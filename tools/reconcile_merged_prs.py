#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Scan merged flagship PRs and recover any unpublished signed hybrid PQ receipts.

Security properties:
- Validates immutable flagship repo ID (`1515721584`) before reading PR metadata.
- Treats ALL PR comments as untrusted input: extracts bounded JSON blocks matching
  `Signed hybrid verification receipt (rtz-verification-receipt-v1)` and feeds each
  candidate through `tools.publish_verified_receipt.verify_and_append_receipt()`
  (verifying real Ed25519 + ML-DSA-65 hybrid signatures against `keyring.json`,
  `pr_number`, `pr_head_sha`, `merge_commit_sha`, `strict_improvement`, axioms,
  and duplicate `canonical_sbean_sha256`).
- A forged or tampered receipt block posted by an attacker is logged in
  `rejected_blocks[]` and NEVER prevents recovery of a genuine signed receipt.
- Processes merged PRs in ascending `merged_at` chronological order.
"""

from __future__ import annotations

import argparse
import base64
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Callable
import urllib.error
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.publish_verified_receipt import (
    DEFAULT_KEYRING_PATH,
    DEFAULT_LEDGER_PATH,
    DEFAULT_SNAPSHOT_PATH,
    PublishReceiptError,
    verify_and_append_receipt,
)
from tools.scoring import load_events_jsonl
from transparency.cas import CASError, parse_strict_json_bytes

DEFAULT_SUBMISSIONS_REPO = "race-to-zero/open-algorithm-agents"
DEFAULT_SUBMISSIONS_REPO_ID = 1515721584
_MAX_RECEIPT_BLOCK_BYTES = 32_768
_SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
_RECEIPT_DETAILS_RE = re.compile(
    r"<details>\s*<summary>\s*Signed hybrid verification receipt\s*\(rtz-verification-receipt-v1\)\s*</summary>"
    r"\s*```json\s*(\{.*?\})\s*```\s*</details>",
    re.DOTALL | re.IGNORECASE,
)

HttpTransportFn = Callable[
    [str, str, dict[str, Any] | None, dict[str, str]],
    tuple[int, dict[str, str], Any],
]


class ReconcileMergedError(ValueError):
    """Raised on repository identity or API failures during merged-PR reconciliation."""


def _default_transport(
    method: str,
    url: str,
    payload: dict[str, Any] | None,
    headers: dict[str, str],
) -> tuple[int, dict[str, str], Any]:
    req = urllib.request.Request(url, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            resp_headers = {k.lower(): v for k, v in resp.headers.items()}
            raw = resp.read().decode("utf-8")
            return resp.status, resp_headers, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in exc.headers.items()} if exc.headers else {}
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            body = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            body = {"message": raw[:240]}
        return exc.code, resp_headers, body


def extract_receipt_blocks(comment_body: str) -> list[str]:
    """Extract bounded JSON candidate strings from a PR comment body."""
    if not isinstance(comment_body, str) or "rtz-verification-receipt-v1" not in comment_body:
        return []
    blocks: list[str] = []
    for match in _RECEIPT_DETAILS_RE.finditer(comment_body):
        raw = match.group(1).strip()
        if len(raw.encode("utf-8")) <= _MAX_RECEIPT_BLOCK_BYTES:
            blocks.append(raw)
    return blocks


def _parse_assumptions_map(raw_list: Any) -> dict[str, str]:
    if not isinstance(raw_list, list):
        return {}
    out: dict[str, str] = {}
    for item in raw_list:
        if isinstance(item, str) and "=" in item:
            k, v = item.split("=", 1)
            out[k.strip()] = v.strip()
    return out


def reconcile_merged_prs(
    *,
    submissions_repo: str = DEFAULT_SUBMISSIONS_REPO,
    keyring_path: Path = DEFAULT_KEYRING_PATH,
    ledger_path: Path = DEFAULT_LEDGER_PATH,
    snapshot_path: Path = DEFAULT_SNAPSHOT_PATH,
    max_pages: int = 30,
    per_page: int = 100,
    github_token: str | None = None,
    transport: HttpTransportFn | None = None,
) -> dict[str, Any]:
    """Recover any merged-but-unpublished verified submissions into `ledger_path`."""
    http = transport if transport is not None else _default_transport
    headers = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "rtz-reconcile-merged-prs/1.0",
    }
    tok = github_token if github_token is not None else (
        os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""
    )
    if tok:
        headers["Authorization"] = f"Bearer {tok}"

    st, _, repo_meta = http(
        "GET", f"https://api.github.com/repos/{submissions_repo}", None, dict(headers)
    )
    if st != 200 or not isinstance(repo_meta, dict):
        raise ReconcileMergedError(f"Failed to fetch repo metadata for {submissions_repo}: HTTP {st}")
    if (
        repo_meta.get("id") != DEFAULT_SUBMISSIONS_REPO_ID
        or repo_meta.get("full_name") != DEFAULT_SUBMISSIONS_REPO
    ):
        raise ReconcileMergedError(
            f"Unexpected submissions repo identity: id={repo_meta.get('id')!r}, "
            f"full_name={repo_meta.get('full_name')!r}"
        )

    merged_prs: list[dict[str, Any]] = []
    for page in range(1, max(1, int(max_pages)) + 1):
        url = (
            f"https://api.github.com/repos/{submissions_repo}/pulls"
            f"?state=closed&sort=updated&direction=desc&per_page={int(per_page)}&page={page}"
        )
        pst, _, pbody = http("GET", url, None, dict(headers))
        if pst != 200 or not isinstance(pbody, list):
            raise ReconcileMergedError(f"Failed to list closed PRs (page {page}): HTTP {pst}")
        if not pbody:
            break
        for pr in pbody:
            if not isinstance(pr, dict):
                continue
            if pr.get("merged_at") and (pr.get("base") or {}).get("ref") == "main":
                merged_prs.append(pr)
        if len(pbody) < int(per_page):
            break

    # Chronological oldest -> newest so incumbent chains apply deterministically.
    merged_prs.sort(key=lambda p: (str(p.get("merged_at") or ""), int(p.get("number") or 0)))

    existing_events = load_events_jsonl(ledger_path) if ledger_path.is_file() else []
    recorded_pr_numbers = {
        int(ev["pr_number"])
        for ev in existing_events
        if ev.get("type") == "plan_evaluated" and isinstance(ev.get("pr_number"), int)
    }

    appended: list[dict[str, Any]] = []
    skipped_existing: list[int] = []
    no_receipt: list[int] = []
    rejected_blocks: list[dict[str, Any]] = []

    for pr in merged_prs:
        pr_num = int(pr["number"])
        if pr_num in recorded_pr_numbers:
            skipped_existing.append(pr_num)
            continue
        head_sha = str((pr.get("head") or {}).get("sha") or "").strip().lower()
        merge_sha = str(pr.get("merge_commit_sha") or "").strip().lower()
        if not (_SHA40_RE.match(head_sha) and _SHA40_RE.match(merge_sha)):
            rejected_blocks.append({"pr_number": pr_num, "reason": "invalid_head_or_merge_sha"})
            continue
        user = pr.get("user") or {}
        owner_id = user.get("id")
        owner_handle = user.get("login")

        comments: list[dict[str, Any]] = []
        for cpage in range(1, 6):
            curl = (
                f"https://api.github.com/repos/{submissions_repo}/issues/{pr_num}/comments"
                f"?per_page=100&page={cpage}"
            )
            cst, _, cbody = http("GET", curl, None, dict(headers))
            if cst != 200 or not isinstance(cbody, list) or not cbody:
                break
            comments.extend(c for c in cbody if isinstance(c, dict))
            if len(cbody) < 100:
                break

        candidate_blocks: list[str] = []
        for c in comments:
            candidate_blocks.extend(extract_receipt_blocks(str(c.get("body") or "")))
        if not candidate_blocks:
            no_receipt.append(pr_num)
            continue

        recovered_for_pr = False
        for raw_json in reversed(candidate_blocks):
            try:
                rcpt = parse_strict_json_bytes(raw_json.encode("utf-8"))
                if not isinstance(rcpt, dict):
                    raise PublishReceiptError("Receipt block root must be a JSON object.")
                assumptions = _parse_assumptions_map(rcpt.get("assumptions"))
                sub_id = assumptions.get("submission_id", "")
                race_id = str(rcpt.get("race_id") or "")
                spec_ver = rcpt.get("spec_version")
                if not sub_id:
                    raise PublishReceiptError("Receipt missing submission_id assumption.")
                res = verify_and_append_receipt(
                    pr_number=pr_num,
                    pr_head_sha=head_sha,
                    merge_commit_sha=merge_sha,
                    require_merge_commit=True,
                    submission_id=sub_id,
                    race_id=race_id,
                    spec_version=spec_ver,
                    receipt_json_b64=base64.b64encode(raw_json.encode("utf-8")).decode("ascii"),
                    owner_id=owner_id,
                    owner_handle=owner_handle,
                    keyring_path=keyring_path,
                    ledger_path=ledger_path,
                    snapshot_path=snapshot_path,
                    recorded_at_utc=str(pr.get("merged_at") or "").strip() or None,
                    historical_recovery=True,
                )
                if res.get("appended"):
                    appended.append(res)
                    recorded_pr_numbers.add(pr_num)
                else:
                    skipped_existing.append(pr_num)
                recovered_for_pr = True
                break
            except (CASError, PublishReceiptError, TypeError, ValueError) as exc:
                rejected_blocks.append({"pr_number": pr_num, "reason": str(exc)[:240]})
        if not recovered_for_pr and pr_num not in skipped_existing:
            continue

    return {
        "ok": True,
        "scanned_merged_prs": len(merged_prs),
        "appended_count": len(appended),
        "appended": appended,
        "skipped_existing": skipped_existing,
        "no_receipt": no_receipt,
        "no_receipt_needs_reverify": list(no_receipt),
        "rejected_blocks": rejected_blocks,
        "dispositions": {
            "recovered": [int(str(a["entry_id"]).rsplit("PR", 1)[-1]) for a in appended if "PR" in str(a.get("entry_id", ""))],
            "already_present": len(skipped_existing),
            "needs_trusted_reverify": list(no_receipt),
            "rejected_receipt_blocks": len(rejected_blocks),
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Recover unpublished merged flagship PRs from signed hybrid PQ receipts."
    )
    parser.add_argument("--submissions-repo", default=DEFAULT_SUBMISSIONS_REPO)
    parser.add_argument("--keyring", type=Path, default=DEFAULT_KEYRING_PATH)
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER_PATH)
    parser.add_argument("--snapshot", type=Path, default=DEFAULT_SNAPSHOT_PATH)
    parser.add_argument("--max-pages", type=int, default=30)
    parser.add_argument("--per-page", type=int, default=100)
    parser.add_argument("--full-scan", action="store_true", help="Scan up to 50 pages (5,000 closed PRs).")
    parser.add_argument("--summary-out", type=Path, default=None)
    args = parser.parse_args(argv)

    eff_max_pages = max(args.max_pages, 50) if args.full_scan else args.max_pages
    eff_per_page = max(1, min(100, int(args.per_page)))
    try:
        summary = reconcile_merged_prs(
            submissions_repo=args.submissions_repo,
            keyring_path=args.keyring,
            ledger_path=args.ledger,
            snapshot_path=args.snapshot,
            max_pages=eff_max_pages,
            per_page=eff_per_page,
        )
    except ReconcileMergedError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
