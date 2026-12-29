#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Idempotent reconciliation helper for verified flagship submissions.

Checks:
1. Immutable flagship repository identity (`1515721584`) and live PR merge state.
2. Presence and `merge_commit_sha` consistency in `events/ledger.jsonl`.
3. Optional `origin/competition-data` commit SHA and `snapshots/public/manifest.sha256`.
4. Optional explicit dispatch of `publish-competition-data.yml` (when merged and
   missing from ledger, with a supplied signed receipt file) and/or
   `publish-competition-snapshot.yml` (when `competition-data` commit + snapshot
   digest are available).

Pure stdlib Python. Never uses `--admin` bypass, never mutates branch protection,
and never leaks tokens in output JSON.
"""

from __future__ import annotations

import argparse
import base64
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Callable
import urllib.error
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.scoring import load_events_jsonl

DEFAULT_SUBMISSIONS_REPO = "race-to-zero/open-algorithm-agents"
DEFAULT_SUBMISSIONS_REPO_ID = 1515721584
DEFAULT_ENGINE_REPO = "race-to-zero/race-to-zero-engine"
DEFAULT_WEBSITE_REPO = "race-to-zero/race-to-zero.github.io"
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_MANIFEST_PATH = REPO_ROOT / "snapshots" / "public" / "manifest.sha256"

_PR_RE = re.compile(r"^[1-9][0-9]{0,8}$")
_SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
_SHA64_RE = re.compile(r"^[0-9a-f]{64}$")

HttpTransportFn = Callable[
    [str, str, dict[str, Any] | None, dict[str, str]],
    tuple[int, dict[str, str], Any],
]


class ReconcileError(ValueError):
    """Raised when reconciliation inputs or live API invariants fail closed."""


def _default_transport(
    method: str,
    url: str,
    payload: dict[str, Any] | None,
    headers: dict[str, str],
) -> tuple[int, dict[str, str], Any]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            resp_headers = {k.lower(): v for k, v in resp.headers.items()}
            raw = resp.read().decode("utf-8")
            body: Any = json.loads(raw) if raw else {}
            return resp.status, resp_headers, body
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in exc.headers.items()} if exc.headers else {}
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            body = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            body = {"message": raw[:240]}
        return exc.code, resp_headers, body


def _parse_manifest_sha256(manifest_path: Path) -> str | None:
    if not manifest_path.is_file():
        return None
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        parts = line.strip().split()
        if len(parts) == 2 and parts[1] == "snapshot.json" and _SHA64_RE.match(parts[0].lower()):
            return parts[0].lower()
    return None


def _find_ledger_entry_for_pr(events: list[dict[str, Any]], pr_number: int) -> dict[str, Any] | None:
    for ev in events:
        if ev.get("type") == "plan_evaluated" and ev.get("pr_number") == pr_number:
            return ev
    return None


def _resolve_git_branch_sha(repo_root: Path, branch: str) -> str | None:
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "--verify", f"origin/{branch}"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    cand = proc.stdout.strip().lower()
    return cand if _SHA40_RE.match(cand) else None


def reconcile_submission(
    *,
    pr_number: int,
    submissions_repo: str = DEFAULT_SUBMISSIONS_REPO,
    engine_repo: str = DEFAULT_ENGINE_REPO,
    website_repo: str = DEFAULT_WEBSITE_REPO,
    ledger_path: Path = DEFAULT_LEDGER_PATH,
    manifest_path: Path = DEFAULT_MANIFEST_PATH,
    repo_root: Path = REPO_ROOT,
    receipt_path: Path | None = None,
    dispatch_data: bool = False,
    dispatch_site: bool = False,
    data_commit_sha: str | None = None,
    dry_run: bool = False,
    dispatch_token: str | None = None,
    transport: HttpTransportFn | None = None,
) -> dict[str, Any]:
    """Inspect and optionally reconcile a verified submission across PR, ledger, and website."""
    if isinstance(pr_number, bool) or not _PR_RE.match(str(pr_number)):
        raise ReconcileError(f"Invalid pr_number: {pr_number!r}")
    http = transport if transport is not None else _default_transport
    base_headers = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "rtz-reconcile-submission/1.0",
    }

    st, _, repo_meta = http("GET", f"https://api.github.com/repos/{submissions_repo}", None, dict(base_headers))
    if st != 200 or not isinstance(repo_meta, dict):
        raise ReconcileError(f"Failed to fetch submissions repo metadata: HTTP {st}")
    if (
        repo_meta.get("id") != DEFAULT_SUBMISSIONS_REPO_ID
        or repo_meta.get("full_name") != DEFAULT_SUBMISSIONS_REPO
    ):
        raise ReconcileError(
            f"Unexpected submissions repo identity: id={repo_meta.get('id')!r}, "
            f"full_name={repo_meta.get('full_name')!r}"
        )

    st, _, pr_data = http(
        "GET",
        f"https://api.github.com/repos/{submissions_repo}/pulls/{pr_number}",
        None,
        dict(base_headers),
    )
    if st != 200 or not isinstance(pr_data, dict):
        raise ReconcileError(f"Failed to fetch PR #{pr_number}: HTTP {st}")

    pr_state = str(pr_data.get("state") or "")
    merged = pr_data.get("merged") is True
    head_sha = str((pr_data.get("head") or {}).get("sha") or "").strip().lower()
    raw_merge = str(pr_data.get("merge_commit_sha") or "").strip().lower()
    merge_sha = raw_merge if (merged and _SHA40_RE.match(raw_merge)) else None

    events = load_events_jsonl(ledger_path) if ledger_path.is_file() else []
    ledger_ev = _find_ledger_entry_for_pr(events, pr_number)
    ledger_present = ledger_ev is not None
    ledger_merge_sha = (
        str(ledger_ev.get("merge_commit_sha")).lower()
        if (ledger_ev and ledger_ev.get("merge_commit_sha"))
        else None
    )

    eff_data_sha = (
        data_commit_sha.strip().lower()
        if (data_commit_sha and data_commit_sha.strip())
        else _resolve_git_branch_sha(repo_root, "competition-data")
    )
    if eff_data_sha is not None and not _SHA40_RE.match(eff_data_sha):
        raise ReconcileError(f"Invalid data_commit_sha: {data_commit_sha!r}")
    snapshot_sha256 = _parse_manifest_sha256(manifest_path)

    actions_needed: list[str] = []
    dispatched: list[dict[str, Any]] = []

    if not merged:
        actions_needed.append("pr_not_merged")
    elif not merge_sha:
        actions_needed.append("missing_merge_commit_sha")
    elif not ledger_present:
        actions_needed.append("dispatch_publish_competition_data")
    elif ledger_merge_sha and ledger_merge_sha != merge_sha:
        raise ReconcileError(
            f"Ledger merge_commit_sha {ledger_merge_sha!r} != live PR merge_commit_sha {merge_sha!r}."
        )
    elif ledger_merge_sha is None:
        actions_needed.append("ledger_missing_merge_commit_sha")

    if ledger_present and eff_data_sha and snapshot_sha256:
        actions_needed.append("verify_or_dispatch_website_snapshot")

    token = dispatch_token if dispatch_token is not None else (
        os.environ.get("RTZ_DISPATCH_TOKEN")
        or os.environ.get("GITHUB_TOKEN")
        or os.environ.get("GH_TOKEN")
    )

    if dispatch_data:
        if not merged or not merge_sha:
            raise ReconcileError(f"Refusing to dispatch data lane: PR #{pr_number} is not merged.")
        if not receipt_path or not receipt_path.is_file():
            raise ReconcileError("--receipt-file is required when using --dispatch-data.")
        rcpt_bytes = receipt_path.read_bytes()
        rcpt = json.loads(rcpt_bytes.decode("utf-8"))
        assumptions = dict(
            item.split("=", 1)
            for item in (rcpt.get("assumptions") or [])
            if isinstance(item, str) and "=" in item
        )
        sub_id = str(assumptions.get("submission_id") or "").strip()
        race_id = str(rcpt.get("race_id") or "").strip()
        spec_version = str(rcpt.get("spec_version") or "").strip()
        if not (sub_id and race_id and spec_version and _SHA40_RE.match(head_sha)):
            raise ReconcileError("Receipt missing required submission_id, race_id, or spec_version.")
        payload = {
            "ref": "main",
            "inputs": {
                "pr_number": str(pr_number),
                "pr_head_sha": head_sha,
                "merge_commit_sha": merge_sha,
                "submission_id": sub_id,
                "race_id": race_id,
                "spec_version": spec_version,
                "receipt_json_b64": base64.b64encode(rcpt_bytes).decode("ascii"),
            },
        }
        if dry_run:
            dispatched.append({"workflow": "publish-competition-data.yml", "dry_run": True, "merge_commit_sha": merge_sha})
        else:
            if not token:
                raise ReconcileError("Dispatch token is required to dispatch publish-competition-data.yml.")
            hdrs = {**base_headers, "Authorization": f"Bearer {token}", "Content-Type": "application/json"}
            dst, _, dbody = http(
                "POST",
                f"https://api.github.com/repos/{engine_repo}/actions/workflows/publish-competition-data.yml/dispatches",
                payload,
                hdrs,
            )
            if not (200 <= dst < 300):
                raise ReconcileError(f"publish-competition-data.yml dispatch failed: HTTP {dst}: {dbody}")
            dispatched.append({"workflow": "publish-competition-data.yml", "http_status": dst, "merge_commit_sha": merge_sha})

    if dispatch_site:
        if not merged or not merge_sha:
            raise ReconcileError(f"Refusing to dispatch site snapshot: PR #{pr_number} is not merged.")
        if not eff_data_sha or not snapshot_sha256:
            raise ReconcileError("Both competition-data commit SHA and manifest snapshot_sha256 are required.")
        payload = {
            "ref": "main",
            "inputs": {
                "eng_data_commit_sha": eff_data_sha,
                "snapshot_sha256": snapshot_sha256,
            },
        }
        if dry_run:
            dispatched.append(
                {
                    "workflow": "publish-competition-snapshot.yml",
                    "dry_run": True,
                    "eng_data_commit_sha": eff_data_sha,
                    "snapshot_sha256": snapshot_sha256,
                }
            )
        else:
            if not token:
                raise ReconcileError("Dispatch token is required to dispatch publish-competition-snapshot.yml.")
            hdrs = {**base_headers, "Authorization": f"Bearer {token}", "Content-Type": "application/json"}
            sst, _, sbody = http(
                "POST",
                f"https://api.github.com/repos/{website_repo}/actions/workflows/publish-competition-snapshot.yml/dispatches",
                payload,
                hdrs,
            )
            if not (200 <= sst < 300):
                raise ReconcileError(f"publish-competition-snapshot.yml dispatch failed: HTTP {sst}: {sbody}")
            dispatched.append(
                {
                    "workflow": "publish-competition-snapshot.yml",
                    "http_status": sst,
                    "eng_data_commit_sha": eff_data_sha,
                    "snapshot_sha256": snapshot_sha256,
                }
            )

    status = "reconciled" if (merged and ledger_present and merge_sha) else (
        "pending_data_lane" if (merged and merge_sha and not ledger_present) else "pending_merge"
    )
    return {
        "ok": True,
        "status": status,
        "pr_number": pr_number,
        "pr_state": pr_state,
        "merged": merged,
        "pr_head_sha": head_sha or None,
        "merge_commit_sha": merge_sha,
        "ledger_present": ledger_present,
        "ledger_entry_id": str(ledger_ev.get("entry_id")) if ledger_ev else None,
        "ledger_merge_commit_sha": ledger_merge_sha,
        "competition_data_commit_sha": eff_data_sha,
        "snapshot_sha256": snapshot_sha256,
        "actions_needed": actions_needed,
        "dispatched": dispatched,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Inspect or idempotently reconcile a verified flagship PR across ledger and website."
    )
    parser.add_argument("--pr-number", type=int, required=True)
    parser.add_argument("--submissions-repo", default=DEFAULT_SUBMISSIONS_REPO)
    parser.add_argument("--engine-repo", default=DEFAULT_ENGINE_REPO)
    parser.add_argument("--website-repo", default=DEFAULT_WEBSITE_REPO)
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER_PATH)
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST_PATH)
    parser.add_argument("--receipt-file", type=Path, default=None)
    parser.add_argument("--data-commit-sha", default=None)
    parser.add_argument("--dispatch-data", action="store_true")
    parser.add_argument("--dispatch-site", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    try:
        report = reconcile_submission(
            pr_number=args.pr_number,
            submissions_repo=args.submissions_repo,
            engine_repo=args.engine_repo,
            website_repo=args.website_repo,
            ledger_path=args.ledger,
            manifest_path=args.manifest,
            receipt_path=args.receipt_file,
            dispatch_data=bool(args.dispatch_data),
            dispatch_site=bool(args.dispatch_site),
            data_commit_sha=args.data_commit_sha,
            dry_run=bool(args.dry_run),
        )
    except ReconcileError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
