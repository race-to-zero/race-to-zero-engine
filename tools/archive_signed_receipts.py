# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Archive, preserve raw bytes, and strictly verify historical signed receipts.

Downloads `signed-receipt` GitHub Actions artifacts from
`race-to-zero/open-algorithm-agents` (or re-verifies an existing local archive
offline via `--from-archive`), verifies every unique receipt's hybrid
`Ed25519 + ML-DSA-65` signature against `transparency/keys/keyring.json`, and
performs **unambiguous full-identity reconciliation** against every applicable
signed field of `events/ledger.jsonl` (`plan_evaluated` entries).

Never inflates coverage via partial metadata matches. Reports exact counts for:
`verified_exact`, `ambiguous`, `conflicting`, `unverifiable`, `missing`,
`expired_artifacts`, `download_errors`, and `non_ledger_verified_receipts`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import io
import json
import subprocess
import sys
import tarfile
import zipfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from transparency.cas import sha256_bytes
from transparency.signing import (
    ALG_HYBRID,
    load_keyring,
    supports_ml_dsa_65,
    verify_receipt_signature,
)

REPO_DEFAULT = "race-to-zero/open-algorithm-agents"
ARTIFACT_NAME = "signed-receipt"

RECONCILE_FIELDS: tuple[str, ...] = (
    "race_id",
    "spec_version",
    "case_id",
    "source_sha256",
    "canonical_sbean_sha256",
    "lowered_ir_sha256",
    "discovery_id",
    "pr_number",
    "pr_head_sha",
    "submission_id",
    "cost",
    "verifier_commit_sha",
    "verifier_repo_id",
    "theorem",
)


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _list_artifacts(repo: str, name: str) -> list[dict[str, Any]]:
    proc = subprocess.run(
        [
            "gh",
            "api",
            "--paginate",
            f"repos/{repo}/actions/artifacts?name={name}&per_page=100",
            "--jq",
            ".artifacts[] | {id, name, size_in_bytes, expired, created_at, expires_at, workflow_run_id: .workflow_run.id}",
        ],
        capture_output=True,
        text=True,
        timeout=120,
        check=True,
    )
    items: list[dict[str, Any]] = []
    for line in proc.stdout.splitlines():
        line = line.strip()
        if line:
            items.append(json.loads(line))
    return items


def _download_artifact_zip(repo: str, artifact_id: int) -> bytes:
    proc = subprocess.run(
        ["gh", "api", f"repos/{repo}/actions/artifacts/{artifact_id}/zip"],
        capture_output=True,
        timeout=60,
        check=True,
    )
    return proc.stdout


def _extract_receipt_jsons(zip_bytes: bytes) -> list[tuple[str, bytes]]:
    out: list[tuple[str, bytes]] = []
    with zipfile.ZipFile(io.BytesIO(zip_bytes), "r") as zf:
        for info in zf.infolist():
            if info.is_dir():
                continue
            name = info.filename
            if name.startswith("/") or ".." in Path(name).parts:
                continue
            if not name.endswith(".json"):
                continue
            out.append((Path(name).name, zf.read(info)))
    return out


def _load_ledger_plan_evaluated(repo_root: Path, ref: str = "origin/competition-data") -> list[dict[str, Any]]:
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "show", f"{ref}:events/ledger.jsonl"],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    events: list[dict[str, Any]] = []
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        obj = json.loads(line)
        if (obj.get("type") or obj.get("event_type")) == "plan_evaluated":
            events.append(obj)
    return events


def _parse_assumptions(receipt: dict[str, Any]) -> dict[str, str]:
    parsed: dict[str, str] = {}
    assumptions = receipt.get("assumptions")
    if isinstance(assumptions, list):
        for item in assumptions:
            if isinstance(item, str) and "=" in item:
                k, v = item.split("=", 1)
                k = k.strip()
                if k and k not in parsed:
                    parsed[k] = v.strip()
    return parsed


def extract_receipt_identity(receipt: dict[str, Any]) -> dict[str, str | None]:
    """Extract every signed identity field from top-level fields and assumptions."""
    a = _parse_assumptions(receipt)

    def _s(val: Any) -> str | None:
        if val is None:
            return None
        s = str(val).strip()
        return s if s and s != "None" else None

    return {
        "race_id": _s(receipt.get("race_id")),
        "spec_version": _s(receipt.get("spec_version")),
        "case_id": _s(a.get("case_id")),
        "source_sha256": _s(receipt.get("source_sha256")),
        "canonical_sbean_sha256": _s(a.get("canonical_sbean_sha256")),
        "lowered_ir_sha256": _s(receipt.get("canonical_plan_sha256") or a.get("lowered_ir_sha256")),
        "discovery_id": _s(receipt.get("discovery_id")),
        "pr_number": _s(a.get("pr_number")),
        "pr_head_sha": _s(a.get("pr_head_sha")),
        "submission_id": _s(a.get("submission_id")),
        "cost": _s(receipt.get("cost")),
        "verifier_commit_sha": _s(a.get("verifier_commit_sha")),
        "verifier_repo_id": _s(a.get("verifier_repo_id")),
        "theorem": _s(receipt.get("theorem")),
    }


def extract_ledger_identity(event: dict[str, Any]) -> dict[str, str | None]:
    """Extract every comparable identity field from a `plan_evaluated` ledger event."""
    def _s(val: Any) -> str | None:
        if val is None:
            return None
        s = str(val).strip()
        return s if s and s != "None" else None

    return {
        "race_id": _s(event.get("race_id")),
        "spec_version": _s(event.get("spec_version")),
        "case_id": _s(event.get("case_id")),
        "source_sha256": _s(event.get("source_sha256")),
        "canonical_sbean_sha256": _s(event.get("canonical_sbean_sha256")),
        "lowered_ir_sha256": _s(event.get("lowered_ir_sha256") or event.get("plan_digest")),
        "discovery_id": _s(event.get("discovery_id")),
        "pr_number": _s(event.get("pr_number")),
        "pr_head_sha": _s(event.get("pr_head_sha")),
        "submission_id": _s(event.get("submission_id")),
        "cost": _s(event.get("work_cost")),
        "verifier_commit_sha": _s(event.get("verifier_commit_sha")),
        "verifier_repo_id": _s(event.get("verifier_repo_id")),
        "theorem": _s(event.get("theorem")),
    }


def compare_identities(
    ledger_id: dict[str, str | None],
    receipt_id: dict[str, str | None],
) -> list[dict[str, str | None]]:
    """Return list of field mismatches across ALL applicable signed identity fields.

    Every non-null field on the ledger event MUST exist and equal the receipt's
    signed field (fail closed if a required field is missing on the receipt).
    """
    mismatches: list[dict[str, str | None]] = []
    for field in RECONCILE_FIELDS:
        lv = ledger_id.get(field)
        rv = receipt_id.get(field)
        if lv is None:
            continue
        if rv is None or rv != lv:
            mismatches.append({"field": field, "ledger": lv, "receipt": rv})
    return mismatches


def reconcile_ledger_against_receipts(
    ledger_events: list[dict[str, Any]],
    receipts_by_sha: dict[str, dict[str, Any]],
    verified_ok: set[str],
) -> dict[str, Any]:
    """Classify every ledger event unambiguously without inflating coverage."""
    by_discovery: dict[str, list[str]] = {}
    by_pr: dict[str, list[str]] = {}
    by_submission: dict[str, list[str]] = {}
    r_ids: dict[str, dict[str, str | None]] = {}

    for r_sha, receipt in receipts_by_sha.items():
        ident = extract_receipt_identity(receipt)
        r_ids[r_sha] = ident
        if ident["discovery_id"]:
            by_discovery.setdefault(ident["discovery_id"], []).append(r_sha)
        if ident["pr_number"]:
            by_pr.setdefault(ident["pr_number"], []).append(r_sha)
        if ident["submission_id"]:
            by_submission.setdefault(ident["submission_id"], []).append(r_sha)

    verified_exact_shas: set[str] = set()
    counts = {
        "verified_exact": 0,
        "ambiguous": 0,
        "conflicting": 0,
        "unverifiable": 0,
        "missing": 0,
    }
    samples: dict[str, list[dict[str, Any]]] = {
        "ambiguous": [],
        "conflicting": [],
        "unverifiable": [],
        "missing": [],
    }

    for ev in ledger_events:
        lid = extract_ledger_identity(ev)
        cands: set[str] = set()
        if lid["discovery_id"]:
            cands.update(by_discovery.get(lid["discovery_id"], ()))
        if lid["pr_number"]:
            cands.update(by_pr.get(lid["pr_number"], ()))
        if lid["submission_id"]:
            cands.update(by_submission.get(lid["submission_id"], ()))

        if not cands:
            counts["missing"] += 1
            if len(samples["missing"]) < 20:
                samples["missing"].append({"discovery_id": lid["discovery_id"], "pr_number": lid["pr_number"], "case_id": lid["case_id"]})
            continue

        if len(cands) > 1:
            # Ambiguous if more than one receipt matches any strong identity key.
            counts["ambiguous"] += 1
            if len(samples["ambiguous"]) < 20:
                samples["ambiguous"].append({
                    "discovery_id": lid["discovery_id"],
                    "pr_number": lid["pr_number"],
                    "candidate_receipt_shas": sorted(cands),
                })
            continue

        r_sha = next(iter(cands))
        if r_sha not in verified_ok:
            counts["unverifiable"] += 1
            if len(samples["unverifiable"]) < 20:
                samples["unverifiable"].append({
                    "discovery_id": lid["discovery_id"],
                    "pr_number": lid["pr_number"],
                    "receipt_sha256": r_sha,
                })
            continue

        mismatches = compare_identities(lid, r_ids[r_sha])
        if mismatches:
            counts["conflicting"] += 1
            if len(samples["conflicting"]) < 20:
                samples["conflicting"].append({
                    "discovery_id": lid["discovery_id"],
                    "pr_number": lid["pr_number"],
                    "receipt_sha256": r_sha,
                    "mismatches": mismatches,
                })
            continue

        counts["verified_exact"] += 1
        verified_exact_shas.add(r_sha)

    non_ledger_verified = sorted(verified_ok - verified_exact_shas)
    return {
        "reconcile_fields": list(RECONCILE_FIELDS),
        "ledger_plan_evaluated_total": len(ledger_events),
        **counts,
        "non_ledger_verified_receipts": len(non_ledger_verified),
        "samples": samples,
        "exact_match_complete": (
            counts["verified_exact"] == len(ledger_events)
            and counts["ambiguous"] == 0
            and counts["conflicting"] == 0
            and counts["unverifiable"] == 0
            and counts["missing"] == 0
        ),
    }


def _verify_one(
    item: tuple[str, dict[str, Any]],
    keyring: dict[str, Any],
) -> tuple[str, bool, str | None, str]:
    r_sha, receipt = item
    sig = receipt.get("signature") if isinstance(receipt.get("signature"), dict) else {}
    alg = str(sig.get("algorithm") or "missing")
    ok, err = verify_receipt_signature(receipt, keyring, required_role="verifier")
    return r_sha, ok, err, alg


def _load_receipts_from_archive(archive_path: Path) -> tuple[dict[str, bytes], dict[str, dict[str, Any]], int, int]:
    raw_by_sha: dict[str, bytes] = {}
    objs_by_sha: dict[str, dict[str, Any]] = {}
    raw_files = 0
    dupes = 0
    with tarfile.open(archive_path, "r:gz") as tf:
        for member in tf.getmembers():
            if not member.isfile() or not member.name.startswith("receipts/") or not member.name.endswith(".json"):
                continue
            if member.issym() or member.islnk() or ".." in Path(member.name).parts:
                raise RuntimeError(f"Unsafe archive entry blocked: {member.name!r}")
            raw = tf.extractfile(member).read()
            raw_files += 1
            r_sha = sha256_bytes(raw)
            if r_sha in raw_by_sha:
                dupes += 1
                continue
            raw_by_sha[r_sha] = raw
            objs_by_sha[r_sha] = json.loads(raw.decode("utf-8"))
    return raw_by_sha, objs_by_sha, raw_files, dupes


def archive_receipts(
    *,
    repo: str,
    repo_root: Path,
    keyring_path: Path,
    out_tar: Path | None,
    out_manifest: Path,
    from_archive: Path | None = None,
    workers: int = 12,
    max_artifacts: int | None = None,
) -> dict[str, Any]:
    if not supports_ml_dsa_65():
        raise RuntimeError("OpenSSL >= 3.5 with ML-DSA-65 support is required; refusing partial verification.")

    keyring = load_keyring(keyring_path)
    ledger_events = _load_ledger_plan_evaluated(repo_root)

    download_errors: list[dict[str, Any]] = []
    raw_by_sha: dict[str, bytes] = {}
    objs_by_sha: dict[str, dict[str, Any]] = {}
    receipt_meta: dict[str, dict[str, Any]] = {}
    raw_receipt_files = 0
    duplicate_files = 0
    artifacts_total = 0
    expired_count = 0
    earliest_expiry: str | None = None
    mode = "offline_archive" if from_archive is not None else "live_github"

    if from_archive is not None:
        raw_by_sha, objs_by_sha, raw_receipt_files, duplicate_files = _load_receipts_from_archive(from_archive)
        for r_sha in raw_by_sha:
            receipt_meta[r_sha] = {"artifact_ids": []}
    else:
        artifacts = _list_artifacts(repo, ARTIFACT_NAME)
        artifacts_total = len(artifacts)
        live_artifacts = [a for a in artifacts if not a.get("expired")]
        expired_count = artifacts_total - len(live_artifacts)
        if max_artifacts is not None:
            live_artifacts = live_artifacts[:max_artifacts]
        for a in live_artifacts:
            exp = a.get("expires_at")
            if isinstance(exp, str) and (earliest_expiry is None or exp < earliest_expiry):
                earliest_expiry = exp

        def _fetch(a: dict[str, Any]) -> tuple[dict[str, Any], bytes | None, str | None]:
            try:
                return a, _download_artifact_zip(repo, int(a["id"])), None
            except Exception as exc:
                return a, None, str(exc)[:200]

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
            for a, zbytes, err in pool.map(_fetch, live_artifacts):
                if err is not None or zbytes is None:
                    download_errors.append({"artifact_id": a.get("id"), "error": err})
                    continue
                try:
                    jsons = _extract_receipt_jsons(zbytes)
                except Exception as exc:
                    download_errors.append({"artifact_id": a.get("id"), "error": f"bad_zip: {exc}"})
                    continue
                for fname, raw in jsons:
                    raw_receipt_files += 1
                    try:
                        obj = json.loads(raw.decode("utf-8"))
                    except Exception as exc:
                        download_errors.append({"artifact_id": a.get("id"), "file": fname, "error": f"bad_json: {exc}"})
                        continue
                    if not isinstance(obj, dict):
                        continue
                    # Deduplicate by literal raw file SHA-256 to preserve original bytes unchanged.
                    r_sha = sha256_bytes(raw)
                    if r_sha in raw_by_sha:
                        duplicate_files += 1
                        receipt_meta[r_sha]["artifact_ids"].append(int(a["id"]))
                        continue
                    raw_by_sha[r_sha] = raw
                    objs_by_sha[r_sha] = obj
                    receipt_meta[r_sha] = {
                        "filename": fname,
                        "artifact_ids": [int(a["id"])],
                        "created_at": a.get("created_at"),
                        "expires_at": a.get("expires_at"),
                        "workflow_run_id": a.get("workflow_run_id"),
                    }

    verified_ok: set[str] = set()
    failed_verify: list[dict[str, Any]] = []
    alg_counts: dict[str, int] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        futs = [pool.submit(_verify_one, item, keyring) for item in objs_by_sha.items()]
        for fut in concurrent.futures.as_completed(futs):
            r_sha, ok, err, alg = fut.result()
            alg_counts[alg] = alg_counts.get(alg, 0) + 1
            if ok:
                verified_ok.add(r_sha)
            else:
                r = objs_by_sha[r_sha]
                failed_verify.append({
                    "receipt_sha256": r_sha,
                    "discovery_id": r.get("discovery_id"),
                    "race_id": r.get("race_id"),
                    "algorithm": alg,
                    "error": err,
                })

    reconciliation = reconcile_ledger_against_receipts(ledger_events, objs_by_sha, verified_ok)

    archive_path_str = str(from_archive) if from_archive is not None else None
    archive_bytes = from_archive.stat().st_size if from_archive is not None else 0
    archive_sha = hashlib.sha256(from_archive.read_bytes()).hexdigest() if from_archive is not None else None

    if out_tar is not None:
        out_tar.parent.mkdir(parents=True, exist_ok=True)
        receipt_index: list[dict[str, Any]] = []
        with tarfile.open(out_tar, "w:gz") as tf:
            for r_sha in sorted(raw_by_sha):
                raw = raw_by_sha[r_sha]
                info = tarfile.TarInfo(name=f"receipts/{r_sha}.json")
                info.size = len(raw)
                info.mode = 0o644
                info.mtime = 0
                tf.addfile(info, io.BytesIO(raw))
                r = objs_by_sha[r_sha]
                sig = r.get("signature") if isinstance(r.get("signature"), dict) else {}
                ident = extract_receipt_identity(r)
                receipt_index.append({
                    "raw_sha256": r_sha,
                    **ident,
                    "signature_algorithm": sig.get("algorithm"),
                    "signature_verified": r_sha in verified_ok,
                    "artifact_ids": sorted(receipt_meta.get(r_sha, {}).get("artifact_ids", [])),
                })
            idx_bytes = (json.dumps(receipt_index, indent=2, sort_keys=True) + "\n").encode("utf-8")
            info = tarfile.TarInfo(name="receipt_index.json")
            info.size = len(idx_bytes)
            info.mode = 0o644
            info.mtime = 0
            tf.addfile(info, io.BytesIO(idx_bytes))
        archive_path_str = str(out_tar)
        archive_bytes = out_tar.stat().st_size
        archive_sha = hashlib.sha256(out_tar.read_bytes()).hexdigest()

    out_manifest.parent.mkdir(parents=True, exist_ok=True)
    ok_overall = (
        len(download_errors) == 0
        and expired_count == 0
        and len(failed_verify) == 0
        and reconciliation["exact_match_complete"]
    )
    manifest = {
        "schema_version": "rtz-signed-receipt-archive-v2",
        "mode": mode,
        "generated_utc": _utc_now(),
        "ok": ok_overall,
        "source_repo": repo,
        "artifact_name": ARTIFACT_NAME,
        "keyring_path": str(keyring_path),
        "artifacts_listed_total": artifacts_total,
        "expired_artifacts": expired_count,
        "earliest_artifact_expiry_utc": earliest_expiry,
        "download_errors_count": len(download_errors),
        "download_errors_sample": download_errors[:10],
        "raw_receipt_files_extracted": raw_receipt_files,
        "duplicate_receipt_files": duplicate_files,
        "unique_receipts": len(raw_by_sha),
        "signature_algorithms": alg_counts,
        "cryptographically_verified_hybrid_or_pq": len(verified_ok),
        "verification_failed_count": len(failed_verify),
        "verification_failed_sample": failed_verify[:10],
        "reconciliation": reconciliation,
        "archive_path": archive_path_str,
        "archive_bytes": archive_bytes,
        "archive_sha256": archive_sha,
        "bytes_preserved_verbatim": True,
        "required_algorithm_note": f"Verified via transparency.signing.verify_receipt_signature (preferred {ALG_HYBRID}).",
    }
    out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Archive and strictly verify signed-receipt artifacts.")
    parser.add_argument("--repo", default=REPO_DEFAULT)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--keyring", type=Path, default=Path("transparency/keys/keyring.json"))
    parser.add_argument("--from-archive", type=Path, default=None, help="Re-verify an existing local archive offline.")
    parser.add_argument("--out-tar", type=Path, default=None)
    parser.add_argument("--out-manifest", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--max-artifacts", type=int, default=None)
    args = parser.parse_args(argv)
    res = archive_receipts(
        repo=args.repo,
        repo_root=args.repo_root,
        keyring_path=args.keyring,
        out_tar=args.out_tar,
        out_manifest=args.out_manifest,
        from_archive=args.from_archive,
        workers=args.workers,
        max_artifacts=args.max_artifacts,
    )
    print(json.dumps(res, indent=2))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
