# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Archive, deduplicate, and cryptographically verify historical signed receipts.

Downloads `signed-receipt` GitHub Actions artifacts from
`race-to-zero/open-algorithm-agents` (using the local authenticated `gh` CLI),
verifies every unique receipt's hybrid `Ed25519 + ML-DSA-65` signature against
`transparency/keys/keyring.json`, reports exact coverage against
`events/ledger.jsonl` (`plan_evaluated` entries), and writes a portable
secret-free `.tar.gz` archive plus SHA-256 manifest JSON.

Zero paid infrastructure. Fail-closed signature verification via OpenSSL >= 3.5.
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
import tempfile
import zipfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from transparency.cas import canonical_json_bytes, sha256_bytes
from transparency.signing import (
    ALG_HYBRID,
    load_keyring,
    supports_ml_dsa_65,
    verify_receipt_signature,
)

REPO_DEFAULT = "race-to-zero/open-algorithm-agents"
ARTIFACT_NAME = "signed-receipt"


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


def _receipt_match_keys(receipt: dict[str, Any]) -> list[tuple[str, ...]]:
    keys: list[tuple[str, ...]] = []
    did = receipt.get("discovery_id")
    if isinstance(did, str) and did:
        keys.append(("discovery_id", did))
    race = receipt.get("race_id")
    ver = receipt.get("spec_version")
    src = receipt.get("source_sha256")
    if race and ver and src:
        keys.append(("race_ver_src", str(race), str(ver), str(src)))
    return keys


def _ledger_match_keys(event: dict[str, Any]) -> list[tuple[str, ...]]:
    keys: list[tuple[str, ...]] = []
    did = event.get("discovery_id") or event.get("entry_id")
    if isinstance(did, str) and did:
        keys.append(("discovery_id", did))
    payload = event.get("payload") if isinstance(event.get("payload"), dict) else {}
    race = event.get("race_id") or payload.get("race_id")
    ver = event.get("spec_version") or payload.get("spec_version")
    src = (
        event.get("source_sha256")
        or event.get("canonical_sbean_sha256")
        or payload.get("source_sha256")
        or payload.get("candidate_sha256")
    )
    if race and ver and src:
        keys.append(("race_ver_src", str(race), str(ver), str(src)))
    return keys


def _verify_one(
    item: tuple[str, dict[str, Any]],
    keyring: dict[str, Any],
) -> tuple[str, bool, str | None, str]:
    r_sha, receipt = item
    sig = receipt.get("signature") if isinstance(receipt.get("signature"), dict) else {}
    alg = str(sig.get("algorithm") or "missing")
    ok, err = verify_receipt_signature(receipt, keyring, required_role="verifier")
    return r_sha, ok, err, alg


def archive_receipts(
    *,
    repo: str,
    repo_root: Path,
    keyring_path: Path,
    out_tar: Path,
    out_manifest: Path,
    workers: int = 8,
    max_artifacts: int | None = None,
) -> dict[str, Any]:
    if not supports_ml_dsa_65():
        raise RuntimeError("OpenSSL >= 3.5 with ML-DSA-65 support is required; refusing partial verification.")

    keyring = load_keyring(keyring_path)
    artifacts = _list_artifacts(repo, ARTIFACT_NAME)
    live_artifacts = [a for a in artifacts if not a.get("expired")]
    if max_artifacts is not None:
        live_artifacts = live_artifacts[:max_artifacts]

    ledger_events = _load_ledger_plan_evaluated(repo_root)

    download_errors: list[dict[str, Any]] = []
    unique_receipts: dict[str, dict[str, Any]] = {}
    receipt_meta: dict[str, dict[str, Any]] = {}
    raw_receipt_files = 0
    duplicate_files = 0
    earliest_expiry: str | None = None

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
                r_sha = sha256_bytes(canonical_json_bytes(obj))
                if r_sha in unique_receipts:
                    duplicate_files += 1
                    receipt_meta[r_sha]["artifact_ids"].append(int(a["id"]))
                    continue
                unique_receipts[r_sha] = obj
                receipt_meta[r_sha] = {
                    "filename": fname,
                    "artifact_ids": [int(a["id"])],
                    "created_at": a.get("created_at"),
                    "expires_at": a.get("expires_at"),
                    "workflow_run_id": a.get("workflow_run_id"),
                }

    # Verify all unique receipts cryptographically (parallelized OpenSSL invocations).
    verified_ok: set[str] = set()
    failed_verify: list[dict[str, Any]] = []
    alg_counts: dict[str, int] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        futs = [pool.submit(_verify_one, item, keyring) for item in unique_receipts.items()]
        for fut in concurrent.futures.as_completed(futs):
            r_sha, ok, err, alg = fut.result()
            alg_counts[alg] = alg_counts.get(alg, 0) + 1
            if ok:
                verified_ok.add(r_sha)
            else:
                r = unique_receipts[r_sha]
                failed_verify.append({
                    "receipt_sha256": r_sha,
                    "discovery_id": r.get("discovery_id"),
                    "race_id": r.get("race_id"),
                    "algorithm": alg,
                    "error": err,
                })

    # Compute exact ledger coverage against verified unique receipts.
    verified_lookup: set[tuple[str, ...]] = set()
    for r_sha in verified_ok:
        for k in _receipt_match_keys(unique_receipts[r_sha]):
            verified_lookup.add(k)

    any_lookup: set[tuple[str, ...]] = set()
    for r in unique_receipts.values():
        for k in _receipt_match_keys(r):
            any_lookup.add(k)

    matched_verified = 0
    matched_any_only = 0
    missing_ledger_samples: list[dict[str, Any]] = []
    missing_ledger_count = 0

    for ev in ledger_events:
        lkeys = _ledger_match_keys(ev)
        if any(k in verified_lookup for k in lkeys):
            matched_verified += 1
        elif any(k in any_lookup for k in lkeys):
            matched_any_only += 1
        else:
            missing_ledger_count += 1
            if len(missing_ledger_samples) < 25:
                payload = ev.get("payload") if isinstance(ev.get("payload"), dict) else {}
                missing_ledger_samples.append({
                    "discovery_id": ev.get("discovery_id") or ev.get("entry_id"),
                    "race_id": ev.get("race_id") or payload.get("race_id"),
                    "spec_version": ev.get("spec_version") or payload.get("spec_version"),
                    "timestamp_utc": ev.get("recorded_at") or ev.get("timestamp_utc"),
                })

    out_tar.parent.mkdir(parents=True, exist_ok=True)
    out_manifest.parent.mkdir(parents=True, exist_ok=True)

    receipt_index: list[dict[str, Any]] = []
    with tarfile.open(out_tar, "w:gz") as tf:
        for r_sha in sorted(unique_receipts):
            raw = canonical_json_bytes(unique_receipts[r_sha])
            info = tarfile.TarInfo(name=f"receipts/{r_sha}.json")
            info.size = len(raw)
            info.mode = 0o644
            info.mtime = 0
            tf.addfile(info, io.BytesIO(raw))
            r = unique_receipts[r_sha]
            sig = r.get("signature") if isinstance(r.get("signature"), dict) else {}
            receipt_index.append({
                "receipt_sha256": r_sha,
                "discovery_id": r.get("discovery_id"),
                "race_id": r.get("race_id"),
                "spec_version": r.get("spec_version"),
                "source_sha256": r.get("source_sha256"),
                "signature_algorithm": sig.get("algorithm"),
                "signature_verified": r_sha in verified_ok,
                "artifact_ids": sorted(receipt_meta[r_sha]["artifact_ids"]),
            })
        idx_bytes = (json.dumps(receipt_index, indent=2, sort_keys=True) + "\n").encode("utf-8")
        info = tarfile.TarInfo(name="receipt_index.json")
        info.size = len(idx_bytes)
        info.mode = 0o644
        info.mtime = 0
        tf.addfile(info, io.BytesIO(idx_bytes))

    tar_sha = hashlib.sha256(out_tar.read_bytes()).hexdigest()
    manifest = {
        "schema_version": "rtz-signed-receipt-archive-v1",
        "generated_utc": _utc_now(),
        "source_repo": repo,
        "artifact_name": ARTIFACT_NAME,
        "keyring_path": str(keyring_path),
        "artifacts_listed_total": len(artifacts),
        "artifacts_non_expired": len(live_artifacts),
        "earliest_artifact_expiry_utc": earliest_expiry,
        "download_errors_count": len(download_errors),
        "download_errors_sample": download_errors[:10],
        "raw_receipt_files_extracted": raw_receipt_files,
        "duplicate_receipt_files": duplicate_files,
        "unique_receipts": len(unique_receipts),
        "signature_algorithms": alg_counts,
        "cryptographically_verified_hybrid_or_pq": len(verified_ok),
        "verification_failed_count": len(failed_verify),
        "verification_failed_sample": failed_verify[:10],
        "ledger_plan_evaluated_total": len(ledger_events),
        "ledger_matched_verified_receipt": matched_verified,
        "ledger_matched_unverified_only": matched_any_only,
        "ledger_missing_raw_receipt": missing_ledger_count,
        "ledger_missing_samples": missing_ledger_samples,
        "archive_path": str(out_tar),
        "archive_bytes": out_tar.stat().st_size,
        "archive_sha256": tar_sha,
        "required_algorithm_note": f"Verified via transparency.signing.verify_receipt_signature (preferred {ALG_HYBRID}).",
    }
    out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Archive and cryptographically verify signed-receipt artifacts.")
    parser.add_argument("--repo", default=REPO_DEFAULT)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--keyring", type=Path, default=Path("transparency/keys/keyring.json"))
    parser.add_argument("--out-tar", type=Path, required=True)
    parser.add_argument("--out-manifest", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--max-artifacts", type=int, default=None)
    args = parser.parse_args(argv)
    res = archive_receipts(
        repo=args.repo,
        repo_root=args.repo_root,
        keyring_path=args.keyring,
        out_tar=args.out_tar,
        out_manifest=args.out_manifest,
        workers=args.workers,
        max_artifacts=args.max_artifacts,
    )
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
