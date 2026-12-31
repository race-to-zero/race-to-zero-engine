#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic, secret-scanned, retention-safe recovery archives & offline reconstruction.

Reuses existing `transparency.continuity` and `tools.offline_manifest` directly
without duplicating signing, ledger, or manifest logic.

Security guarantees:
- Pure stdlib, zero network calls.
- Rejects private keys, tokens, `.pem`, `.key`, `.sk`, `.env*`, and credential files.
- Immutable archives: refuses to overwrite an existing target archive directory.
- Anti-rollback verification against a prior `rtz-recovery-manifest-v1.json`.
- Preserves `auto_trust_on_primary_outage: false` strictly.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
SCHEMA_VERSION = "rtz-recovery-manifest-v1"
MANIFEST_NAME = "rtz-recovery-manifest-v1.json"

_SECRET_RE = re.compile(
    r"(?:ghp_[A-Za-z0-9]{20,}|gho_[A-Za-z0-9]{20,}|ghs_[A-Za-z0-9]{20,}|"
    r"github_pat_[A-Za-z0-9_]{20,}|AKIA[0-9A-Z]{16}|"
    r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----)"
)
_FORBIDDEN_NAME_RE = re.compile(
    r"(?:\.pem$|\.key$|\.sk$|\.p12$|\.pfx$|^\.env|credentials|id_rsa|id_ed25519)",
    re.IGNORECASE,
)

# Relative paths included from the engine repository when present.
CORE_ARCHIVE_PATHS: tuple[str, ...] = (
    "events/ledger.jsonl",
    "snapshots/public/snapshot.json",
    "snapshots/public/manifest.sha256",
    "snapshots/public/expansion-catalogue.json",
    "challenges/open_races.json",
    "challenges/contracts/races.json",
    "challenges/headroom_report.json",
    "supply_chain/offline_manifest.json",
    "transparency/continuity_manifest.json",
    "transparency/keyring.json",
    "transparency/checkpoints/latest.checkpoint",
    "security/reviewers.json",
    "docs/MIRROR_POLICY.md",
    "docs/PROJECT_CONTINUITY.md",
)

OPTIONAL_COMMUNITY_FILES: tuple[str, ...] = (
    "discussions_snapshot.json",
    "research_issues_snapshot.json",
    "live_activity_snapshot.json",
    "clearance_index.json",
    "quarantine_index.json",
)


class PreservationError(ValueError):
    """Raised when building or verifying a recovery archive fails closed."""


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _scan_no_secrets(path: Path, rel: str) -> None:
    if path.is_symlink():
        raise PreservationError(f"Symlink forbidden in recovery archive: {rel}")
    if _FORBIDDEN_NAME_RE.search(path.name):
        raise PreservationError(f"Sensitive filename forbidden in recovery archive: {rel}")
    data = path.read_bytes()
    if len(data) <= 8 * 1024 * 1024:
        text = data.decode("utf-8", errors="ignore")
        if _SECRET_RE.search(text):
            raise PreservationError(f"Potential secret/private key detected in recovery archive: {rel}")


def _parse_iso_utc(raw: Any) -> datetime | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    s = raw.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
    except ValueError:
        return None
    return dt.astimezone(timezone.utc) if dt.tzinfo else dt.replace(tzinfo=timezone.utc)


def _count_ledger_lines(path: Path) -> int:
    if not path.is_file():
        return 0
    return sum(1 for line in path.read_text(encoding="utf-8", errors="replace").splitlines() if line.strip())


def build_archive(
    *,
    repo_root: Path = REPO_ROOT,
    out_dir: Path,
    community_dir: Path | None = None,
    prev_manifest_path: Path | None = None,
    allow_existing_empty: bool = False,
) -> dict[str, Any]:
    """Build an immutable, secret-scanned recovery archive directory."""
    if out_dir.exists() and (not allow_existing_empty or any(out_dir.iterdir())):
        raise PreservationError(f"Archive directory already exists (immutable retention): {out_dir}")
    out_dir.mkdir(parents=True, exist_ok=True)

    files_meta: dict[str, dict[str, Any]] = {}
    for rel in CORE_ARCHIVE_PATHS:
        src = repo_root / rel
        if not src.is_file():
            continue
        _scan_no_secrets(src, rel)
        dst = out_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        files_meta[rel] = {
            "sha256": _sha256_file(dst),
            "bytes": dst.stat().st_size,
        }

    if community_dir is not None and community_dir.is_dir():
        for name in OPTIONAL_COMMUNITY_FILES:
            src = community_dir / name
            if not src.is_file():
                continue
            rel = f"community/{name}"
            _scan_no_secrets(src, rel)
            dst = out_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            files_meta[rel] = {
                "sha256": _sha256_file(dst),
                "bytes": dst.stat().st_size,
            }

    if not files_meta:
        raise PreservationError("No archival artifacts found to package.")

    snap_path = out_dir / "snapshots/public/snapshot.json"
    entries_count = 0
    open_races_count = 0
    snapshot_generated_at: str | None = None
    if snap_path.is_file():
        snap = json.loads(snap_path.read_text(encoding="utf-8"))
        entries_count = len(snap.get("entries") or [])
        open_races_count = len(snap.get("open_races") or [])
        snapshot_generated_at = snap.get("generated_at")

    ledger_lines = _count_ledger_lines(out_dir / "events/ledger.jsonl")

    manifest: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "canonical_project_id": "race-to-zero/v1",
        "auto_trust_on_primary_outage": False,
        "contains_secrets": False,
        "stats": {
            "file_count": len(files_meta),
            "total_bytes": sum(v["bytes"] for v in files_meta.values()),
            "ledger_lines": ledger_lines,
            "entries_count": entries_count,
            "open_races_count": open_races_count,
            "snapshot_generated_at": snapshot_generated_at,
        },
        "files": files_meta,
    }
    manifest_path = out_dir / MANIFEST_NAME
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Enforce anti-rollback monotonicity immediately if a previous manifest is supplied.
    verify_archive(archive_dir=out_dir, prev_manifest_path=prev_manifest_path)
    return manifest


def verify_archive(
    *,
    archive_dir: Path,
    prev_manifest_path: Path | None = None,
) -> dict[str, Any]:
    """Verify SHA-256 integrity, zero secrets, and anti-rollback monotonicity."""
    mpath = archive_dir / MANIFEST_NAME
    if not mpath.is_file():
        raise PreservationError(f"Missing recovery manifest: {mpath}")
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    if manifest.get("schema_version") != SCHEMA_VERSION:
        raise PreservationError(f"Unexpected manifest schema: {manifest.get('schema_version')!r}")
    if manifest.get("auto_trust_on_primary_outage") is not False:
        raise PreservationError("auto_trust_on_primary_outage must remain strictly false.")

    listed = manifest.get("files") or {}
    if not isinstance(listed, dict) or not listed:
        raise PreservationError("Recovery manifest lists zero files.")

    # Verify every listed file exists, passes secret scan, and matches SHA-256.
    for rel, meta in listed.items():
        if ".." in rel or rel.startswith("/"):
            raise PreservationError(f"Unsafe path in manifest: {rel!r}")
        p = archive_dir / rel
        if not p.is_file():
            raise PreservationError(f"Missing archived file: {rel}")
        _scan_no_secrets(p, rel)
        actual_sha = _sha256_file(p)
        if actual_sha != meta.get("sha256"):
            raise PreservationError(f"SHA-256 mismatch for {rel}: {actual_sha} != {meta.get('sha256')}")

    # Ensure zero unlisted files crept into the archive.
    actual_rels = {
        p.relative_to(archive_dir).as_posix()
        for p in archive_dir.rglob("*")
        if p.is_file() and p.name != MANIFEST_NAME
    }
    extra = sorted(actual_rels - set(listed.keys()))
    if extra:
        raise PreservationError(f"Unexpected unlisted file(s) in archive: {extra}")

    # Anti-rollback check against previous historical archive manifest.
    if prev_manifest_path is not None and prev_manifest_path.is_file():
        prev = json.loads(prev_manifest_path.read_text(encoding="utf-8"))
        ps = prev.get("stats") or {}
        cs = manifest.get("stats") or {}
        if int(cs.get("ledger_lines") or 0) < int(ps.get("ledger_lines") or 0):
            raise PreservationError(
                f"Rollback detected: ledger_lines decreased ({cs.get('ledger_lines')} < {ps.get('ledger_lines')})."
            )
        if int(cs.get("entries_count") or 0) < int(ps.get("entries_count") or 0):
            raise PreservationError(
                f"Rollback detected: entries_count decreased ({cs.get('entries_count')} < {ps.get('entries_count')})."
            )
        pdt = _parse_iso_utc(ps.get("snapshot_generated_at"))
        cdt = _parse_iso_utc(cs.get("snapshot_generated_at"))
        if pdt is not None and cdt is not None and cdt < pdt:
            raise PreservationError(
                f"Rollback detected: snapshot_generated_at moved backwards ({cs.get('snapshot_generated_at')} < {ps.get('snapshot_generated_at')})."
            )

    return {"ok": True, "file_count": len(listed), "stats": manifest.get("stats")}


def offline_reconstruct_check(
    *,
    archive_dir: Path,
    repo_root: Path = REPO_ROOT,
    run_lean: bool = False,
) -> dict[str, Any]:
    """Verify network-disabled reconstruction checks against an archive & local repo."""
    env = dict(os.environ, RTZ_OFFLINE="1")
    ver = verify_archive(archive_dir=archive_dir)

    om_proc = subprocess.run(
        [sys.executable, "-m", "tools.offline_manifest", "--check"],
        cwd=str(repo_root),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    cont_proc = subprocess.run(
        [sys.executable, "-m", "transparency.cli", "continuity", "verify"],
        cwd=str(repo_root),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )

    lean_status = "skipped"
    lean_detail: str | None = None
    if run_lean:
        cand = repo_root / "challenges/N03/v2/reference.sbean"
        if not cand.is_file():
            cand = repo_root / "challenges/ML113/v1/baseline.sbean"
        if shutil.which("lean") and shutil.which("lake") and cand.is_file():
            lp = subprocess.run(
                [sys.executable, "-m", "checkers.replay", "--input", str(cand)],
                cwd=str(repo_root),
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            lean_status = "passed" if lp.returncode == 0 else "failed"
            lean_detail = (lp.stdout or lp.stderr).strip()[:400]
        else:
            lean_status = "unavailable"
            lean_detail = "lean/lake or reference.sbean not found locally"

    ok = ver["ok"] and om_proc.returncode == 0 and cont_proc.returncode == 0 and lean_status in {"passed", "skipped", "unavailable"}
    return {
        "ok": ok,
        "offline_mode": True,
        "archive_verified": ver["ok"],
        "offline_manifest_ok": om_proc.returncode == 0,
        "continuity_verify_ok": cont_proc.returncode == 0,
        "lean_replay_status": lean_status,
        "lean_replay_detail": lean_detail,
        "stats": ver["stats"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Race to Zero preservation archive builder & offline reconstructor.")
    sub = p.add_subparsers(dest="cmd", required=True)

    pb = sub.add_parser("build")
    pb.add_argument("--out-dir", required=True)
    pb.add_argument("--repo-root", default=str(REPO_ROOT))
    pb.add_argument("--community-dir", default=None)
    pb.add_argument("--prev-manifest", default=None)

    pv = sub.add_parser("verify")
    pv.add_argument("--archive-dir", required=True)
    pv.add_argument("--prev-manifest", default=None)

    pr = sub.add_parser("offline-reconstruct")
    pr.add_argument("--archive-dir", required=True)
    pr.add_argument("--repo-root", default=str(REPO_ROOT))
    pr.add_argument("--run-lean", action="store_true")

    args = p.parse_args(argv)
    try:
        if args.cmd == "build":
            out = build_archive(
                repo_root=Path(args.repo_root),
                out_dir=Path(args.out_dir),
                community_dir=Path(args.community_dir) if args.community_dir else None,
                prev_manifest_path=Path(args.prev_manifest) if args.prev_manifest else None,
            )
            print(json.dumps({"ok": True, "stats": out["stats"]}, indent=2))
            return 0
        if args.cmd == "verify":
            out = verify_archive(
                archive_dir=Path(args.archive_dir),
                prev_manifest_path=Path(args.prev_manifest) if args.prev_manifest else None,
            )
            print(json.dumps(out, indent=2))
            return 0
        out = offline_reconstruct_check(
            archive_dir=Path(args.archive_dir),
            repo_root=Path(args.repo_root),
            run_lean=bool(args.run_lean),
        )
        print(json.dumps(out, indent=2))
        return 0 if out["ok"] else 1
    except PreservationError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
