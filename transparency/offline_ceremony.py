#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Offline, encrypted-at-rest ML-DSA-65 root-of-trust ceremony kit.

Uses OpenSSL >= 3.5 exclusively (zero custom cryptography, zero network calls).
Private keys are ALWAYS encrypted at rest with AES-256-CBC + PBKDF2 passphrase
files (0600 permissions) and never written unencrypted to disk.

Subcommands:
    rehearse       Run full disposable-key lifecycle (--dry-run):
                     encrypted root -> delegated key -> sign keyring &
                     distribution manifest & checkpoint -> verify against
                     pinned root SPKI SHA-256 -> encrypted backup -> clean
                     restore -> re-verify!
    generate-root  Generate an AES-256-encrypted ML-DSA-65 root keypair (manual
                     air-gapped ceremony only — NEVER run in CI or by agents).
    sign-keyring   Sign a delegated keyring JSON using an encrypted root key.
    backup         Create an AES-256-CBC (PBKDF2 600k iter) encrypted backup archive.
    restore        Decrypt & verify a backup archive into a clean directory.
    renewal-check  Check delegated key expiry (warn < 30 days) and emit an
                     unsigned renewal draft without touching the offline root key.
    checksums      Print SHA-256 checksums of the ceremony kit files.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
from typing import Any, Sequence

from . import pqc_policy as pq
from .signing import ALG_ML_DSA_65, find_openssl_binary, supports_ml_dsa_65

REPO_ROOT = Path(__file__).resolve().parent.parent
KIT_FILES: tuple[str, ...] = (
    "transparency/offline_ceremony.py",
    "transparency/pqc_policy.py",
    "transparency/pqc_backfill.py",
    "transparency/signing.py",
    "transparency/log.py",
    "transparency/cas.py",
)
_PBKDF2_ITERS = 600_000


class CeremonyError(ValueError):
    """Raised when an offline ceremony operation fails closed."""


def _require_ossl() -> str:
    if not supports_ml_dsa_65():
        raise CeremonyError("OpenSSL >= 3.5 with NIST FIPS 204 ML-DSA-65 is required.")
    return find_openssl_binary()


def _chmod_0600(path: Path) -> None:
    os.chmod(path, 0o600)


def _check_passphrase_file(pass_file: Path) -> None:
    if not pass_file.is_file() or pass_file.is_symlink():
        raise CeremonyError(f"Passphrase file not found or symlink: {pass_file}")
    if pass_file.stat().st_size < 16:
        raise CeremonyError("Passphrase file must be at least 16 bytes.")


def generate_encrypted_mldsa65_keypair(
    out_dir: Path,
    key_id: str,
    pass_file: Path,
) -> dict[str, str]:
    """Generate AES-256-CBC encrypted ML-DSA-65 private key + public PEM + SPKI SHA-256."""
    ossl = _require_ossl()
    _check_passphrase_file(pass_file)
    out_dir.mkdir(parents=True, exist_ok=True)
    priv = out_dir / f"{key_id}.priv.enc.pem"
    pub = out_dir / f"{key_id}.pub.pem"
    if priv.exists() or pub.exists():
        raise CeremonyError(f"Refusing to overwrite existing key files for {key_id!r} in {out_dir}")

    subprocess.run(
        [
            ossl, "genpkey",
            "-algorithm", ALG_ML_DSA_65,
            "-aes-256-cbc",
            "-pass", f"file:{pass_file}",
            "-out", str(priv),
        ],
        check=True,
        capture_output=True,
    )
    _chmod_0600(priv)
    priv_text = priv.read_text(encoding="utf-8")
    if "ENCRYPTED PRIVATE KEY" not in priv_text:
        priv.unlink(missing_ok=True)
        raise CeremonyError("Generated private key is NOT encrypted at rest; aborted.")

    subprocess.run(
        [
            ossl, "pkey",
            "-in", str(priv),
            "-passin", f"file:{pass_file}",
            "-pubout",
            "-out", str(pub),
        ],
        check=True,
        capture_output=True,
    )
    spki_sha = pq._pem_spki_sha256(pub.read_text(encoding="utf-8"))
    return {
        "key_id": key_id,
        "priv_enc_path": str(priv),
        "pub_path": str(pub),
        "spki_sha256": spki_sha,
    }


def _sign_with_encrypted_mldsa65(payload: bytes, priv_enc_path: Path, pass_file: Path) -> str:
    import base64

    ossl = _require_ossl()
    _check_passphrase_file(pass_file)
    with tempfile.TemporaryDirectory(prefix="rtz_sign_") as td:
        in_f = Path(td) / "msg.bin"
        sig_f = Path(td) / "msg.sig"
        in_f.write_bytes(payload)
        subprocess.run(
            [
                ossl, "pkeyutl", "-sign",
                "-inkey", str(priv_enc_path),
                "-passin", f"file:{pass_file}",
                "-rawin",
                "-in", str(in_f),
                "-out", str(sig_f),
            ],
            check=True,
            capture_output=True,
        )
        return base64.b64encode(sig_f.read_bytes()).decode("ascii")


def sign_keyring_encrypted(
    keyring_body: dict[str, Any],
    *,
    root_key_id: str,
    root_priv_enc_path: Path,
    root_pass_file: Path,
) -> dict[str, Any]:
    """Sign a canonical delegated keyring using the encrypted offline ML-DSA-65 root key."""
    from .cas import canonical_json_bytes

    payload = pq._KEYRING_DOMAIN + canonical_json_bytes(keyring_body)
    sig_b64 = _sign_with_encrypted_mldsa65(payload, root_priv_enc_path, root_pass_file)
    return {
        **keyring_body,
        "root_signature": {
            "algorithm": ALG_ML_DSA_65,
            "key_id": root_key_id,
            "signature_b64": sig_b64,
        },
    }


def create_encrypted_backup(src_dir: Path, out_enc_path: Path, pass_file: Path) -> dict[str, Any]:
    """Pack `src_dir` into an AES-256-CBC (PBKDF2 600k iter) encrypted backup archive."""
    ossl = _require_ossl()
    _check_passphrase_file(pass_file)
    if out_enc_path.exists():
        raise CeremonyError(f"Refusing to overwrite existing backup: {out_enc_path}")
    out_enc_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="rtz_bkp_") as td:
        tar_path = Path(td) / "ceremony.tar.gz"
        with tarfile.open(tar_path, "w:gz") as tf:
            for item in sorted(src_dir.iterdir()):
                tf.add(item, arcname=item.name)
        subprocess.run(
            [
                ossl, "enc", "-aes-256-cbc", "-salt", "-pbkdf2",
                "-iter", str(_PBKDF2_ITERS),
                "-in", str(tar_path),
                "-out", str(out_enc_path),
                "-pass", f"file:{pass_file}",
            ],
            check=True,
            capture_output=True,
        )
    _chmod_0600(out_enc_path)
    sha = hashlib.sha256(out_enc_path.read_bytes()).hexdigest()
    return {"backup_path": str(out_enc_path), "sha256": sha, "bytes": out_enc_path.stat().st_size}


def restore_encrypted_backup(enc_path: Path, dest_dir: Path, pass_file: Path) -> list[str]:
    """Decrypt and safely extract an encrypted backup archive (blocks traversal/symlinks)."""
    ossl = _require_ossl()
    _check_passphrase_file(pass_file)
    if dest_dir.exists() and any(dest_dir.iterdir()):
        raise CeremonyError(f"Restore destination must be empty: {dest_dir}")
    dest_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="rtz_rst_") as td:
        tar_path = Path(td) / "ceremony.tar.gz"
        proc = subprocess.run(
            [
                ossl, "enc", "-d", "-aes-256-cbc", "-pbkdf2",
                "-iter", str(_PBKDF2_ITERS),
                "-in", str(enc_path),
                "-out", str(tar_path),
                "-pass", f"file:{pass_file}",
            ],
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise CeremonyError("Backup decryption failed (wrong passphrase or corrupted archive).")
        restored: list[str] = []
        dest_real = dest_dir.resolve()
        with tarfile.open(tar_path, "r:gz") as tf:
            for member in tf.getmembers():
                if member.issym() or member.islnk() or ".." in Path(member.name).parts or member.name.startswith("/"):
                    raise CeremonyError(f"Unsafe archive entry blocked: {member.name!r}")
                target = (dest_real / member.name).resolve()
                if not target.is_relative_to(dest_real):
                    raise CeremonyError(f"Archive path escapes destination: {member.name!r}")
                tf.extract(member, dest_dir, set_attrs=False)
                if member.isfile():
                    if member.name.endswith(".enc.pem"):
                        _chmod_0600(target)
                    restored.append(member.name)
    return sorted(restored)


def check_delegation_renewal(
    keyring_doc: dict[str, Any],
    *,
    warn_days: int = 30,
    now: datetime | None = None,
) -> dict[str, Any]:
    """Check delegated key expiry and emit an unsigned renewal draft if expiring soon."""
    eff_now = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
    alerts: list[dict[str, Any]] = []
    draft_keys: list[dict[str, Any]] = []
    needs_renewal = False
    for k in keyring_doc.get("delegated_keys") or []:
        if str(k.get("status") or "").lower() != "active":
            continue
        raw_exp = k.get("expires_utc")
        exp_dt = pq._parse_utc(raw_exp)
        if exp_dt is None:
            alerts.append({"key_id": k.get("key_id"), "status": "missing_expiry"})
            needs_renewal = True
            continue
        days_left = (exp_dt - eff_now).total_seconds() / 86400.0
        if days_left <= 0:
            alerts.append({"key_id": k.get("key_id"), "status": "expired", "days_left": round(days_left, 2)})
            needs_renewal = True
        elif days_left <= warn_days:
            alerts.append({"key_id": k.get("key_id"), "status": "expiring_soon", "days_left": round(days_left, 2)})
            needs_renewal = True
            draft_keys.append({
                "replaces": k.get("key_id"),
                "algorithm": k.get("algorithm"),
                "scopes": k.get("scopes"),
                "proposed_expires_utc": (eff_now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "public_key_pem": "<SUPPLY_NEW_PUBLIC_PEM_FROM_OFFLINE_KEYGEN>",
            })
    return {
        "checked_utc": eff_now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "warn_days": warn_days,
        "needs_renewal": needs_renewal,
        "alerts": alerts,
        "unsigned_renewal_draft": draft_keys if draft_keys else None,
        "touches_offline_root": False,
    }


def compute_kit_checksums(repo_root: Path = REPO_ROOT) -> dict[str, str]:
    """Return SHA-256 digests of every file in the minimal ceremony kit."""
    out: dict[str, str] = {}
    for rel in KIT_FILES:
        p = repo_root / rel
        if p.is_file():
            out[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out


def rehearse_full_lifecycle() -> dict[str, Any]:
    """Execute full end-to-end encrypted ceremony rehearsal using disposable test keys."""
    with tempfile.TemporaryDirectory(prefix="rtz_ceremony_rehearsal_") as td:
        base = Path(td)
        pass_f = base / "test_passphrase.txt"
        pass_f.write_bytes(os.urandom(24).hex().encode("ascii"))
        _chmod_0600(pass_f)

        key_dir = base / "custody"
        root_info = generate_encrypted_mldsa65_keypair(key_dir, "disposable-root-mldsa65", pass_f)
        del_info = generate_encrypted_mldsa65_keypair(key_dir, "disposable-delegated-v1", pass_f)

        now = datetime.now(timezone.utc)
        keyring_body: dict[str, Any] = {
            "schema_version": "rtz-pq-root-keyring-v1",
            "version": 1,
            "rehearsal_only": True,
            "root_key": {
                "key_id": root_info["key_id"],
                "algorithm": ALG_ML_DSA_65,
                "public_key_pem": Path(root_info["pub_path"]).read_text(encoding="utf-8"),
            },
            "delegated_keys": [
                {
                    "key_id": del_info["key_id"],
                    "algorithm": ALG_ML_DSA_65,
                    "status": "active",
                    "scopes": ["distribution_signer", "checkpoint_signer"],
                    "expires_utc": (now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "public_key_pem": Path(del_info["pub_path"]).read_text(encoding="utf-8"),
                }
            ],
        }
        signed_kr = sign_keyring_encrypted(
            keyring_body,
            root_key_id=root_info["key_id"],
            root_priv_enc_path=Path(root_info["priv_enc_path"]),
            root_pass_file=pass_f,
        )
        (key_dir / "signed_keyring.json").write_text(json.dumps(signed_kr, indent=2) + "\n", encoding="utf-8")

        # Verify against pinned root SPKI SHA-256.
        verified_keys = pq.verify_delegated_keyring(signed_kr, pinned_root_spki_sha256=root_info["spki_sha256"], now=now)

        # Sign a sample distribution manifest with the encrypted delegated key.
        from .cas import canonical_json_bytes, sha256_bytes

        dist_body = {
            "schema_version": pq.DIST_MANIFEST_SCHEMA,
            "manifest_version": 1,
            "issued_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "expands_operator_permissions": False,
            "artifacts": {
                "agent.txt": {
                    "artifact_class": "agent_instructions",
                    "sha256": sha256_bytes(b"rehearsal agent.txt\n"),
                    "bytes": len(b"rehearsal agent.txt\n"),
                }
            },
        }
        dist_sig_b64 = _sign_with_encrypted_mldsa65(
            pq._DIST_DOMAIN + canonical_json_bytes(dist_body),
            Path(del_info["priv_enc_path"]),
            pass_f,
        )
        dist_manifest = {
            **dist_body,
            "signature": {
                "algorithm": ALG_ML_DSA_65,
                "key_id": del_info["key_id"],
                "signature_b64": dist_sig_b64,
            },
        }
        dist_res = pq.verify_distribution_manifest(
            dist_manifest,
            artifact_bytes_by_path={"agent.txt": b"rehearsal agent.txt\n"},
            keys_by_id=verified_keys,
            min_version=1,
            now=now,
        )

        # Create encrypted backup -> restore into clean directory -> re-verify!
        bkp = create_encrypted_backup(key_dir, base / "ceremony_backup.tar.gz.enc", pass_f)
        restored_dir = base / "restored"
        restored_files = restore_encrypted_backup(Path(bkp["backup_path"]), restored_dir, pass_f)
        restored_kr = json.loads((restored_dir / "signed_keyring.json").read_text(encoding="utf-8"))
        restored_verified = pq.verify_delegated_keyring(
            restored_kr,
            pinned_root_spki_sha256=root_info["spki_sha256"],
            now=now,
        )
        renewal = check_delegation_renewal(restored_kr, warn_days=30, now=now + timedelta(days=75))

        return {
            "ok": True,
            "rehearsal_only": True,
            "production_root_generated": False,
            "root_encrypted_at_rest": True,
            "pinned_root_spki_sha256": root_info["spki_sha256"],
            "dist_manifest_verified": dist_res["ok"],
            "backup_bytes": bkp["bytes"],
            "backup_sha256": bkp["sha256"],
            "restored_files": restored_files,
            "restored_keyring_verified": len(restored_verified) == 1,
            "renewal_warning_triggered_at_day_75": renewal["needs_renewal"],
            "kit_checksums": compute_kit_checksums(),
        }


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Race to Zero offline encrypted ML-DSA-65 ceremony kit.")
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("rehearse", help="Run full lifecycle rehearsal with disposable test keys (never production).")
    sub.add_parser("checksums", help="Print SHA-256 checksums of all ceremony kit files.")
    pr = sub.add_parser("renewal-check", help="Check delegated key expiry & emit unsigned renewal draft.")
    pr.add_argument("--keyring", required=True)
    pr.add_argument("--warn-days", type=int, default=30)

    pg = sub.add_parser("generate-root", help="Generate AES-256-encrypted ML-DSA-65 keypair (air-gapped manual use only).")
    pg.add_argument("--out-dir", required=True)
    pg.add_argument("--key-id", required=True)
    pg.add_argument("--pass-file", required=True)

    pb = sub.add_parser("backup", help="Create AES-256-CBC (PBKDF2 600k iter) encrypted backup.")
    pb.add_argument("--src-dir", required=True)
    pb.add_argument("--out", required=True)
    pb.add_argument("--pass-file", required=True)

    px = sub.add_parser("restore", help="Decrypt & safely restore an encrypted backup archive.")
    px.add_argument("--in", dest="enc_in", required=True)
    px.add_argument("--dest-dir", required=True)
    px.add_argument("--pass-file", required=True)

    args = p.parse_args(argv)
    try:
        if args.cmd == "rehearse":
            print(json.dumps(rehearse_full_lifecycle(), indent=2))
            return 0
        if args.cmd == "checksums":
            print(json.dumps(compute_kit_checksums(), indent=2, sort_keys=True))
            return 0
        if args.cmd == "renewal-check":
            doc = json.loads(Path(args.keyring).read_text(encoding="utf-8"))
            print(json.dumps(check_delegation_renewal(doc, warn_days=args.warn_days), indent=2))
            return 0
        if args.cmd == "generate-root":
            print(json.dumps(generate_encrypted_mldsa65_keypair(Path(args.out_dir), args.key_id, Path(args.pass_file)), indent=2))
            return 0
        if args.cmd == "backup":
            print(json.dumps(create_encrypted_backup(Path(args.src_dir), Path(args.out), Path(args.pass_file)), indent=2))
            return 0
        if args.cmd == "restore":
            print(json.dumps({"ok": True, "restored_files": restore_encrypted_backup(Path(args.enc_in), Path(args.dest_dir), Path(args.pass_file))}, indent=2))
            return 0
    except CeremonyError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
