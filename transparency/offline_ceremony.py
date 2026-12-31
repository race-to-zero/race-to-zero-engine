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

from .cas import canonical_json_bytes, sha256_bytes
from . import pqc_policy as pq
from .signing import ALG_ML_DSA_65, find_openssl_binary, supports_ml_dsa_65

_CHECKPOINT_DOMAIN = b"rtz-pq-checkpoint-v1\n"
_CHECKPOINT_SCHEMA = "rtz-pq-checkpoint-v1"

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


def sign_checkpoint_encrypted(
    checkpoint_body: dict[str, Any],
    *,
    key_id: str,
    priv_enc_path: Path,
    pass_file: Path,
) -> dict[str, Any]:
    """Sign a canonical transparency checkpoint using an encrypted ML-DSA-65 key."""
    payload = _CHECKPOINT_DOMAIN + canonical_json_bytes(checkpoint_body)
    sig_b64 = _sign_with_encrypted_mldsa65(payload, priv_enc_path, pass_file)
    return {
        **checkpoint_body,
        "signature": {
            "algorithm": ALG_ML_DSA_65,
            "key_id": key_id,
            "signature_b64": sig_b64,
        },
    }


def verify_checkpoint_signed(
    checkpoint_doc: dict[str, Any],
    *,
    keys_by_id: dict[str, Any],
    expected_min_tree_size: int = 0,
    now: datetime | None = None,
) -> dict[str, Any]:
    """Verify a signed ML-DSA-65 transparency checkpoint & anti-rollback tree_size."""
    if checkpoint_doc.get("schema_version") != _CHECKPOINT_SCHEMA:
        raise CeremonyError(f"Unexpected checkpoint schema: {checkpoint_doc.get('schema_version')!r}")
    tree_size = checkpoint_doc.get("tree_size")
    if isinstance(tree_size, bool) or not isinstance(tree_size, int) or tree_size < expected_min_tree_size:
        raise CeremonyError(f"Checkpoint rollback/invalid tree_size: {tree_size!r} < {expected_min_tree_size}")
    body = {k: v for k, v in checkpoint_doc.items() if k != "signature"}
    res = pq.verify_pq_object(
        _CHECKPOINT_DOMAIN,
        body,
        checkpoint_doc.get("signature") or {},
        keys_by_id=keys_by_id,
        required_scope="checkpoint_signer",
        now=now,
    )
    return {"ok": True, "tree_size": tree_size, "merkle_root_sha256": checkpoint_doc.get("merkle_root_sha256"), **res}


def sign_manifest_encrypted(
    manifest_body: dict[str, Any],
    *,
    key_id: str,
    priv_enc_path: Path,
    pass_file: Path,
) -> dict[str, Any]:
    """Sign a canonical `rtz-pq-dist-manifest-v1` using an encrypted ML-DSA-65 key."""
    payload = pq._DIST_DOMAIN + canonical_json_bytes(manifest_body)
    sig_b64 = _sign_with_encrypted_mldsa65(payload, priv_enc_path, pass_file)
    return {
        **manifest_body,
        "signature": {
            "algorithm": ALG_ML_DSA_65,
            "key_id": key_id,
            "signature_b64": sig_b64,
        },
    }


def verify_kit_checksums(expected_map: dict[str, str], repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify ceremony kit SHA-256 digests against a complete, independently pinned map.

    Fails closed if ANY required file in `KIT_FILES` is absent from `expected_map`,
    if unexpected entries are present, or if any digest mismatches or is missing on disk.
    """
    if not isinstance(expected_map, dict) or not expected_map:
        raise CeremonyError("Expected checksums map is empty or invalid.")
    required = set(KIT_FILES)
    provided = set(expected_map.keys())
    incomplete = sorted(required - provided)
    unexpected = sorted(provided - required)
    if incomplete or unexpected:
        raise CeremonyError(
            f"Incomplete or invalid checksums manifest (missing_required={incomplete}, unexpected={unexpected})."
        )
    actual = compute_kit_checksums(repo_root)
    mismatches: list[str] = []
    missing_on_disk: list[str] = []
    for rel in sorted(required):
        exp_sha = expected_map[rel]
        if rel not in actual:
            missing_on_disk.append(rel)
        elif not isinstance(exp_sha, str) or actual[rel] != exp_sha.strip().lower():
            mismatches.append(f"{rel}: {actual[rel]} != {exp_sha}")
    if missing_on_disk or mismatches:
        raise CeremonyError(
            f"Kit checksum verification failed (missing_on_disk={missing_on_disk}, mismatches={mismatches})."
        )
    return {"ok": True, "verified_files": len(required), "complete_kit": True}


def check_delegation_renewal(
    keyring_doc: dict[str, Any],
    *,
    warn_days: int = 30,
    now: datetime | None = None,
) -> dict[str, Any]:
    """Check delegated/production key expiry; fail closed on empty or incompatible keyrings.

    Supports both `delegated_keys` (`rtz-pq-root-keyring-v1`) and `keys`
    (production `rtz-keyring-v1`). Never silently reports renewal unnecessary
    when zero keys are recognised.
    """
    if not isinstance(keyring_doc, dict):
        raise CeremonyError("Keyring document must be a JSON object.")
    raw_keys = keyring_doc.get("delegated_keys")
    schema_field = "delegated_keys"
    if not isinstance(raw_keys, list):
        raw_keys = keyring_doc.get("keys")
        schema_field = "keys"
    if not isinstance(raw_keys, list) or len(raw_keys) == 0:
        raise CeremonyError(
            "Incompatible or empty keyring: expected non-empty 'delegated_keys' or 'keys' list; "
            "refusing to report renewal unnecessary."
        )
    eff_now = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
    alerts: list[dict[str, Any]] = []
    draft_keys: list[dict[str, Any]] = []
    needs_renewal = False
    active_checked = 0
    for k in raw_keys:
        if not isinstance(k, dict):
            raise CeremonyError("Keyring contains non-object key entry.")
        if str(k.get("status") or "").lower() != "active":
            continue
        active_checked += 1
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
                "scopes": k.get("scopes") or k.get("roles"),
                "proposed_expires_utc": (eff_now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "public_key_pem": "<SUPPLY_NEW_PUBLIC_PEM_FROM_OFFLINE_KEYGEN>",
            })
    if active_checked == 0:
        raise CeremonyError("Keyring contains zero active keys; refusing to report renewal unnecessary.")
    return {
        "checked_utc": eff_now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "keyring_field": schema_field,
        "active_keys_checked": active_checked,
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

        # Create encrypted backup -> restore into clean directory -> re-verify
        # AND prove the restored encrypted private key can sign a checkpoint!
        bkp = create_encrypted_backup(key_dir, base / "ceremony_backup.tar.gz.enc", pass_f)
        restored_dir = base / "restored"
        restored_files = restore_encrypted_backup(Path(bkp["backup_path"]), restored_dir, pass_f)
        restored_kr = json.loads((restored_dir / "signed_keyring.json").read_text(encoding="utf-8"))
        restored_verified = pq.verify_delegated_keyring(
            restored_kr,
            pinned_root_spki_sha256=root_info["spki_sha256"],
            now=now,
        )
        cp_body = {
            "schema_version": _CHECKPOINT_SCHEMA,
            "tree_size": 1244,
            "merkle_root_sha256": "73df0e7b2a7fd939eb191cb8b46e9d12879b443547a8cab86d4f28a5f6ae9b3e",
            "issued_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        restored_del_priv = restored_dir / f"{del_info['key_id']}.priv.enc.pem"
        signed_cp = sign_checkpoint_encrypted(
            cp_body,
            key_id=del_info["key_id"],
            priv_enc_path=restored_del_priv,
            pass_file=pass_f,
        )
        cp_ver = verify_checkpoint_signed(
            signed_cp,
            keys_by_id=restored_verified,
            expected_min_tree_size=1244,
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
            "checkpoint_verified_with_restored_key": cp_ver["ok"],
            "checkpoint_tree_size": cp_ver["tree_size"],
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

    pvc = sub.add_parser("verify-checksums", help="Verify kit SHA-256 digests against an independently trusted JSON file.")
    pvc.add_argument("--expected", required=True)

    psk = sub.add_parser("sign-keyring", help="Sign delegated keyring JSON with encrypted offline ML-DSA-65 root key.")
    psk.add_argument("--in", dest="kr_in", required=True)
    psk.add_argument("--out", required=True)
    psk.add_argument("--root-key-id", required=True)
    psk.add_argument("--root-priv-enc", required=True)
    psk.add_argument("--pass-file", required=True)

    pvk = sub.add_parser("verify-keyring", help="Verify signed keyring against pinned root SPKI SHA-256.")
    pvk.add_argument("--keyring", required=True)
    pvk.add_argument("--pinned-root-fp", required=True)

    psc = sub.add_parser("sign-checkpoint", help="Sign transparency checkpoint JSON with encrypted ML-DSA-65 key.")
    psc.add_argument("--in", dest="cp_in", required=True)
    psc.add_argument("--out", required=True)
    psc.add_argument("--key-id", required=True)
    psc.add_argument("--priv-enc", required=True)
    psc.add_argument("--pass-file", required=True)

    pvcp = sub.add_parser("verify-checkpoint", help="Verify signed transparency checkpoint against signed keyring.")
    pvcp.add_argument("--checkpoint", required=True)
    pvcp.add_argument("--keyring", required=True)
    pvcp.add_argument("--pinned-root-fp", required=True)
    pvcp.add_argument("--min-tree-size", type=int, default=0)

    psm = sub.add_parser("sign-manifest", help="Sign distribution manifest JSON with encrypted ML-DSA-65 key.")
    psm.add_argument("--in", dest="m_in", required=True)
    psm.add_argument("--out", required=True)
    psm.add_argument("--key-id", required=True)
    psm.add_argument("--priv-enc", required=True)
    psm.add_argument("--pass-file", required=True)

    pvm = sub.add_parser("verify-manifest", help="Verify signed distribution manifest against signed keyring & local files.")
    pvm.add_argument("--manifest", required=True)
    pvm.add_argument("--keyring", required=True)
    pvm.add_argument("--pinned-root-fp", required=True)
    pvm.add_argument("--artifacts-root", required=True)
    pvm.add_argument("--min-version", type=int, default=0)

    args = p.parse_args(argv)
    try:
        if args.cmd == "rehearse":
            print(json.dumps(rehearse_full_lifecycle(), indent=2))
            return 0
        if args.cmd == "checksums":
            print(json.dumps(compute_kit_checksums(), indent=2, sort_keys=True))
            return 0
        if args.cmd == "verify-checksums":
            exp = json.loads(Path(args.expected).read_text(encoding="utf-8"))
            print(json.dumps(verify_kit_checksums(exp), indent=2))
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
        if args.cmd == "sign-keyring":
            body = json.loads(Path(args.kr_in).read_text(encoding="utf-8"))
            out = sign_keyring_encrypted(body, root_key_id=args.root_key_id, root_priv_enc_path=Path(args.root_priv_enc), root_pass_file=Path(args.pass_file))
            Path(args.out).write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
            print(json.dumps({"ok": True, "written_to": args.out}))
            return 0
        if args.cmd == "verify-keyring":
            kr = json.loads(Path(args.keyring).read_text(encoding="utf-8"))
            keys = pq.verify_delegated_keyring(kr, pinned_root_spki_sha256=args.pinned_root_fp)
            active = sorted(kid for kid, entry in keys.items() if str(entry.get("status") or "").lower() == "active")
            revoked = sorted(kid for kid, entry in keys.items() if str(entry.get("status") or "").lower() == "revoked")
            print(json.dumps({"ok": True, "delegated_key_ids": active, "revoked_key_ids": revoked}))
            return 0
        if args.cmd == "sign-checkpoint":
            body = json.loads(Path(args.cp_in).read_text(encoding="utf-8"))
            out = sign_checkpoint_encrypted(body, key_id=args.key_id, priv_enc_path=Path(args.priv_enc), pass_file=Path(args.pass_file))
            Path(args.out).write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
            print(json.dumps({"ok": True, "written_to": args.out}))
            return 0
        if args.cmd == "verify-checkpoint":
            kr = json.loads(Path(args.keyring).read_text(encoding="utf-8"))
            keys = pq.verify_delegated_keyring(kr, pinned_root_spki_sha256=args.pinned_root_fp)
            cp = json.loads(Path(args.checkpoint).read_text(encoding="utf-8"))
            print(json.dumps(verify_checkpoint_signed(cp, keys_by_id=keys, expected_min_tree_size=args.min_tree_size), indent=2))
            return 0
        if args.cmd == "sign-manifest":
            body = json.loads(Path(args.m_in).read_text(encoding="utf-8"))
            out = sign_manifest_encrypted(body, key_id=args.key_id, priv_enc_path=Path(args.priv_enc), pass_file=Path(args.pass_file))
            Path(args.out).write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
            print(json.dumps({"ok": True, "written_to": args.out}))
            return 0
        if args.cmd == "verify-manifest":
            kr = json.loads(Path(args.keyring).read_text(encoding="utf-8"))
            keys = pq.verify_delegated_keyring(kr, pinned_root_spki_sha256=args.pinned_root_fp)
            man = json.loads(Path(args.manifest).read_text(encoding="utf-8"))
            aroot = Path(args.artifacts_root)
            raw_map = {rel: (aroot / rel).read_bytes() for rel in (man.get("artifacts") or {}) if (aroot / rel).is_file()}
            print(json.dumps(pq.verify_distribution_manifest(man, artifact_bytes_by_path=raw_map, keys_by_id=keys, min_version=args.min_version), indent=2))
            return 0
    except (CeremonyError, pq.PQPolicyError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
