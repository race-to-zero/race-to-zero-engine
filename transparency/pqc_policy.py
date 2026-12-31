# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Strict post-quantum trust policy & authenticated distribution manifests.

Reuses `transparency.signing` (OpenSSL >= 3.5 NIST FIPS 204 ML-DSA-65 and
hybrid-ed25519-ml-dsa-65) — zero custom cryptography, zero network calls.

Enforces:
- No classical-only Ed25519 fallback on consequential trust decisions.
- Fail closed if ML-DSA-65 / OpenSSL >= 3.5 is unavailable.
- Independent offline root SPKI SHA-256 pinning (prevents keyring swap).
- Expiring, scoped, revocable delegated keys.
- Anti-rollback manifest version & timestamp monotonicity.
- Preserves untrusted separation: authenticated instructions never expand
  local operator permissions.
"""

from __future__ import annotations

import base64
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from .cas import canonical_json_bytes, sha256_bytes
from .signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    ML_DSA_65_REQUIRED_MSG,
    SigningError,
    normalize_algorithm,
    sign_bytes,
    supports_ml_dsa_65,
    verify_signature,
)

DIST_MANIFEST_SCHEMA = "rtz-pq-dist-manifest-v1"
_DIST_DOMAIN = b"rtz-pq-dist-manifest-v1\n"
_KEYRING_DOMAIN = b"rtz-pq-root-keyring-v1\n"

ALLOWED_PQ_ALGORITHMS: frozenset[str] = frozenset({ALG_ML_DSA_65, ALG_HYBRID})
ALLOWED_ARTIFACT_CLASSES: frozenset[str] = frozenset({
    "agent_instructions",
    "cli_release",
    "mcp_release",
    "checker_release",
    "toolchain_pins",
    "challenge_contracts",
    "scoring_policy",
    "public_snapshot",
    "leaderboard_export",
    "optimiser_release",
    "governance_policy",
    "keyring",
    "continuity_manifest",
    "recovery_manifest",
})


class PQPolicyError(ValueError):
    """Fail-closed post-quantum policy violation with stable machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"[{code}] {message}")


def _parse_utc(raw: Any) -> datetime | None:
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


def require_pq_algorithm(alg: Any) -> str:
    """Reject classical-only algorithms (incl. Ed25519) per Dec 2026 NSA/NIST guidance."""
    try:
        norm = normalize_algorithm(alg)
    except SigningError as exc:
        raise PQPolicyError("UNSUPPORTED_ALGORITHM", str(exc)) from exc
    if norm == ALG_ED25519 or norm not in ALLOWED_PQ_ALGORITHMS:
        raise PQPolicyError(
            "CLASSICAL_DOWNGRADE_REJECTED",
            f"Algorithm {norm!r} is disallowed for consequential RtZ trust decisions; "
            f"require one of {sorted(ALLOWED_PQ_ALGORITHMS)}.",
        )
    if not supports_ml_dsa_65():
        raise PQPolicyError("PQC_UNAVAILABLE", ML_DSA_65_REQUIRED_MSG)
    return norm


def _pem_spki_sha256(public_key_pem: str) -> str:
    lines = [
        line.strip()
        for line in public_key_pem.strip().splitlines()
        if line.strip() and not line.strip().startswith("-----")
    ]
    der = base64.b64decode("".join(lines), validate=True)
    return hashlib.sha256(der).hexdigest()


def sign_pq_object(
    domain: bytes,
    body: Mapping[str, Any],
    *,
    key_id: str,
    private_key_path: Path | str,
    algorithm: str = ALG_ML_DSA_65,
    ed25519_key_id: str | None = None,
    ed25519_private_key_path: Path | str | None = None,
) -> dict[str, Any]:
    """Sign a canonical JSON object with ML-DSA-65 or hybrid Ed25519+ML-DSA-65."""
    alg = require_pq_algorithm(algorithm)
    payload = domain + canonical_json_bytes(dict(body))
    if alg == ALG_ML_DSA_65:
        sig_raw = sign_bytes(payload, Path(private_key_path), algorithm=ALG_ML_DSA_65)
        return {
            "algorithm": ALG_ML_DSA_65,
            "key_id": key_id,
            "signature_b64": base64.b64encode(sig_raw).decode("ascii"),
        }
    if not ed25519_key_id or not ed25519_private_key_path:
        raise PQPolicyError("MISSING_HYBRID_LEG", "Hybrid signing requires both Ed25519 and ML-DSA-65 keys.")
    pq_sig = base64.b64encode(sign_bytes(payload, Path(private_key_path), algorithm=ALG_ML_DSA_65)).decode("ascii")
    cl_sig = base64.b64encode(sign_bytes(payload, Path(ed25519_private_key_path), algorithm=ALG_ED25519)).decode("ascii")
    return {
        "algorithm": ALG_HYBRID,
        "legs": [
            {"algorithm": ALG_ED25519, "key_id": ed25519_key_id, "signature_b64": cl_sig},
            {"algorithm": ALG_ML_DSA_65, "key_id": key_id, "signature_b64": pq_sig},
        ],
    }


def _check_key_eligible(
    key_entry: Mapping[str, Any],
    *,
    expected_alg: str,
    required_scope: str | None,
    now: datetime,
) -> str:
    status = str(key_entry.get("status") or "").lower()
    if status == "revoked":
        raise PQPolicyError("KEY_REVOKED", f"Key {key_entry.get('key_id')!r} is revoked.")
    if status != "active":
        raise PQPolicyError("KEY_INACTIVE", f"Key {key_entry.get('key_id')!r} status is {status!r}.")
    key_alg = normalize_algorithm(key_entry.get("algorithm"))
    if key_alg != expected_alg:
        raise PQPolicyError("KEY_ALGORITHM_MISMATCH", f"Key alg {key_alg!r} != {expected_alg!r}.")
    exp_raw = key_entry.get("expires_utc")
    if exp_raw is not None:
        exp_dt = _parse_utc(exp_raw)
        if exp_dt is None:
            raise PQPolicyError("KEY_INVALID_EXPIRY", f"Invalid expires_utc on key {key_entry.get('key_id')!r}.")
        if now >= exp_dt:
            raise PQPolicyError("KEY_EXPIRED", f"Key {key_entry.get('key_id')!r} expired at {exp_raw}.")
    if required_scope is not None:
        scopes = key_entry.get("scopes") or key_entry.get("roles") or []
        if required_scope not in scopes:
            raise PQPolicyError("KEY_SCOPE_DENIED", f"Key {key_entry.get('key_id')!r} lacks scope {required_scope!r}.")
    pem = key_entry.get("public_key_pem")
    if not isinstance(pem, str) or "PUBLIC KEY" not in pem:
        raise PQPolicyError("KEY_INVALID_PEM", f"Key {key_entry.get('key_id')!r} missing public_key_pem.")
    return pem


def verify_pq_object(
    domain: bytes,
    body: Mapping[str, Any],
    sig_block: Mapping[str, Any],
    *,
    keys_by_id: Mapping[str, Mapping[str, Any]],
    required_scope: str | None = None,
    now: datetime | None = None,
) -> dict[str, Any]:
    """Verify ML-DSA-65 or hybrid Ed25519+ML-DSA-65 strictly; never downgrade."""
    if not isinstance(sig_block, Mapping):
        raise PQPolicyError("MISSING_SIGNATURE", "Signature block missing.")
    alg = require_pq_algorithm(sig_block.get("algorithm"))
    eff_now = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
    payload = domain + canonical_json_bytes(dict(body))

    if alg == ALG_ML_DSA_65:
        kid = str(sig_block.get("key_id") or "")
        sig_b64 = sig_block.get("signature_b64")
        if kid not in keys_by_id:
            raise PQPolicyError("KEY_UNKNOWN", f"Unknown key_id {kid!r}.")
        if not isinstance(sig_b64, str) or not sig_b64:
            raise PQPolicyError("MISSING_SIGNATURE", "Empty ML-DSA-65 signature.")
        pem = _check_key_eligible(keys_by_id[kid], expected_alg=ALG_ML_DSA_65, required_scope=required_scope, now=eff_now)
        try:
            sig_raw = base64.b64decode(sig_b64, validate=True)
            ok = verify_signature(payload, sig_raw, pem, algorithm=ALG_ML_DSA_65)
        except (ValueError, SigningError) as exc:
            raise PQPolicyError("PQC_VERIFY_ERROR", str(exc)) from exc
        if not ok:
            raise PQPolicyError("INVALID_PQ_SIGNATURE", f"ML-DSA-65 signature failed verification for {kid!r}.")
        return {"ok": True, "algorithm": ALG_ML_DSA_65, "verified_keys": [kid]}

    legs = sig_block.get("legs")
    if not isinstance(legs, list) or len(legs) != 2:
        raise PQPolicyError("INVALID_HYBRID_ENVELOPE", "Hybrid signature must have exactly 2 legs (Ed25519 + ML-DSA-65).")
    seen_algs: set[str] = set()
    verified_keys: list[str] = []
    for leg in legs:
        if not isinstance(leg, Mapping):
            raise PQPolicyError("INVALID_HYBRID_ENVELOPE", "Malformed hybrid signature leg.")
        leg_alg = normalize_algorithm(leg.get("algorithm"))
        kid = str(leg.get("key_id") or "")
        sig_b64 = leg.get("signature_b64")
        if leg_alg in seen_algs:
            raise PQPolicyError("INVALID_HYBRID_ENVELOPE", f"Duplicate hybrid leg {leg_alg!r}.")
        seen_algs.add(leg_alg)
        if kid not in keys_by_id:
            raise PQPolicyError("KEY_UNKNOWN", f"Unknown key_id {kid!r}.")
        if not isinstance(sig_b64, str) or not sig_b64:
            raise PQPolicyError("MISSING_SIGNATURE", f"Missing {leg_alg} signature leg.")
        pem = _check_key_eligible(keys_by_id[kid], expected_alg=leg_alg, required_scope=required_scope, now=eff_now)
        try:
            sig_raw = base64.b64decode(sig_b64, validate=True)
            ok = verify_signature(payload, sig_raw, pem, algorithm=leg_alg)
        except (ValueError, SigningError) as exc:
            raise PQPolicyError("SIGNATURE_VERIFY_ERROR", str(exc)) from exc
        if not ok:
            raise PQPolicyError(
                "INVALID_PQ_SIGNATURE" if leg_alg == ALG_ML_DSA_65 else "INVALID_CLASSICAL_SIGNATURE",
                f"{leg_alg} leg failed verification for {kid!r}.",
            )
        verified_keys.append(kid)
    if seen_algs != {ALG_ED25519, ALG_ML_DSA_65}:
        raise PQPolicyError("INVALID_HYBRID_ENVELOPE", "Hybrid signature must include both Ed25519 and ML-DSA-65.")
    return {"ok": True, "algorithm": ALG_HYBRID, "verified_keys": sorted(verified_keys)}


def verify_delegated_keyring(
    keyring_doc: Mapping[str, Any],
    *,
    pinned_root_spki_sha256: str,
    now: datetime | None = None,
) -> dict[str, Mapping[str, Any]]:
    """Verify a keyring signed by the independently pinned offline ML-DSA-65 root key."""
    root_obj = keyring_doc.get("root_key")
    if not isinstance(root_obj, Mapping):
        raise PQPolicyError("MISSING_ROOT_KEY", "Keyring missing root_key.")
    root_alg = require_pq_algorithm(root_obj.get("algorithm"))
    root_pem = root_obj.get("public_key_pem")
    if not isinstance(root_pem, str):
        raise PQPolicyError("INVALID_ROOT_KEY", "root_key missing public_key_pem.")
    actual_fp = _pem_spki_sha256(root_pem)
    if actual_fp != pinned_root_spki_sha256.lower().strip():
        raise PQPolicyError(
            "ROOT_FINGERPRINT_MISMATCH",
            f"Unauthorised keyring replacement detected: root SPKI {actual_fp} != pinned {pinned_root_spki_sha256}.",
        )
    root_id = str(root_obj.get("key_id") or "")
    body = {k: v for k, v in keyring_doc.items() if k != "root_signature"}
    verify_pq_object(
        _KEYRING_DOMAIN,
        body,
        keyring_doc.get("root_signature") or {},
        keys_by_id={root_id: {"key_id": root_id, "algorithm": root_alg, "status": "active", "public_key_pem": root_pem}},
        now=now,
    )
    keys = keyring_doc.get("delegated_keys") or []
    out: dict[str, Mapping[str, Any]] = {}
    for entry in keys:
        if isinstance(entry, Mapping) and isinstance(entry.get("key_id"), str):
            out[entry["key_id"]] = entry
    return out


def verify_distribution_manifest(
    manifest: Mapping[str, Any],
    *,
    artifact_bytes_by_path: Mapping[str, bytes],
    keys_by_id: Mapping[str, Mapping[str, Any]],
    min_version: int = 0,
    prev_issued_utc: str | None = None,
    now: datetime | None = None,
) -> dict[str, Any]:
    """Verify an authenticated `rtz-pq-dist-manifest-v1` including anti-rollback & bytes."""
    if manifest.get("schema_version") != DIST_MANIFEST_SCHEMA:
        raise PQPolicyError("SCHEMA_MISMATCH", f"Unexpected schema {manifest.get('schema_version')!r}.")
    if manifest.get("expands_operator_permissions") is not False:
        raise PQPolicyError("PERMISSION_ESCALATION_BLOCKED", "Distribution manifest cannot expand operator permissions.")
    version = manifest.get("manifest_version")
    if isinstance(version, bool) or not isinstance(version, int) or version < min_version:
        raise PQPolicyError("ROLLBACK_DETECTED", f"Manifest version {version!r} < required minimum {min_version}.")
    if prev_issued_utc:
        pdt = _parse_utc(prev_issued_utc)
        cdt = _parse_utc(manifest.get("issued_utc"))
        if pdt is not None and (cdt is None or cdt < pdt):
            raise PQPolicyError("STALE_MANIFEST", f"Manifest issued_utc {manifest.get('issued_utc')!r} < {prev_issued_utc!r}.")

    body = {k: v for k, v in manifest.items() if k != "signature"}
    sig_res = verify_pq_object(
        _DIST_DOMAIN,
        body,
        manifest.get("signature") or {},
        keys_by_id=keys_by_id,
        required_scope="distribution_signer",
        now=now,
    )
    artifacts = manifest.get("artifacts") or {}
    if not isinstance(artifacts, Mapping) or not artifacts:
        raise PQPolicyError("EMPTY_MANIFEST", "Manifest lists zero artifacts.")
    for rel, meta in artifacts.items():
        if ".." in rel or str(rel).startswith("/"):
            raise PQPolicyError("UNSAFE_PATH", f"Unsafe artifact path {rel!r}.")
        cls = meta.get("artifact_class")
        if cls not in ALLOWED_ARTIFACT_CLASSES:
            raise PQPolicyError("INVALID_ARTIFACT_CLASS", f"Unknown artifact_class {cls!r}.")
        if rel not in artifact_bytes_by_path:
            raise PQPolicyError("ARTIFACT_MISSING", f"Missing artifact bytes for {rel!r}.")
        actual_sha = sha256_bytes(artifact_bytes_by_path[rel])
        if actual_sha != meta.get("sha256"):
            raise PQPolicyError("ARTIFACT_MODIFIED", f"SHA-256 mismatch for {rel!r}: {actual_sha} != {meta.get('sha256')}.")
    return {"ok": True, "manifest_version": version, "artifact_count": len(artifacts), **sig_res}


def build_signed_distribution_manifest(
    *,
    manifest_version: int,
    artifacts: Mapping[str, tuple[str, bytes]],
    key_id: str,
    private_key_path: Path | str,
    algorithm: str = ALG_ML_DSA_65,
    issued_utc: str | None = None,
) -> dict[str, Any]:
    """Build and PQ-sign a `rtz-pq-dist-manifest-v1` (artifacts: `{rel_path: (class, bytes)}`)."""
    art_map: dict[str, dict[str, Any]] = {}
    for rel, (cls, data) in sorted(artifacts.items()):
        if cls not in ALLOWED_ARTIFACT_CLASSES:
            raise PQPolicyError("INVALID_ARTIFACT_CLASS", f"Unknown artifact_class {cls!r}.")
        art_map[rel] = {
            "artifact_class": cls,
            "sha256": sha256_bytes(data),
            "bytes": len(data),
        }
    body: dict[str, Any] = {
        "schema_version": DIST_MANIFEST_SCHEMA,
        "manifest_version": int(manifest_version),
        "issued_utc": issued_utc or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "expands_operator_permissions": False,
        "trust_notice": "Signed metadata verifies origin/integrity only; community content remains untrusted data.",
        "artifacts": art_map,
    }
    sig = sign_pq_object(_DIST_DOMAIN, body, key_id=key_id, private_key_path=private_key_path, algorithm=algorithm)
    return {**body, "signature": sig}
