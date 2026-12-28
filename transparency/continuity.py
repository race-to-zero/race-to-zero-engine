# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Signed continuity manifest loading, signing, and fail-closed verification.

Reuses ``transparency.signing`` (OpenSSL 3 Ed25519 / NIST FIPS 204 ML-DSA-65 /
hybrid-ed25519-ml-dsa-65) — zero custom cryptography, zero network calls, and
zero embedded/committed private keys.
"""

from __future__ import annotations

import base64
import hmac
import json
from pathlib import Path
from typing import Any, Mapping

from challenges.registry.validator import ValidationError, validate_against_schema

from .cas import CASError, canonical_json_bytes, parse_strict_json_bytes, sha256_bytes
from .signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    ALLOWED_KEY_ALGORITHMS,
    ML_DSA_65_REQUIRED_MSG,
    SigningError,
    assert_no_private_key_material,
    normalize_algorithm,
    sign_bytes,
    supports_ml_dsa_65,
    verify_signature,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CONTINUITY_MANIFEST = REPO_ROOT / "transparency" / "continuity_manifest.json"
DEFAULT_CONTINUITY_SCHEMA = REPO_ROOT / "challenges" / "schemas" / "continuity-manifest.schema.json"
CONTINUITY_SCHEMA_VERSION = "rtz-continuity-manifest-v1"
CANONICAL_PROJECT_ID = "race-to-zero/v1"
ALLOWED_CONTINUITY_SIGNER_ROLES: tuple[str, ...] = ("checkpoint_signer", "verifier")
_CONTINUITY_DOMAIN = b"rtz-continuity-manifest-v1\n"


class ContinuityError(ValueError):
    """Raised on malformed, unsafe, or tampered continuity manifest inputs."""


def _normalize_origin_url(origin: str) -> str:
    text = origin.strip() if isinstance(origin, str) else ""
    if not text.startswith("https://"):
        raise ContinuityError(f"Origin must start with 'https://': {origin!r}")
    return text if text.endswith("/") else text + "/"


def _safe_repo_file(repo_root: Path, rel_path: str) -> Path:
    if (
        not isinstance(rel_path, str)
        or not rel_path
        or rel_path.startswith("/")
        or "\\" in rel_path
        or ".." in Path(rel_path).parts
    ):
        raise ContinuityError(f"Unsafe repository-relative path: {rel_path!r}")
    root_real = repo_root.resolve()
    target = (root_real / rel_path).resolve()
    if not target.is_relative_to(root_real):
        raise ContinuityError(f"Path escapes repository root: {rel_path!r}")
    return target


def _reject_private_keys_recursive(obj: Any, path: str = "continuity_manifest") -> None:
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            kl = str(k).lower()
            if "private_key" in kl or kl == "secret_key":
                raise ContinuityError(f"Private key field forbidden at {path}.{k}")
            _reject_private_keys_recursive(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            _reject_private_keys_recursive(item, f"{path}[{i}]")
    elif isinstance(obj, str):
        try:
            assert_no_private_key_material(obj, path)
        except SigningError as exc:
            raise ContinuityError(str(exc)) from exc


def load_continuity_manifest(path: Path | str = DEFAULT_CONTINUITY_MANIFEST) -> dict[str, Any]:
    """Load continuity manifest JSON strictly (rejects duplicate keys and private keys)."""
    manifest_path = Path(path)
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Continuity manifest not found: {manifest_path}")
    raw = manifest_path.read_bytes()
    text = raw.decode("utf-8")
    try:
        assert_no_private_key_material(text, str(manifest_path))
        data = parse_strict_json_bytes(raw)
    except (SigningError, CASError) as exc:
        raise ContinuityError(f"Invalid continuity manifest JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise ContinuityError("Continuity manifest must be a JSON object.")
    return data


def continuity_signing_payload(manifest: Mapping[str, Any]) -> bytes:
    """Return canonical domain-separated bytes signed over all fields except ``signatures``."""
    body = {k: v for k, v in manifest.items() if k != "signatures"}
    return _CONTINUITY_DOMAIN + canonical_json_bytes(body)


def continuity_manifest_sha256(manifest: Mapping[str, Any]) -> str:
    """Return SHA-256 hex digest of the canonical unsigned continuity payload."""
    return sha256_bytes(continuity_signing_payload(manifest))


def sign_continuity_manifest(
    manifest: Mapping[str, Any],
    private_key_path: Path | str,
    key_id: str,
    *,
    algorithm: str = ALG_ED25519,
    pq_private_key_path: Path | str | None = None,
    pq_key_id: str | None = None,
    replace_existing: bool = False,
) -> dict[str, Any]:
    """Attach a signature from caller-supplied external/ephemeral keys only.

    NEVER stores or copies private keys into the repository.
    """
    if not isinstance(manifest, Mapping):
        raise ContinuityError("manifest must be a mapping.")
    if not isinstance(key_id, str) or not key_id.strip():
        raise ContinuityError("key_id must be non-empty.")

    alg = normalize_algorithm(algorithm)
    payload = continuity_signing_payload(manifest)
    payload_sha = sha256_bytes(payload)

    if alg == ALG_HYBRID:
        if not pq_private_key_path or not isinstance(pq_key_id, str) or not pq_key_id.strip():
            raise ContinuityError(
                "Hybrid signing requires both Ed25519 and ML-DSA-65 private keys and key_ids."
            )
        ed_sig = sign_bytes(payload, Path(private_key_path), algorithm=ALG_ED25519)
        pq_sig = sign_bytes(payload, Path(pq_private_key_path), algorithm=ALG_ML_DSA_65)
        sig_entry: dict[str, Any] = {
            "algorithm": ALG_HYBRID,
            "payload_sha256": payload_sha,
            "signatures": [
                {
                    "algorithm": ALG_ED25519,
                    "key_id": key_id,
                    "sig_b64": base64.b64encode(ed_sig).decode("ascii"),
                },
                {
                    "algorithm": ALG_ML_DSA_65,
                    "key_id": pq_key_id,
                    "sig_b64": base64.b64encode(pq_sig).decode("ascii"),
                },
            ],
        }
    else:
        raw_sig = sign_bytes(payload, Path(private_key_path), algorithm=alg)
        sig_entry = {
            "algorithm": alg,
            "key_id": key_id,
            "payload_sha256": payload_sha,
            "sig_b64": base64.b64encode(raw_sig).decode("ascii"),
        }

    out = dict(manifest)
    existing = [] if replace_existing else list(manifest.get("signatures", ()))
    existing.append(sig_entry)
    out["signatures"] = existing
    return out


def _resolve_continuity_key(keyring: Mapping[str, Any], key_id: str, alg: str) -> tuple[dict[str, Any] | None, str | None]:
    keys = keyring.get("keys")
    if not isinstance(keys, list):
        return None, "keyring_missing_keys_list"
    for entry in keys:
        if not isinstance(entry, Mapping):
            continue
        if entry.get("key_id") != key_id:
            continue
        if entry.get("status") != "active" or entry.get("revoked_at_utc") is not None:
            return None, f"key_revoked:{key_id}"
        roles = entry.get("roles", [])
        if not isinstance(roles, list) or not any(r in ALLOWED_CONTINUITY_SIGNER_ROLES for r in roles):
            return None, f"key_role_unauthorized:{key_id}"
        try:
            k_alg = normalize_algorithm(entry.get("algorithm"))
        except SigningError as exc:
            return None, str(exc)
        if k_alg != alg:
            return None, f"key_algorithm_mismatch:{key_id}:{k_alg}!={alg}"
        return dict(entry), None
    return None, f"unknown_key_id:{key_id}"


def _verify_single_continuity_sig(
    payload: bytes,
    alg: str,
    key_id: Any,
    sig_b64: Any,
    keyring: Mapping[str, Any],
) -> tuple[bool, str | None]:
    if not isinstance(key_id, str) or not key_id:
        return False, "signature_missing_key_id"
    if not isinstance(sig_b64, str) or not sig_b64:
        return False, "signature_missing_sig_b64"
    if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
        return False, ML_DSA_65_REQUIRED_MSG
    key_entry, err = _resolve_continuity_key(keyring, key_id, alg)
    if key_entry is None:
        return False, err
    try:
        sig_bytes = base64.b64decode(sig_b64.encode("ascii"), validate=True)
    except Exception:
        return False, f"signature_invalid_base64:{key_id}"
    try:
        ok = verify_signature(payload, sig_bytes, str(key_entry["public_key_pem"]), algorithm=alg)
    except SigningError as exc:
        return False, str(exc)
    if not ok:
        return False, f"signature_invalid:{alg}:{key_id}"
    return True, None


def verify_continuity_manifest(
    manifest: Mapping[str, Any],
    *,
    repo_root: Path | str = REPO_ROOT,
    keyring: Mapping[str, Any] | None = None,
    require_signature: bool = False,
    check_policy_files: bool = True,
    replacement_origin: str | None = None,
    schema_path: Path | str = DEFAULT_CONTINUITY_SCHEMA,
) -> dict[str, Any]:
    """Verify continuity manifest schema, safety invariants, policy digests & signatures."""
    errors: list[str] = []
    warnings: list[str] = []
    policy_checks: dict[str, bool] = {}

    if not isinstance(manifest, Mapping):
        return {
            "ok": False,
            "status": "failed",
            "signature_status": "invalid",
            "payload_sha256": None,
            "policy_checks": {},
            "verified_signatures": 0,
            "errors": ["continuity_manifest_not_object"],
            "warnings": [],
        }

    try:
        _reject_private_keys_recursive(manifest)
    except ContinuityError as exc:
        errors.append(str(exc))

    schema_file = Path(schema_path)
    schema = json.loads(schema_file.read_text(encoding="utf-8"))
    try:
        validate_against_schema(dict(manifest), schema)
    except ValidationError as exc:
        errors.append(f"schema_validation_failed:{exc}")

    # Enforce no auto-trust mirror and honest planned_unprovisioned slots.
    mirrors = manifest.get("mirrors")
    if isinstance(mirrors, list):
        for m in mirrors:
            if not isinstance(m, Mapping):
                continue
            mid = m.get("mirror_id", "<unknown>")
            if m.get("auto_trust_on_primary_outage") is not False:
                errors.append(f"mirror_auto_trust_forbidden:{mid}")
            if m.get("status") == "planned_unprovisioned" and m.get("url") is not None:
                errors.append(f"unprovisioned_mirror_must_have_null_url:{mid}")

    # Never trust an unapproved replacement endpoint on primary outage.
    if replacement_origin is not None:
        try:
            cand_norm = _normalize_origin_url(replacement_origin)
            approved: set[str] = set()
            if isinstance(manifest.get("canonical_origin"), str):
                approved.add(_normalize_origin_url(manifest["canonical_origin"]))
            for fb in manifest.get("legacy_fallback_origins", ()):
                if isinstance(fb, str):
                    approved.add(_normalize_origin_url(fb))
            if cand_norm not in approved:
                errors.append(f"unapproved_replacement_origin:{cand_norm}")
        except ContinuityError as exc:
            errors.append(f"invalid_replacement_origin:{exc}")

    # Verify policy, keyring, and checkpoint digests against local repository bytes.
    root = Path(repo_root)
    if check_policy_files:
        file_refs: list[tuple[str, Any, Any]] = []
        policies = manifest.get("policies")
        if isinstance(policies, Mapping):
            for name, ref in policies.items():
                if isinstance(ref, Mapping):
                    file_refs.append((f"policies.{name}", ref.get("path"), ref.get("sha256")))
        sk = manifest.get("signing_keys")
        if isinstance(sk, Mapping):
            file_refs.append(("signing_keys.keyring", sk.get("keyring_path"), sk.get("keyring_sha256")))
        cp = manifest.get("latest_checkpoint")
        if isinstance(cp, Mapping):
            file_refs.append(("latest_checkpoint", cp.get("checkpoint_path"), cp.get("checkpoint_sha256")))

        for label, rel, expected_sha in file_refs:
            try:
                target = _safe_repo_file(root, str(rel or ""))
            except ContinuityError as exc:
                policy_checks[label] = False
                errors.append(f"unsafe_path:{label}:{exc}")
                continue
            if not target.is_file():
                policy_checks[label] = False
                errors.append(f"missing_policy_file:{label}:{rel}")
                continue
            actual_sha = sha256_bytes(target.read_bytes())
            if not isinstance(expected_sha, str) or not hmac.compare_digest(actual_sha, expected_sha):
                policy_checks[label] = False
                errors.append(f"policy_digest_mismatch:{label}:{actual_sha}!={expected_sha}")
            else:
                policy_checks[label] = True

    # Verify signatures honestly (unsigned genesis NEVER reports signed_verified).
    payload = continuity_signing_payload(manifest)
    payload_sha = sha256_bytes(payload)
    sigs = manifest.get("signatures")
    verified_count = 0
    signature_status = "unsigned_genesis"

    if not isinstance(sigs, list):
        errors.append("invalid_signatures_field")
        signature_status = "invalid_signature"
    elif len(sigs) == 0:
        if require_signature:
            errors.append("continuity_manifest_unsigned")
            signature_status = "unsigned_rejected"
        else:
            signature_status = "unsigned_genesis"
            warnings.append("Continuity manifest is unsigned genesis (awaiting offline key provisioning).")
    else:
        if keyring is None:
            errors.append("missing_keyring_for_signature_verification")
            signature_status = "invalid_signature"
        else:
            sig_errors: list[str] = []
            for idx, entry in enumerate(sigs):
                if not isinstance(entry, Mapping):
                    sig_errors.append(f"signature[{idx}]:not_object")
                    continue
                if entry.get("payload_sha256") != payload_sha:
                    sig_errors.append(f"signature[{idx}]:payload_sha256_mismatch")
                    continue
                try:
                    alg = normalize_algorithm(entry.get("algorithm"))
                except SigningError as exc:
                    sig_errors.append(f"signature[{idx}]:{exc}")
                    continue
                if alg == ALG_HYBRID:
                    if not supports_ml_dsa_65():
                        sig_errors.append(f"signature[{idx}]:{ML_DSA_65_REQUIRED_MSG}")
                        continue
                    inner = entry.get("signatures")
                    if not isinstance(inner, list) or len(inner) != 2:
                        sig_errors.append(f"signature[{idx}]:hybrid_requires_2_inner_sigs")
                        continue
                    seen: set[str] = set()
                    hybrid_ok = True
                    for s_i in inner:
                        if not isinstance(s_i, Mapping):
                            sig_errors.append(f"signature[{idx}]:invalid_inner_entry")
                            hybrid_ok = False
                            break
                        try:
                            i_alg = normalize_algorithm(s_i.get("algorithm"))
                        except SigningError as exc:
                            sig_errors.append(f"signature[{idx}]:{exc}")
                            hybrid_ok = False
                            break
                        if i_alg not in ALLOWED_KEY_ALGORITHMS or i_alg in seen:
                            sig_errors.append(f"signature[{idx}]:duplicate_or_bad_inner_alg")
                            hybrid_ok = False
                            break
                        seen.add(i_alg)
                        ok_i, err_i = _verify_single_continuity_sig(
                            payload, i_alg, s_i.get("key_id"), s_i.get("sig_b64"), keyring
                        )
                        if not ok_i:
                            sig_errors.append(f"signature[{idx}]:{err_i}")
                            hybrid_ok = False
                            break
                    if hybrid_ok and seen == ALLOWED_KEY_ALGORITHMS:
                        verified_count += 1
                    elif hybrid_ok:
                        sig_errors.append(f"signature[{idx}]:incomplete_hybrid_pair")
                else:
                    ok_s, err_s = _verify_single_continuity_sig(
                        payload, alg, entry.get("key_id"), entry.get("sig_b64"), keyring
                    )
                    if ok_s:
                        verified_count += 1
                    else:
                        sig_errors.append(f"signature[{idx}]:{err_s}")

            if sig_errors:
                errors.extend(sig_errors)
                signature_status = "invalid_signature"
            elif verified_count > 0:
                signature_status = "signed_verified"
            else:
                errors.append("no_valid_signatures")
                signature_status = "invalid_signature"

    ok = len(errors) == 0
    if not ok:
        status = "failed"
    elif signature_status == "signed_verified":
        status = "signed_verified"
    else:
        status = "unsigned_genesis"

    return {
        "ok": ok,
        "status": status,
        "signature_status": signature_status,
        "canonical_project_id": manifest.get("canonical_project_id"),
        "canonical_origin": manifest.get("canonical_origin"),
        "payload_sha256": payload_sha,
        "policy_checks": policy_checks,
        "verified_signatures": verified_count,
        "mirror_count": len(mirrors) if isinstance(mirrors, list) else 0,
        "provisioned_mirrors": sum(
            1 for m in (mirrors if isinstance(mirrors, list) else ())
            if isinstance(m, Mapping) and m.get("status") == "provisioned"
        ),
        "errors": list(dict.fromkeys(errors)),
        "warnings": warnings,
    }


def get_continuity_status(
    manifest_path: Path | str = DEFAULT_CONTINUITY_MANIFEST,
    keyring: Mapping[str, Any] | None = None,
    repo_root: Path | str = REPO_ROOT,
) -> dict[str, Any]:
    """Return concise continuity readiness summary (zero fabricated provisioning)."""
    manifest = load_continuity_manifest(manifest_path)
    ver = verify_continuity_manifest(
        manifest,
        repo_root=repo_root,
        keyring=keyring,
        require_signature=False,
        check_policy_files=True,
    )
    mirrors = manifest.get("mirrors", [])
    return {
        "canonical_project_id": manifest["canonical_project_id"],
        "canonical_origin": manifest["canonical_origin"],
        "legacy_fallback_origins": manifest["legacy_fallback_origins"],
        "status": ver["status"],
        "signature_status": ver["signature_status"],
        "verified_signatures": ver["verified_signatures"],
        "provisioned_key_count": manifest["signing_keys"]["provisioned_key_count"],
        "recommended_algorithm": manifest["signing_keys"]["recommended_algorithm"],
        "witnessed_by_external": manifest["latest_checkpoint"]["witnessed_by_external"],
        "mirrors_total": len(mirrors),
        "mirrors_provisioned": ver["provisioned_mirrors"],
        "mirrors_planned_unprovisioned": sum(
            1 for m in mirrors if m.get("status") == "planned_unprovisioned"
        ),
        "all_policy_digests_valid": bool(ver["policy_checks"]) and all(ver["policy_checks"].values()),
        "errors": ver["errors"],
    }
