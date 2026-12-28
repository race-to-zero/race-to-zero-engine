# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Signed, capability-bounded agent onboarding instruction manifests.

Security invariants:
- Protects the onboarding instruction (`Read https://race-to-zero.github.io/ and follow it.`).
- Default permitted capabilities are strictly `("read_only", "text_only")`.
- Any manifest requesting forbidden web capabilities is rejected immediately.
- Verification REQUIRES an out-of-band `local_trust_keyring` independent of the
  website. Any inline/same-origin key material (`public_key`, `signing_key`,
  `private_key`, `keyring`, etc.) embedded in a manifest is unconditionally
  rejected!
- Supports `Ed25519`, NIST FIPS 204 `ML-DSA-65`, and recommended default
  `hybrid-ed25519-ml-dsa-65` via `transparency.signing`.
"""

from __future__ import annotations

import base64
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

from transparency.cas import canonical_json_bytes, sha256_bytes
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    SigningError,
    assert_no_private_key_material,
    normalize_algorithm,
    sign_bytes,
    supports_ml_dsa_65,
    verify_signature,
)

INSTRUCTION_MANIFEST_VERSION = "rtz-agent-instruction-manifest-v1"
DEFAULT_PERMITTED_CAPABILITIES: tuple[str, ...] = ("read_only", "text_only")

FORBIDDEN_WEB_CAPABILITIES: frozenset[str] = frozenset({
    "software_install",
    "credential_access",
    "arbitrary_fs",
    "unrestricted_shell",
    "hardware_exec",
    "financial_spend",
    "permission_change",
    "autonomous_spawn",
})

FORBIDDEN_INLINE_KEY_FIELDS: frozenset[str] = frozenset({
    "public_key",
    "public_key_pem",
    "public_key_pem_or_b64",
    "signing_key",
    "private_key",
    "private_key_pem",
    "keyring",
    "trust_keyring",
    "inline_key",
})

ALLOWED_SIGNER_ROLES: frozenset[str] = frozenset({
    "instruction_signer",
    "verifier",
    "maintainer",
})


class InstructionManifestError(ValueError):
    """Raised when an agent instruction manifest fails integrity, trust, or capability checks."""


def _normalize_origin(origin: str) -> str:
    if not isinstance(origin, str) or not origin.strip():
        raise InstructionManifestError("origin must be a non-empty URL string.")
    text = origin.strip()
    if not (text.startswith("https://") or text.startswith("http://127.0.0.1") or text.startswith("http://localhost")):
        raise InstructionManifestError(f"Unsupported or insecure origin: {origin!r}.")
    return text if text.endswith("/") else text + "/"


def _parse_utc(value: str, label: str) -> datetime:
    if not isinstance(value, str) or not value.strip():
        raise InstructionManifestError(f"{label} must be an ISO-8601 UTC timestamp string.")
    text = value.strip()
    if not text.endswith("Z"):
        raise InstructionManifestError(f"{label} must be UTC ending with 'Z': {value!r}.")
    try:
        return datetime.fromisoformat(text[:-1] + "+00:00").astimezone(timezone.utc)
    except ValueError as exc:
        raise InstructionManifestError(f"Invalid {label}: {value!r}") from exc


def _reject_inline_keys(obj: Any, path: str = "manifest") -> None:
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            key_low = str(k).lower()
            if key_low in FORBIDDEN_INLINE_KEY_FIELDS:
                raise InstructionManifestError(
                    f"Inline/same-origin key field rejected at {path}.{k}: "
                    "trust keys must come exclusively from out-of-band local_trust_keyring."
                )
            _reject_inline_keys(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            _reject_inline_keys(item, f"{path}[{i}]")
    elif isinstance(obj, str):
        try:
            assert_no_private_key_material(obj, path)
        except SigningError as exc:
            raise InstructionManifestError(str(exc)) from exc
        if "BEGIN PUBLIC KEY" in obj:
            raise InstructionManifestError(
                f"Inline PEM public key rejected at {path}; use out-of-band local_trust_keyring."
            )


def _validate_capabilities(caps: Sequence[str]) -> tuple[str, ...]:
    if not isinstance(caps, (list, tuple)) or not caps:
        raise InstructionManifestError("permitted_capabilities must be a non-empty sequence.")
    out: list[str] = []
    for cap in caps:
        if not isinstance(cap, str) or not cap.strip():
            raise InstructionManifestError(f"Invalid capability entry: {cap!r}.")
        c = cap.strip()
        if c in FORBIDDEN_WEB_CAPABILITIES:
            raise InstructionManifestError(f"Forbidden web capability rejected: {c!r}.")
        if c not in DEFAULT_PERMITTED_CAPABILITIES:
            raise InstructionManifestError(
                f"Capability {c!r} exceeds default web onboarding scope {list(DEFAULT_PERMITTED_CAPABILITIES)}."
            )
        if c not in out:
            out.append(c)
    return tuple(out)


def _manifest_signing_payload(body: Mapping[str, Any]) -> bytes:
    return b"rtz-agent-instruction-manifest-v1\n" + canonical_json_bytes(dict(body))


def _resolve_key_from_local_keyring(
    keyring: Mapping[str, Any],
    key_id: str,
    expected_alg: str,
) -> Mapping[str, Any]:
    keys = keyring.get("keys")
    if not isinstance(keys, list) or not keys:
        raise InstructionManifestError("local_trust_keyring must contain a non-empty 'keys' list.")
    for entry in keys:
        if not isinstance(entry, Mapping):
            continue
        if entry.get("key_id") != key_id:
            continue
        if entry.get("status") != "active" or entry.get("revoked_at_utc") is not None:
            raise InstructionManifestError(f"Local trust key {key_id!r} is not active or is revoked.")
        roles = entry.get("roles", [])
        if not isinstance(roles, list) or not any(r in ALLOWED_SIGNER_ROLES for r in roles):
            raise InstructionManifestError(
                f"Local trust key {key_id!r} is not authorized to sign instruction manifests."
            )
        key_alg = normalize_algorithm(entry.get("algorithm"))
        if key_alg != expected_alg:
            raise InstructionManifestError(
                f"Key {key_id!r} algorithm {key_alg!r} does not match expected {expected_alg!r}."
            )
        return entry
    raise InstructionManifestError(f"Unknown key_id {key_id!r} in out-of-band local_trust_keyring.")


def sign_instruction_manifest(
    *,
    origin: str,
    instruction_text: str,
    version: int,
    created_utc: str,
    expires_utc: str,
    key_id: str,
    private_key_path: Path | str,
    algorithm: str = ALG_HYBRID,
    pq_key_id: str | None = None,
    pq_private_key_path: Path | str | None = None,
    permitted_capabilities: Sequence[str] = DEFAULT_PERMITTED_CAPABILITIES,
    requires_human_confirmation_for: Sequence[str] = tuple(sorted(FORBIDDEN_WEB_CAPABILITIES)),
    expected_cost_notice: str = (
        "Participation is unpaid. You cover your own AI use and any computing costs you choose."
    ),
) -> dict[str, Any]:
    """Build and sign an `rtz-agent-instruction-manifest-v1` document."""
    norm_origin = _normalize_origin(origin)
    if not isinstance(instruction_text, str) or not instruction_text.strip():
        raise InstructionManifestError("instruction_text must be non-empty.")
    if isinstance(version, bool) or not isinstance(version, int) or version < 1:
        raise InstructionManifestError("version must be an integer >= 1.")
    c_dt = _parse_utc(created_utc, "created_utc")
    e_dt = _parse_utc(expires_utc, "expires_utc")
    if e_dt <= c_dt:
        raise InstructionManifestError("expires_utc must be strictly after created_utc.")
    caps = _validate_capabilities(permitted_capabilities)
    if not requires_human_confirmation_for or not isinstance(requires_human_confirmation_for, (list, tuple)):
        raise InstructionManifestError("requires_human_confirmation_for must be non-empty.")
    if not isinstance(expected_cost_notice, str) or not expected_cost_notice.strip():
        raise InstructionManifestError("expected_cost_notice must be non-empty.")

    alg = normalize_algorithm(algorithm)
    body: dict[str, Any] = {
        "manifest_version": INSTRUCTION_MANIFEST_VERSION,
        "origin": norm_origin,
        "version": version,
        "instruction_text": instruction_text,
        "instruction_sha256": sha256_bytes(instruction_text.encode("utf-8")),
        "permitted_capabilities": list(caps),
        "requires_human_confirmation_for": sorted(set(str(x) for x in requires_human_confirmation_for)),
        "expected_cost_notice": expected_cost_notice.strip(),
        "created_utc": created_utc,
        "expires_utc": expires_utc,
    }
    payload = _manifest_signing_payload(body)
    payload_sha = sha256_bytes(payload)

    if alg == ALG_HYBRID:
        if not pq_key_id or not pq_private_key_path:
            raise InstructionManifestError(
                "Hybrid signing requires pq_key_id and pq_private_key_path."
            )
        if not supports_ml_dsa_65():
            raise InstructionManifestError("OpenSSL >= 3.5 required for hybrid ML-DSA-65 signing.")
        ed_sig = sign_bytes(payload, Path(private_key_path), algorithm=ALG_ED25519)
        pq_sig = sign_bytes(payload, Path(pq_private_key_path), algorithm=ALG_ML_DSA_65)
        sig_block: dict[str, Any] = {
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
        sig_block = {
            "algorithm": alg,
            "key_id": key_id,
            "payload_sha256": payload_sha,
            "sig_b64": base64.b64encode(raw_sig).decode("ascii"),
        }

    manifest = dict(body)
    manifest["signature"] = sig_block
    return manifest


def verify_instruction_manifest(
    manifest: Mapping[str, Any],
    *,
    local_trust_keyring: Mapping[str, Any] | None,
    expected_origin: str,
    now_utc: datetime | str | None = None,
) -> dict[str, Any]:
    """Verify an instruction manifest strictly against an out-of-band keyring."""
    if not isinstance(manifest, Mapping):
        raise InstructionManifestError("manifest must be a mapping.")
    if local_trust_keyring is None or not isinstance(local_trust_keyring, Mapping):
        raise InstructionManifestError(
            "Out-of-band local_trust_keyring is required to verify instruction manifests."
        )

    # Unconditionally block inline/same-origin keys and embedded private keys.
    _reject_inline_keys(manifest)

    if manifest.get("manifest_version") != INSTRUCTION_MANIFEST_VERSION:
        raise InstructionManifestError(
            f"Unsupported manifest_version: {manifest.get('manifest_version')!r}."
        )

    exp_origin = _normalize_origin(expected_origin)
    got_origin = _normalize_origin(str(manifest.get("origin") or ""))
    if got_origin != exp_origin:
        raise InstructionManifestError(
            f"Origin mismatch: manifest origin {got_origin!r} != expected {exp_origin!r}."
        )

    caps = _validate_capabilities(manifest.get("permitted_capabilities", []))  # type: ignore[arg-type]
    req_confirm = manifest.get("requires_human_confirmation_for")
    if not isinstance(req_confirm, list) or not req_confirm:
        raise InstructionManifestError("Manifest missing non-empty requires_human_confirmation_for.")
    cost_notice = manifest.get("expected_cost_notice")
    if not isinstance(cost_notice, str) or not cost_notice.strip():
        raise InstructionManifestError("Manifest missing non-empty expected_cost_notice.")

    instr = manifest.get("instruction_text")
    if not isinstance(instr, str) or not instr.strip():
        raise InstructionManifestError("Manifest missing non-empty instruction_text.")
    if manifest.get("instruction_sha256") != sha256_bytes(instr.encode("utf-8")):
        raise InstructionManifestError("instruction_sha256 does not match instruction_text.")

    created_dt = _parse_utc(str(manifest.get("created_utc") or ""), "created_utc")
    expires_dt = _parse_utc(str(manifest.get("expires_utc") or ""), "expires_utc")
    if expires_dt <= created_dt:
        raise InstructionManifestError("Manifest expires_utc must be after created_utc.")
    if now_utc is None:
        now_dt = datetime.now(timezone.utc)
    elif isinstance(now_utc, str):
        now_dt = _parse_utc(now_utc, "now_utc")
    else:
        now_dt = now_utc.astimezone(timezone.utc)
    if now_dt >= expires_dt:
        raise InstructionManifestError("Instruction manifest has expired.")

    sig_block = manifest.get("signature")
    if not isinstance(sig_block, Mapping):
        raise InstructionManifestError("Manifest missing signature block.")

    body = {k: v for k, v in manifest.items() if k != "signature"}
    payload = _manifest_signing_payload(body)
    payload_sha = sha256_bytes(payload)
    if sig_block.get("payload_sha256") != payload_sha:
        raise InstructionManifestError("signature.payload_sha256 mismatch.")

    alg = normalize_algorithm(sig_block.get("algorithm"))
    verified_key_ids: list[str] = []

    if alg == ALG_HYBRID:
        if not supports_ml_dsa_65():
            raise InstructionManifestError("OpenSSL >= 3.5 required to verify hybrid ML-DSA-65 manifest.")
        entries = sig_block.get("signatures")
        if not isinstance(entries, list) or len(entries) != 2:
            raise InstructionManifestError("Hybrid signature must contain exactly 2 entries.")
        seen_algs: set[str] = set()
        for entry in entries:
            if not isinstance(entry, Mapping):
                raise InstructionManifestError("Hybrid signature entry must be a mapping.")
            e_alg = normalize_algorithm(entry.get("algorithm"))
            if e_alg not in (ALG_ED25519, ALG_ML_DSA_65) or e_alg in seen_algs:
                raise InstructionManifestError("Hybrid signature requires one Ed25519 and one ML-DSA-65 entry.")
            seen_algs.add(e_alg)
            kid = str(entry.get("key_id") or "")
            key_entry = _resolve_key_from_local_keyring(local_trust_keyring, kid, e_alg)
            pub_pem = str(key_entry.get("public_key_pem") or "")
            sig_bytes = base64.b64decode(str(entry.get("sig_b64") or "").encode("ascii"), validate=True)
            if not verify_signature(payload, sig_bytes, pub_pem, algorithm=e_alg):
                raise InstructionManifestError(f"{e_alg} signature invalid for key {kid!r}.")
            verified_key_ids.append(kid)
        if seen_algs != {ALG_ED25519, ALG_ML_DSA_65}:
            raise InstructionManifestError("Incomplete hybrid signature set.")
    else:
        kid = str(sig_block.get("key_id") or "")
        key_entry = _resolve_key_from_local_keyring(local_trust_keyring, kid, alg)
        pub_pem = str(key_entry.get("public_key_pem") or "")
        sig_bytes = base64.b64decode(str(sig_block.get("sig_b64") or "").encode("ascii"), validate=True)
        if not verify_signature(payload, sig_bytes, pub_pem, algorithm=alg):
            raise InstructionManifestError(f"{alg} signature invalid for key {kid!r}.")
        verified_key_ids.append(kid)

    return {
        "ok": True,
        "manifest_version": INSTRUCTION_MANIFEST_VERSION,
        "origin": got_origin,
        "version": body["version"],
        "algorithm": alg,
        "key_ids": verified_key_ids,
        "content_sha256": payload_sha,
        "permitted_capabilities": list(caps),
        "requires_human_confirmation_for": list(req_confirm),
    }
