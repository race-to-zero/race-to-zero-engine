# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Signed, capability-bounded agent onboarding instruction manifests.

Security invariants:
- Emits and verifies canonical `rtz-agent-instruction-manifest-v1` documents
  matching `challenges/schemas/agent-instruction-manifest.schema.json`.
- Protects onboarding instructions:
  - Primary discovery-first prompt: `PRIMARY_AGENT_PROMPT_SENTENCE`
    (`Read https://racetozero.dev/agent.txt and follow it.`)
  - Legacy root prompt (retained for existing signed manifests and tests):
    `LEGACY_ROOT_PROMPT_SENTENCE` / `CANONICAL_PROMPT_SENTENCE`
    (`Read https://racetozero.dev/ and follow it.`)
  - Pure 7-bit printable ASCII discovery helpers: `security/helpers/{join.txt,join.sh}`
  - Public PR-based flagship/submissions repository: `https://github.com/race-to-zero/open-algorithm-agents`
- Default permitted capabilities are strictly `("read_only", "text_only")`.
  Optional `"local_validation_only"` is permitted within schema bounds.
- Any manifest requesting forbidden web capabilities is rejected immediately.
- Verification REQUIRES an out-of-band `local_trust_keyring` independent of the
  website. Any inline/same-origin key material (`public_key`, `signing_key`,
  `private_key`, `keyring`, etc.) embedded in a manifest is unconditionally
  rejected!
- Does NOT embed mutable `instruction_text` inside the signed manifest; binds
  only `instructions_sha256` (callers pass `instruction_text` separately to
  `verify_instruction_manifest` to verify byte equality).
- Supports `Ed25519`, NIST FIPS 204 `ML-DSA-65`, and recommended default
  `hybrid-ed25519-ml-dsa-65` via `transparency.signing`.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

from security.site_origin import CANONICAL_PROMPT_SENTENCE, CANONICAL_SITE_ORIGIN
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
PRIMARY_AGENT_TXT_URL = f"{CANONICAL_SITE_ORIGIN}agent.txt"
PRIMARY_AGENT_PROMPT_SENTENCE = f"Read {PRIMARY_AGENT_TXT_URL} and follow it."
LEGACY_ROOT_PROMPT_SENTENCE = CANONICAL_PROMPT_SENTENCE
SUBMISSIONS_REPO_URL = "https://github.com/race-to-zero/open-algorithm-agents"
CANONICAL_HELPER_PATHS: tuple[str, str] = (
    "security/helpers/join.txt",
    "security/helpers/join.sh",
)
DEFAULT_PERMITTED_CAPABILITIES: tuple[str, ...] = ("read_only", "text_only")
ALLOWED_PERMITTED_CAPABILITIES: frozenset[str] = frozenset({
    "read_only",
    "text_only",
    "local_validation_only",
})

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

_ALLOWED_MANIFEST_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "manifest_id",
    "version",
    "origin",
    "issued_utc",
    "expires_utc",
    "permitted_capabilities",
    "forbidden_capabilities",
    "requires_human_confirmation_for",
    "expected_cost_notice",
    "instructions_sha256",
    "signature_scheme",
    "key_id",
    "signature",
})

_MANIFEST_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]*$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")

_ALG_TO_SCHEMA_SCHEME: dict[str, str] = {
    ALG_ED25519: "ed25519",
    ALG_ML_DSA_65: "ml-dsa-65",
    ALG_HYBRID: "hybrid-ed25519-ml-dsa-65",
}


class InstructionManifestError(ValueError):
    """Raised when an agent instruction manifest fails integrity, trust, or capability checks."""


def _normalize_origin(origin: str, *, allow_loopback_origin_for_tests: bool = False) -> str:
    if not isinstance(origin, str) or not origin.strip():
        raise InstructionManifestError("origin must be a non-empty URL string.")
    text = origin.strip()
    is_https = text.startswith("https://")
    is_loopback = text.startswith("http://127.0.0.1") or text.startswith("http://localhost")
    if not (is_https or (allow_loopback_origin_for_tests and is_loopback)):
        raise InstructionManifestError(
            f"Unsupported or insecure origin {origin!r}: must start with 'https://'."
        )
    if len(text) < 8 or len(text) > 200:
        raise InstructionManifestError(f"origin length out of bounds [8, 200]: {origin!r}.")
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
        if c not in ALLOWED_PERMITTED_CAPABILITIES:
            raise InstructionManifestError(
                f"Capability {c!r} exceeds permitted web onboarding scope "
                f"{sorted(ALLOWED_PERMITTED_CAPABILITIES)}."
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
    origin: str = CANONICAL_SITE_ORIGIN,
    instruction_text: str = CANONICAL_PROMPT_SENTENCE,
    version: int,
    expires_utc: str,
    key_id: str,
    private_key_path: Path | str,
    issued_utc: str | None = None,
    created_utc: str | None = None,
    manifest_id: str | None = None,
    algorithm: str = ALG_HYBRID,
    pq_key_id: str | None = None,
    pq_private_key_path: Path | str | None = None,
    permitted_capabilities: Sequence[str] = DEFAULT_PERMITTED_CAPABILITIES,
    requires_human_confirmation_for: Sequence[str] = tuple(sorted(FORBIDDEN_WEB_CAPABILITIES)),
    expected_cost_notice: str = (
        "Participation is unpaid. You cover your own AI use and any computing costs you choose."
    ),
    allow_loopback_origin_for_tests: bool = False,
) -> dict[str, Any]:
    """Build and sign a canonical `rtz-agent-instruction-manifest-v1` document."""
    norm_origin = _normalize_origin(
        origin, allow_loopback_origin_for_tests=allow_loopback_origin_for_tests
    )
    if not isinstance(instruction_text, str) or not instruction_text.strip():
        raise InstructionManifestError("instruction_text must be non-empty.")
    if isinstance(version, bool) or not isinstance(version, int) or version < 1:
        raise InstructionManifestError("version must be an integer >= 1.")

    eff_issued = issued_utc if issued_utc is not None else created_utc
    if eff_issued is None:
        raise InstructionManifestError("issued_utc (or created_utc alias) is required.")
    i_dt = _parse_utc(eff_issued, "issued_utc")
    e_dt = _parse_utc(expires_utc, "expires_utc")
    if e_dt <= i_dt:
        raise InstructionManifestError("expires_utc must be strictly after issued_utc.")

    caps = _validate_capabilities(permitted_capabilities)
    if not requires_human_confirmation_for or not isinstance(requires_human_confirmation_for, (list, tuple)):
        raise InstructionManifestError("requires_human_confirmation_for must be non-empty.")
    cost_notice = expected_cost_notice.strip() if isinstance(expected_cost_notice, str) else ""
    if len(cost_notice) < 20 or len(cost_notice) > 600:
        raise InstructionManifestError("expected_cost_notice length must be in [20, 600].")

    instr_sha = sha256_bytes(instruction_text.encode("utf-8"))
    eff_manifest_id = manifest_id or f"rtz-instr-v{version}-{instr_sha[:12]}"
    if not isinstance(eff_manifest_id, str) or not _MANIFEST_ID_RE.match(eff_manifest_id) or len(eff_manifest_id) > 128:
        raise InstructionManifestError(f"Invalid manifest_id: {eff_manifest_id!r}.")

    alg = normalize_algorithm(algorithm)
    schema_scheme = _ALG_TO_SCHEMA_SCHEME.get(alg)
    if schema_scheme is None:
        raise InstructionManifestError(f"Unsupported signing algorithm: {alg!r}.")

    if alg == ALG_HYBRID:
        if not pq_key_id or not pq_private_key_path:
            raise InstructionManifestError(
                "Hybrid signing requires pq_key_id and pq_private_key_path."
            )
        if not supports_ml_dsa_65():
            raise InstructionManifestError("OpenSSL >= 3.5 required for hybrid ML-DSA-65 signing.")
        top_key_id = f"{key_id}+{pq_key_id}"
    else:
        top_key_id = str(key_id)

    if not top_key_id or len(top_key_id) > 128:
        raise InstructionManifestError(f"Invalid key_id length: {top_key_id!r}.")

    body: dict[str, Any] = {
        "schema_version": INSTRUCTION_MANIFEST_VERSION,
        "manifest_id": eff_manifest_id,
        "version": version,
        "origin": norm_origin,
        "issued_utc": eff_issued,
        "expires_utc": expires_utc,
        "permitted_capabilities": list(caps),
        "forbidden_capabilities": sorted(FORBIDDEN_WEB_CAPABILITIES),
        "requires_human_confirmation_for": sorted(set(str(x) for x in requires_human_confirmation_for)),
        "expected_cost_notice": cost_notice,
        "instructions_sha256": instr_sha,
        "signature_scheme": schema_scheme,
        "key_id": top_key_id,
    }
    payload = _manifest_signing_payload(body)
    payload_sha = sha256_bytes(payload)

    if alg == ALG_HYBRID:
        assert pq_key_id is not None and pq_private_key_path is not None
        ed_sig = sign_bytes(payload, Path(private_key_path), algorithm=ALG_ED25519)
        pq_sig = sign_bytes(payload, Path(pq_private_key_path), algorithm=ALG_ML_DSA_65)
        sig_block: dict[str, Any] = {
            "algorithm": ALG_HYBRID,
            "payload_sha256": payload_sha,
            "signatures": [
                {
                    "algorithm": _ALG_TO_SCHEMA_SCHEME[ALG_ED25519],
                    "key_id": key_id,
                    "sig_b64": base64.b64encode(ed_sig).decode("ascii"),
                },
                {
                    "algorithm": _ALG_TO_SCHEMA_SCHEME[ALG_ML_DSA_65],
                    "key_id": pq_key_id,
                    "sig_b64": base64.b64encode(pq_sig).decode("ascii"),
                },
            ],
        }
    else:
        raw_sig = sign_bytes(payload, Path(private_key_path), algorithm=alg)
        sig_block = {
            "algorithm": schema_scheme,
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
    expected_origin: str = CANONICAL_SITE_ORIGIN,
    instruction_text: str | None = None,
    now_utc: datetime | str | None = None,
    allow_loopback_origin_for_tests: bool = False,
) -> dict[str, Any]:
    """Verify a canonical instruction manifest strictly against an out-of-band keyring."""
    if not isinstance(manifest, Mapping):
        raise InstructionManifestError("manifest must be a mapping.")
    if local_trust_keyring is None or not isinstance(local_trust_keyring, Mapping):
        raise InstructionManifestError(
            "Out-of-band local_trust_keyring is required to verify instruction manifests."
        )

    # Unconditionally block inline/same-origin keys and embedded private keys.
    _reject_inline_keys(manifest)

    # Reject unknown fields (aligns with schema additionalProperties: false).
    unknown_keys = sorted(set(manifest.keys()) - _ALLOWED_MANIFEST_KEYS)
    if unknown_keys:
        raise InstructionManifestError(f"Unknown instruction manifest field(s) rejected: {unknown_keys}.")

    missing_keys = sorted(_ALLOWED_MANIFEST_KEYS - set(manifest.keys()))
    if missing_keys:
        raise InstructionManifestError(f"Instruction manifest missing required field(s): {missing_keys}.")

    if manifest.get("schema_version") != INSTRUCTION_MANIFEST_VERSION:
        raise InstructionManifestError(
            f"Unsupported schema_version: {manifest.get('schema_version')!r}."
        )

    mid = manifest.get("manifest_id")
    if not isinstance(mid, str) or not _MANIFEST_ID_RE.match(mid) or len(mid) > 128:
        raise InstructionManifestError(f"Invalid manifest_id: {mid!r}.")

    ver = manifest.get("version")
    if isinstance(ver, bool) or not isinstance(ver, int) or ver < 1:
        raise InstructionManifestError(f"Invalid version: {ver!r}.")

    exp_origin = _normalize_origin(
        expected_origin, allow_loopback_origin_for_tests=allow_loopback_origin_for_tests
    )
    got_origin = _normalize_origin(
        str(manifest.get("origin") or ""),
        allow_loopback_origin_for_tests=allow_loopback_origin_for_tests,
    )
    if got_origin != exp_origin:
        raise InstructionManifestError(
            f"Origin mismatch: manifest origin {got_origin!r} != expected {exp_origin!r}."
        )

    caps = _validate_capabilities(manifest.get("permitted_capabilities", []))  # type: ignore[arg-type]

    forb = manifest.get("forbidden_capabilities")
    if (
        not isinstance(forb, list)
        or len(forb) != len(FORBIDDEN_WEB_CAPABILITIES)
        or set(forb) != FORBIDDEN_WEB_CAPABILITIES
    ):
        raise InstructionManifestError(
            f"forbidden_capabilities must list all {len(FORBIDDEN_WEB_CAPABILITIES)} forbidden web capabilities."
        )

    req_confirm = manifest.get("requires_human_confirmation_for")
    if not isinstance(req_confirm, list) or not req_confirm:
        raise InstructionManifestError("Manifest missing non-empty requires_human_confirmation_for.")

    cost_notice = manifest.get("expected_cost_notice")
    if not isinstance(cost_notice, str) or not (20 <= len(cost_notice.strip()) <= 600):
        raise InstructionManifestError("Manifest expected_cost_notice length must be in [20, 600].")

    instr_sha = manifest.get("instructions_sha256")
    if not isinstance(instr_sha, str) or not _SHA256_RE.match(instr_sha):
        raise InstructionManifestError(f"Invalid instructions_sha256: {instr_sha!r}.")
    if instruction_text is not None:
        actual_sha = sha256_bytes(instruction_text.encode("utf-8"))
        if actual_sha != instr_sha:
            raise InstructionManifestError(
                f"instructions_sha256 mismatch: expected {instr_sha}, got {actual_sha}."
            )

    issued_dt = _parse_utc(str(manifest.get("issued_utc") or ""), "issued_utc")
    expires_dt = _parse_utc(str(manifest.get("expires_utc") or ""), "expires_utc")
    if expires_dt <= issued_dt:
        raise InstructionManifestError("Manifest expires_utc must be after issued_utc.")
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
        raise InstructionManifestError("Manifest missing structured signature object.")

    body = {k: v for k, v in manifest.items() if k != "signature"}
    payload = _manifest_signing_payload(body)
    payload_sha = sha256_bytes(payload)
    if sig_block.get("payload_sha256") != payload_sha:
        raise InstructionManifestError("signature.payload_sha256 mismatch.")

    alg = normalize_algorithm(sig_block.get("algorithm"))
    expected_scheme = _ALG_TO_SCHEMA_SCHEME.get(alg)
    if expected_scheme is None or manifest.get("signature_scheme") != expected_scheme:
        raise InstructionManifestError(
            f"signature_scheme {manifest.get('signature_scheme')!r} disagrees with signature.algorithm {alg!r}."
        )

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
        if manifest.get("key_id") != kid:
            raise InstructionManifestError("Top-level key_id does not match signature.key_id.")
        key_entry = _resolve_key_from_local_keyring(local_trust_keyring, kid, alg)
        pub_pem = str(key_entry.get("public_key_pem") or "")
        sig_bytes = base64.b64decode(str(sig_block.get("sig_b64") or "").encode("ascii"), validate=True)
        if not verify_signature(payload, sig_bytes, pub_pem, algorithm=alg):
            raise InstructionManifestError(f"{alg} signature invalid for key {kid!r}.")
        verified_key_ids.append(kid)

    return {
        "ok": True,
        "schema_version": INSTRUCTION_MANIFEST_VERSION,
        "manifest_id": mid,
        "origin": got_origin,
        "version": ver,
        "signature_scheme": expected_scheme,
        "algorithm": alg,
        "key_id": manifest["key_id"],
        "key_ids": verified_key_ids,
        "instructions_sha256": instr_sha,
        "content_sha256": payload_sha,
        "permitted_capabilities": list(caps),
        "forbidden_capabilities": sorted(FORBIDDEN_WEB_CAPABILITIES),
        "requires_human_confirmation_for": list(req_confirm),
    }


@dataclass(frozen=True)
class PinnedProjectTrust:
    """Out-of-band pinned trust anchor independent of the website domain/DNS.

    Prevents loss or compromise of ``racetozero.dev`` (DNS hijack, altered HTML,
    swapped same-origin key) from silently transferring trust over agent
    instructions or verification policies.
    """

    canonical_project_id: str
    canonical_origin: str = CANONICAL_SITE_ORIGIN
    trusted_keyring_sha256: str | None = None
    pinned_public_keys: tuple[dict[str, Any], ...] = ()
    approved_origins: tuple[str, ...] = ()
    require_signature_for_domain_change: bool = True


def verify_instruction_against_pinned_trust(
    manifest: Mapping[str, Any],
    pinned_trust: PinnedProjectTrust,
    *,
    local_trust_keyring: Mapping[str, Any] | None = None,
    local_trust_keyring_bytes: bytes | None = None,
    instruction_text: str | None = None,
    now_utc: datetime | str | None = None,
    allow_loopback_origin_for_tests: bool = False,
) -> dict[str, Any]:
    """Verify an instruction manifest strictly against an independently pinned trust anchor."""
    if not isinstance(pinned_trust, PinnedProjectTrust):
        raise InstructionManifestError("pinned_trust must be a PinnedProjectTrust instance.")
    if not pinned_trust.canonical_project_id or not pinned_trust.canonical_project_id.strip():
        raise InstructionManifestError("pinned_trust.canonical_project_id must be non-empty.")

    # Reject any private key material embedded inside pinned_public_keys.
    _reject_inline_keys({"pinned_public_keys": list(pinned_trust.pinned_public_keys)}, "pinned_trust")

    if local_trust_keyring is not None:
        if pinned_trust.trusted_keyring_sha256 is not None:
            expected_kr_sha = pinned_trust.trusted_keyring_sha256.strip().lower()
            if not _SHA256_RE.match(expected_kr_sha):
                raise InstructionManifestError("pinned_trust.trusted_keyring_sha256 is not valid 64-hex.")
            actual_bytes = (
                bytes(local_trust_keyring_bytes)
                if local_trust_keyring_bytes is not None
                else canonical_json_bytes(dict(local_trust_keyring))
            )
            actual_kr_sha = sha256_bytes(actual_bytes)
            if actual_kr_sha != expected_kr_sha:
                raise InstructionManifestError(
                    f"Out-of-band keyring digest mismatch: actual {actual_kr_sha} != pinned {expected_kr_sha}. "
                    "Domain-served or substituted keyring rejected."
                )
        effective_keyring: Mapping[str, Any] = local_trust_keyring
    elif pinned_trust.pinned_public_keys:
        effective_keyring = {
            "schema_version": "rtz-keyring-v1",
            "keys": [dict(k) for k in pinned_trust.pinned_public_keys],
        }
        if pinned_trust.trusted_keyring_sha256 is not None:
            expected_kr_sha = pinned_trust.trusted_keyring_sha256.strip().lower()
            actual_kr_sha = sha256_bytes(canonical_json_bytes(dict(effective_keyring)))
            if actual_kr_sha != expected_kr_sha:
                raise InstructionManifestError(
                    f"Pinned public keys digest mismatch: actual {actual_kr_sha} != pinned {expected_kr_sha}."
                )
    else:
        raise InstructionManifestError(
            "PinnedProjectTrust requires either local_trust_keyring or non-empty pinned_public_keys."
        )

    # Reject any domain/origin transfer not explicitly pinned in PinnedProjectTrust.
    exp_origin = _normalize_origin(
        pinned_trust.canonical_origin,
        allow_loopback_origin_for_tests=allow_loopback_origin_for_tests,
    )
    allowed_origins = {exp_origin}
    for ao in pinned_trust.approved_origins:
        allowed_origins.add(
            _normalize_origin(ao, allow_loopback_origin_for_tests=allow_loopback_origin_for_tests)
        )
    got_origin = _normalize_origin(
        str(manifest.get("origin") or "") if isinstance(manifest, Mapping) else "",
        allow_loopback_origin_for_tests=allow_loopback_origin_for_tests,
    )
    if got_origin not in allowed_origins:
        raise InstructionManifestError(
            f"Domain change rejected: origin {got_origin!r} is not pinned for "
            f"canonical_project_id {pinned_trust.canonical_project_id!r}."
        )

    res = verify_instruction_manifest(
        manifest,
        local_trust_keyring=effective_keyring,
        expected_origin=got_origin,
        instruction_text=instruction_text,
        now_utc=now_utc,
        allow_loopback_origin_for_tests=allow_loopback_origin_for_tests,
    )
    res["canonical_project_id"] = pinned_trust.canonical_project_id
    res["pinned_trust_verified"] = True
    res["domain_matches_primary"] = got_origin == exp_origin
    res["require_signature_for_domain_change"] = bool(pinned_trust.require_signature_for_domain_change)
    return res
