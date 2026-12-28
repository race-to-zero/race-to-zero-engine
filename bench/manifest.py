# SPDX-License-Identifier: Apache-2.0
"""Signed GPU job manifest creation and strict fail-closed verification.

IMPORTANT — Signing algorithm note:
This module uses HMAC-SHA256 with caller-supplied / operator-supplied key bytes
so the offline CPU verification harness remains pure stdlib with zero hardcoded
production keys. **Production deployments MUST replace HMAC-SHA256 with
asymmetric detached signatures (Ed25519 or Sigstore/cosign)** generated offline
with hardware-backed keys, distributing only public verification keys to hosts.
A valid signature authenticates provenance; it is NEVER proof of safe execution.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
import hashlib
import hmac
import json
import re
import threading
from typing import Any, Mapping, Sequence

from .suites import FROZEN_SUITES, get_suite

DOMAIN_SEPARATOR = b"race-to-zero-bench-manifest-v1\n"
MIN_HMAC_KEY_BYTES = 16
MAX_MANIFEST_BYTES = 32_768
MAX_JSON_DEPTH = 4
DEFAULT_MAX_CLOCK_SKEW_SECONDS = 60
DEFAULT_MAX_TTL_SECONDS = 86_400

REQUIRED_MANIFEST_FIELDS: frozenset[str] = frozenset(
    {
        "job_id",
        "race_id",
        "spec_version",
        "canonical_plan_sha256",
        "proof_receipt_sha256",
        "artifact_sha256",
        "compiler_version",
        "backend",
        "suite_id",
        "shape_cases",
        "input_seed",
        "device_class",
        "precision",
        "created_utc",
        "expires_utc",
        "operator_id",
        "key_id",
        "signature_hmac_sha256",
    }
)

OPTIONAL_MANIFEST_FIELDS: frozenset[str] = frozenset({"nonce"})
ALLOWED_MANIFEST_FIELDS: frozenset[str] = REQUIRED_MANIFEST_FIELDS | OPTIONAL_MANIFEST_FIELDS

FORBIDDEN_EXECUTION_FIELDS: frozenset[str] = frozenset(
    {
        "shell",
        "cmd",
        "command",
        "commands",
        "hook",
        "hooks",
        "pre_hook",
        "post_hook",
        "binary",
        "binary_path",
        "executable",
        "script",
        "exec",
        "eval",
        "extern",
        "env",
        "environment",
        "mounts",
        "host_socket",
        "network",
        "compiler_flags",
        "flags",
        "callback",
        "initializer",
        "plugin",
        "path",
        "source",
        "code",
        "kernel",
        "kernel_src",
        "olean",
        "lean",
        "bean",
        "gbean",
        "cbean",
    }
)

FORBIDDEN_FILE_EXTENSIONS: tuple[str, ...] = (
    ".sh",
    ".bash",
    ".zsh",
    ".py",
    ".so",
    ".dll",
    ".dylib",
    ".exe",
    ".bin",
    ".cu",
    ".ptx",
    ".cubin",
    ".lean",
    ".olean",
    ".bean",
    ".gbean",
    ".cbean",
)

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_SAFE_IDENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:+-]{0,127}$")
_ISO_UTC_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?(?:Z|\+00:00)$"
)
_MAX_SEED = (1 << 63) - 1


class ManifestValidationError(ValueError):
    """Raised whenever manifest parsing, signing, or verification fails closed."""


@dataclass(frozen=True)
class ExpectedBindings:
    """Optional independently verified digests and contract fields to bind against."""

    canonical_plan_sha256: str | None = None
    proof_receipt_sha256: str | None = None
    artifact_sha256: str | None = None
    race_id: str | None = None
    spec_version: int | None = None
    suite_id: str | None = None
    precision: str | None = None
    shape_cases: tuple[str, ...] | None = None


@dataclass
class RevocationList:
    """Revoked job IDs, signing keys, artifacts, plans, or operators."""

    job_ids: set[str] = field(default_factory=set)
    key_ids: set[str] = field(default_factory=set)
    artifact_sha256s: set[str] = field(default_factory=set)
    plan_sha256s: set[str] = field(default_factory=set)
    operator_ids: set[str] = field(default_factory=set)


class ReplayRegistry:
    """Thread-safe in-memory replay protection for seen job IDs and optional nonces."""

    def __init__(
        self,
        initial_job_ids: Sequence[str] = (),
        initial_nonces: Sequence[str] = (),
    ) -> None:
        self._lock = threading.Lock()
        self._seen_job_ids: set[str] = set(initial_job_ids)
        self._seen_nonces: set[str] = set(initial_nonces)

    def check_not_seen(self, job_id: str, nonce: str | None = None) -> None:
        with self._lock:
            if job_id in self._seen_job_ids:
                raise ManifestValidationError(f"Replay detected for job_id: {job_id!r}")
            if nonce is not None and nonce in self._seen_nonces:
                raise ManifestValidationError(f"Replay detected for nonce: {nonce!r}")

    def record(self, job_id: str, nonce: str | None = None) -> None:
        with self._lock:
            if job_id in self._seen_job_ids:
                raise ManifestValidationError(f"Replay detected for job_id: {job_id!r}")
            if nonce is not None and nonce in self._seen_nonces:
                raise ManifestValidationError(f"Replay detected for nonce: {nonce!r}")
            self._seen_job_ids.add(job_id)
            if nonce is not None:
                self._seen_nonces.add(nonce)


@dataclass(frozen=True)
class VerifiedManifest:
    """Validated, immutable manifest object returned after all checks pass."""

    job_id: str
    race_id: str
    spec_version: int
    canonical_plan_sha256: str
    proof_receipt_sha256: str
    artifact_sha256: str
    compiler_version: str
    backend: str
    suite_id: str
    shape_cases: tuple[str, ...]
    input_seed: int
    device_class: str
    precision: str
    created_utc: str
    expires_utc: str
    operator_id: str
    key_id: str
    signature_hmac_sha256: str
    nonce: str | None = None


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _check_sha256_hex(field_name: str, value: Any) -> str:
    if not isinstance(value, str) or not _HEX64_RE.match(value):
        raise ManifestValidationError(
            f"Field {field_name!r} must be a 64-character lowercase hex SHA-256 digest"
        )
    return value


def _check_safe_ident(field_name: str, value: Any) -> str:
    if not isinstance(value, str) or not _SAFE_IDENT_RE.match(value):
        raise ManifestValidationError(
            f"Field {field_name!r} contains invalid or unsafe characters: {value!r}"
        )
    lowered = value.lower()
    if ".." in lowered:
        raise ManifestValidationError(
            f"Field {field_name!r} must not contain path traversal '..'"
        )
    for ext in FORBIDDEN_FILE_EXTENSIONS:
        if lowered.endswith(ext):
            raise ManifestValidationError(
                f"Field {field_name!r} references forbidden executable/source extension {ext!r}"
            )
    return value


def _parse_utc_timestamp(field_name: str, value: Any) -> datetime:
    if not isinstance(value, str) or not _ISO_UTC_RE.match(value):
        raise ManifestValidationError(
            f"Field {field_name!r} must be an ISO-8601 UTC timestamp ending in Z or +00:00"
        )
    normalized = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        dt = datetime.fromisoformat(normalized)
    except ValueError as exc:
        raise ManifestValidationError(
            f"Field {field_name!r} is not a valid UTC timestamp: {value!r}"
        ) from exc
    if dt.tzinfo is None or dt.utcoffset() != timedelta(0):
        raise ManifestValidationError(f"Field {field_name!r} must be UTC")
    return dt.astimezone(timezone.utc)


def _validate_hmac_key(key: Any) -> bytes:
    if not isinstance(key, (bytes, bytearray)) or len(key) < MIN_HMAC_KEY_BYTES:
        raise ManifestValidationError(
            f"Signing/verification key must be bytes of length >= {MIN_HMAC_KEY_BYTES}"
        )
    return bytes(key)


def _canonical_payload_bytes(manifest: Mapping[str, Any]) -> bytes:
    unsigned = {k: v for k, v in manifest.items() if k != "signature_hmac_sha256"}
    try:
        body = json.dumps(
            unsigned,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=True,
            allow_nan=False,
        ).encode("utf-8")
    except (TypeError, ValueError) as exc:
        raise ManifestValidationError(f"Manifest payload is not canonical JSON: {exc}") from exc
    return DOMAIN_SEPARATOR + body


def compute_manifest_signature(manifest: Mapping[str, Any], key: bytes) -> str:
    """Compute HMAC-SHA256 hex signature over the canonical unsigned manifest payload."""
    key_bytes = _validate_hmac_key(key)
    digest = hmac.new(key_bytes, _canonical_payload_bytes(manifest), hashlib.sha256)
    return digest.hexdigest()


def _check_json_depth(value: Any, depth: int = 1) -> None:
    if depth > MAX_JSON_DEPTH:
        raise ManifestValidationError(f"JSON nesting depth exceeds limit {MAX_JSON_DEPTH}")
    if isinstance(value, dict):
        for v in value.values():
            _check_json_depth(v, depth + 1)
    elif isinstance(value, list):
        for item in value:
            _check_json_depth(item, depth + 1)


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise ManifestValidationError(f"Duplicate JSON key detected: {k!r}")
        obj[k] = v
    return obj


def _reject_json_constant(token: str) -> Any:
    raise ManifestValidationError(f"Non-standard JSON constant rejected: {token!r}")


def parse_manifest_json(
    raw_json: str | bytes,
    max_bytes: int = MAX_MANIFEST_BYTES,
) -> dict[str, Any]:
    """Safely parse raw manifest JSON with byte, depth, duplicate-key, and NaN guards."""
    if isinstance(raw_json, str):
        raw_bytes = raw_json.encode("utf-8")
    elif isinstance(raw_json, (bytes, bytearray)):
        raw_bytes = bytes(raw_json)
    else:
        raise ManifestValidationError("Manifest input must be str or bytes")

    if len(raw_bytes) > max_bytes:
        raise ManifestValidationError(
            f"Manifest exceeds byte limit ({len(raw_bytes)} > {max_bytes})"
        )
    try:
        text = raw_bytes.decode("utf-8")
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_json_constant,
        )
    except ManifestValidationError:
        raise
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        raise ManifestValidationError(f"Invalid manifest JSON: {exc}") from exc

    if not isinstance(parsed, dict):
        raise ManifestValidationError("Manifest top-level value must be a JSON object")
    _check_json_depth(parsed)
    return parsed


def _validate_shape_cases(raw_shapes: Any) -> tuple[str, ...]:
    if not isinstance(raw_shapes, (list, tuple)) or len(raw_shapes) == 0:
        raise ManifestValidationError("Field 'shape_cases' must be a non-empty list of strings")
    result: list[str] = []
    seen: set[str] = set()
    for item in raw_shapes:
        shape_id = _check_safe_ident("shape_cases[]", item)
        if shape_id in seen:
            raise ManifestValidationError(f"Duplicate shape case in manifest: {shape_id!r}")
        seen.add(shape_id)
        result.append(shape_id)
    return tuple(result)


def _validate_manifest_schema(manifest: Mapping[str, Any]) -> dict[str, Any]:
    if not isinstance(manifest, Mapping):
        raise ManifestValidationError("Manifest must be a mapping")

    keys = set(manifest.keys())
    forbidden_present = sorted(keys & FORBIDDEN_EXECUTION_FIELDS)
    if forbidden_present:
        raise ManifestValidationError(
            f"Forbidden hook/binary/shell field(s) rejected: {forbidden_present}"
        )

    missing = sorted(REQUIRED_MANIFEST_FIELDS - keys)
    if missing:
        raise ManifestValidationError(f"Manifest missing required field(s): {missing}")

    unknown = sorted(keys - ALLOWED_MANIFEST_FIELDS)
    if unknown:
        raise ManifestValidationError(f"Manifest contains unknown field(s): {unknown}")

    cleaned: dict[str, Any] = {}
    cleaned["job_id"] = _check_safe_ident("job_id", manifest["job_id"])
    cleaned["race_id"] = _check_safe_ident("race_id", manifest["race_id"])
    if not _is_strict_int(manifest["spec_version"]) or manifest["spec_version"] < 1:
        raise ManifestValidationError("Field 'spec_version' must be a positive integer")
    cleaned["spec_version"] = manifest["spec_version"]

    cleaned["canonical_plan_sha256"] = _check_sha256_hex(
        "canonical_plan_sha256", manifest["canonical_plan_sha256"]
    )
    cleaned["proof_receipt_sha256"] = _check_sha256_hex(
        "proof_receipt_sha256", manifest["proof_receipt_sha256"]
    )
    cleaned["artifact_sha256"] = _check_sha256_hex(
        "artifact_sha256", manifest["artifact_sha256"]
    )
    cleaned["compiler_version"] = _check_safe_ident(
        "compiler_version", manifest["compiler_version"]
    )
    cleaned["backend"] = _check_safe_ident("backend", manifest["backend"])
    cleaned["suite_id"] = _check_safe_ident("suite_id", manifest["suite_id"])
    cleaned["shape_cases"] = list(_validate_shape_cases(manifest["shape_cases"]))

    if not _is_strict_int(manifest["input_seed"]) or not (0 <= manifest["input_seed"] <= _MAX_SEED):
        raise ManifestValidationError(
            f"Field 'input_seed' must be an integer in [0, {_MAX_SEED}]"
        )
    cleaned["input_seed"] = manifest["input_seed"]

    cleaned["device_class"] = _check_safe_ident("device_class", manifest["device_class"])
    cleaned["precision"] = _check_safe_ident("precision", manifest["precision"]).lower()
    cleaned["created_utc"] = manifest["created_utc"]
    cleaned["expires_utc"] = manifest["expires_utc"]
    created_dt = _parse_utc_timestamp("created_utc", cleaned["created_utc"])
    expires_dt = _parse_utc_timestamp("expires_utc", cleaned["expires_utc"])
    if expires_dt <= created_dt:
        raise ManifestValidationError("Field 'expires_utc' must be strictly after 'created_utc'")

    cleaned["operator_id"] = _check_safe_ident("operator_id", manifest["operator_id"])
    cleaned["key_id"] = _check_safe_ident("key_id", manifest["key_id"])
    cleaned["signature_hmac_sha256"] = _check_sha256_hex(
        "signature_hmac_sha256", manifest["signature_hmac_sha256"]
    )

    if "nonce" in manifest:
        cleaned["nonce"] = _check_safe_ident("nonce", manifest["nonce"])

    return cleaned


def create_signed_manifest(
    *,
    job_id: str,
    race_id: str,
    spec_version: int,
    canonical_plan_sha256: str,
    proof_receipt_sha256: str,
    artifact_sha256: str,
    compiler_version: str,
    backend: str,
    suite_id: str,
    shape_cases: Sequence[str],
    input_seed: int,
    device_class: str,
    precision: str,
    created_utc: str,
    expires_utc: str,
    operator_id: str,
    key_id: str,
    signing_key: bytes,
    nonce: str | None = None,
) -> dict[str, Any]:
    """Create and HMAC-SHA256 sign a manifest using an explicit caller-supplied key."""
    payload: dict[str, Any] = {
        "job_id": job_id,
        "race_id": race_id,
        "spec_version": spec_version,
        "canonical_plan_sha256": canonical_plan_sha256,
        "proof_receipt_sha256": proof_receipt_sha256,
        "artifact_sha256": artifact_sha256,
        "compiler_version": compiler_version,
        "backend": backend,
        "suite_id": suite_id,
        "shape_cases": list(shape_cases),
        "input_seed": input_seed,
        "device_class": device_class,
        "precision": precision,
        "created_utc": created_utc,
        "expires_utc": expires_utc,
        "operator_id": operator_id,
        "key_id": key_id,
        "signature_hmac_sha256": "0" * 64,
    }
    if nonce is not None:
        payload["nonce"] = nonce

    validated = _validate_manifest_schema(payload)
    # Preserve normalized precision in signed payload.
    validated["signature_hmac_sha256"] = compute_manifest_signature(validated, signing_key)
    return validated


def verify_manifest(
    manifest: Mapping[str, Any] | str | bytes,
    *,
    key_ring: Mapping[str, bytes],
    now_utc: datetime | str | None = None,
    replay_registry: ReplayRegistry | None = None,
    revocation_list: RevocationList | None = None,
    expected_bindings: ExpectedBindings | None = None,
    approved_backends: frozenset[str] | set[str] | None = None,
    max_clock_skew_seconds: int = DEFAULT_MAX_CLOCK_SKEW_SECONDS,
    max_ttl_seconds: int = DEFAULT_MAX_TTL_SECONDS,
    max_age_seconds: int | None = None,
    verify_against_suite: bool = True,
    consume_replay: bool = True,
) -> VerifiedManifest:
    """Strictly verify a signed GPU job manifest. Fails closed on ANY error."""
    try:
        raw_obj = parse_manifest_json(manifest) if isinstance(manifest, (str, bytes, bytearray)) else manifest
        cleaned = _validate_manifest_schema(raw_obj)

        # Reject any precision case-tampering (e.g., signed as "BF16" vs canonical "bf16")
        if raw_obj["precision"] != cleaned["precision"]:
            raise ManifestValidationError("Field 'precision' must be lowercase canonical form")

        # 1. Timestamp / expiry / staleness validation
        if now_utc is None:
            now_dt = datetime.now(timezone.utc)
        elif isinstance(now_utc, str):
            now_dt = _parse_utc_timestamp("now_utc", now_utc)
        elif isinstance(now_utc, datetime) and now_utc.tzinfo is not None:
            now_dt = now_utc.astimezone(timezone.utc)
        else:
            raise ManifestValidationError("now_utc must be timezone-aware datetime or UTC ISO string")

        created_dt = _parse_utc_timestamp("created_utc", cleaned["created_utc"])
        expires_dt = _parse_utc_timestamp("expires_utc", cleaned["expires_utc"])

        if (expires_dt - created_dt).total_seconds() > max_ttl_seconds:
            raise ManifestValidationError(
                f"Manifest TTL exceeds maximum allowed {max_ttl_seconds}s"
            )
        if created_dt > now_dt + timedelta(seconds=max_clock_skew_seconds):
            raise ManifestValidationError("Manifest created_utc is in the future beyond clock skew")
        if now_dt >= expires_dt:
            raise ManifestValidationError("Manifest has expired")
        if max_age_seconds is not None and (now_dt - created_dt).total_seconds() > max_age_seconds:
            raise ManifestValidationError(
                f"Manifest is stale (age exceeds {max_age_seconds}s)"
            )

        # 2. Revocation checks
        if revocation_list is not None:
            if cleaned["job_id"] in revocation_list.job_ids:
                raise ManifestValidationError(f"Job ID is revoked: {cleaned['job_id']!r}")
            if cleaned["key_id"] in revocation_list.key_ids:
                raise ManifestValidationError(f"Signing key_id is revoked: {cleaned['key_id']!r}")
            if cleaned["artifact_sha256"] in revocation_list.artifact_sha256s:
                raise ManifestValidationError("Artifact digest is revoked")
            if cleaned["canonical_plan_sha256"] in revocation_list.plan_sha256s:
                raise ManifestValidationError("Canonical plan digest is revoked")
            if cleaned["operator_id"] in revocation_list.operator_ids:
                raise ManifestValidationError(f"Operator ID is revoked: {cleaned['operator_id']!r}")

        # 3. Backend allowlist check
        if approved_backends is not None and cleaned["backend"] not in approved_backends:
            raise ManifestValidationError(
                f"Backend {cleaned['backend']!r} is not in approved_backends allowlist"
            )

        # 4. Signature verification (constant-time hmac.compare_digest)
        if not isinstance(key_ring, Mapping) or cleaned["key_id"] not in key_ring:
            raise ManifestValidationError(f"Unknown signing key_id: {cleaned['key_id']!r}")
        expected_sig = compute_manifest_signature(cleaned, key_ring[cleaned["key_id"]])
        provided_sig = cleaned["signature_hmac_sha256"]
        if not hmac.compare_digest(expected_sig, provided_sig):
            raise ManifestValidationError("Manifest HMAC-SHA256 signature verification failed")

        # 5. Hash and contract binding consistency checks
        if expected_bindings is not None:
            if expected_bindings.canonical_plan_sha256 is not None and not hmac.compare_digest(
                cleaned["canonical_plan_sha256"], expected_bindings.canonical_plan_sha256
            ):
                raise ManifestValidationError("canonical_plan_sha256 binding mismatch")
            if expected_bindings.proof_receipt_sha256 is not None and not hmac.compare_digest(
                cleaned["proof_receipt_sha256"], expected_bindings.proof_receipt_sha256
            ):
                raise ManifestValidationError("proof_receipt_sha256 binding mismatch")
            if expected_bindings.artifact_sha256 is not None and not hmac.compare_digest(
                cleaned["artifact_sha256"], expected_bindings.artifact_sha256
            ):
                raise ManifestValidationError("artifact_sha256 binding mismatch")
            if expected_bindings.race_id is not None and cleaned["race_id"] != expected_bindings.race_id:
                raise ManifestValidationError("race_id binding mismatch")
            if (
                expected_bindings.spec_version is not None
                and cleaned["spec_version"] != expected_bindings.spec_version
            ):
                raise ManifestValidationError("spec_version binding mismatch")
            if expected_bindings.suite_id is not None and cleaned["suite_id"] != expected_bindings.suite_id:
                raise ManifestValidationError("suite_id binding mismatch")
            if (
                expected_bindings.precision is not None
                and cleaned["precision"] != expected_bindings.precision.lower()
            ):
                raise ManifestValidationError("precision binding mismatch")
            if (
                expected_bindings.shape_cases is not None
                and tuple(cleaned["shape_cases"]) != tuple(expected_bindings.shape_cases)
            ):
                raise ManifestValidationError("shape_cases binding mismatch")

        # 6. Frozen suite metadata check
        if verify_against_suite:
            if cleaned["race_id"] not in FROZEN_SUITES:
                raise ManifestValidationError(
                    f"Race {cleaned['race_id']!r} is not in frozen pilot suites"
                )
            suite = get_suite(cleaned["race_id"])
            if cleaned["spec_version"] != suite.spec_version:
                raise ManifestValidationError(
                    f"spec_version {cleaned['spec_version']} != suite {suite.spec_version}"
                )
            if cleaned["suite_id"] != suite.suite_id:
                raise ManifestValidationError(
                    f"suite_id {cleaned['suite_id']!r} != suite {suite.suite_id!r}"
                )
            if cleaned["precision"] != suite.precision:
                raise ManifestValidationError(
                    f"precision {cleaned['precision']!r} != suite {suite.precision!r}"
                )
            if set(cleaned["shape_cases"]) != set(suite.shape_case_ids):
                raise ManifestValidationError(
                    "shape_cases do not match complete frozen suite shape set"
                )

        # 7. Replay check (record ONLY after every check above succeeded)
        nonce = cleaned.get("nonce")
        if replay_registry is not None:
            if consume_replay:
                replay_registry.record(cleaned["job_id"], nonce)
            else:
                replay_registry.check_not_seen(cleaned["job_id"], nonce)

        return VerifiedManifest(
            job_id=cleaned["job_id"],
            race_id=cleaned["race_id"],
            spec_version=cleaned["spec_version"],
            canonical_plan_sha256=cleaned["canonical_plan_sha256"],
            proof_receipt_sha256=cleaned["proof_receipt_sha256"],
            artifact_sha256=cleaned["artifact_sha256"],
            compiler_version=cleaned["compiler_version"],
            backend=cleaned["backend"],
            suite_id=cleaned["suite_id"],
            shape_cases=tuple(cleaned["shape_cases"]),
            input_seed=cleaned["input_seed"],
            device_class=cleaned["device_class"],
            precision=cleaned["precision"],
            created_utc=cleaned["created_utc"],
            expires_utc=cleaned["expires_utc"],
            operator_id=cleaned["operator_id"],
            key_id=cleaned["key_id"],
            signature_hmac_sha256=cleaned["signature_hmac_sha256"],
            nonce=nonce,
        )
    except ManifestValidationError:
        raise
    except Exception as exc:
        raise ManifestValidationError(f"Manifest verification failed closed: {exc}") from exc
