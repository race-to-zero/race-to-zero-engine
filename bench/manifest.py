# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Signed GPU job manifest creation and strict fail-closed verification.

Federated asymmetric signing (recommended / required for federation):
Uses ``transparency/signing.py`` via OpenSSL 3 with zero custom cryptography
and zero shared secrets across operators:
- ``Ed25519``
- ``ML-DSA-65`` (NIST FIPS 204 post-quantum, requires OpenSSL >= 3.5)
- ``hybrid-ed25519-ml-dsa-65`` (both Ed25519 AND ML-DSA-65 must verify)

Deprecated legacy mode (``legacy_local_hmac``):
``compute_manifest_signature``, ``create_signed_manifest``, and
``verify_manifest`` remain strictly for backward-compatible offline local unit
tests. Shared-secret HMAC manifests are **unconditionally rejected** by
``verify_asymmetric_manifest`` and federated benchmarking (``bench/federation.py``).

Never embed or commit private keys anywhere in manifests or operator records.
A valid signature authenticates provenance only; it is NEVER proof of safe
execution. Participant GPUs must NEVER be attached as GitHub Actions
self-hosted runners.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
import hashlib
import hmac
import json
from pathlib import Path
import re
import threading
from typing import Any, Mapping, Sequence

from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    ALLOWED_KEY_ALGORITHMS,
    ALLOWED_SIGNATURE_ALGORITHMS,
    SigningError,
    assert_no_private_key_material,
    normalize_algorithm,
    resolve_signing_key,
    sign_bytes,
    supports_ml_dsa_65,
    verify_signature,
)

from .suites import FROZEN_SUITES, get_suite

DOMAIN_SEPARATOR = b"race-to-zero-bench-manifest-v1\n"
ASYMMETRIC_DOMAIN_SEPARATOR = b"race-to-zero-bench-manifest-asym-v1\n"
LEGACY_LOCAL_HMAC_SCHEME = "legacy_local_hmac"
FORBIDDEN_FEDERATED_SCHEMES: frozenset[str] = frozenset(
    {"hmac", "hmac-sha256", "hmac_sha256", "legacy_local_hmac", "shared_secret", "none"}
)

MIN_HMAC_KEY_BYTES = 16
MAX_MANIFEST_BYTES = 32_768
MAX_ASYMMETRIC_MANIFEST_BYTES = 65_536
MAX_JSON_DEPTH = 4
MAX_ASYMMETRIC_JSON_DEPTH = 6
DEFAULT_MAX_CLOCK_SKEW_SECONDS = 60
DEFAULT_MAX_TTL_SECONDS = 86_400

_COMMON_MANIFEST_FIELDS: frozenset[str] = frozenset(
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
    }
)

REQUIRED_MANIFEST_FIELDS: frozenset[str] = _COMMON_MANIFEST_FIELDS | {"signature_hmac_sha256"}
OPTIONAL_MANIFEST_FIELDS: frozenset[str] = frozenset({"nonce"})
ALLOWED_MANIFEST_FIELDS: frozenset[str] = REQUIRED_MANIFEST_FIELDS | OPTIONAL_MANIFEST_FIELDS

REQUIRED_ASYMMETRIC_MANIFEST_FIELDS: frozenset[str] = _COMMON_MANIFEST_FIELDS | {
    "signature_scheme",
    "signature",
}
ALLOWED_ASYMMETRIC_MANIFEST_FIELDS: frozenset[str] = (
    REQUIRED_ASYMMETRIC_MANIFEST_FIELDS | OPTIONAL_MANIFEST_FIELDS
)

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
_SAFE_FED_IDENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:@+-]{0,127}$")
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
    """Validated immutable manifest returned by deprecated ``legacy_local_hmac`` verifier."""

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
    signature_scheme: str = LEGACY_LOCAL_HMAC_SCHEME


@dataclass(frozen=True)
class VerifiedAsymmetricManifest:
    """Validated immutable manifest verified under an asymmetric public-key scheme."""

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
    signature_scheme: str
    signature_payload_sha256: str
    pq_key_id: str | None = None
    nonce: str | None = None


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def assert_no_private_keys_recursive(obj: Any, source: str = "<manifest>") -> None:
    """Recursively reject any PEM/text private key markers anywhere in a payload."""
    try:
        if isinstance(obj, str):
            assert_no_private_key_material(obj, source)
        elif isinstance(obj, Mapping):
            for k, v in obj.items():
                assert_no_private_keys_recursive(k, f"{source}.<key>")
                assert_no_private_keys_recursive(v, f"{source}.{k}")
        elif isinstance(obj, (list, tuple)):
            for idx, item in enumerate(obj):
                assert_no_private_keys_recursive(item, f"{source}[{idx}]")
    except SigningError as exc:
        raise ManifestValidationError(str(exc)) from exc


def _check_sha256_hex(field_name: str, value: Any) -> str:
    if not isinstance(value, str) or not _HEX64_RE.match(value):
        raise ManifestValidationError(
            f"Field {field_name!r} must be a 64-character lowercase hex SHA-256 digest"
        )
    return value


def _check_safe_ident(field_name: str, value: Any, *, allow_at: bool = False) -> str:
    pattern = _SAFE_FED_IDENT_RE if allow_at else _SAFE_IDENT_RE
    if not isinstance(value, str) or not pattern.match(value):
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


def _canonical_payload_bytes(
    manifest: Mapping[str, Any],
    *,
    domain: bytes = DOMAIN_SEPARATOR,
    exclude_keys: frozenset[str] = frozenset({"signature_hmac_sha256"}),
) -> bytes:
    unsigned = {k: v for k, v in manifest.items() if k not in exclude_keys}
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
    return domain + body


def compute_manifest_signature(manifest: Mapping[str, Any], key: bytes) -> str:
    """DEPRECATED (``legacy_local_hmac``): local unit-test HMAC-SHA256 only."""
    key_bytes = _validate_hmac_key(key)
    digest = hmac.new(key_bytes, _canonical_payload_bytes(manifest), hashlib.sha256)
    return digest.hexdigest()


def _check_json_depth(value: Any, depth: int = 1, max_depth: int = MAX_JSON_DEPTH) -> None:
    if depth > max_depth:
        raise ManifestValidationError(f"JSON nesting depth exceeds limit {max_depth}")
    if isinstance(value, dict):
        for v in value.values():
            _check_json_depth(v, depth + 1, max_depth)
    elif isinstance(value, list):
        for item in value:
            _check_json_depth(item, depth + 1, max_depth)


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
    max_depth: int = MAX_JSON_DEPTH,
) -> dict[str, Any]:
    """Safely parse raw manifest JSON with byte, depth, duplicate-key, NaN, and private-key guards."""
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
        assert_no_private_keys_recursive(text, "manifest_json")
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
    _check_json_depth(parsed, max_depth=max_depth)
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


def _validate_common_fields(manifest: Mapping[str, Any], *, allow_at_ids: bool = False) -> dict[str, Any]:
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

    cleaned["operator_id"] = _check_safe_ident(
        "operator_id", manifest["operator_id"], allow_at=allow_at_ids
    )
    cleaned["key_id"] = _check_safe_ident("key_id", manifest["key_id"], allow_at=allow_at_ids)

    if "nonce" in manifest:
        cleaned["nonce"] = _check_safe_ident("nonce", manifest["nonce"])

    return cleaned


def _validate_manifest_schema(manifest: Mapping[str, Any]) -> dict[str, Any]:
    if not isinstance(manifest, Mapping):
        raise ManifestValidationError("Manifest must be a mapping")
    assert_no_private_keys_recursive(manifest, "manifest")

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

    cleaned = _validate_common_fields(manifest, allow_at_ids=False)
    cleaned["signature_hmac_sha256"] = _check_sha256_hex(
        "signature_hmac_sha256", manifest["signature_hmac_sha256"]
    )
    return cleaned


def _validate_runtime_policies(
    cleaned: Mapping[str, Any],
    *,
    now_utc: datetime | str | None,
    revocation_list: RevocationList | None,
    expected_bindings: ExpectedBindings | None,
    approved_backends: frozenset[str] | set[str] | None,
    max_clock_skew_seconds: int,
    max_ttl_seconds: int,
    max_age_seconds: int | None,
    verify_against_suite: bool,
) -> None:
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

    if approved_backends is not None and cleaned["backend"] not in approved_backends:
        raise ManifestValidationError(
            f"Backend {cleaned['backend']!r} is not in approved_backends allowlist"
        )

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


def create_asymmetric_manifest(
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
    private_key_path: Path,
    algorithm: str = ALG_HYBRID,
    pq_private_key_path: Path | None = None,
    pq_key_id: str | None = None,
    nonce: str | None = None,
) -> dict[str, Any]:
    """Create and sign a federated manifest using OpenSSL 3 asymmetric signatures.

    Supports ``Ed25519``, NIST FIPS 204 ``ML-DSA-65``, and
    ``hybrid-ed25519-ml-dsa-65`` (recommended default). Zero shared secrets.
    """
    try:
        alg = normalize_algorithm(algorithm)
    except SigningError as exc:
        raise ManifestValidationError(str(exc)) from exc

    unsigned: dict[str, Any] = {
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
        "signature_scheme": alg,
    }
    if nonce is not None:
        unsigned["nonce"] = nonce

    assert_no_private_keys_recursive(unsigned, "manifest")
    cleaned = _validate_common_fields(unsigned, allow_at_ids=True)
    cleaned["signature_scheme"] = alg

    payload = _canonical_payload_bytes(
        cleaned,
        domain=ASYMMETRIC_DOMAIN_SEPARATOR,
        exclude_keys=frozenset({"signature"}),
    )
    payload_sha256 = hashlib.sha256(payload).hexdigest()

    try:
        if alg == ALG_HYBRID:
            if pq_private_key_path is None or pq_key_id is None:
                raise ManifestValidationError(
                    "hybrid-ed25519-ml-dsa-65 requires pq_private_key_path and pq_key_id"
                )
            safe_pq_key_id = _check_safe_ident("pq_key_id", pq_key_id, allow_at=True)
            ed_sig = sign_bytes(payload, Path(private_key_path), algorithm=ALG_ED25519)
            pq_sig = sign_bytes(payload, Path(pq_private_key_path), algorithm=ALG_ML_DSA_65)
            cleaned["signature"] = {
                "algorithm": ALG_HYBRID,
                "payload_sha256": payload_sha256,
                "signatures": [
                    {
                        "algorithm": ALG_ED25519,
                        "key_id": cleaned["key_id"],
                        "sig_b64": base64.b64encode(ed_sig).decode("ascii"),
                    },
                    {
                        "algorithm": ALG_ML_DSA_65,
                        "key_id": safe_pq_key_id,
                        "sig_b64": base64.b64encode(pq_sig).decode("ascii"),
                    },
                ],
            }
        else:
            sig = sign_bytes(payload, Path(private_key_path), algorithm=alg)
            cleaned["signature"] = {
                "algorithm": alg,
                "key_id": cleaned["key_id"],
                "payload_sha256": payload_sha256,
                "sig_b64": base64.b64encode(sig).decode("ascii"),
            }
    except SigningError as exc:
        raise ManifestValidationError(f"Asymmetric manifest signing failed: {exc}") from exc

    return cleaned


def _verify_one_asym_entry(
    payload: bytes,
    alg: str,
    key_id: Any,
    sig_b64: Any,
    trusted_keyring: dict[str, Any],
    required_role: str,
    revocation_list: RevocationList | None,
) -> None:
    if not isinstance(key_id, str) or not key_id:
        raise ManifestValidationError("Asymmetric signature entry missing key_id")
    if revocation_list is not None and key_id in revocation_list.key_ids:
        raise ManifestValidationError(f"Signing key_id is revoked: {key_id!r}")
    if not isinstance(sig_b64, str):
        raise ManifestValidationError("Asymmetric signature entry missing sig_b64")
    if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
        raise ManifestValidationError("OpenSSL >= 3.5 required to verify ML-DSA-65")

    try:
        key_entry = resolve_signing_key(trusted_keyring, key_id, required_role)
        key_alg = normalize_algorithm(key_entry["algorithm"])
    except SigningError as exc:
        raise ManifestValidationError(str(exc)) from exc

    if key_alg != alg:
        raise ManifestValidationError(
            f"Key {key_id!r} algorithm {key_alg!r} does not match signature algorithm {alg!r}"
        )

    try:
        sig_bytes = base64.b64decode(sig_b64.encode("ascii"), validate=True)
    except Exception as exc:
        raise ManifestValidationError(f"Invalid base64 signature for key {key_id!r}") from exc

    try:
        valid = verify_signature(payload, sig_bytes, key_entry["public_key_pem"], algorithm=alg)
    except SigningError as exc:
        raise ManifestValidationError(str(exc)) from exc
    if not valid:
        raise ManifestValidationError(
            f"{alg} signature verification failed for key {key_id!r}"
        )


def verify_asymmetric_manifest(
    manifest: Mapping[str, Any] | str | bytes,
    *,
    trusted_keyring: Mapping[str, Any],
    require_federated_scheme: bool = True,
    required_role: str = "benchmark_operator",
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
) -> VerifiedAsymmetricManifest:
    """Strictly verify a federated asymmetric manifest (Ed25519 / ML-DSA-65 / hybrid).

    Unconditionally rejects shared-secret HMAC manifests and any embedded
    private key material. Fails closed on ANY error.
    """
    try:
        raw_obj = (
            parse_manifest_json(
                manifest,
                max_bytes=MAX_ASYMMETRIC_MANIFEST_BYTES,
                max_depth=MAX_ASYMMETRIC_JSON_DEPTH,
            )
            if isinstance(manifest, (str, bytes, bytearray))
            else manifest
        )
        if not isinstance(raw_obj, Mapping):
            raise ManifestValidationError("Manifest must be a mapping")
        assert_no_private_keys_recursive(raw_obj, "manifest")
        if not isinstance(trusted_keyring, Mapping):
            raise ManifestValidationError("trusted_keyring must be a public keyring mapping")
        assert_no_private_keys_recursive(trusted_keyring, "trusted_keyring")

        # Unconditionally reject legacy shared-secret HMAC manifests!
        if "signature_hmac_sha256" in raw_obj:
            raise ManifestValidationError(
                "Shared-secret HMAC manifests (signature_hmac_sha256) are unconditionally "
                "rejected by asymmetric/federated verification"
            )
        raw_scheme = raw_obj.get("signature_scheme")
        if isinstance(raw_scheme, str) and raw_scheme.lower() in FORBIDDEN_FEDERATED_SCHEMES:
            raise ManifestValidationError(
                f"Shared-secret/legacy scheme {raw_scheme!r} is unconditionally rejected "
                "in federated verification"
            )

        keys = set(raw_obj.keys())
        forbidden_present = sorted(keys & FORBIDDEN_EXECUTION_FIELDS)
        if forbidden_present:
            raise ManifestValidationError(
                f"Forbidden hook/binary/shell field(s) rejected: {forbidden_present}"
            )
        missing = sorted(REQUIRED_ASYMMETRIC_MANIFEST_FIELDS - keys)
        if missing:
            raise ManifestValidationError(f"Manifest missing required field(s): {missing}")
        unknown = sorted(keys - ALLOWED_ASYMMETRIC_MANIFEST_FIELDS)
        if unknown:
            raise ManifestValidationError(f"Manifest contains unknown field(s): {unknown}")

        try:
            alg = normalize_algorithm(raw_scheme)
        except SigningError as exc:
            raise ManifestValidationError(str(exc)) from exc
        if require_federated_scheme and alg not in ALLOWED_SIGNATURE_ALGORITHMS:
            raise ManifestValidationError(f"Unsupported federated scheme: {alg!r}")

        cleaned = _validate_common_fields(raw_obj, allow_at_ids=True)
        if raw_obj["precision"] != cleaned["precision"]:
            raise ManifestValidationError("Field 'precision' must be lowercase canonical form")
        cleaned["signature_scheme"] = alg

        _validate_runtime_policies(
            cleaned,
            now_utc=now_utc,
            revocation_list=revocation_list,
            expected_bindings=expected_bindings,
            approved_backends=approved_backends,
            max_clock_skew_seconds=max_clock_skew_seconds,
            max_ttl_seconds=max_ttl_seconds,
            max_age_seconds=max_age_seconds,
            verify_against_suite=verify_against_suite,
        )

        sig_block = raw_obj["signature"]
        if not isinstance(sig_block, Mapping):
            raise ManifestValidationError("Field 'signature' must be an object")
        try:
            sig_alg = normalize_algorithm(sig_block.get("algorithm"))
        except SigningError as exc:
            raise ManifestValidationError(str(exc)) from exc
        if sig_alg != alg:
            raise ManifestValidationError(
                f"signature.algorithm {sig_alg!r} does not match signature_scheme {alg!r}"
            )

        payload = _canonical_payload_bytes(
            cleaned,
            domain=ASYMMETRIC_DOMAIN_SEPARATOR,
            exclude_keys=frozenset({"signature"}),
        )
        computed_digest = hashlib.sha256(payload).hexdigest()
        declared_digest = sig_block.get("payload_sha256")
        if not isinstance(declared_digest, str) or not hmac.compare_digest(
            computed_digest, declared_digest
        ):
            raise ManifestValidationError("signature.payload_sha256 does not match manifest body")

        pq_key_id: str | None = None
        keyring_dict = dict(trusted_keyring)
        if alg == ALG_HYBRID:
            entries = sig_block.get("signatures")
            if not isinstance(entries, list) or len(entries) != 2:
                raise ManifestValidationError(
                    "Hybrid signature block must contain exactly 2 signatures (Ed25519 + ML-DSA-65)"
                )
            seen_algs: set[str] = set()
            signer_key_ids: set[str] = set()
            for entry in entries:
                if not isinstance(entry, Mapping):
                    raise ManifestValidationError("Hybrid signature entry must be an object")
                try:
                    e_alg = normalize_algorithm(entry.get("algorithm"))
                except SigningError as exc:
                    raise ManifestValidationError(str(exc)) from exc
                if e_alg not in ALLOWED_KEY_ALGORITHMS or e_alg in seen_algs:
                    raise ManifestValidationError(
                        "Hybrid signature must contain exactly one Ed25519 and one ML-DSA-65 entry"
                    )
                seen_algs.add(e_alg)
                _verify_one_asym_entry(
                    payload,
                    e_alg,
                    entry.get("key_id"),
                    entry.get("sig_b64"),
                    keyring_dict,
                    required_role,
                    revocation_list,
                )
                signer_key_ids.add(entry["key_id"])
                if e_alg == ALG_ML_DSA_65:
                    pq_key_id = entry["key_id"]
            if seen_algs != ALLOWED_KEY_ALGORITHMS:
                raise ManifestValidationError(
                    "Hybrid signature must include both Ed25519 and ML-DSA-65"
                )
            if cleaned["key_id"] not in signer_key_ids:
                raise ManifestValidationError(
                    "Manifest key_id does not match verified hybrid signer keys"
                )
        else:
            if sig_block.get("key_id") != cleaned["key_id"]:
                raise ManifestValidationError(
                    "signature.key_id does not match manifest key_id"
                )
            _verify_one_asym_entry(
                payload,
                alg,
                sig_block.get("key_id"),
                sig_block.get("sig_b64"),
                keyring_dict,
                required_role,
                revocation_list,
            )

        nonce = cleaned.get("nonce")
        if replay_registry is not None:
            if consume_replay:
                replay_registry.record(cleaned["job_id"], nonce)
            else:
                replay_registry.check_not_seen(cleaned["job_id"], nonce)

        return VerifiedAsymmetricManifest(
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
            signature_scheme=alg,
            signature_payload_sha256=computed_digest,
            pq_key_id=pq_key_id,
            nonce=nonce,
        )
    except ManifestValidationError:
        raise
    except Exception as exc:
        raise ManifestValidationError(f"Asymmetric manifest verification failed closed: {exc}") from exc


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
    """DEPRECATED (``legacy_local_hmac``): create an HMAC-SHA256 manifest for local tests only."""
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
    """DEPRECATED (``legacy_local_hmac``): strictly verify a local-test HMAC-SHA256 manifest."""
    try:
        raw_obj = parse_manifest_json(manifest) if isinstance(manifest, (str, bytes, bytearray)) else manifest
        cleaned = _validate_manifest_schema(raw_obj)

        if raw_obj["precision"] != cleaned["precision"]:
            raise ManifestValidationError("Field 'precision' must be lowercase canonical form")

        _validate_runtime_policies(
            cleaned,
            now_utc=now_utc,
            revocation_list=revocation_list,
            expected_bindings=expected_bindings,
            approved_backends=approved_backends,
            max_clock_skew_seconds=max_clock_skew_seconds,
            max_ttl_seconds=max_ttl_seconds,
            max_age_seconds=max_age_seconds,
            verify_against_suite=verify_against_suite,
        )

        if not isinstance(key_ring, Mapping) or cleaned["key_id"] not in key_ring:
            raise ManifestValidationError(f"Unknown signing key_id: {cleaned['key_id']!r}")
        expected_sig = compute_manifest_signature(cleaned, key_ring[cleaned["key_id"]])
        provided_sig = cleaned["signature_hmac_sha256"]
        if not hmac.compare_digest(expected_sig, provided_sig):
            raise ManifestValidationError("Manifest HMAC-SHA256 signature verification failed")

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
            signature_scheme=LEGACY_LOCAL_HMAC_SCHEME,
        )
    except ManifestValidationError:
        raise
    except Exception as exc:
        raise ManifestValidationError(f"Manifest verification failed closed: {exc}") from exc
