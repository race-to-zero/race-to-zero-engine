# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Race to Zero contributors
"""Federated GPU benchmarking coordination, operator registry, and signed receipts.

Security & governance invariants:
- **Zero shared secrets across operators:** uses ``transparency/signing.py``
  asymmetric public-key signatures (``Ed25519``, NIST FIPS 204 ``ML-DSA-65``,
  and ``hybrid-ed25519-ml-dsa-65``). Shared-secret HMAC manifests/receipts are
  unconditionally rejected.
- **No public self-hosted runners:** participant GPUs must NEVER be attached as
  GitHub Actions self-hosted runners. Public GPU dispatch remains disabled
  (``DEFAULT_DISPATCH_ENABLED = False``).
- **Integrity disclaimer:** Every receipt, replication report, and device
  leaderboard embeds the verbatim disclaimer:
  ``"An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred."``
- **Zero records from GPU timing:** GPU timings never award computational work
  records, even after independent replication.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import random
import re
from typing import Any, Mapping, Sequence

from transparency import BENCHMARK_INTEGRITY_DISCLAIMER
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    ALLOWED_KEY_ALGORITHMS,
    ALLOWED_SIGNATURE_ALGORITHMS,
    KEYRING_SCHEMA_VERSION,
    SigningError,
    assert_no_private_key_material,
    normalize_algorithm,
    sign_bytes,
    supports_ml_dsa_65,
    verify_signature,
)

from .controller import DEFAULT_DISPATCH_ENABLED
from .manifest import FORBIDDEN_FEDERATED_SCHEMES, assert_no_private_keys_recursive

OPERATOR_SCHEMA_VERSION = "rtz-federated-operator-v1"
FEDERATED_RECEIPT_VERSION = "rtz-federated-benchmark-receipt-v1"
FEDERATED_PROTOCOL_VERSION = "rtz-fed-bench-v1"
DEFAULT_REPLICATION_REL_TOL = 0.05

EVIDENCE_LEVEL_T0 = "T0"
EVIDENCE_LEVEL_T1 = "T1"
EVIDENCE_LEVEL_T2 = "T2"
EVIDENCE_LEVEL_T3 = "T3"
EVIDENCE_LEVEL_LABELS: Mapping[str, str] = {
    EVIDENCE_LEVEL_T0: "GPU_PENDING",
    EVIDENCE_LEVEL_T1: "PROVISIONAL",
    EVIDENCE_LEVEL_T2: "REPRODUCED",
    EVIDENCE_LEVEL_T3: "STRONGLY_REPRODUCED",
}
REQUIRED_HARDWARE_MATCH_FIELDS: tuple[str, ...] = (
    "gpu_model",
    "arch",
    "driver",
    "runtime",
    "compiler",
    "backend",
    "precision",
    "shape",
    "layout",
    "memory_config",
    "power_clock_policy",
    "protocol_version",
)
VALID_COMPILATION_MODES: frozenset[str] = frozenset(
    {"identical_executable_replay", "independent_recompilation_from_sbean"}
)
_AFFIL_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,63}$")

_RECEIPT_DOMAIN = b"rtz-federated-receipt-v1\n"
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_GITHUB_LOGIN_RE = re.compile(
    r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?(?:\[bot\])?$"
)
_KEY_ID_RE = re.compile(r"^[A-Za-z0-9._:@-]{1,64}$")
_RACE_ID_RE = re.compile(r"^(?:[A-Z][0-9]{2}|CL[0-9]{2})$")
_ISO_UTC_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?(?:Z|\+00:00)$"
)
_VALID_KEY_STATUSES: frozenset[str] = frozenset({"active", "rotated", "revoked"})
_VALID_AVAILABILITY: frozenset[str] = frozenset({"online_opt_in", "paused", "offline"})
_PUBLIC_KEY_HEADER = "-----BEGIN PUBLIC KEY-----"
_PUBLIC_KEY_FOOTER = "-----END PUBLIC KEY-----"


class FederationError(ValueError):
    """Raised when federated operator, receipt, or replication verification fails closed."""


class FederationStopError(FederationError):
    """Raised when an operator's independent local emergency stop flag is active."""


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_finite_positive(value: Any) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(value)
        and value > 0.0
    )


def _is_finite_nonneg(value: Any) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(value)
        and value >= 0.0
    )


def _check_hex64(value: Any, name: str) -> str:
    if not isinstance(value, str) or not _HEX64_RE.match(value):
        raise FederationError(f"{name} must be a 64-character lowercase hex SHA-256 digest")
    return value


def _parse_utc(value: Any, name: str) -> datetime:
    if not isinstance(value, str) or not _ISO_UTC_RE.match(value):
        raise FederationError(f"{name} must be an ISO-8601 UTC timestamp ending in Z or +00:00")
    norm = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        dt = datetime.fromisoformat(norm)
    except ValueError as exc:
        raise FederationError(f"Invalid UTC timestamp for {name}: {value!r}") from exc
    if dt.tzinfo is None or dt.utcoffset() != timedelta(0):
        raise FederationError(f"{name} must be UTC")
    return dt.astimezone(timezone.utc)


def _canonical_json_bytes(obj: Mapping[str, Any]) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def _normalize_public_key_pem(raw_value: Any, source: str) -> str:
    if not isinstance(raw_value, str) or not raw_value.strip():
        raise FederationError(f"Public key in {source} must be a non-empty PEM or base64 string")
    try:
        assert_no_private_key_material(raw_value, source)
    except SigningError as exc:
        raise FederationError(str(exc)) from exc

    if _PUBLIC_KEY_HEADER in raw_value and _PUBLIC_KEY_FOOTER in raw_value:
        return raw_value

    try:
        decoded = base64.b64decode(raw_value.encode("ascii"), validate=True).decode("utf-8")
    except Exception as exc:
        raise FederationError(
            f"Public key in {source} is neither a valid PEM PUBLIC KEY block nor valid base64 PEM"
        ) from exc
    try:
        assert_no_private_key_material(decoded, f"{source} (base64-decoded)")
    except SigningError as exc:
        raise FederationError(str(exc)) from exc
    if _PUBLIC_KEY_HEADER not in decoded or _PUBLIC_KEY_FOOTER not in decoded:
        raise FederationError(f"Decoded public key in {source} missing PUBLIC KEY PEM boundaries")
    return decoded


def _percentile(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        raise FederationError("Cannot compute percentile of empty sample list")
    if n == 1:
        return float(sorted_vals[0])
    pos = q * (n - 1)
    lo = math.floor(pos)
    hi = math.ceil(pos)
    if lo == hi:
        return float(sorted_vals[lo])
    w = pos - lo
    return float(sorted_vals[lo] * (1.0 - w) + sorted_vals[hi] * w)


def compute_sample_stats(baseline_ms: Sequence[float], candidate_ms: Sequence[float]) -> dict[str, Any]:
    """Compute paired median speedup and IQR dispersion from raw positive millisecond samples."""
    if not baseline_ms or len(baseline_ms) != len(candidate_ms):
        raise FederationError("baseline_ms and candidate_ms must be non-empty equal-length lists")
    ratios: list[float] = []
    for b, c in zip(baseline_ms, candidate_ms):
        if not _is_finite_positive(b) or not _is_finite_positive(c):
            raise FederationError("All raw timing samples must be finite positive numbers")
        ratios.append(float(b) / float(c))
    sorted_r = sorted(ratios)
    q1 = _percentile(sorted_r, 0.25)
    med = _percentile(sorted_r, 0.50)
    q3 = _percentile(sorted_r, 0.75)
    return {
        "n": len(ratios),
        "median_speedup": med,
        "q1_speedup": q1,
        "q3_speedup": q3,
        "iqr_speedup": q3 - q1,
        "min_speedup": sorted_r[0],
        "max_speedup": sorted_r[-1],
    }


class LocalEmergencyStop:
    """Independent host-local file-based stop flag (NEVER remote-overridable).

    Only the physical/local host operator may remove the stop file after
    verifying safety. There is intentionally no remote clear or network hook.
    """

    def __init__(self, stop_file: str | Path) -> None:
        self.stop_file = Path(stop_file)

    def is_stopped(self) -> bool:
        try:
            return self.stop_file.exists()
        except OSError:
            # Fail closed if stop flag state cannot be inspected.
            return True

    def trigger(self, reason: str = "operator_local_stop") -> None:
        self.stop_file.parent.mkdir(parents=True, exist_ok=True)
        ts = datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
        fd = os.open(str(self.stop_file), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(f"STOP {ts} {reason}\n")
            fh.flush()

    def assert_running(self) -> None:
        if self.is_stopped():
            raise FederationStopError(
                f"Local emergency stop active at {self.stop_file}; refusing job/receipt processing"
            )


@dataclass(frozen=True)
class OperatorPublicKey:
    """Single public verification key owned by a federated operator."""

    key_id: str
    scheme: str
    public_key_pem: str
    status: str
    revoked_utc: str | None = None


@dataclass(frozen=True)
class OperatorRecord:
    """Validated public operator identity, keys, capabilities, and local policy."""

    operator_id: str
    github_login: str
    github_user_id: int
    public_keys: tuple[OperatorPublicKey, ...]
    hardware_capabilities: tuple[dict[str, Any], ...]
    local_acceptance_policy: dict[str, Any]
    availability: str
    protocol_version: str
    isolation_attestation_summary: dict[str, Any]
    revoked_utc: str | None = None
    organisation_id: str = ""
    affiliation_group: str = ""


class OperatorRegistry:
    """In-memory registry of federated benchmark operators and public keys only.

    Enforces schema invariants, rejects embedded private keys, preserves audit
    records across revocations, and exports ``rtz-keyring-v1`` public keyrings.
    Participant GPUs must NEVER be attached as GitHub Actions self-hosted runners.
    """

    def __init__(self) -> None:
        self._operators: dict[str, OperatorRecord] = {}
        self._github_user_ids: dict[int, str] = {}
        self._key_owner: dict[str, str] = {}
        self._revocation_audit: list[dict[str, Any]] = []

    @property
    def default_dispatch_enabled(self) -> bool:
        return DEFAULT_DISPATCH_ENABLED

    @property
    def revocation_audit(self) -> tuple[dict[str, Any], ...]:
        return tuple(self._revocation_audit)

    def register_production_operator(self, record: Mapping[str, Any]) -> OperatorRecord:
        """Register an active production GPU operator (fails closed while disabled by policy)."""
        return self.register(record, production_workload=True)

    def register(
        self,
        record: Mapping[str, Any],
        *,
        production_workload: bool = False,
    ) -> OperatorRecord:
        """Validate and register an operator record.

        Active production workload registration MUST pass ``production_workload=True``
        (or call ``register_production_operator``), which fails closed against
        ``security/capabilities.json``. ``production_workload=False`` is retained
        solely for isolated synthetic CPU dev-fixture and simulation tests.
        """
        if production_workload:
            from security.capabilities import assert_capability_enabled

            assert_capability_enabled("gpu_benchmarking", context="production")
        if not isinstance(record, Mapping):
            raise FederationError("Operator record must be a mapping")
        try:
            assert_no_private_keys_recursive(record, "operator_record")
        except ValueError as exc:
            raise FederationError(str(exc)) from exc

        if record.get("schema_version") != OPERATOR_SCHEMA_VERSION:
            raise FederationError(
                f"Unsupported operator schema_version {record.get('schema_version')!r}"
            )
        if record.get("protocol_version") != FEDERATED_PROTOCOL_VERSION:
            raise FederationError(
                f"Unsupported protocol_version {record.get('protocol_version')!r}"
            )

        op_meta = record.get("operator_id")
        if not isinstance(op_meta, Mapping):
            raise FederationError("operator_id must be {github_login, github_user_id}")
        login = op_meta.get("github_login")
        user_id = op_meta.get("github_user_id")
        if not isinstance(login, str) or not _GITHUB_LOGIN_RE.match(login):
            raise FederationError(f"Invalid github_login: {login!r}")
        if not _is_strict_int(user_id) or user_id < 1:
            raise FederationError(f"Invalid github_user_id: {user_id!r}")
        canonical_op_id = f"{login}:{user_id}"

        if canonical_op_id in self._operators:
            raise FederationError(f"Operator already registered: {canonical_op_id!r}")
        if user_id in self._github_user_ids:
            raise FederationError(
                f"GitHub numeric account ID {user_id} already registered under "
                f"{self._github_user_ids[user_id]!r}"
            )

        raw_keys = record.get("public_keys")
        if not isinstance(raw_keys, list) or not raw_keys:
            raise FederationError("public_keys must be a non-empty list")
        parsed_keys: list[OperatorPublicKey] = []
        local_key_ids: set[str] = set()
        for idx, k in enumerate(raw_keys):
            if not isinstance(k, Mapping):
                raise FederationError(f"public_keys[{idx}] must be an object")
            key_id = k.get("key_id")
            if not isinstance(key_id, str) or not _KEY_ID_RE.match(key_id):
                raise FederationError(f"Invalid public_keys[{idx}].key_id: {key_id!r}")
            if key_id in local_key_ids or key_id in self._key_owner:
                raise FederationError(f"Duplicate key_id across registry: {key_id!r}")
            local_key_ids.add(key_id)
            try:
                scheme = normalize_algorithm(k.get("scheme"))
            except SigningError as exc:
                raise FederationError(str(exc)) from exc
            if scheme not in ALLOWED_KEY_ALGORITHMS:
                raise FederationError(
                    f"public_keys[{idx}].scheme must be one of {sorted(ALLOWED_KEY_ALGORITHMS)}"
                )
            pem = _normalize_public_key_pem(
                k.get("public_key_pem_or_b64"), f"public_keys[{idx}]"
            )
            status = k.get("status")
            if status not in _VALID_KEY_STATUSES:
                raise FederationError(f"Invalid key status: {status!r}")
            revoked_utc = k.get("revoked_utc")
            if revoked_utc is not None:
                _parse_utc(revoked_utc, f"public_keys[{idx}].revoked_utc")
            parsed_keys.append(
                OperatorPublicKey(
                    key_id=key_id,
                    scheme=scheme,
                    public_key_pem=pem,
                    status=status,
                    revoked_utc=revoked_utc,
                )
            )

        caps = record.get("hardware_capabilities")
        if not isinstance(caps, list) or not caps:
            raise FederationError("hardware_capabilities must be a non-empty list")
        clean_caps: list[dict[str, Any]] = []
        for idx, c in enumerate(caps):
            if not isinstance(c, Mapping):
                raise FederationError(f"hardware_capabilities[{idx}] must be an object")
            if not isinstance(c.get("device_class"), str) or not c["device_class"].strip():
                raise FederationError(f"hardware_capabilities[{idx}].device_class required")
            if not isinstance(c.get("arch"), str) or not c["arch"].strip():
                raise FederationError(f"hardware_capabilities[{idx}].arch required")
            if not _is_finite_positive(c.get("memory_gb")):
                raise FederationError(f"hardware_capabilities[{idx}].memory_gb must be > 0")
            precs = c.get("supported_precisions")
            if not isinstance(precs, list) or not precs or not all(isinstance(p, str) for p in precs):
                raise FederationError(
                    f"hardware_capabilities[{idx}].supported_precisions must be non-empty string list"
                )
            clean_caps.append(
                {
                    "device_class": c["device_class"],
                    "arch": c["arch"],
                    "memory_gb": float(c["memory_gb"]),
                    "supported_precisions": sorted({p.lower() for p in precs}),
                }
            )

        policy = record.get("local_acceptance_policy")
        if not isinstance(policy, Mapping):
            raise FederationError("local_acceptance_policy must be an object")
        allowed_races = policy.get("allowed_races")
        if (
            not isinstance(allowed_races, list)
            or not allowed_races
            or not all(isinstance(r, str) and _RACE_ID_RE.match(r) for r in allowed_races)
        ):
            raise FederationError("local_acceptance_policy.allowed_races invalid")
        max_job_s = policy.get("max_job_seconds")
        max_jobs_day = policy.get("max_jobs_per_day")
        max_spend = policy.get("max_spend_usd")
        if not _is_strict_int(max_job_s) or not (1 <= max_job_s <= 3600):
            raise FederationError("local_acceptance_policy.max_job_seconds must be int in [1, 3600]")
        if not _is_strict_int(max_jobs_day) or not (1 <= max_jobs_day <= 200):
            raise FederationError("local_acceptance_policy.max_jobs_per_day must be int in [1, 200]")
        if isinstance(max_spend, bool) or max_spend != 0:
            raise FederationError("local_acceptance_policy.max_spend_usd must be 0")

        availability = record.get("availability")
        if availability not in _VALID_AVAILABILITY:
            raise FederationError(f"Invalid availability: {availability!r}")

        iso = record.get("isolation_attestation_summary")
        if not isinstance(iso, Mapping):
            raise FederationError("isolation_attestation_summary must be an object")
        if iso.get("self_hosted_github_runner") is not False:
            raise FederationError(
                "Participant GPUs must NEVER be attached as GitHub Actions self-hosted runners"
            )
        for req_true in (
            "dedicated_host",
            "network_disabled",
            "secrets_absent",
            "personal_mounts_absent",
            "local_emergency_stop_configured",
        ):
            if iso.get(req_true) is not True:
                raise FederationError(f"isolation_attestation_summary.{req_true} must be True")

        op_revoked = record.get("revoked_utc")
        if op_revoked is not None:
            _parse_utc(op_revoked, "revoked_utc")

        raw_org = record.get("organisation_id")
        if raw_org is None:
            org_id = f"independent:{user_id}"
        elif isinstance(raw_org, str) and _AFFIL_ID_RE.match(raw_org):
            org_id = raw_org
        else:
            raise FederationError(f"Invalid organisation_id: {raw_org!r}")

        raw_affil = record.get("affiliation_group")
        if raw_affil is None:
            affil_group = org_id
        elif isinstance(raw_affil, str) and _AFFIL_ID_RE.match(raw_affil):
            affil_group = raw_affil
        else:
            raise FederationError(f"Invalid affiliation_group: {raw_affil!r}")

        op_obj = OperatorRecord(
            operator_id=canonical_op_id,
            github_login=login,
            github_user_id=user_id,
            public_keys=tuple(parsed_keys),
            hardware_capabilities=tuple(clean_caps),
            local_acceptance_policy={
                "allowed_races": sorted(set(allowed_races)),
                "max_job_seconds": max_job_s,
                "max_jobs_per_day": max_jobs_day,
                "max_spend_usd": 0,
            },
            availability=availability,
            protocol_version=FEDERATED_PROTOCOL_VERSION,
            isolation_attestation_summary=dict(iso),
            revoked_utc=op_revoked,
            organisation_id=org_id,
            affiliation_group=affil_group,
        )
        self._operators[canonical_op_id] = op_obj
        self._github_user_ids[user_id] = canonical_op_id
        for pk in parsed_keys:
            self._key_owner[pk.key_id] = canonical_op_id
        return op_obj

    def get_operator(self, operator_id: str) -> OperatorRecord:
        if operator_id not in self._operators:
            raise FederationError(f"Unknown operator_id: {operator_id!r}")
        return self._operators[operator_id]

    def is_operator_revoked(self, operator_id: str) -> bool:
        return self.get_operator(operator_id).revoked_utc is not None

    def revoke_operator(self, operator_id: str, revoked_utc: str, reason: str = "") -> None:
        _parse_utc(revoked_utc, "revoked_utc")
        op = self.get_operator(operator_id)
        updated = OperatorRecord(
            operator_id=op.operator_id,
            github_login=op.github_login,
            github_user_id=op.github_user_id,
            public_keys=op.public_keys,
            hardware_capabilities=op.hardware_capabilities,
            local_acceptance_policy=op.local_acceptance_policy,
            availability="offline",
            protocol_version=op.protocol_version,
            isolation_attestation_summary=op.isolation_attestation_summary,
            revoked_utc=revoked_utc,
            organisation_id=op.organisation_id,
            affiliation_group=op.affiliation_group,
        )
        self._operators[operator_id] = updated
        self._revocation_audit.append(
            {
                "event": "operator_revoked",
                "operator_id": operator_id,
                "revoked_utc": revoked_utc,
                "reason": reason,
            }
        )

    def revoke_key(self, operator_id: str, key_id: str, revoked_utc: str, reason: str = "") -> None:
        _parse_utc(revoked_utc, "revoked_utc")
        op = self.get_operator(operator_id)
        found = False
        new_keys: list[OperatorPublicKey] = []
        for pk in op.public_keys:
            if pk.key_id == key_id:
                found = True
                new_keys.append(
                    OperatorPublicKey(
                        key_id=pk.key_id,
                        scheme=pk.scheme,
                        public_key_pem=pk.public_key_pem,
                        status="revoked",
                        revoked_utc=revoked_utc,
                    )
                )
            else:
                new_keys.append(pk)
        if not found:
            raise FederationError(f"Key {key_id!r} does not belong to operator {operator_id!r}")
        self._operators[operator_id] = OperatorRecord(
            operator_id=op.operator_id,
            github_login=op.github_login,
            github_user_id=op.github_user_id,
            public_keys=tuple(new_keys),
            hardware_capabilities=op.hardware_capabilities,
            local_acceptance_policy=op.local_acceptance_policy,
            availability=op.availability,
            protocol_version=op.protocol_version,
            isolation_attestation_summary=op.isolation_attestation_summary,
            revoked_utc=op.revoked_utc,
            organisation_id=op.organisation_id,
            affiliation_group=op.affiliation_group,
        )
        self._revocation_audit.append(
            {
                "event": "key_revoked",
                "operator_id": operator_id,
                "key_id": key_id,
                "revoked_utc": revoked_utc,
                "reason": reason,
            }
        )

    def resolve_active_operator_key(
        self,
        operator_id: str,
        key_id: str,
        expected_scheme: str,
    ) -> OperatorPublicKey:
        op = self.get_operator(operator_id)
        if op.revoked_utc is not None:
            raise FederationError(
                f"Operator {operator_id!r} is revoked (revoked_utc={op.revoked_utc})"
            )
        for pk in op.public_keys:
            if pk.key_id == key_id:
                if pk.status != "active" or pk.revoked_utc is not None:
                    raise FederationError(
                        f"Key {key_id!r} for operator {operator_id!r} is {pk.status} "
                        f"(revoked_utc={pk.revoked_utc})"
                    )
                if pk.scheme != expected_scheme:
                    raise FederationError(
                        f"Key {key_id!r} scheme {pk.scheme!r} != {expected_scheme!r}"
                    )
                return pk
        raise FederationError(f"Key {key_id!r} not owned by operator {operator_id!r}")

    def export_public_keyring(self, operator_id: str | None = None) -> dict[str, Any]:
        """Export an ``rtz-keyring-v1`` public keyring compatible with ``transparency/signing.py``."""
        ops = [self.get_operator(operator_id)] if operator_id is not None else list(self._operators.values())
        keys: list[dict[str, Any]] = []
        for op in ops:
            for pk in op.public_keys:
                active = (
                    op.revoked_utc is None
                    and pk.status == "active"
                    and pk.revoked_utc is None
                )
                keys.append(
                    {
                        "key_id": pk.key_id,
                        "algorithm": pk.scheme,
                        "roles": ["benchmark_operator"],
                        "public_key_pem": pk.public_key_pem,
                        "status": "active" if active else "revoked",
                        "revoked_at_utc": pk.revoked_utc or op.revoked_utc,
                    }
                )
        return {"schema_version": KEYRING_SCHEMA_VERSION, "keys": keys}

    def check_local_policy_accepts_job(
        self,
        operator_id: str,
        race_id: str,
        job_seconds: int,
        *,
        emergency_stop: LocalEmergencyStop | None = None,
    ) -> None:
        if emergency_stop is not None:
            emergency_stop.assert_running()
        op = self.get_operator(operator_id)
        if op.revoked_utc is not None:
            raise FederationError(f"Operator {operator_id!r} is revoked")
        if op.availability != "online_opt_in":
            raise FederationError(
                f"Operator {operator_id!r} availability is {op.availability!r}, not 'online_opt_in'"
            )
        if race_id not in op.local_acceptance_policy["allowed_races"]:
            raise FederationError(f"Race {race_id!r} not allowed by operator policy")
        if not _is_strict_int(job_seconds) or job_seconds <= 0 or job_seconds > op.local_acceptance_policy["max_job_seconds"]:
            raise FederationError(
                f"Requested job_seconds {job_seconds!r} exceeds operator policy ceiling"
            )


def _receipt_signing_bytes(receipt: Mapping[str, Any]) -> bytes:
    unsigned = {k: v for k, v in receipt.items() if k != "signature"}
    return _RECEIPT_DOMAIN + _canonical_json_bytes(unsigned)


def create_federated_receipt(
    *,
    receipt_id: str,
    race_id: str,
    candidate_sha256: str,
    spec_version: int,
    spec_sha256: str,
    verification_evidence_sha256: str,
    artifact_sha256: str,
    compiler_and_dependency_versions: Mapping[str, str],
    hardware_characteristics: Mapping[str, Any],
    precision: str,
    reference_impl_id: str,
    reference_impl_sha256: str,
    workload_definition: Mapping[str, Any],
    baseline_ms: Sequence[float],
    candidate_ms: Sequence[float],
    ci_low: float,
    ci_high: float,
    correctness_passed: bool,
    gradients_passed: bool,
    operator_id: str,
    created_utc: str,
    expires_utc: str,
    key_id: str,
    private_key_path: Path,
    signature_scheme: str = ALG_HYBRID,
    pq_private_key_path: Path | None = None,
    pq_key_id: str | None = None,
    work_cost_baseline: int | float | None = None,
    work_cost_candidate: int | float | None = None,
    proof_verified_reduction: bool = False,
) -> dict[str, Any]:
    """Build and asymmetrically sign a ``FederatedBenchmarkReceipt``."""
    try:
        alg = normalize_algorithm(signature_scheme)
    except SigningError as exc:
        raise FederationError(str(exc)) from exc

    stats = compute_sample_stats(baseline_ms, candidate_ms)
    if not _is_finite_positive(ci_low) or not _is_finite_positive(ci_high) or ci_low > ci_high:
        raise FederationError("ci_low and ci_high must be finite positive floats with ci_low <= ci_high")
    if type(correctness_passed) is not bool or type(gradients_passed) is not bool:
        raise FederationError("correctness_passed and gradients_passed must be strict booleans")
    if type(proof_verified_reduction) is not bool:
        raise FederationError("proof_verified_reduction must be a strict boolean")
    for wname, wval in (("work_cost_baseline", work_cost_baseline), ("work_cost_candidate", work_cost_candidate)):
        if wval is not None and (isinstance(wval, bool) or not isinstance(wval, (int, float)) or not math.isfinite(float(wval))):
            raise FederationError(f"{wname} must be a finite number or None")

    receipt: dict[str, Any] = {
        "receipt_version": FEDERATED_RECEIPT_VERSION,
        "protocol_version": FEDERATED_PROTOCOL_VERSION,
        "receipt_id": receipt_id,
        "race_id": race_id,
        "candidate_sha256": _check_hex64(candidate_sha256, "candidate_sha256"),
        "spec_version": spec_version,
        "spec_sha256": _check_hex64(spec_sha256, "spec_sha256"),
        "verification_evidence_sha256": _check_hex64(
            verification_evidence_sha256, "verification_evidence_sha256"
        ),
        "artifact_sha256": _check_hex64(artifact_sha256, "artifact_sha256"),
        "compiler_and_dependency_versions": dict(compiler_and_dependency_versions),
        "hardware_characteristics": dict(hardware_characteristics),
        "precision": precision.lower(),
        "reference_impl_id": reference_impl_id,
        "reference_impl_sha256": _check_hex64(reference_impl_sha256, "reference_impl_sha256"),
        "workload_definition": dict(workload_definition),
        "raw_measurement_samples_ms": {
            "baseline_ms": [float(x) for x in baseline_ms],
            "candidate_ms": [float(x) for x in candidate_ms],
        },
        "uncertainty": {
            "n": stats["n"],
            "median_speedup": stats["median_speedup"],
            "iqr_speedup": stats["iqr_speedup"],
            "ci_low": float(ci_low),
            "ci_high": float(ci_high),
        },
        "correctness_passed": correctness_passed,
        "gradients_passed": gradients_passed,
        "work_cost_baseline": work_cost_baseline,
        "work_cost_candidate": work_cost_candidate,
        "proof_verified_reduction": proof_verified_reduction,
        "operator_id": operator_id,
        "created_utc": created_utc,
        "expires_utc": expires_utc,
        "signature_scheme": alg,
        "key_id": key_id,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
    }
    try:
        assert_no_private_keys_recursive(receipt, "federated_receipt")
    except ValueError as exc:
        raise FederationError(str(exc)) from exc

    payload = _receipt_signing_bytes(receipt)
    payload_sha256 = hashlib.sha256(payload).hexdigest()

    try:
        if alg == ALG_HYBRID:
            if pq_private_key_path is None or pq_key_id is None:
                raise FederationError("Hybrid receipt signing requires pq_private_key_path and pq_key_id")
            ed_sig = sign_bytes(payload, Path(private_key_path), algorithm=ALG_ED25519)
            pq_sig = sign_bytes(payload, Path(pq_private_key_path), algorithm=ALG_ML_DSA_65)
            receipt["signature"] = {
                "algorithm": ALG_HYBRID,
                "payload_sha256": payload_sha256,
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
            sig = sign_bytes(payload, Path(private_key_path), algorithm=alg)
            receipt["signature"] = {
                "algorithm": alg,
                "key_id": key_id,
                "payload_sha256": payload_sha256,
                "sig_b64": base64.b64encode(sig).decode("ascii"),
            }
    except SigningError as exc:
        raise FederationError(f"Federated receipt signing failed: {exc}") from exc
    return receipt


_REQUIRED_RECEIPT_FIELDS: frozenset[str] = frozenset(
    {
        "receipt_version",
        "protocol_version",
        "receipt_id",
        "race_id",
        "candidate_sha256",
        "spec_version",
        "spec_sha256",
        "verification_evidence_sha256",
        "artifact_sha256",
        "compiler_and_dependency_versions",
        "hardware_characteristics",
        "precision",
        "reference_impl_id",
        "reference_impl_sha256",
        "workload_definition",
        "raw_measurement_samples_ms",
        "uncertainty",
        "correctness_passed",
        "gradients_passed",
        "work_cost_baseline",
        "work_cost_candidate",
        "proof_verified_reduction",
        "operator_id",
        "created_utc",
        "expires_utc",
        "signature_scheme",
        "key_id",
        "disclaimer",
        "signature",
    }
)


def verify_federated_receipt(
    receipt: Mapping[str, Any],
    registry: OperatorRegistry,
    *,
    emergency_stop: LocalEmergencyStop | None = None,
    now_utc: datetime | str | None = None,
    expected_spec_sha256: str | None = None,
    expected_candidate_sha256: str | None = None,
) -> dict[str, Any]:
    """Strictly verify a federated benchmark receipt against ``OperatorRegistry``.

    Rejects shared-secret HMAC schemes, private-key material, missing verbatim
    disclaimer, expired receipts, revoked operators/keys, cross-operator key
    spoofing, tampered raw samples vs summary stats, and invalid signatures.
    """
    if emergency_stop is not None:
        emergency_stop.assert_running()

    if not isinstance(receipt, Mapping):
        raise FederationError("Federated receipt must be a mapping")
    try:
        assert_no_private_keys_recursive(receipt, "federated_receipt")
    except ValueError as exc:
        raise FederationError(str(exc)) from exc

    if "signature_hmac_sha256" in receipt:
        raise FederationError("Shared-secret HMAC receipts are unconditionally rejected")
    raw_scheme = receipt.get("signature_scheme")
    if isinstance(raw_scheme, str) and raw_scheme.lower() in FORBIDDEN_FEDERATED_SCHEMES:
        raise FederationError(f"Forbidden shared-secret/legacy scheme: {raw_scheme!r}")

    missing = sorted(_REQUIRED_RECEIPT_FIELDS - set(receipt.keys()))
    if missing:
        raise FederationError(f"Federated receipt missing required field(s): {missing}")

    if receipt["receipt_version"] != FEDERATED_RECEIPT_VERSION:
        raise FederationError(f"Unsupported receipt_version: {receipt['receipt_version']!r}")
    if receipt["protocol_version"] != FEDERATED_PROTOCOL_VERSION:
        raise FederationError(f"Unsupported protocol_version: {receipt['protocol_version']!r}")
    if receipt["disclaimer"] != BENCHMARK_INTEGRITY_DISCLAIMER:
        raise FederationError("Federated receipt missing exact verbatim integrity disclaimer")

    for df in (
        "candidate_sha256",
        "spec_sha256",
        "verification_evidence_sha256",
        "artifact_sha256",
        "reference_impl_sha256",
    ):
        _check_hex64(receipt[df], df)

    if not _is_strict_int(receipt["spec_version"]) or receipt["spec_version"] < 1:
        raise FederationError("spec_version must be a positive integer")
    if not isinstance(receipt["compiler_and_dependency_versions"], Mapping) or not receipt["compiler_and_dependency_versions"]:
        raise FederationError("compiler_and_dependency_versions must be a non-empty mapping")

    hw = receipt["hardware_characteristics"]
    if not isinstance(hw, Mapping):
        raise FederationError("hardware_characteristics must be a mapping")
    for k in ("device_class", "arch", "driver_version"):
        if not isinstance(hw.get(k), str) or not hw[k].strip():
            raise FederationError(f"hardware_characteristics.{k} must be a non-empty string")
    if not _is_finite_positive(hw.get("memory_gb")):
        raise FederationError("hardware_characteristics.memory_gb must be finite and > 0")

    wl = receipt["workload_definition"]
    if not isinstance(wl, Mapping):
        raise FederationError("workload_definition must be a mapping")
    if not isinstance(wl.get("suite_id"), str) or not wl["suite_id"].strip():
        raise FederationError("workload_definition.suite_id required")
    if not isinstance(wl.get("shape_cases"), list) or not wl["shape_cases"]:
        raise FederationError("workload_definition.shape_cases must be non-empty list")
    if type(wl.get("includes_backward")) is not bool:
        raise FederationError("workload_definition.includes_backward must be bool")

    if not isinstance(receipt["precision"], str) or receipt["precision"] != receipt["precision"].lower():
        raise FederationError("precision must be lowercase canonical string")
    if type(receipt["correctness_passed"]) is not bool or type(receipt["gradients_passed"]) is not bool:
        raise FederationError("correctness_passed and gradients_passed must be booleans")
    if type(receipt["proof_verified_reduction"]) is not bool:
        raise FederationError("proof_verified_reduction must be boolean")

    created_dt = _parse_utc(receipt["created_utc"], "created_utc")
    expires_dt = _parse_utc(receipt["expires_utc"], "expires_utc")
    if expires_dt <= created_dt:
        raise FederationError("expires_utc must be strictly after created_utc")
    if now_utc is None:
        now_dt = datetime.now(timezone.utc)
    elif isinstance(now_utc, str):
        now_dt = _parse_utc(now_utc, "now_utc")
    elif isinstance(now_utc, datetime) and now_utc.tzinfo is not None:
        now_dt = now_utc.astimezone(timezone.utc)
    else:
        raise FederationError("now_utc must be timezone-aware datetime or UTC ISO string")
    if now_dt >= expires_dt:
        raise FederationError("Federated receipt has expired")

    if expected_spec_sha256 is not None and not hmac.compare_digest(
        receipt["spec_sha256"], expected_spec_sha256
    ):
        raise FederationError("spec_sha256 mismatch")
    if expected_candidate_sha256 is not None and not hmac.compare_digest(
        receipt["candidate_sha256"], expected_candidate_sha256
    ):
        raise FederationError("candidate_sha256 mismatch")

    # Verify raw samples match declared uncertainty statistics (blocks tampered summaries).
    samples = receipt["raw_measurement_samples_ms"]
    if not isinstance(samples, Mapping):
        raise FederationError("raw_measurement_samples_ms must be a mapping")
    recomputed = compute_sample_stats(samples.get("baseline_ms", ()), samples.get("candidate_ms", ()))
    unc = receipt["uncertainty"]
    if not isinstance(unc, Mapping):
        raise FederationError("uncertainty must be a mapping")
    if unc.get("n") != recomputed["n"]:
        raise FederationError("uncertainty.n does not match raw sample count")
    if not _is_finite_positive(unc.get("median_speedup")) or abs(
        float(unc["median_speedup"]) - recomputed["median_speedup"]
    ) > 1e-6:
        raise FederationError("uncertainty.median_speedup inconsistent with raw samples")
    if not _is_finite_nonneg(unc.get("iqr_speedup")) or abs(
        float(unc["iqr_speedup"]) - recomputed["iqr_speedup"]
    ) > 1e-6:
        raise FederationError("uncertainty.iqr_speedup inconsistent with raw samples")
    if not _is_finite_positive(unc.get("ci_low")) or not _is_finite_positive(unc.get("ci_high")) or float(unc["ci_low"]) > float(unc["ci_high"]):
        raise FederationError("uncertainty confidence interval invalid")

    # Verify asymmetric signature against THIS operator's active public key(s) only!
    try:
        alg = normalize_algorithm(raw_scheme)
    except SigningError as exc:
        raise FederationError(str(exc)) from exc
    if alg not in ALLOWED_SIGNATURE_ALGORITHMS:
        raise FederationError(f"Unsupported signature_scheme: {alg!r}")

    sig_block = receipt["signature"]
    if not isinstance(sig_block, Mapping):
        raise FederationError("signature must be a mapping")
    try:
        sig_alg = normalize_algorithm(sig_block.get("algorithm"))
    except SigningError as exc:
        raise FederationError(str(exc)) from exc
    if sig_alg != alg:
        raise FederationError("signature.algorithm does not match signature_scheme")

    payload = _receipt_signing_bytes(receipt)
    payload_sha = hashlib.sha256(payload).hexdigest()
    if not isinstance(sig_block.get("payload_sha256"), str) or not hmac.compare_digest(
        sig_block["payload_sha256"], payload_sha
    ):
        raise FederationError("signature.payload_sha256 mismatch")

    op_id = receipt["operator_id"]
    if alg == ALG_HYBRID:
        if not supports_ml_dsa_65():
            raise FederationError("OpenSSL >= 3.5 required to verify ML-DSA-65")
        entries = sig_block.get("signatures")
        if not isinstance(entries, list) or len(entries) != 2:
            raise FederationError("Hybrid signature must contain exactly 2 entries")
        seen_algs: set[str] = set()
        signer_ids: set[str] = set()
        for entry in entries:
            if not isinstance(entry, Mapping):
                raise FederationError("Hybrid signature entry must be an object")
            try:
                e_alg = normalize_algorithm(entry.get("algorithm"))
            except SigningError as exc:
                raise FederationError(str(exc)) from exc
            if e_alg not in ALLOWED_KEY_ALGORITHMS or e_alg in seen_algs:
                raise FederationError("Hybrid signature requires one Ed25519 and one ML-DSA-65 entry")
            seen_algs.add(e_alg)
            pk = registry.resolve_active_operator_key(op_id, entry.get("key_id", ""), e_alg)
            try:
                sig_bytes = base64.b64decode(str(entry.get("sig_b64", "")).encode("ascii"), validate=True)
                ok = verify_signature(payload, sig_bytes, pk.public_key_pem, algorithm=e_alg)
            except Exception as exc:
                raise FederationError(f"Signature verification failed: {exc}") from exc
            if not ok:
                raise FederationError(f"{e_alg} signature invalid for operator {op_id!r}")
            signer_ids.add(pk.key_id)
        if seen_algs != ALLOWED_KEY_ALGORITHMS or receipt["key_id"] not in signer_ids:
            raise FederationError("Hybrid signer keys incomplete or mismatched with key_id")
    else:
        if sig_block.get("key_id") != receipt["key_id"]:
            raise FederationError("signature.key_id does not match receipt key_id")
        pk = registry.resolve_active_operator_key(op_id, receipt["key_id"], alg)
        try:
            sig_bytes = base64.b64decode(str(sig_block.get("sig_b64", "")).encode("ascii"), validate=True)
            ok = verify_signature(payload, sig_bytes, pk.public_key_pem, algorithm=alg)
        except Exception as exc:
            raise FederationError(f"Signature verification failed: {exc}") from exc
        if not ok:
            raise FederationError(f"{alg} signature invalid for operator {op_id!r}")

    return dict(receipt)


def _cohort_key(receipt: Mapping[str, Any]) -> tuple[str, str, str, str]:
    return (
        str(receipt["hardware_characteristics"]["device_class"]),
        str(receipt["precision"]).lower(),
        str(receipt["spec_sha256"]),
        str(receipt["candidate_sha256"]),
    )


def evaluate_replication_status(
    receipts: Sequence[Mapping[str, Any]],
    registry: OperatorRegistry,
    *,
    rel_tolerance: float = DEFAULT_REPLICATION_REL_TOL,
    now_utc: datetime | str | None = None,
    target_device_class: str | None = None,
    target_precision: str | None = None,
    target_spec_sha256: str | None = None,
    target_candidate_sha256: str | None = None,
) -> dict[str, Any]:
    """Evaluate independent matching-hardware replication status for one cohort.

    States:
    - ``unmeasured`` (0 valid matching operators)
    - ``provisional`` (1 valid matching operator passing correctness/gradients)
    - ``reproduced`` (>=2 distinct matching operators agreeing within ``rel_tolerance``)
    - ``disputed_quarantined`` (disagreement > ``rel_tolerance`` OR correctness/gradient mismatch)
    """
    valid: list[dict[str, Any]] = []
    rejected: list[dict[str, str]] = []

    for idx, rec in enumerate(receipts):
        rec_id = str(rec.get("receipt_id", f"index:{idx}")) if isinstance(rec, Mapping) else f"index:{idx}"
        try:
            verified = verify_federated_receipt(rec, registry, now_utc=now_utc)
            valid.append(verified)
        except FederationError as exc:
            rejected.append({"receipt_id": rec_id, "audit_flag": str(exc)})

    if not valid:
        return {
            "status": "unmeasured",
            "quarantined": False,
            "cohort": None,
            "distinct_operators": 0,
            "operator_ids": [],
            "observed_speedups": {},
            "median_speedup": None,
            "auto_selected_winner": None,
            "non_matching_hardware_receipts": [],
            "rejected_receipts": rejected,
            "work_record_awarded": False,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    if (
        target_device_class is not None
        or target_precision is not None
        or target_spec_sha256 is not None
        or target_candidate_sha256 is not None
    ):
        ref_cohort = (
            target_device_class or str(valid[0]["hardware_characteristics"]["device_class"]),
            (target_precision or str(valid[0]["precision"])).lower(),
            target_spec_sha256 or str(valid[0]["spec_sha256"]),
            target_candidate_sha256 or str(valid[0]["candidate_sha256"]),
        )
    else:
        ref_cohort = _cohort_key(valid[0])

    matching: list[dict[str, Any]] = []
    non_matching: list[dict[str, Any]] = []
    for rec in valid:
        if _cohort_key(rec) == ref_cohort:
            matching.append(rec)
        else:
            non_matching.append(
                {
                    "receipt_id": rec["receipt_id"],
                    "operator_id": rec["operator_id"],
                    "device_class": rec["hardware_characteristics"]["device_class"],
                    "precision": rec["precision"],
                    "spec_sha256": rec["spec_sha256"],
                    "candidate_sha256": rec["candidate_sha256"],
                }
            )

    if not matching:
        return {
            "status": "unmeasured",
            "quarantined": False,
            "cohort": {
                "device_class": ref_cohort[0],
                "precision": ref_cohort[1],
                "spec_sha256": ref_cohort[2],
                "candidate_sha256": ref_cohort[3],
            },
            "distinct_operators": 0,
            "operator_ids": [],
            "observed_speedups": {},
            "median_speedup": None,
            "auto_selected_winner": None,
            "non_matching_hardware_receipts": non_matching,
            "rejected_receipts": rejected,
            "work_record_awarded": False,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    # Deduplicate by authenticated GitHub numeric user ID (and operator_id).
    by_owner: dict[int, dict[str, Any]] = {}
    duplicate_operator_receipts: list[str] = []
    for rec in matching:
        op = registry.get_operator(rec["operator_id"])
        if op.github_user_id in by_owner:
            duplicate_operator_receipts.append(str(rec["receipt_id"]))
            continue
        by_owner[op.github_user_id] = rec

    distinct = list(by_owner.values())
    operator_ids = [r["operator_id"] for r in distinct]
    observed = {r["operator_id"]: float(r["uncertainty"]["median_speedup"]) for r in distinct}

    cohort_info = {
        "device_class": ref_cohort[0],
        "precision": ref_cohort[1],
        "spec_sha256": ref_cohort[2],
        "candidate_sha256": ref_cohort[3],
    }

    # Any correctness or gradient failure/disagreement (or non-bool) immediately quarantines the record!
    if any(r["correctness_passed"] is not True or r["gradients_passed"] is not True for r in distinct):
        return {
            "status": "disputed_quarantined",
            "quarantined": True,
            "dispute_reason": "correctness_or_gradient_mismatch",
            "cohort": cohort_info,
            "distinct_operators": len(distinct),
            "operator_ids": operator_ids,
            "observed_speedups": observed,
            "median_speedup": None,
            "auto_selected_winner": None,
            "duplicate_operator_receipts": duplicate_operator_receipts,
            "non_matching_hardware_receipts": non_matching,
            "rejected_receipts": rejected,
            "work_record_awarded": False,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    if len(distinct) == 1:
        return {
            "status": "provisional",
            "quarantined": False,
            "cohort": cohort_info,
            "distinct_operators": 1,
            "operator_ids": operator_ids,
            "observed_speedups": observed,
            "median_speedup": next(iter(observed.values())),
            "auto_selected_winner": None,
            "duplicate_operator_receipts": duplicate_operator_receipts,
            "non_matching_hardware_receipts": non_matching,
            "rejected_receipts": rejected,
            "work_record_awarded": False,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    speeds = list(observed.values())
    for i in range(len(speeds)):
        for j in range(i + 1, len(speeds)):
            a, b = speeds[i], speeds[j]
            rel_diff = abs(a - b) / max(abs(a), abs(b), 1e-12)
            if rel_diff > rel_tolerance:
                return {
                    "status": "disputed_quarantined",
                    "quarantined": True,
                    "dispute_reason": (
                        f"speedup_disagreement_exceeds_tolerance:{rel_diff:.4f}>{rel_tolerance:.4f}"
                    ),
                    "cohort": cohort_info,
                    "distinct_operators": len(distinct),
                    "operator_ids": operator_ids,
                    "observed_speedups": observed,
                    "median_speedup": None,
                    "auto_selected_winner": None,
                    "duplicate_operator_receipts": duplicate_operator_receipts,
                    "non_matching_hardware_receipts": non_matching,
                    "rejected_receipts": rejected,
                    "work_record_awarded": False,
                    "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
                }

    combined_med = _percentile(sorted(speeds), 0.50)
    return {
        "status": "reproduced",
        "quarantined": False,
        "cohort": cohort_info,
        "distinct_operators": len(distinct),
        "operator_ids": operator_ids,
        "observed_speedups": observed,
        "median_speedup": combined_med,
        "auto_selected_winner": None,
        "duplicate_operator_receipts": duplicate_operator_receipts,
        "non_matching_hardware_receipts": non_matching,
        "rejected_receipts": rejected,
        "work_record_awarded": False,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
    }


def build_device_leaderboard(
    receipts: Sequence[Mapping[str, Any]],
    registry: OperatorRegistry,
    *,
    rel_tolerance: float = DEFAULT_REPLICATION_REL_TOL,
    now_utc: datetime | str | None = None,
) -> dict[str, Any]:
    """Build strictly device-specific and precision-specific leaderboards.

    Never pools different devices or precisions, never awards computational work
    records from GPU timing alone, segregates disputed/quarantined entries, and
    preserves regressions (< 1.0x) and slower proved improvements openly.
    """
    valid: list[dict[str, Any]] = []
    rejected: list[dict[str, str]] = []
    for idx, rec in enumerate(receipts):
        rec_id = str(rec.get("receipt_id", f"index:{idx}")) if isinstance(rec, Mapping) else f"index:{idx}"
        try:
            valid.append(verify_federated_receipt(rec, registry, now_utc=now_utc))
        except FederationError as exc:
            rejected.append({"receipt_id": rec_id, "audit_flag": str(exc)})

    grouped: dict[tuple[str, str, str], dict[str, list[dict[str, Any]]]] = {}
    for rec in valid:
        board_key = (
            str(rec["hardware_characteristics"]["device_class"]),
            str(rec["precision"]).lower(),
            str(rec["spec_sha256"]),
        )
        cand = str(rec["candidate_sha256"])
        grouped.setdefault(board_key, {}).setdefault(cand, []).append(rec)

    boards: dict[str, dict[str, Any]] = {}
    for (device_class, precision, spec_sha), cand_map in sorted(grouped.items()):
        board_id = f"{device_class}|{precision}|{spec_sha[:12]}"
        entries: list[dict[str, Any]] = []
        for cand_sha, cand_receipts in sorted(cand_map.items()):
            rep = evaluate_replication_status(
                cand_receipts,
                registry,
                rel_tolerance=rel_tolerance,
                now_utc=now_utc,
                target_device_class=device_class,
                target_precision=precision,
                target_spec_sha256=spec_sha,
                target_candidate_sha256=cand_sha,
            )
            med = rep["median_speedup"]
            proof_red = any(r["proof_verified_reduction"] is True for r in cand_receipts)
            entries.append(
                {
                    "candidate_sha256": cand_sha,
                    "replication_status": rep["status"],
                    "quarantined": rep["quarantined"],
                    "distinct_operators": rep["distinct_operators"],
                    "operator_ids": rep["operator_ids"],
                    "observed_speedups": rep["observed_speedups"],
                    "median_speedup": med,
                    "regression": (med is not None and med < 1.0),
                    "proof_verified_reduction": proof_red,
                    "work_record_awarded_by_timing": False,
                }
            )
        # Keep quarantined entries segregated at the bottom; sort active entries by speedup desc.
        entries.sort(
            key=lambda e: (
                1 if e["quarantined"] else 0,
                -(e["median_speedup"] if e["median_speedup"] is not None else -1.0),
                e["candidate_sha256"],
            )
        )
        boards[board_id] = {
            "device_class": device_class,
            "precision": precision,
            "spec_sha256": spec_sha,
            "entries": entries,
        }

    return {
        "protocol_version": FEDERATED_PROTOCOL_VERSION,
        "records_from_gpu_timing_allowed": False,
        "boards": boards,
        "rejected_receipts": rejected,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
    }


def recalculate_paired_statistics(
    baseline_ms: Sequence[float],
    candidate_ms: Sequence[float],
    *,
    seed: int = 20261228,
    resamples: int = 1000,
) -> dict[str, Any]:
    """Recompute paired speedup ratios, median, IQR, and deterministic 95% bootstrap CI."""
    base_stats = compute_sample_stats(baseline_ms, candidate_ms)
    ratios = [float(b) / float(c) for b, c in zip(baseline_ms, candidate_ms)]
    n = len(ratios)
    if resamples < 200:
        raise FederationError("resamples must be >= 200")
    rng = random.Random(seed)
    boot_meds: list[float] = []
    for _ in range(resamples):
        sample = sorted(ratios[rng.randrange(n)] for _ in range(n))
        boot_meds.append(_percentile(sample, 0.50))
    boot_meds.sort()
    return {
        **base_stats,
        "ci_low": _percentile(boot_meds, 0.025),
        "ci_high": _percentile(boot_meds, 0.975),
        "bootstrap_seed": seed,
        "bootstrap_resamples": resamples,
    }


def _op_affiliation_keys(op: OperatorRecord) -> set[str]:
    keys: set[str] = set()
    if op.organisation_id:
        keys.add(op.organisation_id.lower())
    if op.affiliation_group:
        keys.add(op.affiliation_group.lower())
    return keys


def assign_confirmation_operators(
    discovery_sha256: str,
    spec_sha256: str,
    contributor_org: str | None,
    operators: Sequence[OperatorRecord],
    *,
    contributor_user_id: int | None = None,
    count: int = 3,
) -> tuple[str, ...]:
    """Deterministically assign post-freeze independent confirmation operators.

    Excludes the contributor, the contributor's org/affiliation group, revoked
    operators, and non-``online_opt_in`` hosts. Selects at most one operator
    per distinct organization/affiliation group.
    """
    _check_hex64(discovery_sha256, "discovery_sha256")
    _check_hex64(spec_sha256, "spec_sha256")
    if not _is_strict_int(count) or count < 1:
        raise FederationError("count must be a positive integer")

    contrib_org_norm = contributor_org.strip().lower() if isinstance(contributor_org, str) and contributor_org.strip() else None
    eligible: list[tuple[str, OperatorRecord]] = []
    for op in operators:
        if op.revoked_utc is not None or op.availability != "online_opt_in":
            continue
        if contributor_user_id is not None and op.github_user_id == contributor_user_id:
            continue
        if contrib_org_norm is not None and contrib_org_norm in _op_affiliation_keys(op):
            continue
        score = hashlib.sha256(
            f"{discovery_sha256}:{spec_sha256}:{op.operator_id}".encode("utf-8")
        ).hexdigest()
        eligible.append((score, op))

    eligible.sort(key=lambda item: (item[0], item[1].operator_id))
    chosen: list[str] = []
    used_users: set[int] = set()
    used_affils: set[str] = set()
    for _, op in eligible:
        if len(chosen) >= count:
            break
        affils = _op_affiliation_keys(op)
        if op.github_user_id in used_users or (affils & used_affils):
            continue
        used_users.add(op.github_user_id)
        used_affils.update(affils)
        chosen.append(op.operator_id)
    return tuple(chosen)


def _extract_hardware_match_config(receipt: Mapping[str, Any]) -> dict[str, object]:
    hw = receipt["hardware_characteristics"]
    wl = receipt["workload_definition"]
    deps = receipt["compiler_and_dependency_versions"]
    return {
        "gpu_model": str(hw.get("gpu_model") or hw["device_class"]),
        "arch": str(hw["arch"]),
        "driver": str(hw.get("driver") or hw["driver_version"]),
        "runtime": str(hw.get("runtime") or deps.get("cuda") or deps.get("runtime") or "unspecified"),
        "compiler": str(hw.get("compiler") or deps.get("bean") or deps.get("compiler") or "unspecified"),
        "backend": str(wl.get("backend") or hw.get("backend") or "unspecified"),
        "precision": str(receipt["precision"]).lower(),
        "shape": tuple(sorted(str(s) for s in wl["shape_cases"])),
        "layout": str(wl.get("layout") or "unspecified"),
        "memory_config": str(hw.get("memory_config") or f"{hw['memory_gb']}"),
        "power_clock_policy": str(hw.get("power_clock_policy") or "unspecified"),
        "protocol_version": str(receipt["protocol_version"]),
    }


def _hardware_match_key(cfg: Mapping[str, object]) -> tuple[object, ...]:
    return tuple(cfg[field] for field in REQUIRED_HARDWARE_MATCH_FIELDS)


def verify_independent_reconstruction_receipt(
    receipt: Mapping[str, Any],
    *,
    expected_sbean_sha256: str,
    expected_spec_version: int,
    expected_verification_ref: str,
    pinned_bean_build: str,
    expected_artifact_sha256: str,
    expected_confirmation_input_sha256: str,
    reference_benchmark_id: str,
    trusted_keyring: Mapping[str, Any],
    require_gradients: bool = True,
) -> dict[str, Any]:
    """Verify all 10 bindings for independent reconstruction from ``.sbean``."""
    if not isinstance(receipt, Mapping):
        raise FederationError("Reconstruction receipt must be a mapping")
    try:
        assert_no_private_keys_recursive(receipt, "reconstruction_receipt")
    except ValueError as exc:
        raise FederationError(str(exc)) from exc
    if "signature_hmac_sha256" in receipt:
        raise FederationError("Shared-secret HMAC reconstruction receipts are rejected")

    # Steps 1-9 binding checks.
    _check_hex64(receipt.get("sbean_sha256"), "sbean_sha256")
    if not hmac.compare_digest(receipt["sbean_sha256"], expected_sbean_sha256):
        raise FederationError("sbean_sha256 binding mismatch")
    if receipt.get("spec_version") != expected_spec_version:
        raise FederationError("spec_version binding mismatch")
    if receipt.get("verification_replay_ref") != expected_verification_ref:
        raise FederationError("verification_replay_ref binding mismatch")
    if receipt.get("pinned_bean_build") != pinned_bean_build:
        raise FederationError("pinned_bean_build mismatch")
    if receipt.get("compilation_passed") is not True or receipt.get("resource_checks_passed") is not True:
        raise FederationError("Compilation or resource checks did not pass")
    mode = receipt.get("compilation_mode")
    if mode not in VALID_COMPILATION_MODES:
        raise FederationError(
            f"compilation_mode must be one of {sorted(VALID_COMPILATION_MODES)}, got {mode!r}"
        )
    _check_hex64(receipt.get("artifact_sha256"), "artifact_sha256")
    if not hmac.compare_digest(receipt["artifact_sha256"], expected_artifact_sha256):
        raise FederationError("artifact_sha256 binding mismatch")
    _check_hex64(receipt.get("confirmation_input_sha256"), "confirmation_input_sha256")
    if receipt.get("inputs_were_fresh") is not True or not hmac.compare_digest(
        receipt["confirmation_input_sha256"], expected_confirmation_input_sha256
    ):
        raise FederationError("Fresh confirmation input digest mismatch or inputs not fresh")
    if receipt.get("numerical_check_passed") is not True:
        raise FederationError("Numerical verification failed during reconstruction")
    if require_gradients and receipt.get("gradients_passed") is not True:
        raise FederationError("Mandatory gradient verification failed during reconstruction")
    if receipt.get("reference_benchmark_id") != reference_benchmark_id:
        raise FederationError("reference_benchmark_id mismatch")
    if receipt.get("disclaimer") != BENCHMARK_INTEGRITY_DISCLAIMER:
        raise FederationError("Reconstruction receipt missing exact verbatim disclaimer")

    # Step 10: verify asymmetric signature against trusted_keyring.
    from transparency.signing import verify_receipt_signature

    sig_ok, sig_err = verify_receipt_signature(
        dict(receipt),
        dict(trusted_keyring),
        required_role="benchmark_operator",
    )
    if not sig_ok:
        raise FederationError(f"Reconstruction receipt signature failed: {sig_err}")

    return {
        "verified": True,
        "compilation_mode": mode,
        "artifact_sha256": receipt["artifact_sha256"],
        "sbean_sha256": receipt["sbean_sha256"],
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
    }


def evaluate_performance_evidence(
    receipts: Sequence[Mapping[str, Any]],
    registry: OperatorRegistry,
    *,
    contributor_user_id: int | None = None,
    contributor_org: str | None = None,
    rel_tolerance: float = DEFAULT_REPLICATION_REL_TOL,
    equiv_tolerance: float = 0.02,
    now_utc: datetime | str | None = None,
    target_hardware_config: Mapping[str, object] | None = None,
    attestation_reports: Mapping[str, Any] | None = None,
    calibration_results: Mapping[str, Any] | None = None,
    compilation_modes: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Evaluate T0/T1/T2/T3 performance evidence with all 8 independent flags.

    Enforces strict role separation (contributor self-measurements remain
    ``preliminary_contributor_claim``), collusion deduplication by
    ``github_user_id`` AND ``organisation_id`` / ``affiliation_group``, full
    12-field hardware matching, raw-sample paired recalculation, calibration
    gating for T3, and revocation audit preservation.
    """
    preliminary_claims: list[dict[str, Any]] = []
    revoked_receipts: list[dict[str, str]] = []
    rejected_receipts: list[dict[str, str]] = []
    verified_independent: list[dict[str, Any]] = []

    contrib_org_norm = contributor_org.strip().lower() if isinstance(contributor_org, str) and contributor_org.strip() else None

    for idx, rec in enumerate(receipts):
        rec_id = str(rec.get("receipt_id", f"index:{idx}")) if isinstance(rec, Mapping) else f"index:{idx}"
        op_id = str(rec.get("operator_id", "")) if isinstance(rec, Mapping) else ""
        try:
            verified = verify_federated_receipt(rec, registry, now_utc=now_utc)
        except FederationError as exc:
            err_msg = str(exc)
            if "revoked" in err_msg.lower() or "rotated" in err_msg.lower():
                revoked_receipts.append({"receipt_id": rec_id, "operator_id": op_id, "reason": err_msg})
            else:
                rejected_receipts.append({"receipt_id": rec_id, "operator_id": op_id, "reason": err_msg})
            continue

        op = registry.get_operator(verified["operator_id"])
        is_contrib = (
            (contributor_user_id is not None and op.github_user_id == contributor_user_id)
            or (contrib_org_norm is not None and contrib_org_norm in _op_affiliation_keys(op))
        )
        if is_contrib:
            preliminary_claims.append(
                {
                    "receipt_id": verified["receipt_id"],
                    "operator_id": verified["operator_id"],
                    "role": "preliminary_contributor_claim",
                    "claimed_speedup": float(verified["uncertainty"]["median_speedup"]),
                    "counts_toward_evidence_level": False,
                }
            )
            continue
        verified_independent.append(verified)

    revoked_flag = len(revoked_receipts) > 0

    if not verified_independent:
        return {
            "evidence_level": EVIDENCE_LEVEL_T0,
            "evidence_label": EVIDENCE_LEVEL_LABELS[EVIDENCE_LEVEL_T0],
            "outcome": "pending",
            "preliminary_contributor_claims": preliminary_claims,
            "qualifying_operator_ids": [],
            "qualifying_org_ids": [],
            "deduplicated_duplicates": [],
            "non_matching_config_receipts": [],
            "revoked_receipts": revoked_receipts,
            "rejected_receipts": rejected_receipts,
            "recalculated_stats": {},
            "flags": {
                "hardware_attestation": "unavailable",
                "software_environment_attestation": "unavailable",
                "trusted_timing_availability": False,
                "independent_compilation": "none",
                "numerical_verification": None,
                "statistical_confidence": False,
                "conflicting_evidence": False,
                "revoked_evidence": revoked_flag,
            },
            "work_record_awarded": False,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    # Filter to matching 12-field hardware/environment config.
    if target_hardware_config is not None:
        ref_key = _hardware_match_key(target_hardware_config)
    else:
        ref_key = _hardware_match_key(_extract_hardware_match_config(verified_independent[0]))

    matching: list[dict[str, Any]] = []
    non_matching: list[dict[str, Any]] = []
    for rec in verified_independent:
        cfg = _extract_hardware_match_config(rec)
        if _hardware_match_key(cfg) == ref_key:
            matching.append(rec)
        else:
            non_matching.append(
                {
                    "receipt_id": rec["receipt_id"],
                    "operator_id": rec["operator_id"],
                    "gpu_model": cfg["gpu_model"],
                    "precision": cfg["precision"],
                }
            )

    # Deduplicate by BOTH github_user_id AND organization_id / affiliation_group.
    qualifying: list[dict[str, Any]] = []
    seen_users: set[int] = set()
    seen_affils: set[str] = set()
    duplicates: list[dict[str, str]] = []
    for rec in matching:
        op = registry.get_operator(rec["operator_id"])
        affils = _op_affiliation_keys(op)
        if op.github_user_id in seen_users or (affils & seen_affils):
            duplicates.append(
                {
                    "receipt_id": rec["receipt_id"],
                    "operator_id": rec["operator_id"],
                    "organisation_id": op.organisation_id,
                    "reason": "duplicate_user_or_organisation_affiliation",
                }
            )
            continue
        seen_users.add(op.github_user_id)
        seen_affils.update(affils)
        qualifying.append(rec)

    # Separate numerical failures from passing qualifying measurements.
    num_failed = [
        r for r in qualifying if r["correctness_passed"] is not True or r["gradients_passed"] is not True
    ]
    num_passed = [
        r for r in qualifying if r["correctness_passed"] is True and r["gradients_passed"] is True
    ]
    numerical_ok = len(num_failed) == 0 and len(num_passed) > 0

    recalculated: dict[str, dict[str, Any]] = {}
    for rec in qualifying:
        samples = rec["raw_measurement_samples_ms"]
        recalculated[rec["operator_id"]] = recalculate_paired_statistics(
            samples["baseline_ms"],
            samples["candidate_ms"],
        )

    # Compute optional attestation / compilation / calibration flags.
    hw_att = "unavailable"
    sw_att = "unavailable"
    if attestation_reports:
        reports = [
            attestation_reports[r["operator_id"]]
            for r in num_passed
            if r["operator_id"] in attestation_reports
        ]
        if reports:
            if all(getattr(rep, "hardware_authenticated", False) for rep in reports):
                hw_att = "authenticated"
            elif any(getattr(rep, "hardware_authenticated", False) for rep in reports):
                hw_att = "partial"
            if all(getattr(rep, "software_authenticated", False) for rep in reports):
                sw_att = "authenticated"

    indep_comp = "none"
    if compilation_modes:
        modes = [
            compilation_modes[r["operator_id"]]
            for r in num_passed
            if r["operator_id"] in compilation_modes
        ]
        if modes and all(m == "independent_recompilation_from_sbean" for m in modes):
            indep_comp = "independent_recompilation_from_sbean"
        elif modes and all(m in VALID_COMPILATION_MODES for m in modes):
            indep_comp = "identical_executable_replay"

    all_cal_passed = False
    if calibration_results and num_passed:
        cal_list = [calibration_results.get(r["operator_id"]) for r in num_passed]
        all_cal_passed = all(c is not None and getattr(c, "passed", False) is True for c in cal_list)

    qualifying_ids = [r["operator_id"] for r in num_passed]
    qualifying_orgs = [registry.get_operator(oid).organisation_id for oid in qualifying_ids]

    if num_failed:
        return {
            "evidence_level": EVIDENCE_LEVEL_T0,
            "evidence_label": EVIDENCE_LEVEL_LABELS[EVIDENCE_LEVEL_T0],
            "outcome": "disputed" if num_passed else "pending",
            "preliminary_contributor_claims": preliminary_claims,
            "qualifying_operator_ids": qualifying_ids,
            "qualifying_org_ids": qualifying_orgs,
            "deduplicated_duplicates": duplicates,
            "non_matching_config_receipts": non_matching,
            "revoked_receipts": revoked_receipts,
            "rejected_receipts": rejected_receipts
            + [
                {
                    "receipt_id": r["receipt_id"],
                    "operator_id": r["operator_id"],
                    "reason": "numerical_or_gradient_verification_failed",
                }
                for r in num_failed
            ],
            "recalculated_stats": recalculated,
            "flags": {
                "hardware_attestation": hw_att,
                "software_environment_attestation": sw_att,
                "trusted_timing_availability": False,
                "independent_compilation": indep_comp,
                "numerical_verification": False,
                "statistical_confidence": False,
                "conflicting_evidence": len(num_passed) > 0,
                "revoked_evidence": revoked_flag,
            },
            "work_record_awarded": False,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    count = len(num_passed)
    speeds = [recalculated[oid]["median_speedup"] for oid in qualifying_ids]
    ci_lows = [recalculated[oid]["ci_low"] for oid in qualifying_ids]
    ci_highs = [recalculated[oid]["ci_high"] for oid in qualifying_ids]

    # Pairwise agreement check.
    disagreed = False
    for i in range(count):
        for j in range(i + 1, count):
            a, b = speeds[i], speeds[j]
            if abs(a - b) / max(abs(a), abs(b), 1e-12) > rel_tolerance:
                disagreed = True
                break
        if disagreed:
            break

    conflicting = disagreed
    stat_confident_gain = (count >= 2) and (not disagreed) and all(lo > 1.0 for lo in ci_lows)
    stat_confident_regress = (count >= 2) and (not disagreed) and all(hi < 1.0 for hi in ci_highs)

    if disagreed:
        level = EVIDENCE_LEVEL_T1 if count == 1 else EVIDENCE_LEVEL_T0
        outcome = "disputed"
    elif count == 0:
        level = EVIDENCE_LEVEL_T0
        outcome = "pending"
    elif count == 1:
        level = EVIDENCE_LEVEL_T1
        outcome = "pending"
    else:
        level = EVIDENCE_LEVEL_T3 if (count >= 3 and all_cal_passed) else EVIDENCE_LEVEL_T2
        med = _percentile(sorted(speeds), 0.50)
        if stat_confident_gain:
            outcome = "reproducibly_faster"
        elif stat_confident_regress:
            outcome = "reproducibly_slower"
        elif abs(med - 1.0) <= equiv_tolerance:
            outcome = "reproducibly_equivalent"
        else:
            outcome = "uncertain"

    return {
        "evidence_level": level,
        "evidence_label": EVIDENCE_LEVEL_LABELS[level],
        "outcome": outcome,
        "preliminary_contributor_claims": preliminary_claims,
        "qualifying_operator_ids": qualifying_ids,
        "qualifying_org_ids": qualifying_orgs,
        "deduplicated_duplicates": duplicates,
        "non_matching_config_receipts": non_matching,
        "revoked_receipts": revoked_receipts,
        "rejected_receipts": rejected_receipts,
        "recalculated_stats": recalculated,
        "flags": {
            "hardware_attestation": hw_att,
            "software_environment_attestation": sw_att,
            "trusted_timing_availability": False,  # Hard invariant.
            "independent_compilation": indep_comp,
            "numerical_verification": numerical_ok,
            "statistical_confidence": stat_confident_gain,
            "conflicting_evidence": conflicting,
            "revoked_evidence": revoked_flag,
        },
        "work_record_awarded": False,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
    }
