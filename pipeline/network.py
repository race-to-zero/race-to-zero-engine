# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Decentralised pull-based verification network model, operator independence, and scale projections.

Design guarantees:
- Five narrowly scoped non-overlapping roles (`intake_coordinator`,
  `independent_verification_worker`, `evidence_aggregator`,
  `data_publication_bot`, `approved_gpu_operator`).
- Zero arbitrary contributor code execution, zero public self-hosted runners,
  zero shared signing secrets (HMAC/symmetric schemes rejected unconditionally),
  zero privileged Issue workflows, zero admin bypass.
- Data-only publication boundary reuses `pipeline.boundaries`.
- Asymmetric OpenSSL signatures via `transparency.signing` (`Ed25519` universal
  on OpenSSL >= 3.0; NIST FIPS 204 `ML-DSA-65` and `hybrid-ed25519-ml-dsa-65`
  when OpenSSL >= 3.5).
- Hard scientific invariant: **multiple valid signatures NEVER substitute for
  formal proof** for mathematical work records. Empirical GPU timings remain
  strictly separate and require `approved_gpu_operator` + distinct-org
  replication.
- Disagreements suspend ONLY the affected job/race without stalling unrelated races.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

from transparency import BENCHMARK_INTEGRITY_DISCLAIMER
from transparency import signing as t_signing
from transparency.cas import canonical_json_bytes, sha256_bytes
from worker.policy import WorkerPolicy, WorkerPolicyError, validate_worker_policy
from worker.selector import build_task_index_from_snapshot, select_tasks

from .boundaries import (
    ALLOWED_DATA_PUBLICATION_PREFIXES,
    BOT_DATA_PUBLISHER,
    validate_publication_changeset,
)

NETWORK_SCHEMA_VERSION = "rtz-verification-network-v1"
RECEIPT_DOMAIN = b"rtz-network-receipt-v1\n"
GPU_RECEIPT_DOMAIN = b"rtz-network-gpu-receipt-v1\n"

FORBIDDEN_SIGNING_SCHEMES: frozenset[str] = frozenset({
    "hmac",
    "hmac-sha256",
    "hmac-sha512",
    "hs256",
    "hs384",
    "hs512",
    "symmetric",
    "shared_secret",
    "shared-secret",
    "none",
    "unsigned",
})

_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:@-]{0,63}$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class NetworkSecurityError(ValueError):
    """Raised when a role, signing scheme, operator, or receipt violates invariants."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def validate_asymmetric_scheme(scheme: str) -> str:
    """Allow ONLY asymmetric signature schemes; reject HMAC/symmetric/shared secrets."""
    if type(scheme) is not str or not scheme.strip():
        raise NetworkSecurityError("Signing scheme must be a non-empty string.")
    low = scheme.strip().lower()
    if low in FORBIDDEN_SIGNING_SCHEMES or "hmac" in low or "shared" in low or "symmetric" in low:
        raise NetworkSecurityError(
            f"Forbidden shared-secret/symmetric signing scheme rejected: {scheme!r}."
        )
    try:
        return t_signing.normalize_algorithm(scheme)
    except t_signing.SigningError as exc:
        raise NetworkSecurityError(str(exc)) from exc


# ---------------------------------------------------------------------------
# 1. Five narrowly scoped, non-overlapping network roles
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class NetworkRole:
    """Immutable least-privilege role contract for the decentralised network."""

    name: str
    permissions: tuple[str, ...]
    data_prefixes: tuple[str, ...] = ()
    allows_arbitrary_code: bool = False
    public_self_hosted_runner: bool = False
    privileged_issue_workflow: bool = False
    uses_shared_secret: bool = False
    admin_bypass: bool = False

    def __post_init__(self) -> None:
        if not self.name or not self.permissions:
            raise NetworkSecurityError("NetworkRole requires non-empty name and permissions.")
        if self.allows_arbitrary_code:
            raise NetworkSecurityError(f"Role {self.name!r}: arbitrary contributor code execution is forbidden.")
        if self.public_self_hosted_runner:
            raise NetworkSecurityError(f"Role {self.name!r}: public self-hosted runners are forbidden.")
        if self.privileged_issue_workflow:
            raise NetworkSecurityError(f"Role {self.name!r}: privileged Issue workflows are forbidden.")
        if self.uses_shared_secret:
            raise NetworkSecurityError(f"Role {self.name!r}: shared signing secrets are forbidden.")
        if self.admin_bypass:
            raise NetworkSecurityError(f"Role {self.name!r}: admin bypass is forbidden.")


ROLE_INTAKE_COORDINATOR = NetworkRole(
    name="intake_coordinator",
    permissions=("screen_submission", "enqueue_immutable_job", "refresh_task_index"),
)
ROLE_INDEPENDENT_VERIFICATION_WORKER = NetworkRole(
    name="independent_verification_worker",
    permissions=("pull_task", "replay_offline_sandbox", "emit_verification_receipt"),
)
ROLE_EVIDENCE_AGGREGATOR = NetworkRole(
    name="evidence_aggregator",
    permissions=("aggregate_receipts", "check_independence", "flag_disagreement", "check_formal_proof_gate"),
)
ROLE_DATA_PUBLICATION_BOT = NetworkRole(
    name="data_publication_bot",
    permissions=("publish_data_batch",),
    data_prefixes=ALLOWED_DATA_PUBLICATION_PREFIXES,
)
ROLE_APPROVED_GPU_OPERATOR = NetworkRole(
    name="approved_gpu_operator",
    permissions=("execute_approved_gpu_job", "emit_benchmark_receipt"),
)

NETWORK_ROLES: dict[str, NetworkRole] = {
    r.name: r
    for r in (
        ROLE_INTAKE_COORDINATOR,
        ROLE_INDEPENDENT_VERIFICATION_WORKER,
        ROLE_EVIDENCE_AGGREGATOR,
        ROLE_DATA_PUBLICATION_BOT,
        ROLE_APPROVED_GPU_OPERATOR,
    )
}


def validate_data_only_publication(changes: Mapping[str, bytes | str]) -> dict[str, Any]:
    """Enforce data-only publication prefixes via `pipeline.boundaries`."""
    return validate_publication_changeset(changes, actor_role=BOT_DATA_PUBLISHER)


# ---------------------------------------------------------------------------
# 2. Pull-based immutable task index & bounded worker policy integration
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PullTaskIndex:
    """Digest-bound immutable task index for pull-based worker discovery."""

    index_id: str
    created_at_utc: str
    entries: tuple[dict[str, Any], ...]
    index_sha256: str
    signature: dict[str, Any] | None = None

    def verify_integrity(self) -> bool:
        body = {
            "index_id": self.index_id,
            "created_at_utc": self.created_at_utc,
            "entries": list(self.entries),
        }
        return sha256_bytes(canonical_json_bytes(body)) == self.index_sha256


def build_pull_task_index(
    snapshot: Mapping[str, Any],
    *,
    index_id: str = "idx-1",
    created_at_utc: str | None = None,
) -> PullTaskIndex:
    ts = created_at_utc or _utc_now()
    raw_idx = build_task_index_from_snapshot(snapshot, generated_at=ts)
    entries = tuple(raw_idx.get("tasks", []))
    body = {
        "index_id": index_id,
        "created_at_utc": ts,
        "entries": list(entries),
    }
    digest = sha256_bytes(canonical_json_bytes(body))
    return PullTaskIndex(
        index_id=index_id,
        created_at_utc=ts,
        entries=entries,
        index_sha256=digest,
    )


def pull_tasks_for_worker(
    index: PullTaskIndex,
    policy: WorkerPolicy | Mapping[str, Any],
    *,
    seed: int = 0,
    limit: int | None = None,
) -> list[dict[str, Any]]:
    """Pull bounded tasks from an immutable index under a validated local WorkerPolicy."""
    if not index.verify_integrity():
        raise NetworkSecurityError("PullTaskIndex failed SHA-256 integrity verification.")
    validated_policy = validate_worker_policy(policy)
    if validated_policy.max_spend_usd > 0.0 and not validated_policy.allow_paid_backends:
        raise WorkerPolicyError("Paid backends are disallowed by local WorkerPolicy.")
    eff_limit = validated_policy.max_active_tasks if limit is None else min(limit, validated_policy.max_active_tasks)
    index_doc = {
        "schema_version": "rtz-task-index-v1",
        "generated_at": index.created_at_utc,
        "tasks": list(index.entries),
    }
    selected = select_tasks(index_doc, validated_policy, seed=seed, limit=max(1, eff_limit))
    return list(selected[:eff_limit])


# ---------------------------------------------------------------------------
# 3. Immutable submissions, versioned jobs, operator registry & asymmetric receipts
# ---------------------------------------------------------------------------

def compute_submission_id(payload_bytes: bytes, race_id: str, spec_version: int) -> str:
    """Derive deterministic content-addressed immutable submission ID."""
    digest = sha256_bytes(
        canonical_json_bytes({
            "race_id": race_id,
            "spec_version": int(spec_version),
            "payload_sha256": sha256_bytes(payload_bytes),
        })
    )
    return f"SUB-{digest[:16]}"


@dataclass(frozen=True)
class VerificationJob:
    """Immutable versioned verification job bound to exact submission & spec."""

    job_id: str
    submission_id: str
    submission_sha256: str
    race_id: str
    spec_version: int
    toolchain_version: str
    cost_metric: str
    created_at_utc: str
    job_digest: str = ""

    def __post_init__(self) -> None:
        if not _ID_RE.match(self.job_id):
            raise NetworkSecurityError(f"Invalid job_id: {self.job_id!r}.")
        if not _SHA256_RE.match(self.submission_sha256):
            raise NetworkSecurityError("submission_sha256 must be 64 lowercase hex chars.")
        if type(self.spec_version) is not int or self.spec_version < 1:
            raise NetworkSecurityError("spec_version must be an integer >= 1.")
        computed = sha256_bytes(canonical_json_bytes({
            "job_id": self.job_id,
            "submission_id": self.submission_id,
            "submission_sha256": self.submission_sha256,
            "race_id": self.race_id,
            "spec_version": self.spec_version,
            "toolchain_version": self.toolchain_version,
            "cost_metric": self.cost_metric,
            "created_at_utc": self.created_at_utc,
        }))
        if self.job_digest and self.job_digest != computed:
            raise NetworkSecurityError("VerificationJob job_digest mismatch.")
        object.__setattr__(self, "job_digest", computed)


@dataclass
class VerificationOperator:
    """Registered verifier or approved GPU operator with explicit org affiliation."""

    operator_id: str
    org_id: str
    key_id: str
    algorithm: str
    role: str  # "independent_verification_worker" | "approved_gpu_operator"
    public_key_pem: str
    status: str = "active"  # "active" | "revoked"
    revoked_at_utc: str | None = None
    revocation_reason: str | None = None
    ml_dsa_65_public_key_pem: str | None = None
    ml_dsa_65_key_id: str | None = None

    def __post_init__(self) -> None:
        if not _ID_RE.match(self.operator_id) or not _ID_RE.match(self.org_id) or not _ID_RE.match(self.key_id):
            raise NetworkSecurityError("operator_id, org_id, and key_id must match safe identifier syntax.")
        self.algorithm = validate_asymmetric_scheme(self.algorithm)
        if self.role not in ("independent_verification_worker", "approved_gpu_operator"):
            raise NetworkSecurityError(f"Invalid operator role: {self.role!r}.")
        t_signing.assert_no_private_key_material(self.public_key_pem, f"operator:{self.operator_id}")
        if self.ml_dsa_65_public_key_pem is not None:
            t_signing.assert_no_private_key_material(
                self.ml_dsa_65_public_key_pem, f"operator:{self.operator_id}:ml_dsa_65"
            )
        if self.ml_dsa_65_key_id is not None and not _ID_RE.match(self.ml_dsa_65_key_id):
            raise NetworkSecurityError("ml_dsa_65_key_id must match safe identifier syntax.")
        if self.algorithm == t_signing.ALG_HYBRID:
            if not self.ml_dsa_65_public_key_pem or not self.ml_dsa_65_key_id:
                raise NetworkSecurityError(
                    "Hybrid operator requires both ml_dsa_65_public_key_pem and ml_dsa_65_key_id."
                )
        if self.status not in ("active", "revoked"):
            raise NetworkSecurityError(f"Invalid operator status: {self.status!r}.")


class OperatorRegistry:
    """Tracks operator identities, org affiliations, and revocations."""

    def __init__(self) -> None:
        self._operators: dict[str, VerificationOperator] = {}
        self._keys: dict[str, str] = {}

    def register(self, op: VerificationOperator) -> None:
        if op.operator_id in self._operators:
            raise NetworkSecurityError(f"Duplicate operator_id: {op.operator_id!r}.")
        if op.key_id in self._keys:
            raise NetworkSecurityError(f"Duplicate key_id: {op.key_id!r}.")
        if op.ml_dsa_65_key_id and (op.ml_dsa_65_key_id == op.key_id or op.ml_dsa_65_key_id in self._keys):
            raise NetworkSecurityError(f"Duplicate key_id: {op.ml_dsa_65_key_id!r}.")
        self._operators[op.operator_id] = op
        self._keys[op.key_id] = op.operator_id
        if op.ml_dsa_65_key_id:
            self._keys[op.ml_dsa_65_key_id] = op.operator_id

    def get(self, operator_id: str) -> VerificationOperator | None:
        return self._operators.get(operator_id)

    def revoke(self, operator_id: str, reason: str, revoked_at_utc: str | None = None) -> None:
        op = self._operators.get(operator_id)
        if op is None:
            raise NetworkSecurityError(f"Unknown operator_id: {operator_id!r}.")
        op.status = "revoked"
        op.revoked_at_utc = revoked_at_utc or _utc_now()
        op.revocation_reason = reason

    def is_revoked(self, operator_id: str) -> bool:
        op = self._operators.get(operator_id)
        return op is None or op.status != "active" or op.revoked_at_utc is not None


def _receipt_signing_bytes(receipt_body: Mapping[str, Any], *, domain: bytes = RECEIPT_DOMAIN) -> bytes:
    clean = {k: v for k, v in receipt_body.items() if k != "signature"}
    return domain + canonical_json_bytes(clean)


def sign_network_receipt(
    *,
    job: VerificationJob,
    verifier_id: str,
    operator_org: str,
    key_id: str,
    private_key_path: Path,
    algorithm: str = t_signing.ALG_ED25519,
    result_digest: str,
    derived_cost: int | None,
    formal_proof_present: bool,
    formal_proof_status: str,
    acceptance_tier: str = "official_acceptance_eligible",
    timestamp_utc: str | None = None,
    pq_private_key_path: Path | None = None,
    pq_key_id: str | None = None,
) -> dict[str, Any]:
    """Build and asymmetrically sign a receipt strictly bound to all 6 required fields."""
    alg = validate_asymmetric_scheme(algorithm)
    if acceptance_tier not in ("permissionless_replay", "official_acceptance_eligible"):
        raise NetworkSecurityError(f"Invalid acceptance_tier: {acceptance_tier!r}.")
    if not _SHA256_RE.match(result_digest):
        raise NetworkSecurityError("result_digest must be 64 lowercase hex chars.")
    if type(formal_proof_present) is not bool:
        raise NetworkSecurityError("formal_proof_present must be a strict boolean.")
    if derived_cost is not None and (isinstance(derived_cost, bool) or not isinstance(derived_cost, int)):
        raise NetworkSecurityError("derived_cost must be an integer or None.")

    body: dict[str, Any] = {
        "schema_version": NETWORK_SCHEMA_VERSION,
        "kind": "verification_receipt",
        "job_id": job.job_id,
        "submission_id": job.submission_id,
        "submission_sha256": job.submission_sha256,
        "race_id": job.race_id,
        "spec_version": job.spec_version,
        "verifier_id": verifier_id,
        "operator_org": operator_org,
        "toolchain_version": job.toolchain_version,
        "result_digest": result_digest,
        "derived_cost": derived_cost,
        "formal_proof_present": formal_proof_present,
        "formal_proof_status": formal_proof_status,
        "acceptance_tier": acceptance_tier,
        "timestamp_utc": timestamp_utc or _utc_now(),
    }
    payload = _receipt_signing_bytes(body)
    payload_sha = sha256_bytes(payload)

    if alg == t_signing.ALG_HYBRID:
        if pq_private_key_path is None or not pq_key_id:
            raise NetworkSecurityError("Hybrid signing requires pq_private_key_path and pq_key_id.")
        ed_sig = t_signing.sign_bytes(payload, private_key_path, algorithm=t_signing.ALG_ED25519)
        pq_sig = t_signing.sign_bytes(payload, pq_private_key_path, algorithm=t_signing.ALG_ML_DSA_65)
        body["signature"] = {
            "algorithm": t_signing.ALG_HYBRID,
            "payload_sha256": payload_sha,
            "signatures": [
                {"algorithm": t_signing.ALG_ED25519, "key_id": key_id, "sig_b64": base64.b64encode(ed_sig).decode("ascii")},
                {"algorithm": t_signing.ALG_ML_DSA_65, "key_id": pq_key_id, "sig_b64": base64.b64encode(pq_sig).decode("ascii")},
            ],
        }
    else:
        sig = t_signing.sign_bytes(payload, private_key_path, algorithm=alg)
        body["signature"] = {
            "algorithm": alg,
            "key_id": key_id,
            "payload_sha256": payload_sha,
            "sig_b64": base64.b64encode(sig).decode("ascii"),
        }
    return body


def sign_gpu_benchmark_receipt(
    *,
    job: VerificationJob,
    operator_id: str,
    operator_org: str,
    key_id: str,
    private_key_path: Path,
    hardware_class: str,
    precision: str,
    median_ratio: float,
    ci95_low: float,
    ci95_high: float,
    includes_backward: bool,
    algorithm: str = t_signing.ALG_ED25519,
    timestamp_utc: str | None = None,
) -> dict[str, Any]:
    """Build and asymmetrically sign a separate empirical GPU benchmark receipt."""
    import math as _math

    alg = validate_asymmetric_scheme(algorithm)
    if alg == t_signing.ALG_HYBRID:
        raise NetworkSecurityError("Use sign_network_receipt pattern or Ed25519/ML-DSA-65 for single GPU operator key.")
    if type(includes_backward) is not bool:
        raise NetworkSecurityError("includes_backward must be a strict boolean.")
    for fname, fval in (("median_ratio", median_ratio), ("ci95_low", ci95_low), ("ci95_high", ci95_high)):
        if isinstance(fval, bool) or not isinstance(fval, (int, float)) or not _math.isfinite(float(fval)):
            raise NetworkSecurityError(f"{fname} must be a finite number.")
    result_digest = sha256_bytes(canonical_json_bytes({
        "hardware_class": hardware_class,
        "precision": precision,
        "median_ratio": round(float(median_ratio), 6),
        "ci95_low": round(float(ci95_low), 6),
        "ci95_high": round(float(ci95_high), 6),
        "includes_backward": includes_backward,
    }))
    body: dict[str, Any] = {
        "schema_version": NETWORK_SCHEMA_VERSION,
        "kind": "gpu_benchmark_receipt",
        "job_id": job.job_id,
        "submission_sha256": job.submission_sha256,
        "race_id": job.race_id,
        "spec_version": job.spec_version,
        "verifier_id": operator_id,
        "operator_org": operator_org,
        "toolchain_version": job.toolchain_version,
        "result_digest": result_digest,
        "hardware_class": hardware_class,
        "precision": precision,
        "median_ratio": float(median_ratio),
        "ci95_low": float(ci95_low),
        "ci95_high": float(ci95_high),
        "includes_backward": includes_backward,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        "timestamp_utc": timestamp_utc or _utc_now(),
    }
    payload = _receipt_signing_bytes(body, domain=GPU_RECEIPT_DOMAIN)
    sig = t_signing.sign_bytes(payload, private_key_path, algorithm=alg)
    body["signature"] = {
        "algorithm": alg,
        "key_id": key_id,
        "payload_sha256": sha256_bytes(payload),
        "sig_b64": base64.b64encode(sig).decode("ascii"),
    }
    return body


def verify_network_receipt(
    receipt: Mapping[str, Any],
    job: VerificationJob,
    registry: OperatorRegistry,
    *,
    required_role: str = "independent_verification_worker",
    domain: bytes = RECEIPT_DOMAIN,
) -> tuple[bool, str | None]:
    """Validate receipt binding, operator status/role/org, and asymmetric signature."""
    # Exact binding check across all 6 immutable fields.
    checks = (
        ("submission_sha256", job.submission_sha256),
        ("race_id", job.race_id),
        ("spec_version", job.spec_version),
        ("toolchain_version", job.toolchain_version),
        ("job_id", job.job_id),
    )
    for field_name, expected in checks:
        if receipt.get(field_name) != expected:
            return False, f"Receipt binding mismatch for {field_name}: got {receipt.get(field_name)!r}, expected {expected!r}."

    verifier_id = receipt.get("verifier_id")
    if type(verifier_id) is not str or not verifier_id:
        return False, "Receipt missing verifier_id."
    if not _SHA256_RE.match(str(receipt.get("result_digest", ""))):
        return False, "Receipt missing valid result_digest."

    sig_block = receipt.get("signature")
    if not isinstance(sig_block, Mapping):
        return False, "Receipt missing signature block."
    try:
        alg = validate_asymmetric_scheme(str(sig_block.get("algorithm", "")))
    except NetworkSecurityError as exc:
        return False, str(exc)

    op = registry.get(verifier_id)
    if op is None:
        return False, f"Unknown operator '{verifier_id}'."
    if registry.is_revoked(verifier_id):
        return False, f"Operator '{verifier_id}' is revoked ({op.revocation_reason or 'inactive'})."
    if op.role != required_role:
        return False, f"Operator '{verifier_id}' role '{op.role}' != required '{required_role}'."
    if receipt.get("operator_org") != op.org_id:
        return False, f"Receipt org mismatch for '{verifier_id}': got {receipt.get('operator_org')!r}, expected {op.org_id!r}."

    payload = _receipt_signing_bytes(receipt, domain=domain)
    if sig_block.get("payload_sha256") != sha256_bytes(payload):
        return False, "Signature payload_sha256 mismatch."

    if alg == t_signing.ALG_HYBRID:
        if not t_signing.supports_ml_dsa_65():
            return False, t_signing.ML_DSA_65_REQUIRED_MSG
        if op.algorithm != t_signing.ALG_HYBRID:
            return False, f"Signature algorithm {alg!r} != operator key algorithm {op.algorithm!r}."
        if not op.ml_dsa_65_public_key_pem or not op.ml_dsa_65_key_id:
            return False, f"Operator '{verifier_id}' missing ml_dsa_65_public_key_pem or ml_dsa_65_key_id."
        legs = sig_block.get("signatures")
        if not isinstance(legs, list) or len(legs) != 2:
            return False, "Hybrid signature must contain exactly 2 legs."
        seen: set[str] = set()
        for leg in legs:
            if not isinstance(leg, Mapping):
                return False, "Hybrid signature leg must be an object."
            try:
                l_alg = validate_asymmetric_scheme(str(leg.get("algorithm", "")))
            except NetworkSecurityError as exc:
                return False, str(exc)
            if l_alg in seen or l_alg not in t_signing.ALLOWED_KEY_ALGORITHMS:
                return False, "Hybrid signature must contain exactly one Ed25519 and one ML-DSA-65 leg."
            seen.add(l_alg)
            if l_alg == t_signing.ALG_ED25519:
                expected_kid = op.key_id
                pub_pem = op.public_key_pem
            else:
                expected_kid = op.ml_dsa_65_key_id
                pub_pem = op.ml_dsa_65_public_key_pem
            if leg.get("key_id") != expected_kid:
                return False, f"Hybrid {l_alg} key_id {leg.get('key_id')!r} != registered {expected_kid!r}."
            try:
                sig_bytes = base64.b64decode(str(leg.get("sig_b64", "")).encode("ascii"), validate=True)
                if not t_signing.verify_signature(payload, sig_bytes, pub_pem, algorithm=l_alg):
                    return False, f"{l_alg} signature invalid."
            except Exception as exc:
                return False, f"{l_alg} signature check failed: {exc}"
        if seen != t_signing.ALLOWED_KEY_ALGORITHMS:
            return False, "Hybrid signature must include both Ed25519 and ML-DSA-65."
        return True, None

    if sig_block.get("key_id") != op.key_id:
        return False, f"Receipt key_id {sig_block.get('key_id')!r} != registered key_id {op.key_id!r}."
    if alg != op.algorithm:
        return False, f"Signature algorithm {alg!r} != operator key algorithm {op.algorithm!r}."
    try:
        sig_bytes = base64.b64decode(str(sig_block.get("sig_b64", "")).encode("ascii"), validate=True)
    except Exception:
        return False, "Invalid base64 signature."
    try:
        ok = t_signing.verify_signature(payload, sig_bytes, op.public_key_pem, algorithm=alg)
    except t_signing.SigningError as exc:
        return False, str(exc)
    if not ok:
        return False, f"Asymmetric {alg} signature verification failed."
    return True, None


# ---------------------------------------------------------------------------
# 4. Decentralised aggregator (formal-proof gate, org independence, isolation)
# ---------------------------------------------------------------------------

class DecentralisedVerifierNetwork:
    """Aggregates independent signed verification receipts without central bottlenecks."""

    def __init__(self, registry: OperatorRegistry, *, min_distinct_orgs: int = 2) -> None:
        if type(min_distinct_orgs) is not int or min_distinct_orgs < 1:
            raise ValueError("min_distinct_orgs must be >= 1.")
        self.registry = registry
        self.min_distinct_orgs = min_distinct_orgs
        self.suspended_races: dict[str, str] = {}
        self.suspended_jobs: dict[str, str] = {}

    def aggregate_job(
        self,
        job: VerificationJob,
        receipts: Sequence[Mapping[str, Any]],
        *,
        contributor_org: str | None = None,
    ) -> dict[str, Any]:
        """Aggregate receipts for `job`.

        Guarantees:
        - `permissionless_replay` receipts never count toward `official_acceptance_eligible`.
        - Duplicate receipts from same operator or same org count at most once.
        - Contributor's own org cannot count as an independent verifier org.
        - Multiple valid signatures NEVER substitute for formal proof.
        - Disagreement suspends ONLY this job and race (other races stay unblocked).
        """
        if job.race_id in self.suspended_races:
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "status": "suspended_race",
                "reason": self.suspended_races[job.race_id],
                "official_acceptance_eligible": False,
                "permissionless_replay_count": 0,
                "distinct_verifier_orgs": [],
                "rejected_receipts": [],
            }

        accepted_by_org: dict[str, Mapping[str, Any]] = {}
        seen_operators: set[str] = set()
        seen_keys: set[str] = set()
        permissionless_count = 0
        rejected: list[dict[str, str]] = []

        for idx, rec in enumerate(receipts):
            if rec.get("acceptance_tier") == "permissionless_replay":
                permissionless_count += 1
                continue

            ok, err = verify_network_receipt(rec, job, self.registry)
            if not ok:
                rejected.append({"index": str(idx), "reason": err or "invalid receipt"})
                continue

            vid = str(rec["verifier_id"])
            org = str(rec["operator_org"])
            sig_blk = rec["signature"]
            if sig_blk.get("algorithm") == t_signing.ALG_HYBRID:
                rec_kids = [str(leg.get("key_id", "")) for leg in sig_blk.get("signatures", ()) if leg.get("key_id")]
            else:
                single_kid = str(sig_blk.get("key_id", ""))
                rec_kids = [single_kid] if single_kid else []
            if vid in seen_operators or any(k in seen_keys for k in rec_kids):
                rejected.append({"index": str(idx), "reason": f"duplicate receipt from operator/key ({vid})"})
                continue
            if contributor_org is not None and org == contributor_org:
                rejected.append({"index": str(idx), "reason": f"self-verification blocked (same org {org!r})"})
                continue
            if org in accepted_by_org:
                rejected.append({"index": str(idx), "reason": f"duplicate org affiliation ({org!r}); max 1 vote per org"})
                continue

            seen_operators.add(vid)
            seen_keys.update(rec_kids)
            accepted_by_org[org] = rec

        if not accepted_by_org:
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "status": "pending_independent_verification",
                "official_acceptance_eligible": False,
                "permissionless_replay_count": permissionless_count,
                "distinct_verifier_orgs": [],
                "rejected_receipts": rejected,
            }

        # Disagreement check across independent orgs (strict boolean formal_proof_present!).
        outcomes = {
            (
                r.get("result_digest"),
                r.get("derived_cost"),
                r.get("formal_proof_status"),
                r.get("formal_proof_present") if type(r.get("formal_proof_present")) is bool else None,
            )
            for r in accepted_by_org.values()
        }
        if len(outcomes) > 1:
            reason = (
                f"Disagreement between independent orgs {sorted(accepted_by_org.keys())} "
                f"on job {job.job_id} ({len(outcomes)} distinct outcomes)."
            )
            self.suspended_jobs[job.job_id] = reason
            self.suspended_races[job.race_id] = reason
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "status": "suspended_disagreement",
                "reason": reason,
                "official_acceptance_eligible": False,
                "permissionless_replay_count": permissionless_count,
                "distinct_verifier_orgs": sorted(accepted_by_org.keys()),
                "rejected_receipts": rejected,
            }

        result_digest, derived_cost, proof_status, proof_present = next(iter(outcomes))

        # HARD INVARIANT: multiple valid signatures NEVER substitute for formal proof!
        if proof_present is not True or proof_status != "proved":
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "status": "rejected_no_formal_proof",
                "reason": (
                    "Multiple valid signatures NEVER substitute for formal proof: "
                    f"formal_proof_present={proof_present}, formal_proof_status={proof_status!r}."
                ),
                "official_acceptance_eligible": False,
                "result_digest": result_digest,
                "derived_cost": None,
                "permissionless_replay_count": permissionless_count,
                "distinct_verifier_orgs": sorted(accepted_by_org.keys()),
                "rejected_receipts": rejected,
            }

        distinct_orgs = sorted(accepted_by_org.keys())
        if len(distinct_orgs) < self.min_distinct_orgs:
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "status": "provisional_awaiting_quorum",
                "official_acceptance_eligible": False,
                "result_digest": result_digest,
                "derived_cost": derived_cost,
                "permissionless_replay_count": permissionless_count,
                "distinct_verifier_orgs": distinct_orgs,
                "rejected_receipts": rejected,
            }

        return {
            "job_id": job.job_id,
            "race_id": job.race_id,
            "status": "official_acceptance_eligible",
            "official_acceptance_eligible": True,
            "result_digest": result_digest,
            "derived_cost": derived_cost,
            "permissionless_replay_count": permissionless_count,
            "distinct_verifier_orgs": distinct_orgs,
            "rejected_receipts": rejected,
        }

    def aggregate_gpu_benchmark(
        self,
        job: VerificationJob,
        receipts: Sequence[Mapping[str, Any]],
    ) -> dict[str, Any]:
        """Aggregate empirical GPU benchmark receipts separately from formal proof records."""
        by_org: dict[str, Mapping[str, Any]] = {}
        rejected: list[dict[str, str]] = []

        for idx, rec in enumerate(receipts):
            if rec.get("disclaimer") != BENCHMARK_INTEGRITY_DISCLAIMER:
                rejected.append({"index": str(idx), "reason": "missing verbatim benchmark disclaimer"})
                continue
            ok, err = verify_network_receipt(
                rec,
                job,
                self.registry,
                required_role="approved_gpu_operator",
                domain=GPU_RECEIPT_DOMAIN,
            )
            if not ok:
                rejected.append({"index": str(idx), "reason": err or "invalid GPU receipt"})
                continue
            org = str(rec["operator_org"])
            if org in by_org:
                rejected.append({"index": str(idx), "reason": f"duplicate GPU org {org!r}"})
                continue
            by_org[org] = rec

        orgs = sorted(by_org.keys())
        if not orgs:
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "gpu_status": "unmeasured",
                "reproduced_gain": False,
                "distinct_gpu_orgs": [],
                "rejected_receipts": rejected,
                "earns_record": False,
            }

        all_above_1x = all(float(r.get("ci95_low", 0.0)) > 1.0 for r in by_org.values())
        if len(orgs) >= 2 and all_above_1x:
            return {
                "job_id": job.job_id,
                "race_id": job.race_id,
                "gpu_status": "reproduced_gain",
                "reproduced_gain": True,
                "distinct_gpu_orgs": orgs,
                "rejected_receipts": rejected,
                "earns_record": False,  # Empirical GPU timing NEVER awards a record!
            }
        return {
            "job_id": job.job_id,
            "race_id": job.race_id,
            "gpu_status": "provisional" if len(orgs) == 1 else "inconclusive",
            "reproduced_gain": False,
            "distinct_gpu_orgs": orgs,
            "rejected_receipts": rejected,
            "earns_record": False,
        }


def execute_verification_in_sandbox(
    job: VerificationJob,
    cmd: Sequence[str],
    *,
    workdir_files: Mapping[str, bytes | str] | None = None,
    timeout_seconds: int = 30,
    cpu_seconds: int = 20,
    memory_max_mb: int = 512,
    tasks_max: int = 32,
    fsize_mb: int = 64,
    require_hard_isolation: bool = True,
    require_cgroup_limits: bool | None = None,
    trusted_toolchain_binds: Sequence[tuple[str, str]] = (),
    extra_env: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Execute one verification job inside the disposable CPU sandbox (fail closed).

    Note: sandboxed command execution alone never asserts `formal_proof_present=True`;
    callers must verify Lean kernel output and axioms separately before signing.
    """
    from security import sandbox as rtz_sandbox

    sb = rtz_sandbox.run_isolated_cpu_command(
        cmd,
        workdir_files=workdir_files,
        timeout_seconds=timeout_seconds,
        cpu_seconds=cpu_seconds,
        memory_max_mb=memory_max_mb,
        tasks_max=tasks_max,
        fsize_mb=fsize_mb,
        require_hard_isolation=require_hard_isolation,
        require_cgroup_limits=require_cgroup_limits,
        trusted_toolchain_binds=trusted_toolchain_binds,
        extra_env=extra_env,
    )
    return {
        "schema_version": NETWORK_SCHEMA_VERSION,
        "job_id": job.job_id,
        "submission_sha256": job.submission_sha256,
        "race_id": job.race_id,
        "spec_version": job.spec_version,
        "status": sb.status,
        "executed": sb.executed,
        "returncode": sb.returncode,
        "stdout": sb.stdout,
        "stderr": sb.stderr,
        "stdout_sha256": sha256_bytes(sb.stdout.encode("utf-8")),
        "stderr_sha256": sha256_bytes(sb.stderr.encode("utf-8")),
        "isolation_used": dict(sb.isolation_used),
        "reason": sb.reason,
        "formal_proof_present": False,
    }


# ---------------------------------------------------------------------------
# 5. Analytical GitHub scale & cost projection (100 / 1,000 / 10,000 contributors)
# ---------------------------------------------------------------------------

def project_github_scale(active_contributors: int) -> dict[str, Any]:
    """Analytical projection of GitHub API, CI minutes, storage, and USD cost.

    Marked explicitly as `analytical_projection_only: True` (no fabricated
    measurements). Assumes pull-based workers fetch static CDN/Pages task
    indexes instead of polling GitHub Issues API per worker!
    """
    if type(active_contributors) is not int or active_contributors < 1:
        raise ValueError("active_contributors must be an integer >= 1.")

    assumptions = {
        "submissions_per_contributor_per_day": 0.5,
        "api_calls_per_submission_batched": 2.0,
        "pages_index_polls_per_contributor_per_day": 12.0,
        "ci_verify_jobs_per_submission": 1.0,
        "avg_ci_minutes_per_job": 0.5,
        "batched_snapshot_deploys_per_day": 24,
        "snapshot_deploy_minutes": 1.0,
        "avg_submission_bytes_kb": 12.0,
        "avg_receipt_and_bundle_bytes_kb": 36.0,
        "github_rest_api_limit_per_hour": 5000,
        "github_actions_free_minutes_public_repo": "unlimited_standard_runners",
        "github_actions_free_minutes_private_month": 2000,
        "github_actions_paid_usd_per_minute_linux": 0.008,
        "github_storage_free_mb": 500.0,
        "github_storage_paid_usd_per_gb_month": 0.25,
    }

    submissions_day = active_contributors * assumptions["submissions_per_contributor_per_day"]
    # Static CDN/Pages serves task indexes -> GitHub API calls scale with batched submissions, NOT pollers.
    api_calls_day = round(
        submissions_day * assumptions["api_calls_per_submission_batched"]
        + assumptions["batched_snapshot_deploys_per_day"] * 3,
        1,
    )
    peak_api_calls_hour = (api_calls_day / 24.0) * 3.0  # 3x burst factor
    api_headroom_pct = round(
        max(0.0, 100.0 * (1.0 - peak_api_calls_hour / assumptions["github_rest_api_limit_per_hour"])),
        2,
    )

    ci_minutes_month = round(
        (
            submissions_day * assumptions["ci_verify_jobs_per_submission"] * assumptions["avg_ci_minutes_per_job"]
            + assumptions["batched_snapshot_deploys_per_day"] * assumptions["snapshot_deploy_minutes"]
        )
        * 30.0,
        1,
    )
    git_storage_mb_month = round(
        submissions_day * 30.0 * assumptions["avg_submission_bytes_kb"] / 1024.0,
        2,
    )
    release_storage_mb_month = round(
        submissions_day * 30.0 * assumptions["avg_receipt_and_bundle_bytes_kb"] / 1024.0,
        2,
    )

    # Free-tier cost assumes public repo standard runners + batched Pages static deploys.
    # Paid-tier estimates worst-case private/metered Linux runners + metered storage over 500 MB.
    overage_ci_min = max(0.0, ci_minutes_month - assumptions["github_actions_free_minutes_private_month"])
    overage_storage_gb = max(
        0.0,
        (git_storage_mb_month + release_storage_mb_month - assumptions["github_storage_free_mb"]) / 1024.0,
    )
    paid_usd_month = round(
        overage_ci_min * assumptions["github_actions_paid_usd_per_minute_linux"]
        + overage_storage_gb * assumptions["github_storage_paid_usd_per_gb_month"],
        2,
    )
    free_tier_usd_month = 0.0

    bottlenecks: list[str] = []
    if peak_api_calls_hour > 0.5 * assumptions["github_rest_api_limit_per_hour"]:
        bottlenecks.append("GitHub REST API burst rate limit approaching ceiling (>50% hourly quota).")
    if git_storage_mb_month > 500.0:
        bottlenecks.append("Git repository monthly growth exceeds 500 MB; move raw bundles to Releases/CAS mirror.")
    if ci_minutes_month > 50_000:
        bottlenecks.append("Central CI verification queue would bottleneck; offload proof replay to volunteer workers.")
    if not bottlenecks:
        bottlenecks.append("Within comfortable free-tier public-repo operating headroom under batched static architecture.")

    mitigations = [
        "Serve task indexes via cached static GitHub Pages/CDN (zero per-worker Issue API polling).",
        "Batch reviewed data commits rather than one Pages rebuild per submission.",
        "Push large verification bundles/raw samples to GitHub Releases or external CAS mirrors (keep Git repo lean).",
        "Distribute Lean replay across independent pull-based verifier workers emitting asymmetric receipts.",
    ]

    return {
        "analytical_projection_only": True,
        "active_contributors": active_contributors,
        "assumptions": assumptions,
        "submissions_per_day": submissions_day,
        "github_api_calls_per_day": api_calls_day,
        "peak_api_calls_per_hour_3x_burst": round(peak_api_calls_hour, 1),
        "github_api_rate_limit_headroom_pct": api_headroom_pct,
        "ci_minutes_per_month": ci_minutes_month,
        "git_storage_mb_per_month": git_storage_mb_month,
        "release_storage_mb_per_month": release_storage_mb_month,
        "projected_usd_month_free_tier": free_tier_usd_month,
        "projected_usd_month_paid_if_metered": paid_usd_month,
        "bottlenecks": bottlenecks,
        "mitigations": mitigations,
    }


# ---------------------------------------------------------------------------
# 6. Local synthetic-operator end-to-end demonstration
# ---------------------------------------------------------------------------

def run_synthetic_network_demo(tmp_dir: Path) -> dict[str, Any]:
    """Run an offline synthetic-operator demo using ephemeral Ed25519 keys (zero prod creds)."""
    td = Path(tmp_dir)
    td.mkdir(parents=True, exist_ok=True)

    # Ephemeral synthetic identities across 3 distinct orgs + 1 GPU operator org.
    a_priv, a_pub = t_signing.generate_ed25519_keypair(td, "syn-alpha")
    b_priv, b_pub = t_signing.generate_ed25519_keypair(td, "syn-beta")
    c_priv, c_pub = t_signing.generate_ed25519_keypair(td, "syn-gamma")
    g1_priv, g1_pub = t_signing.generate_ed25519_keypair(td, "syn-gpu1")
    g2_priv, g2_pub = t_signing.generate_ed25519_keypair(td, "syn-gpu2")

    reg = OperatorRegistry()
    reg.register(VerificationOperator("op-alpha", "org-alpha", "syn-alpha", "Ed25519", "independent_verification_worker", a_pub.read_text("utf-8")))
    reg.register(VerificationOperator("op-beta", "org-beta", "syn-beta", "Ed25519", "independent_verification_worker", b_pub.read_text("utf-8")))
    reg.register(VerificationOperator("op-gamma", "org-gamma", "syn-gamma", "Ed25519", "independent_verification_worker", c_pub.read_text("utf-8")))
    reg.register(VerificationOperator("gpu-1", "org-gpu-1", "syn-gpu1", "Ed25519", "approved_gpu_operator", g1_pub.read_text("utf-8")))
    reg.register(VerificationOperator("gpu-2", "org-gpu-2", "syn-gpu2", "Ed25519", "approved_gpu_operator", g2_pub.read_text("utf-8")))

    net = DecentralisedVerifierNetwork(reg, min_distinct_orgs=2)
    payload = b'{"race_id":"M03","ops":48}'
    sub_id = compute_submission_id(payload, "M03", 1)
    job_ok = VerificationJob(
        job_id="JOB-M03-001",
        submission_id=sub_id,
        submission_sha256=sha256_bytes(payload),
        race_id="M03",
        spec_version=1,
        toolchain_version="lean4:4.14.0",
        cost_metric="binary_add_sub_ops",
        created_at_utc="2026-12-28T16:00:00Z",
    )
    res_dig = sha256_bytes(b"proved:M03:48")

    r_alpha = sign_network_receipt(
        job=job_ok, verifier_id="op-alpha", operator_org="org-alpha", key_id="syn-alpha",
        private_key_path=a_priv, result_digest=res_dig, derived_cost=48,
        formal_proof_present=True, formal_proof_status="proved",
    )
    r_beta = sign_network_receipt(
        job=job_ok, verifier_id="op-beta", operator_org="org-beta", key_id="syn-beta",
        private_key_path=b_priv, result_digest=res_dig, derived_cost=48,
        formal_proof_present=True, formal_proof_status="proved",
    )
    r_local = sign_network_receipt(
        job=job_ok, verifier_id="op-gamma", operator_org="org-gamma", key_id="syn-gamma",
        private_key_path=c_priv, result_digest=res_dig, derived_cost=48,
        formal_proof_present=True, formal_proof_status="proved",
        acceptance_tier="permissionless_replay",
    )
    agg_ok = net.aggregate_job(job_ok, [r_alpha, r_beta, r_local], contributor_org="org-contrib")

    # Separate GPU benchmark replication across 2 distinct approved GPU orgs.
    gb1 = sign_gpu_benchmark_receipt(
        job=job_ok, operator_id="gpu-1", operator_org="org-gpu-1", key_id="syn-gpu1",
        private_key_path=g1_priv, hardware_class="synthetic-gpu", precision="bf16",
        median_ratio=1.18, ci95_low=1.12, ci95_high=1.24, includes_backward=True,
    )
    gb2 = sign_gpu_benchmark_receipt(
        job=job_ok, operator_id="gpu-2", operator_org="org-gpu-2", key_id="syn-gpu2",
        private_key_path=g2_priv, hardware_class="synthetic-gpu", precision="bf16",
        median_ratio=1.16, ci95_low=1.10, ci95_high=1.22, includes_backward=True,
    )
    gpu_agg = net.aggregate_gpu_benchmark(job_ok, [gb1, gb2])

    return {
        "synthetic_demo_only": True,
        "aggregation": agg_ok,
        "gpu_aggregation": gpu_agg,
        "scale_projections": {
            "100": project_github_scale(100),
            "1000": project_github_scale(1000),
            "10000": project_github_scale(10000),
        },
    }
