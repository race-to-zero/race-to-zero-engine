# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Deterministic event-sourced record, timing, correction, and points engine.

Scientific contract (Race-to-Zero-Agent.md §5, §6, §8):
- ONLY a formally proved strict reduction in the frozen work metric on the same
  (race_id, spec_version) earns a record.
- Progress = 100 * (1 - cost / baseline_cost).
- Ties preserve the earlier record. Unrelated metrics/versions are never pooled.
- A faster equal-work result updates GPU timing ONLY (no record).
- A slower proved reduction retains its record and visibly shows its regression.
- Failed proof, missing backward gradients, changed precision, omitted slow cases,
  or invalid zero-threshold checks block claims.
- One operator = provisional; >= 2 independent operators on matching hardware =
  reproduced (gain claimed only when both 95% CIs lie strictly above 1.0x).
- Pilot points: 100 proved step, 25 documented assist, 10 independent reproduction,
  50 confirmed bug. Split-batch bundling awards ONE 100-pt credit for the best
  valid plan in a batch. Duplicate, self-replication, self-assist, and circular
  credit are blocked.
- Disputes freeze awards; withdrawals reverse records and awards with a linked
  correction entry, trigger descendant recheck, and recompute the entire graph
  and point totals deterministically from the append-only event stream.
"""

from __future__ import annotations

import hashlib
import hmac
import json
import math
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable

from tools.identity import AuthorshipMode, normalize_owner_id
from tools.intake import IntakeValidationError, parse_strict_json

_VALID_REPLAY_MODES: frozenset[str] = frozenset({"development", "production"})
_FORBIDDEN_PROD_PROVENANCE_RE = re.compile(
    r"(?:dev_fixture|development_only|synthetic|mock|fake)",
    re.IGNORECASE,
)

POINTS_PROVED_STEP = 100
POINTS_LOWER_BOUND_STEP = 100
POINTS_ASSIST = 25
POINTS_REPRODUCTION = 10
POINTS_CONFIRMED_BUG = 50
EVENT_SCHEMA_VERSION = "rtz-event-v1"
REVALIDATION_RECEIPT_SCHEMA = "rtz-revalidation-receipt-v1"
ALLOWED_REVALIDATION_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")

_EVENT_TYPE_PRECEDENCE: dict[str, int] = {
    "agent_identity_reconciled": 5,
    "race_registered": 10,
    "plan_evaluated": 20,
    "lower_bound_evaluated": 25,
    "gpu_timing_recorded": 30,
    "assist_recorded": 40,
    "independent_reproduction": 40,
    "bug_confirmed": 40,
    "entry_disputed": 50,
    "entry_withdrawn": 60,
    "bound_withdrawn": 65,
    "descendant_revalidated": 70,
    "entry_reinstated": 80,
    "job_revoked": 90,
    "timing_invalidated": 90,
    "optimiser_registered": 95,
    "optimiser_evaluated": 96,
    "optimiser_reproduced": 97,
    "optimiser_revoked": 98,
    "optimiser_classification_reconciled": 98,
    "rsi_generation_recorded": 99,
    "log_recorded": 100,
}

_REVALIDATION_RECEIPT_REQUIRED_KEYS: frozenset[str] = frozenset(
    {
        "schema_version",
        "entry_id",
        "submission_sha256",
        "race_id",
        "spec_version",
        "contract_sha256",
        "applicable_invalidation_event_id",
        "checker_version",
        "toolchain_version",
        "theorem",
        "axioms",
        "recomputed_work_cost",
        "replay_result",
        "verifier_id",
        "verifier_provenance",
    }
)
_REVALIDATION_RECEIPT_OPTIONAL_KEYS: frozenset[str] = frozenset(
    {"verifier_owner_id", "signature"}
)
_REVALIDATION_RECEIPT_ALLOWED_KEYS: frozenset[str] = (
    _REVALIDATION_RECEIPT_REQUIRED_KEYS | _REVALIDATION_RECEIPT_OPTIONAL_KEYS
)


@dataclass(frozen=True)
class AwardEligibilityPolicy:
    """Single declarative policy governing award eligibility across all event types."""

    kind: str
    points: int
    allowed_target_decisions: frozenset[str] | None  # None = independent of target entry
    requires_distinct_owner: bool
    requires_own_evidence: str
    withdrawn_target_status: str | None  # "reversed" | None (retained)
    suspended_target_status: str | None  # "frozen" | None (retained)


ELIGIBILITY_MATRIX: dict[str, AwardEligibilityPolicy] = {
    "proved_step": AwardEligibilityPolicy(
        kind="proved_step",
        points=POINTS_PROVED_STEP,
        allowed_target_decisions=frozenset({"accepted_record"}),
        requires_distinct_owner=False,
        requires_own_evidence="formal_proof_strict_reduction",
        withdrawn_target_status="reversed",
        suspended_target_status="frozen",
    ),
    "assist": AwardEligibilityPolicy(
        kind="assist",
        points=POINTS_ASSIST,
        allowed_target_decisions=frozenset({"accepted_record"}),
        requires_distinct_owner=True,
        requires_own_evidence="documented_assist",
        withdrawn_target_status="reversed",
        suspended_target_status="frozen",
    ),
    "reproduction": AwardEligibilityPolicy(
        kind="reproduction",
        points=POINTS_REPRODUCTION,
        allowed_target_decisions=frozenset(
            {"accepted_record", "accepted_equal_work", "accepted_timing_only"}
        ),
        requires_distinct_owner=True,
        requires_own_evidence="independent_reproduction_evidence",
        withdrawn_target_status="reversed",
        suspended_target_status="frozen",
    ),
    "confirmed_bug": AwardEligibilityPolicy(
        kind="confirmed_bug",
        points=POINTS_CONFIRMED_BUG,
        allowed_target_decisions=None,
        requires_distinct_owner=False,
        requires_own_evidence="confirmed_bug",
        withdrawn_target_status=None,
        suspended_target_status=None,
    ),
    "lower_bound_step": AwardEligibilityPolicy(
        kind="lower_bound_step",
        points=POINTS_LOWER_BOUND_STEP,
        allowed_target_decisions=frozenset({"accepted_lower_bound"}),
        requires_distinct_owner=False,
        requires_own_evidence="formal_lower_bound_strict_increase",
        withdrawn_target_status="reversed",
        suspended_target_status="frozen",
    ),
}


def _is_exact_int(value: Any) -> bool:
    return type(value) is int


def _is_finite_number(value: Any) -> bool:
    return type(value) in (int, float) and math.isfinite(value)


def _strict_bool(
    mapping: dict[str, Any],
    key: str,
    *,
    required_affirmative: bool = False,
    optional_default: bool | None = None,
) -> tuple[bool, bool, str | None]:
    """Read a strictly typed boolean from ``mapping`` without conflating absent and null.

    Returns ``(value, is_valid, error_code)``:
    - Present with explicit ``None`` -> ``(False, False, f"explicit_null_evidence:{key}")``
    - Present with non-bool -> ``(False, False, f"non_boolean_evidence:{key}")``
    - Absent with ``required_affirmative=True`` (or ``optional_default=None``)
      -> ``(False, False, f"missing_affirmative_evidence:{key}")``
    - Absent with non-None ``optional_default`` -> ``(optional_default, True, None)``
    - Present with strict ``bool`` -> ``(val, True, None)``
    """
    if key in mapping:
        val = mapping[key]
        if val is None:
            return False, False, f"explicit_null_evidence:{key}"
        if type(val) is not bool:
            return False, False, f"non_boolean_evidence:{key}"
        return val, True, None
    if required_affirmative or optional_default is None:
        return False, False, f"missing_affirmative_evidence:{key}"
    return optional_default, True, None


def _event_order_key(ev: dict[str, Any]) -> tuple[str, int, str]:
    ev_type = str(ev.get("type", ""))
    return (
        str(ev.get("recorded_at", "")),
        _EVENT_TYPE_PRECEDENCE.get(ev_type, 50),
        str(ev.get("event_id", "")),
    )


def compute_revalidation_receipt_sha256(receipt: dict[str, Any]) -> str:
    """Compute canonical SHA-256 over a revalidation receipt excluding optional signature."""
    body = {k: v for k, v in receipt.items() if k != "signature"}
    canon = json.dumps(
        body,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")
    return hashlib.sha256(canon).hexdigest()


def build_revalidation_receipt(
    *,
    entry_id: str,
    submission_sha256: str,
    race_id: str,
    spec_version: int,
    contract_sha256: str,
    applicable_invalidation_event_id: str,
    checker_version: str,
    toolchain_version: str,
    theorem: str,
    axioms: list[str] | tuple[str, ...],
    recomputed_work_cost: int,
    replay_result: str = "proved",
    verifier_id: str,
    verifier_provenance: str | dict[str, Any],
    verifier_owner_id: str | int | None = None,
    signature: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], str]:
    """Construct a canonical `rtz-revalidation-receipt-v1` dict and its SHA-256 digest."""
    receipt: dict[str, Any] = {
        "schema_version": REVALIDATION_RECEIPT_SCHEMA,
        "entry_id": entry_id,
        "submission_sha256": submission_sha256,
        "race_id": race_id,
        "spec_version": spec_version,
        "contract_sha256": contract_sha256,
        "applicable_invalidation_event_id": applicable_invalidation_event_id,
        "checker_version": checker_version,
        "toolchain_version": toolchain_version,
        "theorem": theorem,
        "axioms": list(axioms),
        "recomputed_work_cost": recomputed_work_cost,
        "replay_result": replay_result,
        "verifier_id": verifier_id,
        "verifier_provenance": verifier_provenance,
    }
    if verifier_owner_id is not None:
        receipt["verifier_owner_id"] = normalize_owner_id(verifier_owner_id)
    digest = compute_revalidation_receipt_sha256(receipt)
    if signature is not None:
        receipt["signature"] = signature
    return receipt, digest


def _has_active_verifier_key(keyring: Any) -> bool:
    if not isinstance(keyring, dict):
        return False
    keys = keyring.get("keys")
    if not isinstance(keys, list):
        return False
    for entry in keys:
        if (
            isinstance(entry, dict)
            and entry.get("status") == "active"
            and isinstance(entry.get("roles"), list)
            and "verifier" in entry["roles"]
        ):
            return True
    return False


def _load_gpu_benchmarking_state() -> str:
    try:
        from security.capabilities import get_capability, load_capabilities

        caps = load_capabilities()
        return str(get_capability("gpu_benchmarking", doc=caps)["status"])
    except Exception as exc:
        raise ScoringError(f"Failed to load authoritative gpu_benchmarking capability: {exc}") from exc


def _validate_revalidation_receipt(
    ev: dict[str, Any],
    *,
    raw_target: dict[str, Any] | None,
    race_spec: RaceSpec | None,
    ancestor_withdrawal_events_at_time: set[str],
    latest_invalidation_event_id_at_time: str | None,
    verifier_keyring: dict[str, Any] | None = None,
    mode: str = "development",
) -> tuple[bool, str | None]:
    """Verify an authoritative offline `rtz-revalidation-receipt-v1` against full ancestry & contract."""
    if raw_target is None:
        return False, "unknown_entry"
    pv, ok_pv, err_pv = _strict_bool(ev, "revalidation_proof_verified", required_affirmative=True)
    if not ok_pv:
        return False, err_pv
    if not pv:
        return False, "revalidation_proof_failed"

    ev_sha = ev.get("revalidation_receipt_sha256")
    if type(ev_sha) is not str or not _SHA256_HEX_RE.fullmatch(ev_sha):
        return False, "invalid_revalidation_receipt_sha256"

    receipt = ev.get("revalidation_receipt")
    if type(receipt) is not dict:
        return False, "missing_revalidation_receipt_object"
    if receipt.get("schema_version") != REVALIDATION_RECEIPT_SCHEMA:
        return False, "invalid_revalidation_receipt_schema_version"

    missing_keys = sorted(_REVALIDATION_RECEIPT_REQUIRED_KEYS - set(receipt.keys()))
    if missing_keys:
        return False, f"incomplete_revalidation_receipt:missing={','.join(missing_keys)}"
    extra_keys = sorted(set(receipt.keys()) - _REVALIDATION_RECEIPT_ALLOWED_KEYS)
    if extra_keys:
        return False, f"invalid_revalidation_receipt_fields:{','.join(extra_keys)}"

    # Non-empty string checks on metadata bindings.
    for s_key in ("checker_version", "toolchain_version", "theorem", "verifier_id", "contract_sha256", "applicable_invalidation_event_id"):
        val = receipt.get(s_key)
        if type(val) is not str or not val.strip():
            return False, f"invalid_revalidation_receipt_{s_key}"
    prov = receipt.get("verifier_provenance")
    if not ((type(prov) is str and bool(prov.strip())) or (type(prov) is dict and bool(prov))):
        return False, "invalid_revalidation_receipt_verifier_provenance"

    # Canonical target, race, spec, submission, theorem, and contract bindings.
    if receipt["entry_id"] != str(ev.get("entry_id")) or receipt["entry_id"] != str(raw_target.get("entry_id")):
        return False, "revalidation_entry_id_mismatch"
    sub_sha = receipt.get("submission_sha256")
    target_digest = raw_target.get("plan_digest")
    if type(sub_sha) is not str or not _SHA256_HEX_RE.fullmatch(sub_sha) or sub_sha != target_digest:
        return False, "revalidation_submission_sha256_mismatch"
    if receipt["race_id"] != str(raw_target.get("race_id")) or receipt["race_id"] != str(ev.get("race_id")):
        return False, "revalidation_race_id_mismatch"
    r_sv = receipt.get("spec_version")
    if not _is_exact_int(r_sv) or r_sv != raw_target.get("spec_version") or r_sv != ev.get("spec_version"):
        return False, "revalidation_spec_version_mismatch"

    if race_spec is not None:
        expected_contract = race_spec.metadata.get("contract_sha256") or race_spec.baseline_plan_digest
        if expected_contract and receipt["contract_sha256"] != expected_contract:
            return False, "revalidation_contract_sha256_mismatch"

    target_thm = raw_target.get("theorem")
    if type(target_thm) is str and target_thm.strip() and receipt["theorem"] != target_thm:
        return False, "revalidation_theorem_mismatch"

    # Replay result & exact cost consistency.
    if receipt.get("replay_result") != "proved":
        return False, f"revalidation_replay_result_not_proved:{receipt.get('replay_result')!r}"

    rev_cost = receipt.get("recomputed_work_cost")
    target_cost = raw_target.get("work_cost")
    if not _is_exact_int(rev_cost) or rev_cost < 0:
        return False, "invalid_revalidated_cost"
    if not _is_exact_int(target_cost) or rev_cost != target_cost:
        return False, "revalidated_cost_mismatch"
    for alias_key in ("revalidated_cost", "recomputed_cost"):
        if alias_key in ev and ev[alias_key] is not None:
            if not _is_exact_int(ev[alias_key]) or ev[alias_key] != rev_cost:
                return False, f"{alias_key}_mismatch"

    # Axioms check (strict list of strings within allowed Lean standard axioms).
    axioms = receipt.get("axioms")
    if not isinstance(axioms, list) or not all(type(ax) is str for ax in axioms):
        return False, "missing_or_invalid_revalidation_axioms"
    disallowed = [ax for ax in axioms if ax not in ALLOWED_REVALIDATION_AXIOMS]
    if disallowed:
        return False, f"disallowed_revalidation_axioms:{','.join(sorted(disallowed))}"
    if "axioms" in ev and ev["axioms"] is not None:
        if ev["axioms"] != axioms:
            return False, "revalidation_axioms_mismatch"

    # Production mode requires an approved keyring with an active verifier key,
    # non-synthetic provenance, and numeric independent verifier_owner_id.
    if mode == "production":
        if not _has_active_verifier_key(verifier_keyring):
            return False, "missing_approved_verifier_keyring"
        prov_text = (
            prov
            if type(prov) is str
            else json.dumps(prov, sort_keys=True, ensure_ascii=True)
        )
        if _FORBIDDEN_PROD_PROVENANCE_RE.search(prov_text):
            return False, "forbidden_non_production_verifier_provenance"
        if "verifier_owner_id" not in receipt or receipt["verifier_owner_id"] is None:
            return False, "missing_verifier_owner_id"

    # Independence check: reject explicit self-revalidation by the same numeric owner_id.
    if "verifier_owner_id" in receipt and receipt["verifier_owner_id"] is not None:
        try:
            v_oid = normalize_owner_id(receipt["verifier_owner_id"])
        except Exception:
            return False, "invalid_verifier_owner_id"
        if v_oid == str(raw_target.get("owner_id", "")):
            return False, "self_revalidation_blocked"

    # Bind to the actual latest ancestral invalidation event ID at or before this event!
    app_inv_id = receipt["applicable_invalidation_event_id"]
    if app_inv_id not in ancestor_withdrawal_events_at_time:
        return False, "revalidation_unknown_ancestor_invalidation_event"
    if latest_invalidation_event_id_at_time is None or app_inv_id != latest_invalidation_event_id_at_time:
        return False, "stale_revalidation_invalidation_event_id"

    # Canonical digest verification (constant-time compare).
    try:
        canonical_digest = compute_revalidation_receipt_sha256(receipt)
    except (ValueError, TypeError):
        return False, "non_canonical_revalidation_receipt"
    if not hmac.compare_digest(canonical_digest, ev_sha):
        return False, "revalidation_receipt_sha256_mismatch"

    # Offline cryptographic signature check (mandatory in production mode; zero network calls).
    sig_present = "signature" in receipt and receipt["signature"] is not None
    if mode == "production" or verifier_keyring is not None:
        if not sig_present:
            return False, "missing_revalidation_signature"
        from transparency.signing import verify_receipt_signature

        sig_ok, sig_err = verify_receipt_signature(receipt, verifier_keyring, required_role="verifier")
        if not sig_ok:
            return False, f"invalid_revalidation_signature:{sig_err}"
    elif sig_present and type(receipt["signature"]) is not dict:
        return False, "invalid_revalidation_signature_block"

    return True, None


def evaluate_award_eligibility(
    kind: str,
    *,
    actor_owner_id: str,
    target_entry: dict[str, Any] | None = None,
    raw_target: dict[str, Any] | None = None,
    record: dict[str, Any] | None = None,
) -> tuple[bool, str | None, str | None]:
    """Centralized single-source-of-truth eligibility check for all award kinds.

    Returns ``(eligible, award_status, block_reason)`` where ``award_status`` is
    one of ``"active" | "frozen" | "reversed"`` when ``eligible`` is ``True``.
    """
    policy = ELIGIBILITY_MATRIX.get(kind)
    if policy is None:
        return False, None, f"unknown_award_kind:{kind}"
    rec = record or {}

    if kind == "confirmed_bug":
        confirmed, ok_type, err_code = _strict_bool(rec, "confirmed", required_affirmative=True)
        if not ok_type:
            return False, None, err_code
        if not confirmed:
            return False, None, "unconfirmed_bug"
        return True, "active", None

    if target_entry is None:
        return False, None, "unknown_entry"

    target_owner = str(target_entry.get("owner_id", ""))
    if policy.requires_distinct_owner and actor_owner_id == target_owner:
        reason = "self_assist_blocked" if kind == "assist" else "self_replication_blocked"
        return False, None, reason

    # Check actor's own qualifying affirmative evidence before inspecting target status.
    if kind == "assist":
        documented, ok_doc, err_doc = _strict_bool(rec, "documented", required_affirmative=True)
        if not ok_doc:
            return False, None, err_doc
        if not documented:
            return False, None, "undocumented_assist"
        if "reason" in rec and (type(rec["reason"]) is not str or not rec["reason"].strip()):
            return False, None, "missing_assist_evidence"
    elif kind == "reproduction":
        rep_ver, ok_rv, err_rv = _strict_bool(rec, "reproduction_verified", required_affirmative=True)
        if not ok_rv:
            return False, None, err_rv
        if not rep_ver:
            return False, None, "unverified_reproduction"
        chk_ok, ok_chk, err_chk = _strict_bool(rec, "checks_passed", required_affirmative=True)
        if not ok_chk:
            return False, None, err_chk
        if not chk_ok:
            return False, None, "reproduction_checks_failed"
        hw_ok, ok_hw, err_hw = _strict_bool(rec, "matching_hardware", optional_default=False)
        if not ok_hw:
            return False, None, err_hw
        replayed, ok_rp, err_rp = _strict_bool(rec, "proof_replayed", optional_default=False)
        if not ok_rp:
            return False, None, err_rp
        formal_ok = rec.get("reproduction_kind") == "formal_proof" and replayed
        if not (hw_ok or formal_ok):
            return False, None, "hardware_mismatch"

    decision = str(target_entry.get("decision", ""))
    status = str(target_entry.get("status", ""))
    rt = raw_target or {}

    # Withdrawn targets never pay active points; preserve reversed audit row ONLY
    # if the target had previously been formally proved with strict affirmative bools.
    if decision == "withdrawn":
        was_proved, ok_pv, _ = _strict_bool(rt, "proof_verified", required_affirmative=True)
        had_prior, ok_hp, _ = _strict_bool(rt, "had_prior_record", optional_default=True)
        if ok_pv and ok_hp and was_proved and (kind not in ("assist", "proved_step") or had_prior):
            return True, policy.withdrawn_target_status or "reversed", None
        return False, None, "ineligible_target_decision:withdrawn_unproved"

    assert policy.allowed_target_decisions is not None
    if decision not in policy.allowed_target_decisions:
        return False, None, f"ineligible_target_decision:{decision}"

    if status == "suspended" and policy.suspended_target_status is not None:
        return True, policy.suspended_target_status, None
    return True, "active", None

BLOCKED_EVENT_TYPES: frozenset[str] = frozenset(
    {
        "moderator_award",
        "moderator_override",
        "volume_bonus",
        "reaction_bonus",
        "compute_spend_bonus",
        "unverified_claim",
    }
)
BLOCKED_EVENT_FIELDS: frozenset[str] = BLOCKED_EVENT_TYPES
_VALID_AUTHORSHIP_MODES: frozenset[str] = frozenset(m.value for m in AuthorshipMode)

UNPAID_SHORT_NOTICE = "Participation is unpaid. Your usual AI costs apply."
UNPAID_FULL_NOTICE = (
    "Participation is unpaid. You cover your own AI use and any computing costs "
    "you choose. We offer no payment, reimbursement, prizes, equity, tokens or "
    "revenue share. Points have no monetary value. They cannot be sold, transferred "
    "or redeemed."
)


class ScoringError(ValueError):
    """Raised when an event violates the scoring ledger schema or invariants."""


@dataclass
class RaceSpec:
    race_id: str
    spec_version: int
    work_unit: str | None
    baseline_cost: int | None
    baseline_plan_digest: str
    timing_only: bool = False
    require_backward: bool = True
    expected_precision: str = "bf16"
    expected_cases: tuple[str, ...] = ()
    case_baselines: dict[str, int] = field(default_factory=dict)
    case_reference_costs: dict[str, int] = field(default_factory=dict)
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass
class ReplayResult:
    """Complete deterministic projection of an append-only event ledger."""

    races: dict[str, RaceSpec]
    entries: list[dict[str, Any]]
    gpu_timings: list[dict[str, Any]]
    corrections: list[dict[str, Any]]
    log: list[dict[str, Any]]
    contributors: list[dict[str, Any]]
    incumbents: dict[tuple[str, int], dict[str, Any]]
    awards: list[dict[str, Any]]
    blocked_events: list[dict[str, Any]]
    descendants_needing_recheck: list[str]
    revoked_jobs: set[str]
    revoked_entries: set[str]
    ancestors_of: dict[str, list[str]] = field(default_factory=dict)
    latest_withdrawn_ancestor_invalidation: dict[str, str] = field(default_factory=dict)
    covered_invalidations: dict[str, list[str]] = field(default_factory=dict)
    blocked_event_ids: set[str] = field(default_factory=set)
    case_incumbents: dict[tuple[str, int, str], dict[str, Any]] = field(default_factory=dict)
    aggregate_incumbents: dict[tuple[str, int], dict[str, Any]] = field(default_factory=dict)
    lower_bounds: list[dict[str, Any]] = field(default_factory=list)
    lower_bound_incumbents: dict[tuple[str, int, str | None], dict[str, Any]] = field(default_factory=dict)
    frontier_states: dict[tuple[str, int, str | None], dict[str, Any]] = field(default_factory=dict)
    race_frontier_states: dict[tuple[str, int], dict[str, Any]] = field(default_factory=dict)
    quarantined_frontiers: list[str] = field(default_factory=list)
    optimiser_events: list[dict[str, Any]] = field(default_factory=list)


def _compute_savings_pct(cost: int, baseline_cost: int) -> float:
    return round(100.0 * (1.0 - (cost / baseline_cost)), 6)


def _parse_case_cost_map(raw_map: Any, label: str) -> dict[str, int]:
    if raw_map is None:
        return {}
    if not isinstance(raw_map, dict):
        raise ScoringError(f"{label} must be a mapping of case_id -> positive int")
    parsed: dict[str, int] = {}
    for raw_k, raw_v in sorted(raw_map.items()):
        if not isinstance(raw_k, str) or not raw_k.strip():
            raise ScoringError(f"{label} key must be a non-empty string, got {raw_k!r}")
        if not _is_exact_int(raw_v) or raw_v <= 0:
            raise ScoringError(f"{label}[{raw_k!r}] must be a positive exact int, got {raw_v!r}")
        parsed[raw_k.strip()] = raw_v
    return parsed


def _recompute_aggregate_incumbent(
    race_key: tuple[str, int],
    spec: RaceSpec,
    case_incumbents: dict[tuple[str, int, str], dict[str, Any]],
    aggregate_incumbents: dict[tuple[str, int], dict[str, Any]],
) -> None:
    if not spec.case_baselines:
        return
    rid, sv = race_key
    per_case: dict[str, dict[str, Any]] = {}
    agg_cost = 0
    base_sum = 0
    for cid in sorted(spec.case_baselines):
        cbase = int(spec.case_baselines[cid])
        cref_raw = spec.case_reference_costs.get(cid)
        cref = int(cref_raw) if cref_raw is not None else None
        cinc = case_incumbents.get((rid, sv, cid))
        best = cbase
        source = "frozen_baseline"
        entry_id: str | None = None
        if cref is not None and cref < best:
            best = cref
            source = "verified_reference"
        if cinc is not None and int(cinc["work_cost"]) < best:
            best = int(cinc["work_cost"])
            source = "competitive_record"
            entry_id = str(cinc["entry_id"])
        per_case[cid] = {
            "cost": best,
            "baseline_cost": cbase,
            "reference_cost": cref,
            "savings_pct": _compute_savings_pct(best, cbase),
            "source": source,
            "entry_id": entry_id,
        }
        agg_cost += best
        base_sum += cbase
    aggregate_incumbents[race_key] = {
        "aggregate_cost": agg_cost,
        "baseline_cost": base_sum,
        "aggregate_savings_pct": _compute_savings_pct(agg_cost, base_sum),
        "cases": per_case,
    }


def _detect_assist_cycle(edges: dict[str, set[str]], src: str, dst: str) -> bool:
    """Return True if adding directed edge src -> dst creates a cycle."""
    if src == dst:
        return True
    stack = [dst]
    visited: set[str] = set()
    while stack:
        cur = stack.pop()
        if cur == src:
            return True
        if cur in visited:
            continue
        visited.add(cur)
        stack.extend(edges.get(cur, ()))
    return False


def load_events_jsonl(path: Path) -> list[dict[str, Any]]:
    """Read an append-only JSONL ledger using strict duplicate-key JSON parsing."""
    events: list[dict[str, Any]] = []
    text = path.read_text(encoding="utf-8")
    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        try:
            obj = parse_strict_json(stripped, max_bytes=64 * 1024, max_depth=12, max_nodes=2000)
        except IntakeValidationError as exc:
            raise ScoringError(f"{path}:{line_no}: {exc.message}") from exc
        if not isinstance(obj, dict) or "type" not in obj or "event_id" not in obj:
            raise ScoringError(f"{path}:{line_no}: Event must be an object with event_id and type")
        events.append(obj)
    return events


def write_events_jsonl(path: Path, events: Iterable[dict[str, Any]]) -> None:
    """Write events deterministically as UTF-8 JSONL."""
    lines = [
        json.dumps(ev, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        for ev in events
    ]
    payload = ("\n".join(lines) + "\n") if lines else ""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(payload, encoding="utf-8")


def _resolve_award_authorship_mode(record: Mapping[str, Any], agent_id: str) -> str:
    """Resolve canonical authorship_mode ('human'|'ai_assisted'|'agent') for an award."""
    raw = str(record.get("authorship_mode") or "").strip().lower()
    if raw in (
        AuthorshipMode.HUMAN.value,
        AuthorshipMode.AI_ASSISTED.value,
        AuthorshipMode.AGENT.value,
    ):
        return raw
    return AuthorshipMode.AGENT.value if agent_id else AuthorshipMode.HUMAN.value


def replay_events(
    events: Iterable[dict[str, Any]],
    *,
    mode: str = "development",
    verifier_keyring: dict[str, Any] | None = None,
    identity_registry_path: Path | str | None = None,
) -> ReplayResult:
    """Deterministically replay all reviewed events into records, timings, corrections, and points."""
    from tools.identity import DEFAULT_CANONICAL_IDENTITIES_PATH, load_canonical_identity_map

    if mode not in _VALID_REPLAY_MODES:
        raise ScoringError(
            f"Unsupported replay mode {mode!r}; expected one of {sorted(_VALID_REPLAY_MODES)}"
        )
    eff_id_path = (
        identity_registry_path
        if identity_registry_path is not None
        else (DEFAULT_CANONICAL_IDENTITIES_PATH if mode == "production" else None)
    )
    canon_ids = load_canonical_identity_map(eff_id_path)
    canonical_by_agent: dict[tuple[str, str], dict[str, Any]] = dict(canon_ids["by_agent_id"])
    canonical_by_owner_slot: dict[tuple[str, int], dict[str, Any]] = dict(canon_ids["by_owner_slot"])
    gpu_benchmarking_state = _load_gpu_benchmarking_state()
    event_list = list(events)
    seen_event_ids: set[str] = set()
    for ev in event_list:
        ev_id = ev.get("event_id")
        if not isinstance(ev_id, str) or not ev_id:
            raise ScoringError("Every event requires a non-empty string event_id")
        if ev_id in seen_event_ids:
            raise ScoringError(f"Duplicate event_id rejected: {ev_id}")
        seen_event_ids.add(ev_id)
        if mode == "production":
            if ev.get("is_fixture") is True or ev.get("fixture_mode") == "development_only":
                raise ScoringError("development_fixture_forbidden_in_production_replay")

    # Sort deterministically by (recorded_at, event_type_precedence, event_id).
    ordered = sorted(event_list, key=_event_order_key)

    races: dict[str, RaceSpec] = {}
    race_versions: dict[tuple[str, int], RaceSpec] = {}
    raw_entries: dict[str, dict[str, Any]] = {}
    entry_order: list[str] = []
    raw_bounds: dict[str, dict[str, Any]] = {}
    bound_order: list[str] = []
    withdrawn_bounds: dict[str, dict[str, Any]] = {}
    explicitly_closed_frontiers: set[tuple[str, int, str | None]] = set()
    disputed_entries: set[str] = set()
    withdrawn_entries: dict[str, dict[str, Any]] = {}
    corrections: list[dict[str, Any]] = []
    correction_events_raw: list[tuple[tuple[str, int, str], dict[str, Any]]] = []
    timings_by_id: dict[str, dict[str, Any]] = {}
    timing_order: list[str] = []
    repro_records: list[dict[str, Any]] = []
    assist_records: list[dict[str, Any]] = []
    bug_records: list[dict[str, Any]] = []
    log_entries: list[dict[str, Any]] = []
    optimiser_events_out: list[dict[str, Any]] = []
    optimiser_owners: dict[str, str] = {}
    optimiser_parents: dict[str, str] = {}
    revoked_jobs: set[str] = set()
    revoked_entries: set[str] = set()
    invalidated_timings: dict[str, str] = {}
    owner_meta: dict[str, dict[str, Any]] = {}
    blocked_events: list[dict[str, Any]] = []

    def _touch_owner(
        owner_id_raw: int | str,
        owner_handle: str,
        agent_id: str,
        agent_name: str,
        slot: int,
        ts: str,
        agent_status: str = "active",
    ) -> str:
        norm_id = normalize_owner_id(owner_id_raw)
        rec = owner_meta.get(norm_id)
        if rec is None:
            rec = {
                "owner_id": norm_id,
                "owner_handle": owner_handle,
                "aliases": {},
                "first_seen_at": ts,
                "last_active_at": ts,
            }
            owner_meta[norm_id] = rec
        if owner_handle:
            rec["owner_handle"] = owner_handle
        if ts:
            if not rec["first_seen_at"] or ts < rec["first_seen_at"]:
                rec["first_seen_at"] = ts
            if ts > rec["last_active_at"]:
                rec["last_active_at"] = ts
        if agent_id:
            canon_entry = canonical_by_agent.get((norm_id, agent_id))
            resolved_slot = int(canon_entry["slot"]) if canon_entry else (int(slot) if _is_exact_int(slot) else 1)
            resolved_name = str(canon_entry["agent_name"]) if canon_entry else agent_name
            resolved_status = str(canon_entry["status"]) if canon_entry else agent_status
            rec["aliases"][agent_id] = {
                "agent_id": agent_id,
                "slot": resolved_slot,
                "agent_name": resolved_name,
                "status": resolved_status,
            }
        return norm_id

    def _resolve_projected_agent_name(owner_id_str: str, agent_id_str: str, recorded_name: str, slot_num: int = 1) -> tuple[str, str | None]:
        canon_entry = (
            canonical_by_agent.get((owner_id_str, agent_id_str))
            if agent_id_str
            else canonical_by_owner_slot.get((owner_id_str, slot_num))
        )
        if canon_entry:
            cname = str(canon_entry["agent_name"])
            orig = recorded_name if recorded_name and recorded_name != cname else None
            return cname, orig
        return recorded_name, None

    def _normalize_agent_fields(ev: dict[str, Any]) -> tuple[str, int, str]:
        raw_agent_id = ev.get("agent_id")
        agent_id = "" if raw_agent_id is None else str(raw_agent_id).strip()
        raw_slot = ev.get("slot")
        slot = int(raw_slot) if _is_exact_int(raw_slot) and raw_slot >= 1 else 1
        raw_mode = ev.get("authorship_mode")
        if raw_mode is None or raw_mode == "":
            mode = AuthorshipMode.AGENT.value if agent_id else AuthorshipMode.HUMAN.value
        else:
            mode = str(raw_mode)
            if mode not in _VALID_AUTHORSHIP_MODES:
                raise ScoringError(f"Invalid authorship_mode: {raw_mode!r}")
        return agent_id, slot, mode

    def _find_blocked_field(ev: dict[str, Any]) -> str | None:
        for field_name in sorted(BLOCKED_EVENT_FIELDS):
            if field_name in ev and ev[field_name] not in (None, False, 0, ""):
                return field_name
        return None

    # Pass 1: gather races, submissions, timings, disputes, withdrawals, revocations, logs.
    revalidation_events: list[dict[str, Any]] = []
    for ev in ordered:
        ev_type = ev.get("type")
        ts = str(ev.get("recorded_at", ""))

        if "schema_version" in ev and ev["schema_version"] != EVENT_SCHEMA_VERSION:
            raise ScoringError(
                f"Unsupported event schema_version {ev['schema_version']!r}; expected {EVENT_SCHEMA_VERSION!r}"
            )

        if ev_type in BLOCKED_EVENT_TYPES:
            blocked_events.append(
                {
                    "event_id": str(ev["event_id"]),
                    "reason": f"blocked_event_type:{ev_type}",
                }
            )
            continue

        if ev_type == "agent_identity_reconciled":
            norm_owner = normalize_owner_id(ev["owner_id"])
            rec_slot = int(ev.get("slot") or 1)
            rec_aid = str(ev.get("agent_id") or f"agt_{norm_owner}_s{rec_slot}").strip()
            rec_name = str(ev.get("canonical_agent_name") or ev.get("agent_name") or "").strip().upper()
            if rec_aid and rec_name:
                entry = {
                    "owner_id": norm_owner,
                    "agent_id": rec_aid,
                    "slot": rec_slot,
                    "agent_name": rec_name,
                    "status": str(ev.get("status") or "active"),
                    "security_reviewer_privileges": False,
                }
                canonical_by_agent[(norm_owner, rec_aid)] = entry
                canonical_by_owner_slot[(norm_owner, rec_slot)] = entry
                _touch_owner(
                    norm_owner,
                    str(ev.get("owner_handle", "")),
                    rec_aid,
                    rec_name,
                    rec_slot,
                    ts,
                    agent_status=entry["status"],
                )
            continue

        if ev_type == "race_registered":
            race_id = str(ev["race_id"])
            raw_sv = ev.get("spec_version")
            if not _is_exact_int(raw_sv) or raw_sv < 1:
                raise ScoringError(f"spec_version for {race_id} must be a positive int, got {raw_sv!r}")
            spec_version = raw_sv
            baseline_cost = ev.get("baseline_cost")
            if baseline_cost is not None and (not _is_exact_int(baseline_cost) or baseline_cost <= 0):
                raise ScoringError(f"baseline_cost for {race_id} v{spec_version} must be a positive int or None")
            timing_only, ok_to, err_to = _strict_bool(ev, "timing_only", optional_default=False)
            if not ok_to:
                raise ScoringError(f"Invalid timing_only ({err_to}) for {race_id} v{spec_version}")
            require_backward, ok_rb, err_rb = _strict_bool(ev, "require_backward", optional_default=True)
            if not ok_rb:
                raise ScoringError(f"Invalid require_backward ({err_rb}) for {race_id} v{spec_version}")
            case_baselines = _parse_case_cost_map(
                ev.get("case_baselines"), f"case_baselines for {race_id} v{spec_version}"
            )
            case_reference_costs = _parse_case_cost_map(
                ev.get("case_reference_costs"),
                f"case_reference_costs for {race_id} v{spec_version}",
            )
            if case_baselines and baseline_cost is not None and sum(case_baselines.values()) != baseline_cost:
                raise ScoringError(
                    f"case_baselines sum ({sum(case_baselines.values())}) != baseline_cost "
                    f"({baseline_cost}) for {race_id} v{spec_version}"
                )
            if case_baselines and case_reference_costs:
                unknown_ref = sorted(set(case_reference_costs.keys()) - set(case_baselines.keys()))
                if unknown_ref:
                    raise ScoringError(
                        f"case_reference_costs has unknown cases {unknown_ref} for {race_id} v{spec_version}"
                    )
            spec = RaceSpec(
                race_id=race_id,
                spec_version=spec_version,
                work_unit=ev.get("work_unit"),
                baseline_cost=baseline_cost,
                baseline_plan_digest=str(ev.get("baseline_plan_digest", "")),
                timing_only=timing_only,
                require_backward=require_backward,
                expected_precision=str(ev.get("expected_precision", "bf16")),
                expected_cases=tuple(ev.get("expected_cases", ())),
                case_baselines=case_baselines,
                case_reference_costs=case_reference_costs,
                metadata=dict(ev.get("metadata", {})),
            )
            races[race_id] = spec
            race_versions[(race_id, spec_version)] = spec

        elif ev_type == "plan_evaluated":
            bad_field = _find_blocked_field(ev)
            if bad_field is not None:
                blocked_events.append({"event_id": str(ev["event_id"]), "reason": f"blocked_event_field:{bad_field}"})
                continue
            entry_id = str(ev["entry_id"])
            if entry_id in raw_entries:
                raise ScoringError(f"Duplicate entry_id: {entry_id}")
            agent_id, slot, authorship_mode_val = _normalize_agent_fields(ev)
            norm_owner = _touch_owner(
                ev["owner_id"],
                str(ev.get("owner_handle", "")),
                agent_id,
                str(ev.get("agent_name", "")),
                slot,
                ts,
            )
            rec = dict(ev)
            rec["owner_id"] = norm_owner
            rec["agent_id"] = agent_id
            rec["slot"] = slot
            rec["authorship_mode"] = authorship_mode_val
            raw_entries[entry_id] = rec
            entry_order.append(entry_id)

        elif ev_type == "gpu_timing_recorded":
            timing_id = str(ev["timing_id"])
            if timing_id in timings_by_id:
                raise ScoringError(f"Duplicate timing_id: {timing_id}")
            timings_by_id[timing_id] = dict(ev)
            timing_order.append(timing_id)

        elif ev_type == "independent_reproduction":
            bad_field = _find_blocked_field(ev)
            if bad_field is not None:
                blocked_events.append({"event_id": str(ev["event_id"]), "reason": f"blocked_event_field:{bad_field}"})
                continue
            agent_id, slot, authorship_mode_val = _normalize_agent_fields(ev)
            norm_owner = _touch_owner(
                ev["owner_id"],
                str(ev.get("owner_handle", "")),
                agent_id,
                str(ev.get("agent_name", "")),
                slot,
                ts,
            )
            rec = dict(ev)
            rec["owner_id"] = norm_owner
            rec["agent_id"] = agent_id
            rec["slot"] = slot
            rec["authorship_mode"] = authorship_mode_val
            repro_records.append(rec)

        elif ev_type == "assist_recorded":
            bad_field = _find_blocked_field(ev)
            if bad_field is not None:
                blocked_events.append({"event_id": str(ev["event_id"]), "reason": f"blocked_event_field:{bad_field}"})
                continue
            agent_id, slot, authorship_mode_val = _normalize_agent_fields(ev)
            norm_owner = _touch_owner(
                ev["owner_id"],
                str(ev.get("owner_handle", "")),
                agent_id,
                str(ev.get("agent_name", "")),
                slot,
                ts,
            )
            rec = dict(ev)
            rec["owner_id"] = norm_owner
            rec["agent_id"] = agent_id
            rec["slot"] = slot
            rec["authorship_mode"] = authorship_mode_val
            assist_records.append(rec)

        elif ev_type == "bug_confirmed":
            bad_field = _find_blocked_field(ev)
            if bad_field is not None:
                blocked_events.append({"event_id": str(ev["event_id"]), "reason": f"blocked_event_field:{bad_field}"})
                continue
            agent_id, slot, authorship_mode_val = _normalize_agent_fields(ev)
            norm_owner = _touch_owner(
                ev["owner_id"],
                str(ev.get("owner_handle", "")),
                agent_id,
                str(ev.get("agent_name", "")),
                slot,
                ts,
            )
            rec = dict(ev)
            rec["owner_id"] = norm_owner
            rec["agent_id"] = agent_id
            rec["slot"] = slot
            rec["authorship_mode"] = authorship_mode_val
            bug_records.append(rec)

        elif ev_type == "entry_disputed":
            correction_events_raw.append((_event_order_key(ev), dict(ev)))

        elif ev_type == "entry_reinstated":
            cleared, ok_clr, err_clr = _strict_bool(ev, "parent_recheck_cleared", optional_default=False)
            if not ok_clr:
                raise ScoringError(f"Invalid parent_recheck_cleared ({err_clr}) on {ev['event_id']}")
            correction_events_raw.append((_event_order_key(ev), dict(ev)))

        elif ev_type == "descendant_revalidated":
            correction_events_raw.append((_event_order_key(ev), dict(ev)))

        elif ev_type == "entry_withdrawn":
            target = str(ev["entry_id"])
            withdrawn_entries[target] = dict(ev)
            revoked_entries.add(target)
            correction_events_raw.append((_event_order_key(ev), dict(ev)))

        elif ev_type == "lower_bound_evaluated":
            bad_field = _find_blocked_field(ev)
            if bad_field is not None:
                blocked_events.append({"event_id": str(ev["event_id"]), "reason": f"blocked_event_field:{bad_field}"})
                continue
            bound_id = str(ev["bound_id"])
            if bound_id in raw_bounds:
                raise ScoringError(f"Duplicate bound_id: {bound_id}")
            agent_id, slot, authorship_mode_val = _normalize_agent_fields(ev)
            norm_owner = _touch_owner(
                ev["owner_id"],
                str(ev.get("owner_handle", "")),
                agent_id,
                str(ev.get("agent_name", "")),
                slot,
                ts,
            )
            rec = dict(ev)
            rec["owner_id"] = norm_owner
            rec["agent_id"] = agent_id
            rec["slot"] = slot
            rec["authorship_mode"] = authorship_mode_val
            raw_bounds[bound_id] = rec
            bound_order.append(bound_id)

        elif ev_type == "bound_withdrawn":
            target_bid = str(ev["bound_id"])
            withdrawn_bounds[target_bid] = dict(ev)
            corrections.append(
                {
                    "id": str(ev.get("correction_id", ev["event_id"])),
                    "event_id": str(ev["event_id"]),
                    "race_id": str(ev["race_id"]),
                    "spec_version": int(ev["spec_version"]),
                    "entry_id": target_bid,
                    "previous_entry_id": ev.get("previous_entry_id"),
                    "status": "withdrawn",
                    "summary": str(ev.get("summary", f"Lower bound {target_bid} withdrawn")),
                    "changed_assumption": str(ev.get("changed_assumption", "unsound_bound")),
                    "discovered_by_handle": ev.get("discovered_by_handle"),
                    "discovered_by_agent": ev.get("discovered_by_agent"),
                    "issue_url": ev.get("issue_url"),
                    "recorded_at": ts,
                }
            )

        elif ev_type == "job_revoked":
            job_id = str(ev["job_id"])
            revoked_jobs.add(job_id)
            if ev.get("timing_id"):
                invalidated_timings[str(ev["timing_id"])] = str(ev.get("reason", "Job revoked"))
            corrections.append(
                {
                    "id": str(ev["correction_id"]),
                    "race_id": str(ev["race_id"]),
                    "spec_version": int(ev["spec_version"]),
                    "entry_id": str(ev.get("entry_id", "")),
                    "previous_entry_id": ev.get("previous_entry_id"),
                    "status": "withdrawn",
                    "summary": str(ev["summary"]),
                    "changed_assumption": str(ev["changed_assumption"]),
                    "discovered_by_handle": ev.get("discovered_by_handle"),
                    "discovered_by_agent": ev.get("discovered_by_agent"),
                    "issue_url": ev.get("issue_url"),
                    "recorded_at": ts,
                }
            )

        elif ev_type == "timing_invalidated":
            invalidated_timings[str(ev["timing_id"])] = str(ev.get("reason", "Timing invalidated"))
            corrections.append(
                {
                    "id": str(ev["correction_id"]),
                    "race_id": str(ev["race_id"]),
                    "spec_version": int(ev["spec_version"]),
                    "entry_id": str(ev.get("entry_id", "")),
                    "previous_entry_id": ev.get("previous_entry_id"),
                    "status": "withdrawn",
                    "summary": str(ev["summary"]),
                    "changed_assumption": str(ev["changed_assumption"]),
                    "discovered_by_handle": ev.get("discovered_by_handle"),
                    "discovered_by_agent": ev.get("discovered_by_agent"),
                    "issue_url": ev.get("issue_url"),
                    "recorded_at": ts,
                }
            )

        elif ev_type in (
            "optimiser_registered",
            "optimiser_evaluated",
            "optimiser_reproduced",
            "optimiser_revoked",
            "optimiser_classification_reconciled",
            "rsi_generation_recorded",
        ):
            # Strictly empirical RSI@home archive stream — NEVER awards Lean proof points
            # or touches algorithm incumbents (`plan_evaluated`).
            opt_id = str(ev.get("optimiser_id", "")).strip()
            if not opt_id:
                raise ScoringError(f"{ev_type} requires non-empty optimiser_id on {ev['event_id']}")
            if ev_type == "optimiser_registered":
                pid = ev.get("parent_id")
                if pid is not None and str(pid).strip():
                    pid_s = str(pid).strip()
                    if pid_s == opt_id:
                        raise ScoringError(f"Circular optimiser self-parent on {opt_id!r}")
                    # Walk ancestors to reject cycles.
                    cur: str | None = pid_s
                    seen_anc: set[str] = {opt_id}
                    while cur is not None:
                        if cur in seen_anc:
                            raise ScoringError(f"Circular optimiser lineage detected involving {opt_id!r}")
                        seen_anc.add(cur)
                        cur = optimiser_parents.get(cur)
                    optimiser_parents[opt_id] = pid_s
                if ev.get("owner_id") is not None:
                    optimiser_owners[opt_id] = str(normalize_owner_id(ev["owner_id"]))
            elif ev_type == "optimiser_reproduced":
                if ev.get("owner_id") is not None:
                    rep_owner = str(normalize_owner_id(ev["owner_id"]))
                    if rep_owner == optimiser_owners.get(opt_id):
                        raise ScoringError(f"Self-reproduction blocked for optimiser {opt_id!r}")
            optimiser_events_out.append(dict(ev))

        elif ev_type == "log_recorded":
            agent_id, slot, authorship_mode_val = _normalize_agent_fields(ev)
            norm_owner = _touch_owner(
                ev["owner_id"],
                str(ev.get("owner_handle", "")),
                agent_id,
                str(ev.get("agent_name", "")),
                slot,
                ts,
            )
            is_example, ok_ex, err_ex = _strict_bool(ev, "is_example", optional_default=False)
            if not ok_ex:
                raise ScoringError(f"Invalid is_example ({err_ex}) on {ev['event_id']}")
            log_entries.append(
                {
                    "id": str(ev["log_id"]),
                    "type": str(ev["log_type"]),
                    "race_id": str(ev["race_id"]),
                    "spec_version": int(ev["spec_version"]),
                    "entry_id": ev.get("entry_id"),
                    "parent_entry_id": ev.get("parent_entry_id"),
                    "reply_to_id": ev.get("reply_to_id"),
                    "owner_id": norm_owner,
                    "owner_handle": str(ev.get("owner_handle", "")),
                    "agent_id": agent_id,
                    "agent_name": str(ev.get("agent_name", "")),
                    "authorship_mode": authorship_mode_val,
                    "source_url": ev.get("source_url"),
                    "source_revision": ev.get("source_revision"),
                    "message": str(ev["message"]),
                    "status": str(ev.get("status", "open")),
                    "recorded_at": ts,
                    "is_example": is_example,
                }
            )
        else:
            raise ScoringError(f"Unknown event type: {ev_type!r}")

    # Pass 2: validate in-ledger ancestry (self-parent, cycles, cross-race/spec, ordering)
    # and walk FULL upward ancestry (straight through already-withdrawn intermediates!).
    for eid in entry_order:
        ev = raw_entries[eid]
        pid = ev.get("parent_id")
        if pid is None or pid == "":
            continue
        pid_str = str(pid)
        if pid_str == eid:
            raise ScoringError(f"Invalid ancestry: self-parent on entry {eid!r}")
        parent_ev = raw_entries.get(pid_str)
        if parent_ev is None:
            # Preserve compatibility with external seed/baseline parent references.
            continue
        if str(parent_ev["race_id"]) != str(ev["race_id"]):
            raise ScoringError(
                f"Invalid ancestry: cross-race parent {pid_str!r} ({parent_ev['race_id']}) "
                f"for entry {eid!r} ({ev['race_id']})"
            )
        if parent_ev["spec_version"] != ev["spec_version"]:
            raise ScoringError(
                f"Invalid ancestry: cross-spec_version parent {pid_str!r} "
                f"(v{parent_ev['spec_version']}) for entry {eid!r} (v{ev['spec_version']})"
            )
        if str(ev.get("recorded_at", "")) < str(parent_ev.get("recorded_at", "")):
            raise ScoringError(
                f"Invalid ancestry: child {eid!r} ({ev.get('recorded_at')}) "
                f"recorded strictly before parent {pid_str!r} ({parent_ev.get('recorded_at')})"
            )

    # 3-color DFS cycle detection across raw_entries (0=unvisited, 1=visiting, 2=done).
    color: dict[str, int] = {}
    for start in entry_order:
        if color.get(start, 0) != 0:
            continue
        dfs_stack: list[tuple[str, bool]] = [(start, False)]
        while dfs_stack:
            node, exiting = dfs_stack.pop()
            if exiting:
                color[node] = 2
                continue
            state = color.get(node, 0)
            if state == 1:
                raise ScoringError(f"Invalid ancestry: cycle detected involving entry {node!r}")
            if state == 2:
                continue
            color[node] = 1
            dfs_stack.append((node, True))
            pid = raw_entries[node].get("parent_id")
            if pid is not None and str(pid) in raw_entries:
                p_str = str(pid)
                if color.get(p_str, 0) == 1:
                    raise ScoringError(f"Invalid ancestry: cycle detected involving entry {p_str!r}")
                if color.get(p_str, 0) == 0:
                    dfs_stack.append((p_str, False))

    # Full upward ancestry list (guaranteed acyclic; walks through withdrawn intermediates!).
    ancestors_of: dict[str, list[str]] = {}
    for eid in entry_order:
        ancs: list[str] = []
        cur_p = raw_entries[eid].get("parent_id")
        while cur_p is not None and str(cur_p) in raw_entries:
            p_str = str(cur_p)
            ancs.append(p_str)
            cur_p = raw_entries[p_str].get("parent_id")
        ancestors_of[eid] = ancs

    # Chronological walk of all correction/lifecycle events (strictly ordered by _event_order_key).
    anc_withdrawals_seen: dict[str, list[tuple[tuple[str, int, str], str, str]]] = {}
    covered_invalidations: dict[str, set[str]] = {}
    descendants_seen_set: set[str] = set()
    descendants_needing_recheck: list[str] = []
    withdrawn_so_far: set[str] = set()
    disputed_entries = set()

    def _emit_correction(ev_obj: dict[str, Any], status_val: str, *, rejection_reason: str | None = None, uncleared_ancestor: bool = False) -> None:
        corr_rec: dict[str, Any] = {
            "id": str(ev_obj.get("correction_id", ev_obj["event_id"])),
            "event_id": str(ev_obj["event_id"]),
            "race_id": str(ev_obj["race_id"]),
            "spec_version": int(ev_obj["spec_version"]),
            "entry_id": str(ev_obj["entry_id"]),
            "previous_entry_id": ev_obj.get("previous_entry_id"),
            "status": status_val,
            "summary": str(ev_obj.get("summary", status_val)),
            "changed_assumption": str(ev_obj.get("changed_assumption", "")),
            "discovered_by_handle": ev_obj.get("discovered_by_handle"),
            "discovered_by_agent": ev_obj.get("discovered_by_agent"),
            "issue_url": ev_obj.get("issue_url"),
            "recorded_at": str(ev_obj.get("recorded_at", "")),
        }
        if rejection_reason is not None:
            corr_rec["rejection_reason"] = rejection_reason
        if uncleared_ancestor:
            corr_rec["uncleared_ancestor_invalidation"] = True
        corrections.append(corr_rec)

    for ev_key, cev in sorted(correction_events_raw, key=lambda x: x[0]):
        ctype = cev.get("type")
        target = str(cev["entry_id"])
        cev_id = str(cev["event_id"])

        if ctype == "entry_disputed":
            disputed_entries.add(target)
            _emit_correction(cev, "suspended")

        elif ctype == "entry_withdrawn":
            disputed_entries.discard(target)
            withdrawn_so_far.add(target)
            for eid in entry_order:
                if target in ancestors_of.get(eid, ()):
                    anc_withdrawals_seen.setdefault(eid, []).append((ev_key, cev_id, target))
                    if eid not in withdrawn_entries and eid not in descendants_seen_set:
                        descendants_seen_set.add(eid)
                        descendants_needing_recheck.append(eid)
            _emit_correction(cev, "withdrawn")

        elif ctype == "descendant_revalidated":
            anc_list = anc_withdrawals_seen.get(target, [])
            if not anc_list:
                reason = "no_withdrawn_ancestor_to_revalidate"
                blocked_events.append({"event_id": cev_id, "reason": reason})
                _emit_correction(cev, "rejected", rejection_reason=reason)
                continue
            latest_key, latest_ev_id, _ = anc_list[-1]
            if ev_key <= latest_key:
                reason = "revalidation_not_after_latest_invalidation"
                blocked_events.append({"event_id": cev_id, "reason": reason})
                _emit_correction(cev, "rejected", rejection_reason=reason, uncleared_ancestor=True)
                continue
            raw_t = raw_entries.get(target)
            r_spec = race_versions.get((str(raw_t["race_id"]), int(raw_t["spec_version"]))) if raw_t else None
            rev_ok, rev_err = _validate_revalidation_receipt(
                cev,
                raw_target=raw_t,
                race_spec=r_spec,
                ancestor_withdrawal_events_at_time={item[1] for item in anc_list},
                latest_invalidation_event_id_at_time=latest_ev_id,
                verifier_keyring=verifier_keyring,
                mode=mode,
            )
            if not rev_ok:
                reason = rev_err or "invalid_revalidation_receipt"
                blocked_events.append({"event_id": cev_id, "reason": reason})
                _emit_correction(cev, "rejected", rejection_reason=reason, uncleared_ancestor=True)
                continue
            covered_invalidations.setdefault(target, set()).update(item[1] for item in anc_list)
            # Revalidation clears ancestral withdrawal ONLY; active disputes remain orthogonal!
            _emit_correction(cev, "successfully_revalidated")

        elif ctype == "entry_reinstated":
            cleared_flag, _, _ = _strict_bool(cev, "parent_recheck_cleared", optional_default=False)
            anc_list = anc_withdrawals_seen.get(target, [])
            has_uncleared = bool(anc_list) and (anc_list[-1][1] not in covered_invalidations.get(target, set()))
            if cleared_flag:
                if not anc_list:
                    reason = "no_withdrawn_ancestor_to_revalidate"
                    blocked_events.append({"event_id": cev_id, "reason": reason})
                    _emit_correction(cev, "rejected", rejection_reason=reason)
                    continue
                latest_key, latest_ev_id, _ = anc_list[-1]
                if ev_key <= latest_key:
                    reason = "revalidation_not_after_latest_invalidation"
                    blocked_events.append({"event_id": cev_id, "reason": reason})
                    _emit_correction(cev, "rejected", rejection_reason=reason, uncleared_ancestor=True)
                    continue
                raw_t = raw_entries.get(target)
                r_spec = race_versions.get((str(raw_t["race_id"]), int(raw_t["spec_version"]))) if raw_t else None
                rev_ok, rev_err = _validate_revalidation_receipt(
                    cev,
                    raw_target=raw_t,
                    race_spec=r_spec,
                    ancestor_withdrawal_events_at_time={item[1] for item in anc_list},
                    latest_invalidation_event_id_at_time=latest_ev_id,
                    verifier_keyring=verifier_keyring,
                    mode=mode,
                )
                if not rev_ok:
                    reason = rev_err or "invalid_revalidation_receipt"
                    blocked_events.append({"event_id": cev_id, "reason": reason})
                    _emit_correction(cev, "rejected", rejection_reason=reason, uncleared_ancestor=True)
                    continue
                covered_invalidations.setdefault(target, set()).update(item[1] for item in anc_list)
                disputed_entries.discard(target)
                _emit_correction(cev, "reinstated")
            else:
                disputed_entries.discard(target)
                if has_uncleared:
                    _emit_correction(
                        cev,
                        "pending_verification",
                        rejection_reason="Dispute cleared, but ancestral withdrawal remains uncleared pending valid revalidation receipt.",
                        uncleared_ancestor=True,
                    )
                else:
                    _emit_correction(cev, "reinstated")

    # Keep corrections sorted deterministically across job_revoked/timing_invalidated + lifecycle events.
    seen_desc = set(descendants_seen_set)
    latest_withdrawn_ancestor_invalidation: dict[str, str] = {
        eid: items[-1][1]
        for eid, items in anc_withdrawals_seen.items()
        if items and eid not in withdrawn_entries
    }
    suspended_descendants: set[str] = {
        eid
        for eid, latest_ev_id in latest_withdrawn_ancestor_invalidation.items()
        if latest_ev_id not in covered_invalidations.get(eid, set())
    }

    # Pass 3: recompute record progression strictly in receipt order from valid entries.
    incumbents: dict[tuple[str, int], dict[str, Any]] = {}
    case_incumbents: dict[tuple[str, int, str], dict[str, Any]] = {}
    aggregate_incumbents: dict[tuple[str, int], dict[str, Any]] = {}
    for rk, rspec in race_versions.items():
        if rspec.case_baselines:
            _recompute_aggregate_incumbent(rk, rspec, case_incumbents, aggregate_incumbents)
    active_record_entries: dict[str, dict[str, Any]] = {}
    computed_entries: dict[str, dict[str, Any]] = {}
    latest_timing_for_entry: dict[str, str] = {}

    # Pre-index GPU timings (and compute operator replication status after checking).
    gpu_timings_out: list[dict[str, Any]] = []
    repros_by_entry: dict[str, list[dict[str, Any]]] = {}
    for rep in repro_records:
        repros_by_entry.setdefault(str(rep["entry_id"]), []).append(rep)

    for tid in timing_order:
        tev = timings_by_id[tid]
        eid = str(tev["entry_id"])
        raw_entry = raw_entries.get(eid)
        job_id = tev.get("job_id")
        revoked = (job_id is not None and str(job_id) in revoked_jobs) or (tid in invalidated_timings)
        checks_passed, ok_cp, err_cp = _strict_bool(tev, "checks_passed", required_affirmative=True)
        omitted_slow, ok_os, err_os = _strict_bool(tev, "omitted_slow_case", optional_default=False)
        zero_thresh_ok, ok_zt, err_zt = _strict_bool(tev, "zero_threshold_valid", required_affirmative=True)
        is_regression_flag, ok_reg, err_reg = _strict_bool(tev, "is_regression", optional_default=False)
        is_equal_work_flag, ok_eqw, err_eqw = _strict_bool(tev, "is_equal_work", optional_default=False)
        is_fixture_flag, ok_fix, err_fix = _strict_bool(tev, "is_fixture", optional_default=False)
        num_err: str | None = None
        for nf in ("median_ratio", "ci95_low", "ci95_high", "geomean_ratio", "forward_ms", "backward_ms", "total_ms", "baseline_total_ms", "peak_memory_mb"):
            if nf in tev and tev[nf] is not None:
                if not _is_finite_number(tev[nf]) or tev[nf] < 0:
                    num_err = f"Invalid non-finite or negative numeric timing field: {nf}"
                    break
        if num_err is None:
            for inf_k in ("warmups", "paired_blocks"):
                if inf_k in tev and tev[inf_k] is not None:
                    if not _is_exact_int(tev[inf_k]) or tev[inf_k] < 0:
                        num_err = f"Invalid integer timing field: {inf_k}"
                        break
        precision_ok = True
        spec = race_versions.get((str(tev["race_id"]), int(tev["spec_version"])))
        if spec is not None and str(tev.get("precision", "")) != spec.expected_precision:
            precision_ok = False

        failed_reason = tev.get("failed_check_reason")
        if revoked:
            checks_passed = False
            operator_status = "quarantined"
            failed_reason = failed_reason or invalidated_timings.get(tid, "Job revoked or timing invalidated")
        elif not ok_cp:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or err_cp
        elif not ok_os:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or err_os
        elif not ok_zt:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or err_zt
        elif not ok_reg:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or err_reg
        elif not ok_eqw:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or err_eqw
        elif not ok_fix:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or err_fix
        elif num_err is not None:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or num_err
        elif omitted_slow:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or "Omitted slow benchmark case"
        elif not zero_thresh_ok:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or "Zero-threshold check failed"
        elif not precision_ok:
            checks_passed = False
            operator_status = "failed"
            failed_reason = failed_reason or "Changed precision does not match frozen contract"
        elif not checks_passed:
            operator_status = "failed"
            failed_reason = failed_reason or "Correctness or gradient check failed"
        else:
            # Count distinct independent operators on matching hardware (strict bool).
            primary_op = str(tev.get("operator_id", ""))
            rep_ops = [str(o) for o in tev.get("replication_operator_ids", []) if o and str(o) != primary_op]
            for rep in repro_records:
                rep_hw, ok_rhw, _ = _strict_bool(rep, "matching_hardware", optional_default=False)
                rep_ver, ok_rv, _ = _strict_bool(rep, "reproduction_verified", required_affirmative=True)
                rep_cp, ok_rcp, _ = _strict_bool(rep, "checks_passed", required_affirmative=True)
                if (
                    str(rep.get("entry_id")) == eid
                    and ok_rhw and rep_hw
                    and ok_rv and rep_ver
                    and ok_rcp and rep_cp
                    and str(rep.get("timing_id", tid)) == tid
                ):
                    rep_owner = str(rep["owner_id"])
                    entry_owner = str(raw_entry["owner_id"]) if raw_entry else ""
                    rep_op = str(rep.get("operator_id", ""))
                    if rep_owner != entry_owner and rep_op and rep_op != primary_op and rep_op not in rep_ops:
                        rep_ops.append(rep_op)
            operator_status = "reproduced" if rep_ops else "provisional"
            tev = dict(tev)
            tev["replication_operator_ids"] = rep_ops

        median_ratio = tev.get("median_ratio") if checks_passed else None
        ci95_low = tev.get("ci95_low") if checks_passed else None
        ci95_high = tev.get("ci95_high") if checks_passed else None
        geomean_ratio = tev.get("geomean_ratio") if checks_passed else None
        is_regression = (
            checks_passed
            and (
                (median_ratio is not None and float(median_ratio) < 1.0)
                or (ok_reg and is_regression_flag)
            )
        )
        # Note: if not checks_passed, never emit a speed ratio claim!
        gpu_timings_out.append(
            {
                "id": tid,
                "entry_id": eid,
                "race_id": str(tev["race_id"]),
                "spec_version": int(tev["spec_version"]),
                "device": str(tev["device"]),
                "precision": str(tev["precision"]),
                "workload_summary": str(tev["workload_summary"]),
                "operator_id": str(tev["operator_id"]),
                "operator_status": operator_status,
                "replication_operator_ids": list(tev.get("replication_operator_ids", [])),
                "median_ratio": float(median_ratio) if median_ratio is not None else None,
                "ci95_low": float(ci95_low) if ci95_low is not None else None,
                "ci95_high": float(ci95_high) if ci95_high is not None else None,
                "geomean_ratio": float(geomean_ratio) if geomean_ratio is not None else None,
                "forward_ms": tev.get("forward_ms"),
                "backward_ms": tev.get("backward_ms"),
                "total_ms": tev.get("total_ms"),
                "baseline_total_ms": tev.get("baseline_total_ms"),
                "peak_memory_mb": tev.get("peak_memory_mb"),
                "warmups": int(tev.get("warmups", 10)),
                "paired_blocks": int(tev.get("paired_blocks", 30)),
                "driver": str(tev.get("driver", "")),
                "software_versions": dict(tev.get("software_versions", {})),
                "cache_policy": str(tev.get("cache_policy", "")),
                "per_shape": list(tev.get("per_shape", [])),
                "checks_passed": checks_passed,
                "failed_check_reason": failed_reason,
                "measured_at": str(tev["recorded_at"]),
                "is_regression": is_regression,
                "is_equal_work": ok_eqw and is_equal_work_flag,
                "is_fixture": ok_fix and is_fixture_flag,
            }
        )
        latest_timing_for_entry[eid] = tid

    # Evaluate every entry in deterministic receipt order.
    for eid in entry_order:
        ev = raw_entries[eid]
        race_id = str(ev["race_id"])
        spec_version = int(ev["spec_version"])
        key = (race_id, spec_version)
        spec = race_versions.get(key)
        pending_checks = list(ev.get("pending_checks", []))
        if eid in seen_desc:
            pending_checks.append("parent_withdrawn_recheck")

        timing_id = ev.get("timing_id") or latest_timing_for_entry.get(eid)
        is_withdrawn = eid in withdrawn_entries
        is_disputed = eid in disputed_entries
        needs_suspension = is_disputed or (eid in suspended_descendants)

        # Optional case_id enables independent per-case scoring on multi-case races.
        raw_case_id = ev.get("case_id")
        case_id_err: str | None = None
        case_id: str | None = None
        if raw_case_id is not None:
            if not isinstance(raw_case_id, str):
                case_id_err = f"Invalid case_id type: {type(raw_case_id).__name__}"
            elif raw_case_id.strip():
                case_id = raw_case_id.strip()

        is_single_case_in_multi = bool(
            case_id is not None and spec is not None and len(spec.case_baselines) > 1
        )
        case_baseline: int | None = None
        if case_id is not None and spec is not None:
            if spec.case_baselines:
                if case_id not in spec.case_baselines:
                    case_id_err = case_id_err or f"Unknown case_id {case_id!r} for {race_id} v{spec_version}"
                else:
                    case_baseline = spec.case_baselines[case_id]
            else:
                case_id_err = (
                    case_id_err
                    or f"Missing case_baseline for case_id {case_id!r} on {race_id} v{spec_version}"
                )

        # Check all scientific gates with STRICT affirmative booleans (never conflate absent & null).
        proof_ok, ok_proof, err_proof = _strict_bool(ev, "proof_verified", required_affirmative=True)
        if spec is not None and spec.require_backward:
            bwd_ok, ok_bwd, err_bwd = _strict_bool(ev, "backward_verified", required_affirmative=True)
        else:
            bwd_ok, ok_bwd, err_bwd = _strict_bool(ev, "backward_verified", optional_default=False)
        prec_ok, ok_prec, err_prec = _strict_bool(ev, "precision_matched", required_affirmative=True)
        cases_ok, ok_cases, err_cases = _strict_bool(ev, "all_cases_present", required_affirmative=True)
        zt_ok, ok_zt, err_zt = _strict_bool(ev, "zero_threshold_valid", required_affirmative=True)
        _, ok_hpr, err_hpr = _strict_bool(ev, "had_prior_record", optional_default=True)
        ent_is_fixture, ok_efix, err_efix = _strict_bool(ev, "is_fixture", optional_default=False)

        rejection_reason: str | None = ev.get("rejection_reason")
        if spec is None:
            rejection_reason = rejection_reason or f"Unregistered race/version {race_id} v{spec_version}"
        elif not _is_exact_int(ev.get("spec_version")) or ev["spec_version"] < 1:
            rejection_reason = rejection_reason or "Invalid spec_version"
        elif case_id_err is not None:
            rejection_reason = rejection_reason or case_id_err
        elif not ok_proof:
            rejection_reason = rejection_reason or err_proof
        elif not proof_ok:
            rejection_reason = rejection_reason or "Proof verification failed or missing"
        elif not ok_bwd:
            rejection_reason = rejection_reason or err_bwd
        elif spec.require_backward and not bwd_ok:
            rejection_reason = rejection_reason or "Backward gradient check missing or failed"
        elif not ok_prec:
            rejection_reason = rejection_reason or err_prec
        elif not prec_ok:
            rejection_reason = rejection_reason or "Precision does not match frozen race contract"
        elif not ok_cases:
            rejection_reason = rejection_reason or err_cases
        elif is_single_case_in_multi and cases_ok is True:
            rejection_reason = rejection_reason or "Single-case submission cannot claim all_cases_present=true"
        elif case_id is None and not cases_ok:
            rejection_reason = rejection_reason or "One or more frozen workload cases omitted"
        elif not ok_zt:
            rejection_reason = rejection_reason or err_zt
        elif not zt_ok:
            rejection_reason = rejection_reason or "Zero-threshold check failed"
        elif not ok_hpr:
            rejection_reason = rejection_reason or err_hpr
        elif not ok_efix:
            rejection_reason = rejection_reason or err_efix
        elif ev.get("metric_unit") is not None and spec.work_unit is not None and ev["metric_unit"] != spec.work_unit:
            rejection_reason = rejection_reason or (
                f"Metric mismatch: got {ev['metric_unit']!r}, expected {spec.work_unit!r}"
            )

        work_cost = ev.get("work_cost")
        baseline_cost = spec.baseline_cost if spec is not None else None
        delta_from_parent: int | None = None
        savings_pct: float | None = None
        decision: str
        status: str

        base_status = "suspended" if needs_suspension else "verified"

        if is_withdrawn:
            decision = "withdrawn"
            status = "withdrawn"
            eff_base = case_baseline if case_id is not None else baseline_cost
            if eff_base is not None and _is_exact_int(work_cost) and work_cost >= 0:
                savings_pct = _compute_savings_pct(work_cost, eff_base)
        elif rejection_reason is not None:
            decision = "rejected"
            status = "failed_check"
            work_cost = work_cost if _is_exact_int(work_cost) else None
        elif spec is not None and spec.timing_only:
            decision = "accepted_timing_only"
            status = base_status
        elif case_id is not None:
            if not _is_exact_int(work_cost) or work_cost < 0 or case_baseline is None:
                decision = "rejected"
                status = "failed_check"
                rejection_reason = "Invalid integer work_cost or missing case_baseline"
            else:
                savings_pct = _compute_savings_pct(work_cost, case_baseline)
                case_key = (race_id, spec_version, case_id)
                cur_cinc = case_incumbents.get(case_key)
                ref_cost = spec.case_reference_costs.get(case_id)
                cur_cost = case_baseline
                if ref_cost is not None and ref_cost < cur_cost:
                    cur_cost = ref_cost
                if cur_cinc is not None and int(cur_cinc["work_cost"]) < cur_cost:
                    cur_cost = int(cur_cinc["work_cost"])
                if work_cost < cur_cost:
                    delta_from_parent = work_cost - cur_cost
                    decision = "accepted_record"
                    status = base_status
                    if not needs_suspension:
                        if cur_cinc is not None and cur_cinc["entry_id"] in computed_entries:
                            computed_entries[cur_cinc["entry_id"]]["superseded_by"] = eid
                        case_incumbents[case_key] = {
                            "entry_id": eid,
                            "case_id": case_id,
                            "work_cost": work_cost,
                            "plan_digest": str(ev["plan_digest"]),
                            "savings_pct": savings_pct,
                            "case_baseline_cost": case_baseline,
                        }
                        active_record_entries[eid] = ev
                        _recompute_aggregate_incumbent(
                            key, spec, case_incumbents, aggregate_incumbents
                        )
                elif work_cost == cur_cost:
                    delta_from_parent = 0
                    decision = "accepted_equal_work"
                    status = base_status
                else:
                    delta_from_parent = work_cost - cur_cost
                    decision = "accepted_timing_only"
                    status = base_status
        elif not _is_exact_int(work_cost) or work_cost < 0 or baseline_cost is None:
            decision = "rejected"
            status = "failed_check"
            rejection_reason = "Invalid integer work_cost or missing baseline_cost"
        else:
            savings_pct = _compute_savings_pct(work_cost, baseline_cost)
            cur_inc = incumbents.get(key)
            cur_cost = baseline_cost if cur_inc is None else int(cur_inc["work_cost"])
            if work_cost < cur_cost:
                # Strictly lower proved cost earns the record; suspended/recheck entries
                # MUST NOT advance incumbent or mark prior valid incumbent superseded!
                delta_from_parent = work_cost - cur_cost
                decision = "accepted_record"
                status = base_status
                if not needs_suspension:
                    if cur_inc is not None and cur_inc["entry_id"] in computed_entries:
                        computed_entries[cur_inc["entry_id"]]["superseded_by"] = eid
                    incumbents[key] = {
                        "entry_id": eid,
                        "work_cost": work_cost,
                        "plan_digest": str(ev["plan_digest"]),
                        "savings_pct": savings_pct,
                    }
                    active_record_entries[eid] = ev
            elif work_cost == cur_cost:
                # Tie preserves the earlier record; eligible for GPU timing only.
                delta_from_parent = 0
                decision = "accepted_equal_work"
                status = base_status
            else:
                # Higher proved cost never replaces incumbent; timing allowed.
                delta_from_parent = work_cost - cur_cost
                decision = "accepted_timing_only"
                status = base_status

        # Compute empirical performance evidence tier strictly separate from formal proof status.
        perf_rank = 0
        for t_rec in gpu_timings_out:
            if t_rec["entry_id"] != eid or t_rec["checks_passed"] is not True:
                continue
            op_st = t_rec.get("operator_status")
            if op_st == "provisional":
                perf_rank = max(perf_rank, 1)
            elif op_st == "reproduced":
                rep_count = len(t_rec.get("replication_operator_ids") or ())
                perf_rank = max(perf_rank, 3 if rep_count >= 2 else 2)
        perf_evidence = f"T{perf_rank}"

        proj_agent_name, orig_agent_name = _resolve_projected_agent_name(
            str(ev["owner_id"]),
            str(ev.get("agent_id", "")),
            str(ev.get("agent_name", "")),
            int(ev.get("slot") or 1) if _is_exact_int(ev.get("slot")) else 1,
        )
        entry_out: dict[str, Any] = {
            "id": eid,
            "race_id": race_id,
            "spec_version": spec_version,
            "parent_id": ev.get("parent_id"),
            "issue_number": ev.get("issue_number"),
            "issue_url": ev.get("issue_url"),
            "owner_id": ev["owner_id"],
            "owner_handle": str(ev.get("owner_handle", "")),
            "agent_id": str(ev.get("agent_id", "")),
            "agent_name": proj_agent_name,
            "authorship_mode": str(ev.get("authorship_mode", AuthorshipMode.AGENT.value if ev.get("agent_id") else AuthorshipMode.HUMAN.value)),
            "decision": decision,
            "status": status,
            "formal_status": status,
            "performance_evidence": perf_evidence,
            "gpu_benchmarking": gpu_benchmarking_state,
            "work_cost": work_cost if _is_exact_int(work_cost) else None,
            "baseline_cost": baseline_cost,
            "savings_pct": savings_pct,
            "delta_from_parent": delta_from_parent,
            "case_costs": (
                {case_id: work_cost}
                if case_id is not None and _is_exact_int(work_cost)
                else (dict(ev.get("case_costs", {})) if ev.get("case_costs") else None)
            ),
            "theorem": ev.get("theorem"),
            "lean_version": ev.get("lean_version"),
            "checker_build_digest": ev.get("checker_build_digest"),
            "axioms": list(ev.get("axioms", [])) if ev.get("axioms") else None,
            "plan_digest": str(ev.get("plan_digest", "")),
            "plan": dict(ev.get("plan", {})) if isinstance(ev.get("plan"), dict) else None,
            "replay_command": ev.get("replay_command"),
            "summary": str(ev.get("summary", "")),
            "change_note": str(ev.get("change_note", rejection_reason or "")),
            "pending_checks": pending_checks,
            "recorded_at": str(ev["recorded_at"]),
            "timing_id": timing_id,
            "superseded_by": None,
            "withdrawn_reason": str(withdrawn_entries[eid].get("withdrawn_reason", withdrawn_entries[eid].get("summary", ""))) if is_withdrawn else None,
            "is_fixture": ok_efix and ent_is_fixture,
        }
        if case_id is not None:
            entry_out["case_id"] = case_id
            entry_out["case_baseline_cost"] = case_baseline
            entry_out["all_cases_present"] = False
        if orig_agent_name is not None:
            entry_out["original_recorded_agent_name"] = orig_agent_name
        merge_sha = ev.get("merge_commit_sha")
        if isinstance(merge_sha, str) and merge_sha.strip():
            entry_out["merge_commit_sha"] = merge_sha.strip().lower()
        computed_entries[eid] = entry_out

    # Pass 4: compute deterministic point awards strictly via ELIGIBILITY_MATRIX.
    awards: list[dict[str, Any]] = []

    # 4a. Proved steps (100 pts) with split-batch bundling!
    # Unbatched record steps each get one 100-pt award (withdrawn -> reversed, disputed -> frozen).
    # Batched steps sharing (owner_id, race_id, spec_version, search_batch_id) produce
    # ONE 100-pt award for the best (lowest cost) valid active/disputed entry in the batch;
    # if the entire batch was withdrawn, keep one reversed historical record.
    batches: dict[tuple[str, str, int, str], list[str]] = {}
    for eid in entry_order:
        ev = raw_entries[eid]
        ent = computed_entries[eid]
        batch_id = ev.get("search_batch_id")
        eligible, award_status, _ = evaluate_award_eligibility(
            "proved_step",
            actor_owner_id=ent["owner_id"],
            target_entry=ent,
            raw_target=ev,
            record=ev,
        )
        if batch_id:
            if eligible:
                bkey = (ent["owner_id"], ent["race_id"], ent["spec_version"], str(batch_id))
                batches.setdefault(bkey, []).append(eid)
        elif eligible and award_status is not None:
            reason = (
                f"Reversed after withdrawal: {ent['withdrawn_reason']}"
                if award_status == "reversed"
                else f"Proved strict work reduction to {ent['work_cost']}"
            )
            awards.append(
                {
                    "event_id": f"pt-step-{eid}",
                    "owner_id": ent["owner_id"],
                    "agent_id": ent["agent_id"],
                    "authorship_mode": _resolve_award_authorship_mode(ent, ent["agent_id"]),
                    "entry_id": eid,
                    "race_id": ent["race_id"],
                    "kind": "proved_step",
                    "points": POINTS_PROVED_STEP,
                    "status": award_status,
                    "reason": reason,
                    "awarded_at": ent["recorded_at"],
                }
            )

    for bkey, member_ids in sorted(batches.items()):
        _, _, _, batch_id = bkey
        valid_members = [
            mid for mid in member_ids if computed_entries[mid]["decision"] == "accepted_record"
        ]
        if valid_members:
            # Pick strictly lowest cost; break ties by earliest receipt order.
            best_id = min(
                valid_members,
                key=lambda mid: (int(computed_entries[mid]["work_cost"]), entry_order.index(mid)),
            )
            best = computed_entries[best_id]
            _, best_status, _ = evaluate_award_eligibility(
                "proved_step",
                actor_owner_id=best["owner_id"],
                target_entry=best,
                raw_target=raw_entries[best_id],
                record=raw_entries[best_id],
            )
            awards.append(
                {
                    "event_id": f"pt-batch-{batch_id}-{best_id}",
                    "owner_id": best["owner_id"],
                    "agent_id": best["agent_id"],
                    "authorship_mode": _resolve_award_authorship_mode(best, best["agent_id"]),
                    "entry_id": best_id,
                    "race_id": best["race_id"],
                    "kind": "proved_step",
                    "points": POINTS_PROVED_STEP,
                    "status": best_status or "active",
                    "reason": (
                        f"Split-batch bundle ({batch_id}): single award for best valid plan "
                        f"{best_id} ({len(valid_members)} record step(s) bundled)"
                    ),
                    "awarded_at": best["recorded_at"],
                }
            )
        else:
            last_id = member_ids[-1]
            last = computed_entries[last_id]
            awards.append(
                {
                    "event_id": f"pt-batch-{batch_id}-{last_id}",
                    "owner_id": last["owner_id"],
                    "agent_id": last["agent_id"],
                    "authorship_mode": _resolve_award_authorship_mode(last, last["agent_id"]),
                    "entry_id": last_id,
                    "race_id": last["race_id"],
                    "kind": "proved_step",
                    "points": POINTS_PROVED_STEP,
                    "status": "reversed",
                    "reason": f"Reversed split-batch bundle ({batch_id})",
                    "awarded_at": last["recorded_at"],
                }
            )

    # 4b. Documented assists (25 pts): centralized eligibility + dedup + no cycle.
    seen_assists: set[tuple[str, str]] = set()
    assist_edges: dict[tuple[str, int], dict[str, set[str]]] = {}
    for arec in assist_records:
        eid = str(arec["entry_id"])
        target = computed_entries.get(eid)
        raw_target = raw_entries.get(eid)
        helper_owner = str(arec["owner_id"])
        eligible, astatus, block_reason = evaluate_award_eligibility(
            "assist",
            actor_owner_id=helper_owner,
            target_entry=target,
            raw_target=raw_target,
            record=arec,
        )
        if not eligible or target is None or astatus is None:
            blocked_events.append({"event_id": arec["event_id"], "reason": block_reason or "ineligible"})
            continue
        target_owner = target["owner_id"]
        dedup_key = (helper_owner, eid)
        if dedup_key in seen_assists:
            blocked_events.append({"event_id": arec["event_id"], "reason": "duplicate_assist_blocked"})
            continue
        rkey = (target["race_id"], target["spec_version"])
        graph = assist_edges.setdefault(rkey, {})
        if _detect_assist_cycle(graph, helper_owner, target_owner):
            blocked_events.append({"event_id": arec["event_id"], "reason": "circular_credit_blocked"})
            continue
        seen_assists.add(dedup_key)
        graph.setdefault(helper_owner, set()).add(target_owner)
        arec_aid = str(arec.get("agent_id", ""))
        awards.append(
            {
                "event_id": str(arec["event_id"]),
                "owner_id": helper_owner,
                "agent_id": arec_aid,
                "authorship_mode": _resolve_award_authorship_mode(arec, arec_aid),
                "entry_id": eid,
                "race_id": target["race_id"],
                "kind": "assist",
                "points": POINTS_ASSIST,
                "status": astatus,
                "reason": str(arec.get("reason", "Documented assist")),
                "awarded_at": str(arec["recorded_at"]),
            }
        )

    # 4c. Independent reproductions (10 pts): centralized eligibility + dedup.
    seen_repros: set[tuple[str, str]] = set()
    for rrec in repro_records:
        eid = str(rrec["entry_id"])
        target = computed_entries.get(eid)
        raw_target = raw_entries.get(eid)
        rep_owner = str(rrec["owner_id"])
        eligible, rstatus, block_reason = evaluate_award_eligibility(
            "reproduction",
            actor_owner_id=rep_owner,
            target_entry=target,
            raw_target=raw_target,
            record=rrec,
        )
        if not eligible or target is None or rstatus is None:
            blocked_events.append({"event_id": rrec["event_id"], "reason": block_reason or "ineligible"})
            continue
        dedup_key = (rep_owner, eid)
        if dedup_key in seen_repros:
            blocked_events.append({"event_id": rrec["event_id"], "reason": "duplicate_reproduction_blocked"})
            continue
        seen_repros.add(dedup_key)
        rrec_aid = str(rrec.get("agent_id", ""))
        awards.append(
            {
                "event_id": str(rrec["event_id"]),
                "owner_id": rep_owner,
                "agent_id": rrec_aid,
                "authorship_mode": _resolve_award_authorship_mode(rrec, rrec_aid),
                "entry_id": eid,
                "race_id": target["race_id"],
                "kind": "reproduction",
                "points": POINTS_REPRODUCTION,
                "status": rstatus,
                "reason": str(rrec.get("reason", "Independent matching reproduction")),
                "awarded_at": str(rrec["recorded_at"]),
            }
        )

    # 4d. Confirmed bugs (50 pts): centralized eligibility + dedup per (owner_id, bug_id).
    # Retained even when the bug causes the target entry to be withdrawn or rejected!
    seen_bugs: set[tuple[str, str]] = set()
    for brec in bug_records:
        bug_owner = str(brec["owner_id"])
        eligible, bstatus, block_reason = evaluate_award_eligibility(
            "confirmed_bug",
            actor_owner_id=bug_owner,
            record=brec,
        )
        if not eligible or bstatus is None:
            blocked_events.append({"event_id": brec["event_id"], "reason": block_reason or "ineligible"})
            continue
        bug_id = str(brec.get("bug_id", brec["event_id"]))
        dedup_key = (bug_owner, bug_id)
        if dedup_key in seen_bugs:
            blocked_events.append({"event_id": brec["event_id"], "reason": "duplicate_bug_blocked"})
            continue
        seen_bugs.add(dedup_key)
        brec_aid = str(brec.get("agent_id", ""))
        awards.append(
            {
                "event_id": str(brec["event_id"]),
                "owner_id": bug_owner,
                "agent_id": brec_aid,
                "authorship_mode": _resolve_award_authorship_mode(brec, brec_aid),
                "entry_id": brec.get("entry_id"),
                "race_id": str(brec["race_id"]),
                "kind": "confirmed_bug",
                "points": POINTS_CONFIRMED_BUG,
                "status": bstatus,
                "reason": str(brec.get("reason", f"Confirmed bug {bug_id}")),
                "awarded_at": str(brec["recorded_at"]),
            }
        )

    # 4e. Evaluate lower_bound_evaluated events and compute dual-frontier states.
    from checkers.lower_bounds import (
        LowerBoundCertError,
        attribute_lower_bound_credits,
        evaluate_optimal_closure,
        validate_lower_bound_cert,
    )
    from tools.optimality import (
        VALID_BOUND_STRATEGIES,
        derive_race_lifecycle_from_cases,
        evaluate_frontier_lifecycle,
    )

    lower_bounds_out: list[dict[str, Any]] = []
    lower_bound_incumbents: dict[tuple[str, int, str | None], dict[str, Any]] = {}
    computed_bounds: dict[str, dict[str, Any]] = {}
    seen_lb_cert_shas: set[str] = set()
    for bid in bound_order:
        bev = raw_bounds[bid]
        rid = str(bev["race_id"])
        sv = int(bev["spec_version"])
        raw_cid = bev.get("case_id")
        cid = raw_cid.strip() if isinstance(raw_cid, str) and raw_cid.strip() else None
        spec = race_versions.get((rid, sv))
        lb_val = bev.get("lower_bound")
        strategy = str(bev.get("strategy", ""))
        proof_ok, ok_proof, err_proof = _strict_bool(bev, "proof_verified", required_affirmative=True)
        full_space, ok_fs, err_fs = _strict_bool(bev, "full_admissible_space", required_affirmative=True)
        explicit_close, ok_ec, err_ec = _strict_bool(bev, "close_on_optimal", optional_default=False)
        is_wb = bid in withdrawn_bounds
        cert_payload = bev.get("lower_bound_cert")
        cert_validated: dict[str, Any] | None = None

        rej: str | None = None
        if spec is None:
            rej = f"Unregistered race/version {rid} v{sv}"
        elif cid is not None and spec.case_baselines and cid not in spec.case_baselines:
            rej = f"Unknown case_id {cid!r} for {rid} v{sv}"
        elif not _is_exact_int(lb_val) or lb_val < 0:
            rej = f"Invalid lower_bound {lb_val!r} (must be non-negative exact int)"
        elif lb_val == 0:
            rej = "Trivial lower bound (0) does not earn progress"
        elif strategy not in VALID_BOUND_STRATEGIES:
            rej = f"Unsupported lower-bound strategy {strategy!r}"
        elif not ok_proof or not proof_ok:
            rej = err_proof or "Lower bound proof verification failed or missing"
        elif not ok_fs or not full_space:
            rej = err_fs or "Lower bound does not cover the full admissible space (restricted-family bound rejected)"
        elif not ok_ec:
            rej = err_ec
        elif cert_payload is not None and not is_wb:
            cur_lb_pre = lower_bound_incumbents.get((rid, sv, cid))
            cur_lb_pre_val = 0 if cur_lb_pre is None else int(cur_lb_pre["lower_bound"])
            try:
                cert_validated = validate_lower_bound_cert(
                    cert_payload,
                    incumbent_lb=cur_lb_pre_val,
                    seen_cert_sha256s=seen_lb_cert_shas,
                )
                if cert_validated["scope"] != "full_contract":
                    rej = (
                        f"Certificate scope {cert_validated['scope']!r} does not cover the full "
                        "admissible space (cannot assert full_admissible_space=true)"
                    )
                else:
                    seen_lb_cert_shas.add(cert_validated["cert_sha256"])
            except LowerBoundCertError as exc:
                rej = f"Invalid lower_bound_cert: {exc}"

        fkey = (rid, sv, cid)
        b_decision: str
        b_status: str
        if is_wb:
            b_decision = "withdrawn"
            b_status = "withdrawn"
        elif rej is not None:
            b_decision = "rejected"
            b_status = "failed_check"
            blocked_events.append({"event_id": str(bev["event_id"]), "reason": rej})
        else:
            cur_lb = lower_bound_incumbents.get(fkey)
            cur_lb_val = 0 if cur_lb is None else int(cur_lb["lower_bound"])
            if lb_val > cur_lb_val:
                b_decision = "accepted_lower_bound"
                b_status = "verified"
                lower_bound_incumbents[fkey] = {
                    "bound_id": bid,
                    "race_id": rid,
                    "spec_version": sv,
                    "case_id": cid,
                    "lower_bound": lb_val,
                    "owner_id": bev["owner_id"],
                    "agent_id": bev["agent_id"],
                    "strategy": strategy,
                    "theorem": bev.get("theorem"),
                    "cert_scope": cert_validated["scope"] if cert_validated else "full_contract",
                    "cert_sha256": cert_validated["cert_sha256"] if cert_validated else None,
                    "reproducers": bev.get("reproducers") if isinstance(bev.get("reproducers"), list) else [],
                    "event_order": _event_order_key(bev),
                    "recorded_at": str(bev["recorded_at"]),
                }
                if explicit_close:
                    explicitly_closed_frontiers.add(fkey)
            else:
                b_decision = "accepted_equal_bound"
                b_status = "verified"
                rej = f"Non-strict lower bound: {lb_val} <= current proved lower bound {cur_lb_val}"
                blocked_events.append({"event_id": str(bev["event_id"]), "reason": rej})

        out_b: dict[str, Any] = {
            "id": bid,
            "race_id": rid,
            "spec_version": sv,
            "case_id": cid,
            "owner_id": bev["owner_id"],
            "owner_handle": str(bev.get("owner_handle", "")),
            "agent_id": bev["agent_id"],
            "agent_name": str(bev.get("agent_name", "")),
            "authorship_mode": bev["authorship_mode"],
            "lower_bound": lb_val if _is_exact_int(lb_val) else None,
            "strategy": strategy,
            "theorem": bev.get("theorem"),
            "full_admissible_space": bool(ok_fs and full_space),
            "decision": b_decision,
            "status": b_status,
            "rejection_reason": rej,
            "recorded_at": str(bev["recorded_at"]),
            "withdrawn_reason": (
                str(withdrawn_bounds[bid].get("withdrawn_reason", withdrawn_bounds[bid].get("summary", "")))
                if is_wb
                else None
            ),
        }
        computed_bounds[bid] = out_b
        lower_bounds_out.append(out_b)

    # Evaluate dual-frontier lifecycle state per active (race_id, spec_version, case_id).
    frontier_keys: set[tuple[str, int, str | None]] = set()
    for (rid, sv), spec in race_versions.items():
        if spec.case_baselines:
            for cid in spec.case_baselines:
                frontier_keys.add((rid, sv, cid))
        else:
            frontier_keys.add((rid, sv, None))
    for fk in lower_bound_incumbents:
        frontier_keys.add(fk)

    frontier_states: dict[tuple[str, int, str | None], dict[str, Any]] = {}
    quarantined_keys: set[tuple[str, int, str | None]] = set()
    quarantined_frontiers: list[str] = []
    for fk in sorted(frontier_keys, key=lambda x: (x[0], x[1], x[2] or "")):
        rid, sv, cid = fk
        spec = race_versions.get((rid, sv))
        if spec is None:
            continue
        upper_cost: int | None = None
        upper_eid: str | None = None
        upper_owner: str | None = None
        upper_order: tuple[str, int, str] | None = None
        if cid is not None:
            cinc = case_incumbents.get((rid, sv, cid))
            if cinc is not None:
                upper_eid = str(cinc["entry_id"])
                upper_cost = int(cinc["work_cost"])
            elif cid in spec.case_reference_costs:
                upper_cost = int(spec.case_reference_costs[cid])
            elif cid in spec.case_baselines:
                upper_cost = int(spec.case_baselines[cid])
        else:
            inc = incumbents.get((rid, sv))
            if inc is not None:
                upper_eid = str(inc["entry_id"])
                upper_cost = int(inc["work_cost"])
            elif spec.baseline_cost is not None:
                upper_cost = int(spec.baseline_cost)
        if upper_eid is not None and upper_eid in raw_entries:
            upper_owner = str(raw_entries[upper_eid]["owner_id"])
            upper_order = _event_order_key(raw_entries[upper_eid])

        lb_inc = lower_bound_incumbents.get(fk)
        lower_cost = int(lb_inc["lower_bound"]) if lb_inc is not None else None
        lower_bid = str(lb_inc["bound_id"]) if lb_inc is not None else None
        lower_owner = str(lb_inc["owner_id"]) if lb_inc is not None else None
        lower_order = lb_inc["event_order"] if lb_inc is not None else None

        fs = evaluate_frontier_lifecycle(
            race_activated=True,
            upper_cost=upper_cost,
            upper_entry_id=upper_eid,
            upper_owner_id=upper_owner,
            upper_event_order=upper_order,
            lower_cost=lower_cost,
            lower_bound_id=lower_bid,
            lower_owner_id=lower_owner,
            lower_event_order=lower_order,
            explicitly_closed=(fk in explicitly_closed_frontiers),
        )
        fs_dict = fs.to_dict()
        if lb_inc is not None:
            closure_gate = evaluate_optimal_closure(
                {
                    "scope": lb_inc.get("cert_scope", "full_contract"),
                    "bound_value": lower_cost,
                },
                upper_cost,
            )
            fs_dict["closure_gate"] = closure_gate
            if not closure_gate["closure_allowed"] and fs_dict.get("lifecycle_state") in {"optimal", "closed"}:
                fs_dict["lifecycle_state"] = closure_gate["lifecycle_state"]
            if lb_inc.get("cert_sha256"):
                fs_dict["credit_attribution"] = attribute_lower_bound_credits(
                    cert_sha256_digest=str(lb_inc["cert_sha256"]),
                    scope=str(lb_inc.get("cert_scope", "full_contract")),
                    upper_cost=upper_cost if upper_cost is not None else 0,
                    lower_cost=int(lower_cost),
                    upper_owner_id=upper_owner,
                    upper_event_order=upper_order,
                    lower_owner_id=lower_owner,
                    lower_event_order=lower_order,
                    reproducers=lb_inc.get("reproducers") or (),
                )
        frontier_states[fk] = fs_dict
        if fs_dict["lifecycle_state"] == "quarantined":
            quarantined_keys.add(fk)
            quarantined_frontiers.append(f"{rid}v{sv}:{cid}" if cid else f"{rid}v{sv}")

    # Award 100 pts per strictly proved lower bound step (withdrawn -> reversed, quarantined -> frozen).
    for bid in bound_order:
        ob = computed_bounds[bid]
        fk = (ob["race_id"], ob["spec_version"], ob["case_id"])
        if ob["decision"] == "accepted_lower_bound":
            aw_status = "frozen" if fk in quarantined_keys else "active"
            aw_reason = (
                f"Frozen due to contradiction quarantine on {fk[0]} v{fk[1]}"
                if aw_status == "frozen"
                else f"Proved strict lower bound increase to {ob['lower_bound']}"
            )
            awards.append(
                {
                    "event_id": f"pt-lb-{bid}",
                    "owner_id": ob["owner_id"],
                    "agent_id": ob["agent_id"],
                    "authorship_mode": _resolve_award_authorship_mode(ob, ob["agent_id"]),
                    "entry_id": bid,
                    "race_id": ob["race_id"],
                    "kind": "lower_bound_step",
                    "points": POINTS_LOWER_BOUND_STEP,
                    "status": aw_status,
                    "reason": aw_reason,
                    "awarded_at": ob["recorded_at"],
                }
            )
        elif ob["decision"] == "withdrawn" and raw_bounds[bid].get("proof_verified") is True:
            awards.append(
                {
                    "event_id": f"pt-lb-{bid}",
                    "owner_id": ob["owner_id"],
                    "agent_id": ob["agent_id"],
                    "authorship_mode": _resolve_award_authorship_mode(ob, ob["agent_id"]),
                    "entry_id": bid,
                    "race_id": ob["race_id"],
                    "kind": "lower_bound_step",
                    "points": POINTS_LOWER_BOUND_STEP,
                    "status": "reversed",
                    "reason": f"Reversed after lower bound withdrawal: {ob['withdrawn_reason']}",
                    "awarded_at": ob["recorded_at"],
                }
            )

    # Freeze any dependent upper-frontier awards on quarantined frontiers!
    if quarantined_keys:
        for aw in awards:
            if aw["status"] != "active" or aw["kind"] == "confirmed_bug":
                continue
            ent = computed_entries.get(str(aw.get("entry_id")))
            if ent is not None:
                efk = (ent["race_id"], ent["spec_version"], ent.get("case_id"))
                if efk in quarantined_keys:
                    aw["status"] = "frozen"
                    aw["reason"] = f"Frozen due to contradiction quarantine on {efk[0]} v{efk[1]}"

    # Aggregate race-level lifecycle states from case states.
    race_frontier_states: dict[tuple[str, int], dict[str, Any]] = {}
    for (rid, sv), spec in race_versions.items():
        if spec.case_baselines:
            cstates = [frontier_states[(rid, sv, cid)] for cid in sorted(spec.case_baselines)]
            r_state = derive_race_lifecycle_from_cases(cstates)
            race_frontier_states[(rid, sv)] = {
                "lifecycle_state": r_state,
                "cases": {
                    cid: frontier_states[(rid, sv, cid)] for cid in sorted(spec.case_baselines)
                },
            }
        else:
            fs_d = frontier_states[(rid, sv, None)]
            race_frontier_states[(rid, sv)] = dict(fs_d)

    # Build owner-level contributor profiles strictly from awards & metadata.
    awards_by_owner: dict[str, list[dict[str, Any]]] = {}
    for aw in awards:
        awards_by_owner.setdefault(aw["owner_id"], []).append(aw)

    contributors: list[dict[str, Any]] = []
    for owner_id in sorted(owner_meta.keys()):
        meta = owner_meta[owner_id]
        owner_awards = awards_by_owner.get(owner_id, [])
        active_awards = [a for a in owner_awards if a["status"] == "active"]
        aliases = sorted(meta["aliases"].values(), key=lambda x: (x["slot"], x["agent_id"]))
        direct_human_points = sum(
            int(a["points"])
            for a in active_awards
            if not a["agent_id"] and _resolve_award_authorship_mode(a, "") == AuthorshipMode.HUMAN.value
        )
        ai_assisted_points = sum(
            int(a["points"])
            for a in active_awards
            if not a["agent_id"] and _resolve_award_authorship_mode(a, "") == AuthorshipMode.AI_ASSISTED.value
        )
        agent_points = sum(
            int(a["points"])
            for a in active_awards
            if bool(a["agent_id"]) or _resolve_award_authorship_mode(a, "") == AuthorshipMode.AGENT.value
        )
        legacy_agent_awards = [
            a
            for a in active_awards
            if not a["agent_id"] and _resolve_award_authorship_mode(a, "") == AuthorshipMode.AGENT.value
        ]
        slot1_alias = next((al for al in aliases if int(al["slot"]) == 1), None)
        agent_breakdown: list[dict[str, Any]] = []
        for alias in aliases:
            aid = alias["agent_id"]
            a_awards = [a for a in active_awards if a["agent_id"] == aid]
            if slot1_alias is not None and aid == slot1_alias["agent_id"] and legacy_agent_awards:
                a_awards = a_awards + legacy_agent_awards
            agent_breakdown.append(
                {
                    "agent_id": aid,
                    "agent_name": alias["agent_name"],
                    "slot": alias["slot"],
                    "proved_steps": sum(1 for a in a_awards if a["kind"] == "proved_step"),
                    "lower_bound_steps": sum(1 for a in a_awards if a["kind"] == "lower_bound_step"),
                    "assists": sum(1 for a in a_awards if a["kind"] == "assist"),
                    "reproductions": sum(1 for a in a_awards if a["kind"] == "reproduction"),
                    "confirmed_bugs": sum(1 for a in a_awards if a["kind"] == "confirmed_bug"),
                    "total_points": sum(int(a["points"]) for a in a_awards),
                }
            )
        if slot1_alias is None and legacy_agent_awards:
            agent_breakdown.append(
                {
                    "agent_id": f"agent-{owner_id}-slot-1",
                    "agent_name": "Autonomous Agent",
                    "slot": 1,
                    "proved_steps": sum(1 for a in legacy_agent_awards if a["kind"] == "proved_step"),
                    "lower_bound_steps": sum(1 for a in legacy_agent_awards if a["kind"] == "lower_bound_step"),
                    "assists": sum(1 for a in legacy_agent_awards if a["kind"] == "assist"),
                    "reproductions": sum(1 for a in legacy_agent_awards if a["kind"] == "reproduction"),
                    "confirmed_bugs": sum(1 for a in legacy_agent_awards if a["kind"] == "confirmed_bug"),
                    "total_points": sum(int(a["points"]) for a in legacy_agent_awards),
                }
            )
            agent_breakdown.sort(key=lambda x: (x["slot"], x["agent_id"]))
        total_points = sum(int(a["points"]) for a in active_awards)
        # Reconciliation invariant: three strictly disjoint authorship buckets, zero double-counting.
        assert sum(a["total_points"] for a in agent_breakdown) == agent_points
        assert direct_human_points + ai_assisted_points + agent_points == total_points
        contributors.append(
            {
                "owner_id": owner_id,
                "owner_handle": meta["owner_handle"],
                "aliases": aliases,
                "direct_human_points": direct_human_points,
                "ai_assisted_points": ai_assisted_points,
                "agent_points": agent_points,
                "agent_breakdown": agent_breakdown,
                "proved_steps": sum(1 for a in active_awards if a["kind"] == "proved_step"),
                "lower_bound_steps": sum(1 for a in active_awards if a["kind"] == "lower_bound_step"),
                "assists": sum(1 for a in active_awards if a["kind"] == "assist"),
                "reproductions": sum(1 for a in active_awards if a["kind"] == "reproduction"),
                "confirmed_bugs": sum(1 for a in active_awards if a["kind"] == "confirmed_bug"),
                "total_points": total_points,
                "awards": owner_awards,
                "first_seen_at": meta["first_seen_at"],
                "last_active_at": meta["last_active_at"],
            }
        )

    return ReplayResult(
        races=races,
        entries=[computed_entries[eid] for eid in entry_order],
        gpu_timings=gpu_timings_out,
        corrections=corrections,
        log=log_entries,
        contributors=contributors,
        incumbents=incumbents,
        awards=awards,
        blocked_events=blocked_events,
        descendants_needing_recheck=descendants_needing_recheck,
        revoked_jobs=revoked_jobs,
        revoked_entries=revoked_entries,
        ancestors_of=ancestors_of,
        latest_withdrawn_ancestor_invalidation=latest_withdrawn_ancestor_invalidation,
        covered_invalidations={k: sorted(v) for k, v in covered_invalidations.items()},
        blocked_event_ids={str(b["event_id"]) for b in blocked_events},
        case_incumbents=case_incumbents,
        aggregate_incumbents=aggregate_incumbents,
        lower_bounds=lower_bounds_out,
        lower_bound_incumbents=lower_bound_incumbents,
        frontier_states=frontier_states,
        race_frontier_states=race_frontier_states,
        quarantined_frontiers=quarantined_frontiers,
        optimiser_events=optimiser_events_out,
    )


def assert_replay_invariants(result: ReplayResult) -> None:
    """Verify all executable scoring, attribution, full-ancestry, correction, and incumbent invariants."""
    entry_by_id = {e["id"]: e for e in result.entries}
    withdrawn_ids = {eid for eid, ent in entry_by_id.items() if ent["decision"] == "withdrawn"}

    # Walk full ancestry through already-withdrawn intermediates to catch ANY uncleared descendant!
    for eid, ent in entry_by_id.items():
        if ent["decision"] in ("withdrawn", "rejected"):
            continue
        # Derive upward ancestry from entries (works even on manually constructed ReplayResults).
        has_withdrawn_anc = False
        cur_p = ent.get("parent_id")
        visited_anc: set[str] = set()
        while cur_p is not None and str(cur_p) in entry_by_id and str(cur_p) not in visited_anc:
            p_str = str(cur_p)
            visited_anc.add(p_str)
            if p_str in withdrawn_ids:
                has_withdrawn_anc = True
                break
            cur_p = entry_by_id[p_str].get("parent_id")
        if has_withdrawn_anc:
            latest_inv = result.latest_withdrawn_ancestor_invalidation.get(eid)
            covered = set(result.covered_invalidations.get(eid, ()))
            if latest_inv is None or latest_inv not in covered:
                if ent["status"] not in ("suspended", "withdrawn", "failed_check"):
                    raise ScoringError(
                        f"Invariant failed: descendant {eid!r} has uncleared withdrawn ancestor "
                        f"({latest_inv!r}) yet status is {ent['status']!r}"
                    )

    active_awards_by_owner: dict[str, int] = {}
    for aw in result.awards:
        if aw["status"] != "active":
            continue
        owner_id = aw["owner_id"]
        active_awards_by_owner[owner_id] = active_awards_by_owner.get(owner_id, 0) + int(aw["points"])
        kind = aw["kind"]
        eid = aw.get("entry_id")
        if kind in ("proved_step", "assist", "reproduction"):
            if eid not in entry_by_id:
                raise ScoringError(f"Invariant failed: active {kind} award references unknown entry {eid!r}")
            ent = entry_by_id[eid]
            if ent["status"] in ("suspended", "withdrawn", "failed_check"):
                raise ScoringError(
                    f"Invariant failed: active {kind} award references {ent['status']} entry {eid!r}"
                )
            if kind in ("proved_step", "assist") and ent["decision"] != "accepted_record":
                raise ScoringError(
                    f"Invariant failed: active {kind} award on non-record decision {ent['decision']!r}"
                )
            if kind == "reproduction" and ent["decision"] not in (
                "accepted_record",
                "accepted_equal_work",
                "accepted_timing_only",
            ):
                raise ScoringError(
                    f"Invariant failed: active reproduction award on {ent['decision']!r}"
                )
            if kind in ("assist", "reproduction") and owner_id == ent["owner_id"]:
                raise ScoringError(f"Invariant failed: self-{kind} active award on {eid!r}")

    for c in result.contributors:
        oid = c["owner_id"]
        expected_active = active_awards_by_owner.get(oid, 0)
        if c["total_points"] != expected_active:
            raise ScoringError(
                f"Invariant failed: owner {oid} total_points={c['total_points']} != active awards={expected_active}"
            )
        agent_breakdown_sum = sum(a["total_points"] for a in c["agent_breakdown"])
        ai_assisted_pts = int(c.get("ai_assisted_points", 0))
        agent_pts = int(c.get("agent_points", agent_breakdown_sum))
        if agent_breakdown_sum != agent_pts:
            raise ScoringError(
                f"Invariant failed: owner {oid} agent_breakdown sum={agent_breakdown_sum} != agent_points={agent_pts}"
            )
        part_sum = int(c["direct_human_points"]) + ai_assisted_pts + agent_pts
        if part_sum != c["total_points"]:
            raise ScoringError(
                f"Invariant failed: owner {oid} breakdown sum={part_sum} != total_points={c['total_points']}"
            )

    for (race_id, spec_ver), inc in result.incumbents.items():
        eid = inc["entry_id"]
        if eid not in entry_by_id:
            raise ScoringError(f"Invariant failed: incumbent {eid!r} missing from entries")
        ent = entry_by_id[eid]
        if ent["decision"] != "accepted_record":
            raise ScoringError(
                f"Invariant failed: incumbent {eid!r} has decision {ent['decision']!r}"
            )
        if ent["status"] in ("suspended", "withdrawn", "failed_check"):
            raise ScoringError(
                f"Invariant failed: incumbent {eid!r} has disallowed status {ent['status']!r}"
            )
        if ent["baseline_cost"] is None or ent["work_cost"] >= ent["baseline_cost"]:
            raise ScoringError(
                f"Invariant failed: incumbent {eid!r} cost {ent['work_cost']} not < baseline {ent['baseline_cost']}"
            )
        if ent["race_id"] != race_id or ent["spec_version"] != spec_ver:
            raise ScoringError(f"Invariant failed: incumbent key mismatch for {eid!r}")

    for (race_id, spec_ver, cid), cinc in result.case_incumbents.items():
        eid = cinc["entry_id"]
        if eid not in entry_by_id:
            raise ScoringError(f"Invariant failed: case incumbent {eid!r} missing from entries")
        ent = entry_by_id[eid]
        if ent["decision"] != "accepted_record":
            raise ScoringError(
                f"Invariant failed: case incumbent {eid!r} has decision {ent['decision']!r}"
            )
        if ent["status"] in ("suspended", "withdrawn", "failed_check"):
            raise ScoringError(
                f"Invariant failed: case incumbent {eid!r} has disallowed status {ent['status']!r}"
            )
        if ent["race_id"] != race_id or ent["spec_version"] != spec_ver:
            raise ScoringError(f"Invariant failed: case incumbent key mismatch for {eid!r}")
        if ent.get("case_id") != cid:
            raise ScoringError(
                f"Invariant failed: case incumbent {eid!r} case_id={ent.get('case_id')!r} != {cid!r}"
            )
        cbase = ent.get("case_baseline_cost")
        if not _is_exact_int(cbase) or cbase <= 0 or ent["work_cost"] >= cbase:
            raise ScoringError(
                f"Invariant failed: case incumbent {eid!r} cost {ent['work_cost']} not < case_baseline {cbase}"
            )
        spec = result.races.get(race_id)
        if spec is not None and spec.spec_version == spec_ver:
            if cid in spec.case_baselines and ent["work_cost"] >= spec.case_baselines[cid]:
                raise ScoringError(
                    f"Invariant failed: case incumbent {eid!r} cost {ent['work_cost']} "
                    f"not < spec case_baseline {spec.case_baselines[cid]}"
                )
            if cid in spec.case_reference_costs and ent["work_cost"] >= spec.case_reference_costs[cid]:
                raise ScoringError(
                    f"Invariant failed: case incumbent {eid!r} cost {ent['work_cost']} "
                    f"not < reference cost {spec.case_reference_costs[cid]}"
                )
            if len(spec.case_baselines) > 1 and ent.get("all_cases_present") is not False:
                raise ScoringError(
                    f"Invariant failed: multi-case single-case incumbent {eid!r} must have all_cases_present=False"
                )

    for (race_id, spec_ver), agg in result.aggregate_incumbents.items():
        spec = result.races.get(race_id)
        if spec is not None and spec.spec_version == spec_ver and spec.case_baselines:
            expected_sum = 0
            for cid in sorted(spec.case_baselines):
                best = int(spec.case_baselines[cid])
                cref = spec.case_reference_costs.get(cid)
                if cref is not None and int(cref) < best:
                    best = int(cref)
                cinc = result.case_incumbents.get((race_id, spec_ver, cid))
                if cinc is not None and int(cinc["work_cost"]) < best:
                    best = int(cinc["work_cost"])
                expected_sum += best
            if agg.get("aggregate_cost") != expected_sum:
                raise ScoringError(
                    f"Invariant failed: aggregate incumbent for {race_id} v{spec_ver} "
                    f"is {agg.get('aggregate_cost')} != expected per-case sum {expected_sum}"
                )

    # Correction history consistency: rejected or uncleared events must NEVER claim reinstated/revalidated.
    for corr in result.corrections:
        c_status = corr.get("status")
        c_eid = corr.get("event_id")
        if c_status in ("reinstated", "successfully_revalidated"):
            if c_eid is not None and c_eid in result.blocked_event_ids:
                raise ScoringError(
                    f"Invariant failed: blocked event {c_eid!r} recorded as {c_status!r} in corrections"
                )
            if corr.get("uncleared_ancestor_invalidation") is True:
                raise ScoringError(
                    f"Invariant failed: correction {corr.get('id')!r} claims {c_status!r} with uncleared ancestor"
                )

    # Dual-frontier optimality invariants: contradiction MUST quarantine & freeze awards.
    from tools.optimality import compute_optimality_gap_pct

    bound_by_id = {b["id"]: b for b in result.lower_bounds}
    for fk, fstate in result.frontier_states.items():
        u = fstate.get("upper_cost")
        lo = fstate.get("lower_cost")
        st = fstate.get("lifecycle_state")
        if u is not None and lo is not None and lo > u:
            if st != "quarantined":
                raise ScoringError(
                    f"Invariant failed: contradiction on {fk} (lower={lo} > upper={u}) must quarantine, got {st!r}"
                )
            if fstate.get("closure_allowed") is not False:
                raise ScoringError(f"Invariant failed: quarantined frontier {fk} must disallow closure")
        expected_gap = compute_optimality_gap_pct(u, lo)
        if fstate.get("optimality_gap_pct") != expected_gap:
            raise ScoringError(
                f"Invariant failed: frontier {fk} gap {fstate.get('optimality_gap_pct')!r} != {expected_gap!r}"
            )
    for aw in result.awards:
        if aw["status"] == "active" and aw["kind"] == "lower_bound_step":
            b_rec = bound_by_id.get(str(aw.get("entry_id")))
            if b_rec is None or b_rec["decision"] != "accepted_lower_bound":
                raise ScoringError(
                    f"Invariant failed: active lower_bound_step award references invalid bound {aw.get('entry_id')!r}"
                )
            fk = (b_rec["race_id"], b_rec["spec_version"], b_rec["case_id"])
            if result.frontier_states.get(fk, {}).get("lifecycle_state") == "quarantined":
                raise ScoringError(
                    f"Invariant failed: active lower_bound_step award on quarantined frontier {fk}"
                )
