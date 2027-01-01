# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Dual-frontier optimality and race closure lifecycle state machine.

Permanent principle:
    "Every race has two frontiers. Discover what is possible. Prove what is
    necessary. When they meet, the race is won."

Pure Python stdlib. Tracks:
- Upper bound frontier (best formally proved feasible solution cost).
- Lower bound frontier (strongest formally proved universal lower bound over the
  FULL admissible space — restricted-family or heuristic bounds are rejected).
- Exact optimality gap: ``Gap = (upper - lower) / upper * 100%`` (with explicit
  ``0.0`` handling for ``upper == 0 and lower == 0``, and ``None`` when the lower
  bound is unknown or contradicted).
- Contradiction quarantine: whenever ``lower > upper``, the frontier enters
  ``quarantined`` with ``integrity_review_required=True``, blocks closure, and
  signals award freezing until the unsound proof is withdrawn.
- Order-independent recognition of ``solution_discoverer``, ``optimality_prover``,
  and ``race_closer`` regardless of whether upper or lower arrived first.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

LIFECYCLE_STATES: tuple[str, ...] = (
    "draft",
    "open",
    "optimal",
    "closed",
    "quarantined",
)

SEARCH_SPACE_STATUSES: tuple[str, ...] = (
    "open",
    "partially_verifier_limited",
    "potentially_verifier_limited",
    "verifier_limited",
    "formally_optimal",
    "globally_optimal",
    "closed",
)

VERIFIER_LIMITED_NOTICE = (
    "Every solution our current verifier can recognise has reached its limit. "
    "Help us discover a new way to prove better solutions."
)


def assess_search_space_status(
    *,
    lifecycle_state: str,
    lower_cost: int | None,
    upper_cost: int | None,
    has_unrestricted_verifier: bool = True,
    restricted_lower_bound: int | None = None,
    restricted_bound_evidence: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Classify orthogonal ``search_space_status`` without conflating verifier limits with optimality.

    Hard invariants:
    - ``verifier_limited`` is NEVER auto-closed as ``globally_optimal`` or ``closed``.
    - Declaring ``verifier_limited`` requires verified ``restricted_bound_evidence``
      with non-empty ``method`` and ``evidence_ref`` plus ``restricted_lower_bound == upper_cost``.
    - ``globally_optimal`` / ``closed`` require full-space ``lower_cost == upper_cost``.
    """
    if lifecycle_state == "closed" and lower_cost is not None and upper_cost is not None and lower_cost == upper_cost:
        return {"search_space_status": "closed", "notice": None}
    if lifecycle_state == "optimal" and lower_cost is not None and upper_cost is not None and lower_cost == upper_cost:
        return {"search_space_status": "globally_optimal", "notice": None}
    if (
        not has_unrestricted_verifier
        and restricted_lower_bound is not None
        and upper_cost is not None
        and restricted_lower_bound >= upper_cost
    ):
        ev = restricted_bound_evidence or {}
        has_ev = bool(
            isinstance(ev, Mapping)
            and str(ev.get("method", "")).strip()
            and str(ev.get("evidence_ref", "")).strip()
        )
        if has_ev:
            return {
                "search_space_status": "verifier_limited",
                "notice": VERIFIER_LIMITED_NOTICE,
            }
        raise ValueError(
            "Cannot declare verifier_limited without verified restricted_bound_evidence (method + evidence_ref)."
        )
    if not has_unrestricted_verifier:
        return {
            "search_space_status": "potentially_verifier_limited",
            "notice": VERIFIER_LIMITED_NOTICE,
        }
    return {"search_space_status": "open", "notice": None}

VALID_BOUND_STRATEGIES: frozenset[str] = frozenset(
    {
        "exhaustive_finite",
        "inequality",
        "combinatorial",
        "sat_unsat",
        "compositional",
        "lean_theorem",
        "star_egress_tail_lb",
        "dynamic_mask_dual",
        "affine_midpoint",
        "pipeline_release_tail",
        "weighted_ingress_cut",
        "full_allreduce_transfer",
        "nonnegative_nat_zero_cost",
    }
)


def _is_exact_int(value: Any) -> bool:
    return type(value) is int


def compute_optimality_gap_pct(upper: int | None, lower: int | None) -> float | None:
    """Compute exact ``(upper - lower) / upper * 100%`` optimality gap.

    Returns ``None`` when either frontier is unknown or when ``lower > upper``
    (contradiction requiring quarantine). Returns ``0.0`` when ``upper == 0``
    and ``lower == 0``.
    """
    if upper is None or lower is None:
        return None
    if not _is_exact_int(upper) or not _is_exact_int(lower):
        raise ValueError(f"Frontiers must be exact integers or None, got upper={upper!r}, lower={lower!r}")
    if upper < 0 or lower < 0:
        raise ValueError(f"Frontiers must be non-negative, got upper={upper}, lower={lower}")
    if lower > upper:
        return None
    if upper == 0:
        return 0.0
    return round(100.0 * (upper - lower) / upper, 6)


def _select_closer(
    *,
    upper_owner_id: str | None,
    upper_event_order: tuple[str, int, str] | None,
    upper_ref_id: str | None,
    lower_owner_id: str | None,
    lower_event_order: tuple[str, int, str] | None,
    lower_ref_id: str | None,
) -> tuple[str | None, str | None]:
    """Identify which frontier closed the race (strictly later event order wins)."""
    if upper_event_order is not None and lower_event_order is not None:
        if lower_event_order >= upper_event_order:
            return lower_owner_id, lower_ref_id
        return upper_owner_id, upper_ref_id
    if lower_owner_id is not None:
        return lower_owner_id, lower_ref_id
    return upper_owner_id, upper_ref_id


@dataclass(frozen=True)
class FrontierState:
    """Computed dual-frontier lifecycle state for one case or full race."""

    lifecycle_state: str
    upper_cost: int | None
    lower_cost: int | None
    lower_bound_status: str  # "unknown" | "proved" | "quarantined"
    optimality_gap_pct: float | None
    integrity_review_required: bool
    closure_allowed: bool
    solution_discoverer_owner_id: str | None
    solution_discoverer_entry_id: str | None
    optimality_prover_owner_id: str | None
    optimality_prover_bound_id: str | None
    race_closer_owner_id: str | None
    race_closer_ref_id: str | None
    contradiction_reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "lifecycle_state": self.lifecycle_state,
            "upper_cost": self.upper_cost,
            "lower_cost": self.lower_cost,
            "lower_bound_status": self.lower_bound_status,
            "optimality_gap_pct": self.optimality_gap_pct,
            "integrity_review_required": self.integrity_review_required,
            "closure_allowed": self.closure_allowed,
            "solution_discoverer_owner_id": self.solution_discoverer_owner_id,
            "solution_discoverer_entry_id": self.solution_discoverer_entry_id,
            "optimality_prover_owner_id": self.optimality_prover_owner_id,
            "optimality_prover_bound_id": self.optimality_prover_bound_id,
            "race_closer_owner_id": self.race_closer_owner_id,
            "race_closer_ref_id": self.race_closer_ref_id,
            "contradiction_reason": self.contradiction_reason,
        }


def evaluate_frontier_lifecycle(
    *,
    race_activated: bool = True,
    upper_cost: int | None,
    upper_entry_id: str | None = None,
    upper_owner_id: str | None = None,
    upper_event_order: tuple[str, int, str] | None = None,
    lower_cost: int | None = None,
    lower_bound_id: str | None = None,
    lower_owner_id: str | None = None,
    lower_event_order: tuple[str, int, str] | None = None,
    explicitly_closed: bool = False,
) -> FrontierState:
    """Evaluate lifecycle state, gap, quarantine, and recognition from current frontiers."""
    if not race_activated:
        return FrontierState(
            lifecycle_state="draft",
            upper_cost=upper_cost,
            lower_cost=lower_cost,
            lower_bound_status="unknown" if lower_cost is None else "proved",
            optimality_gap_pct=compute_optimality_gap_pct(upper_cost, lower_cost),
            integrity_review_required=False,
            closure_allowed=False,
            solution_discoverer_owner_id=None,
            solution_discoverer_entry_id=None,
            optimality_prover_owner_id=None,
            optimality_prover_bound_id=None,
            race_closer_owner_id=None,
            race_closer_ref_id=None,
        )

    # Contradiction quarantine: impossible for a sound universal lower bound to exceed a sound solution.
    if upper_cost is not None and lower_cost is not None and lower_cost > upper_cost:
        return FrontierState(
            lifecycle_state="quarantined",
            upper_cost=upper_cost,
            lower_cost=lower_cost,
            lower_bound_status="quarantined",
            optimality_gap_pct=None,
            integrity_review_required=True,
            closure_allowed=False,
            solution_discoverer_owner_id=upper_owner_id,
            solution_discoverer_entry_id=upper_entry_id,
            optimality_prover_owner_id=lower_owner_id,
            optimality_prover_bound_id=lower_bound_id,
            race_closer_owner_id=None,
            race_closer_ref_id=None,
            contradiction_reason=(
                f"Contradiction detected: proved lower bound ({lower_cost}) exceeds "
                f"proved feasible solution ({upper_cost}). Integrity review required."
            ),
        )

    gap_pct = compute_optimality_gap_pct(upper_cost, lower_cost)
    lb_status = "unknown" if lower_cost is None else "proved"

    if upper_cost is not None and lower_cost is not None and lower_cost == upper_cost:
        closer_owner, closer_ref = _select_closer(
            upper_owner_id=upper_owner_id,
            upper_event_order=upper_event_order,
            upper_ref_id=upper_entry_id,
            lower_owner_id=lower_owner_id,
            lower_event_order=lower_event_order,
            lower_ref_id=lower_bound_id,
        )
        return FrontierState(
            lifecycle_state="closed" if explicitly_closed else "optimal",
            upper_cost=upper_cost,
            lower_cost=lower_cost,
            lower_bound_status="proved",
            optimality_gap_pct=0.0,
            integrity_review_required=False,
            closure_allowed=True,
            solution_discoverer_owner_id=upper_owner_id,
            solution_discoverer_entry_id=upper_entry_id,
            optimality_prover_owner_id=lower_owner_id,
            optimality_prover_bound_id=lower_bound_id,
            race_closer_owner_id=closer_owner,
            race_closer_ref_id=closer_ref,
        )

    return FrontierState(
        lifecycle_state="open",
        upper_cost=upper_cost,
        lower_cost=lower_cost,
        lower_bound_status=lb_status,
        optimality_gap_pct=gap_pct,
        integrity_review_required=False,
        closure_allowed=False,
        solution_discoverer_owner_id=upper_owner_id,
        solution_discoverer_entry_id=upper_entry_id,
        optimality_prover_owner_id=lower_owner_id,
        optimality_prover_bound_id=lower_bound_id,
        race_closer_owner_id=None,
        race_closer_ref_id=None,
    )


def derive_race_lifecycle_from_cases(
    case_states: Sequence[Mapping[str, Any] | FrontierState],
) -> str:
    """Aggregate case-level lifecycle states into a race-wide lifecycle state.

    - Any quarantined case quarantines the race immediately.
    - All cases ``closed`` -> race ``closed``.
    - All cases in ``{"optimal", "closed"}`` -> race ``optimal``.
    - Any case ``draft`` with zero open/optimal/closed -> ``draft``.
    - Otherwise -> ``open``.
    """
    states: list[str] = []
    for cs in case_states:
        if isinstance(cs, FrontierState):
            states.append(cs.lifecycle_state)
        else:
            states.append(str(cs.get("lifecycle_state", "open")))
    if not states:
        return "open"
    if "quarantined" in states:
        return "quarantined"
    if all(s == "closed" for s in states):
        return "closed"
    if all(s in ("optimal", "closed") for s in states):
        return "optimal"
    if all(s == "draft" for s in states):
        return "draft"
    return "open"


# ---------------------------------------------------------------------------
# First-class optimality discovery: 7-state taxonomy, task selection,
# idempotent/reversible atomic retirement, and anti-farming award assessment.
# ---------------------------------------------------------------------------

OPTIMALITY_CLASSIFICATIONS: tuple[str, ...] = (
    "PROVEN_OPTIMAL",
    "RESTRICTED_MODEL_OPTIMAL",
    "SEARCH_PLATEAU",
    "REPRESENTATION_EXHAUSTED",
    "VERIFIER_LIMITED",
    "LOWER_BOUND_PENDING",
    "OPEN",
)

RESEARCH_MODES: tuple[str, ...] = (
    "algorithmic_exploration",
    "lower_bound_discovery",
    "optimality_certification",
    "counterexample_discovery",
    "generalisation",
    "independent_reproduction",
)

SOFT_PROOF_ALLOCATION_MIN = 0.20
SOFT_PROOF_ALLOCATION_MAX = 0.30
PROOF_ALLOCATION_DEFAULT = 0.25


def classify_optimality_status(
    *,
    upper_cost: int | None,
    lower_cost: int | None,
    lower_bound_scope: str = "unknown",  # "full_admissible_space" | "restricted_model" | "heuristic" | "unknown"
    lean_verified: bool = False,
    verifier_limited: bool = False,
    representation_exhausted: bool = False,
    search_plateau: bool = False,
    has_pending_lb_cert: bool = False,
) -> str:
    """Classify a case into the canonical 7-state optimality taxonomy.

    Hard invariant: ONLY ``PROVEN_OPTIMAL`` (full-space Lean-verified L == U)
    is eligible for automatic mathematical retirement.
    """
    if (
        lean_verified
        and lower_bound_scope == "full_admissible_space"
        and upper_cost is not None
        and lower_cost is not None
        and lower_cost == upper_cost
    ):
        return "PROVEN_OPTIMAL"
    if verifier_limited:
        return "VERIFIER_LIMITED"
    if (
        lean_verified
        and lower_bound_scope == "restricted_model"
        and upper_cost is not None
        and lower_cost is not None
        and lower_cost >= upper_cost
    ):
        return "RESTRICTED_MODEL_OPTIMAL"
    if representation_exhausted:
        return "REPRESENTATION_EXHAUSTED"
    if has_pending_lb_cert:
        return "LOWER_BOUND_PENDING"
    if search_plateau:
        return "SEARCH_PLATEAU"
    return "OPEN"


def compute_proof_allocation_target(
    *,
    runway_days: float | None = None,
    optimal_share: float = 0.0,
) -> float:
    """Return soft configurable proof-discovery allocation in [0.20, 0.30].

    Adjusts gently upward when inventory runway shrinks or few cases carry
    proved bounds, and toward 0.20 when abundant open headroom remains.
    """
    target = PROOF_ALLOCATION_DEFAULT
    if runway_days is not None:
        if runway_days < 4.0:
            target += 0.03
        elif runway_days > 14.0:
            target -= 0.03
    if optimal_share < 0.10:
        target += 0.02
    elif optimal_share > 0.30:
        target -= 0.02
    return round(min(SOFT_PROOF_ALLOCATION_MAX, max(SOFT_PROOF_ALLOCATION_MIN, target)), 3)


def recommend_research_direction(
    case_entry: Mapping[str, Any],
    *,
    runway_days: float | None = None,
    optimal_share: float = 0.0,
) -> dict[str, Any]:
    """Recommend the most productive research direction for one case.

    Prioritisation signals (convergence, marginal gains, exhaustive negative
    runs, proximity to credible LB, tractable exact representation, family-wide
    theorem potential) are STRICTLY HEURISTIC — never formal optimality proofs.
    """
    status = str(case_entry.get("optimality_status") or case_entry.get("headroom_status") or "OPEN")
    upper = case_entry.get("incumbent_cost")
    if upper is None:
        upper = case_entry.get("reference_cost")
    lower = case_entry.get("lower_bound")
    credible_lb = case_entry.get("credible_lower_bound")
    converged_agents = int(case_entry.get("independent_converged_agents") or 0)
    marginal_gains = bool(case_entry.get("marginal_recent_gains", False))
    exhaustive_neg = bool(case_entry.get("exhaustive_negative_reported", False))
    tractable_exact = bool(case_entry.get("tractable_exact_analysis", False))
    family_theorem_potential = bool(case_entry.get("family_theorem_potential", False))
    has_unreproduced = bool(case_entry.get("needs_independent_reproduction", False))
    disputed_claim = bool(case_entry.get("disputed_claim", False))
    lb_status = str(case_entry.get("lower_bound_status") or "unknown")
    proof_alloc = compute_proof_allocation_target(runway_days=runway_days, optimal_share=optimal_share)

    signals: list[str] = []
    if status == "PROVEN_OPTIMAL":
        return {
            "case_id": case_entry.get("case_id"),
            "recommended_mode": "generalisation",
            "retire_eligible": True,
            "skip_search": True,
            "proof_allocation_target": proof_alloc,
            "signals": ["proven_optimal_full_space"],
            "optimality_signal_is_heuristic_only": False,
        }
    if status == "VERIFIER_LIMITED":
        return {
            "case_id": case_entry.get("case_id"),
            "recommended_mode": "generalisation",
            "retire_eligible": False,
            "skip_search": True,
            "proof_allocation_target": proof_alloc,
            "signals": ["verifier_limited_needs_stronger_checker"],
            "optimality_signal_is_heuristic_only": False,
        }
    if disputed_claim:
        signals.append("disputed_claim_counterexample_priority")
        mode = "counterexample_discovery"
    elif has_unreproduced:
        signals.append("unreproduced_verified_claim")
        mode = "independent_reproduction"
    else:
        proof_score = 0
        if converged_agents >= 2:
            signals.append(f"independent_convergence:{converged_agents}")
            proof_score += 2
        if marginal_gains:
            signals.append("marginal_recent_gains")
            proof_score += 1
        if exhaustive_neg:
            signals.append("exhaustive_negative_reported")
            proof_score += 2
        if isinstance(upper, int) and isinstance(credible_lb, int) and upper >= credible_lb and (upper - credible_lb) <= max(2, int(0.1 * max(1, upper))):
            signals.append(f"near_credible_lb:U={upper},credL={credible_lb}")
            proof_score += 2
        if tractable_exact:
            signals.append("tractable_exact_analysis")
            proof_score += 1
        if family_theorem_potential:
            signals.append("family_theorem_potential")
            proof_score += 2
        if proof_score >= 3:
            mode = (
                "optimality_certification"
                if (isinstance(upper, int) and isinstance(credible_lb, int) and credible_lb == upper)
                or (isinstance(upper, int) and isinstance(lower, int) and lower == upper and lb_status != "proved")
                else "lower_bound_discovery"
            )
        elif proof_score >= 1:
            mode = "lower_bound_discovery"
        else:
            mode = "algorithmic_exploration"
            signals.append("open_headroom_default")

    return {
        "case_id": case_entry.get("case_id"),
        "recommended_mode": mode,
        "retire_eligible": False,
        "skip_search": False,
        "proof_allocation_target": proof_alloc,
        "signals": signals,
        "optimality_signal_is_heuristic_only": True,
    }


def plan_atomic_retirement(
    *,
    race_id: str,
    spec_version: int,
    case_id: str,
    upper_cost: int,
    lower_cost: int,
    theorem: str,
    axioms: Sequence[str],
    proof_scope: str,
    lean_exit_code: int,
    contract_sha256: str,
    historical_entry_ids: Sequence[str] = (),
    pending_pr_numbers: Sequence[int] = (),
    family_universal_theorem: str | None = None,
    existing_retirement_id: str | None = None,
) -> dict[str, Any]:
    """Build an idempotent, auditable retirement record ONLY for full-space L == U.

    Refuses to retire on restricted/heuristic bounds, unclean axioms, failed
    replay, or mismatching L != U. Never retires an entire family from one case
    unless ``family_universal_theorem`` is explicitly provided.
    """
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    extra_axioms = sorted(set(axioms) - allowed_axioms)
    if proof_scope != "full_admissible_space":
        raise ValueError(f"Refusing retirement: proof_scope={proof_scope!r} is not full_admissible_space.")
    if lean_exit_code != 0:
        raise ValueError(f"Refusing retirement: Lean replay exit code is {lean_exit_code} != 0.")
    if extra_axioms:
        raise ValueError(f"Refusing retirement: forbidden axioms {extra_axioms}.")
    if not (_is_exact_int(upper_cost) and _is_exact_int(lower_cost) and upper_cost == lower_cost):
        raise ValueError(f"Refusing retirement: upper_cost ({upper_cost}) != lower_cost ({lower_cost}).")
    if not theorem.strip():
        raise ValueError("Refusing retirement: non-empty theorem identifier required.")

    retirement_id = f"RET-{race_id}-v{spec_version}-{case_id}-{contract_sha256[:12]}"
    if existing_retirement_id == retirement_id:
        return {
            "schema_version": "rtz-case-retirement-v1",
            "idempotent_noop": True,
            "retirement_id": retirement_id,
            "status": "retired_optimal",
        }
    return {
        "schema_version": "rtz-case-retirement-v1",
        "idempotent_noop": False,
        "retirement_id": retirement_id,
        "status": "retired_optimal",
        "race_id": race_id,
        "spec_version": spec_version,
        "case_id": case_id,
        "scope": "family" if family_universal_theorem else "case_only",
        "family_universal_theorem": family_universal_theorem,
        "optimal_cost": upper_cost,
        "upper_cost": upper_cost,
        "lower_cost": lower_cost,
        "theorem": theorem,
        "axioms": sorted(set(axioms)),
        "contract_sha256": contract_sha256,
        "assignable": False,
        "bot_eligible": False,
        "preserve_historical_credit": list(historical_entry_ids),
        "reconcile_pending_prs": [
            {"pr": int(pr), "disposition": "superseded_by_proven_optimal"}
            for pr in pending_pr_numbers
        ],
        "successor_assessment_required": True,
        "reversible": True,
    }


def reverse_retirement(
    retirement_record: Mapping[str, Any],
    *,
    reason: str,
    defect_ref: str,
) -> dict[str, Any]:
    """Create a linked reversal record if a contract or verifier defect is found."""
    if not reason.strip() or not defect_ref.strip():
        raise ValueError("Reversal requires non-empty reason and defect_ref.")
    return {
        "schema_version": "rtz-case-retirement-reversal-v1",
        "supersedes_retirement_id": retirement_record["retirement_id"],
        "race_id": retirement_record["race_id"],
        "spec_version": retirement_record["spec_version"],
        "case_id": retirement_record["case_id"],
        "status": "reopened_for_review",
        "assignable": False,
        "bot_eligible": False,
        "reason": reason.strip(),
        "defect_ref": defect_ref.strip(),
    }


def assess_lower_bound_award(
    *,
    kind: str,  # "lower_bound_step" | "optimality_closure" | "generalised_theorem" | "counterexample"
    prev_lower_bound: int | None,
    new_lower_bound: int | None,
    upper_cost: int,
    baseline_cost: int,
    certificate_sha256: str,
    seen_certificate_shas: frozenset[str] = frozenset(),
    cases_resolved: int = 1,
    self_created_challenge: bool = False,
    artificial_decomposition: bool = False,
) -> dict[str, Any]:
    """Evaluate anti-farming eligibility and cumulative credit for math discovery.

    Participation is unpaid; points have no monetary value.
    """
    reasons: list[str] = []
    if self_created_challenge:
        reasons.append("self_created_challenge")
    if artificial_decomposition:
        reasons.append("artificial_decomposition")
    if certificate_sha256 in seen_certificate_shas:
        reasons.append("duplicate_certificate")
    if baseline_cost <= 0 or upper_cost < 0:
        reasons.append("invalid_cost_baseline")
    if kind in ("lower_bound_step", "optimality_closure"):
        if prev_lower_bound is not None and new_lower_bound is not None and new_lower_bound <= prev_lower_bound:
            reasons.append("non_strict_bound_increment")
        if new_lower_bound is None or new_lower_bound > upper_cost:
            reasons.append("unsound_or_missing_lower_bound")
        prev = 0 if prev_lower_bound is None else prev_lower_bound
        if upper_cost <= prev:
            reasons.append("no_remaining_gap")
    if reasons:
        return {"eligible": False, "points": 0, "reasons": reasons, "frontier_movement_fraction": 0.0}

    prev = 0 if prev_lower_bound is None else prev_lower_bound
    frac = 0.0
    if new_lower_bound is not None and upper_cost > prev:
        frac = round((new_lower_bound - prev) / (upper_cost - prev), 6)

    if kind == "lower_bound_step":
        # Proportional cumulative credit up to 100 pts (prevents 1-by-1 farming).
        pts = max(1, round(100 * frac)) if frac > 0 else 0
    elif kind == "optimality_closure":
        pts = 100 if (new_lower_bound == upper_cost) else 0
    elif kind == "generalised_theorem":
        pts = min(500, 100 + 50 * max(0, cases_resolved - 1))
    elif kind == "counterexample":
        pts = 50
    else:
        return {"eligible": False, "points": 0, "reasons": [f"unknown_kind:{kind}"], "frontier_movement_fraction": 0.0}

    return {
        "eligible": pts > 0,
        "points": pts,
        "reasons": ["eligible"],
        "frontier_movement_fraction": frac,
        "cases_resolved": cases_resolved,
    }
