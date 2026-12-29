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
