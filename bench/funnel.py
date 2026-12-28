# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Race to Zero contributors
"""Six-stage progressive GPU evaluation funnel and replication slot allocator.

Separates exploratory tuning inputs from frozen confirmation inputs (withheld
until candidate freeze), reserves an explicit ``exploration_budget_fraction``
for unusual solutions outperforming expectations, and applies predeclared
statistical stopping rules.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Mapping, Sequence

FUNNEL_STAGES: tuple[str, ...] = (
    "static_validation",
    "cpu_cost_eligibility",
    "formal_verification",
    "initial_gpu_screening",
    "independent_confirmation",
    "hardware_portability",
)


@dataclass(frozen=True)
class FunnelCandidate:
    """Candidate metadata tracked through the 6-stage evaluation funnel."""

    candidate_id: str
    discovery_sha256: str
    spec_sha256: str
    current_stage: str
    stage_results: Mapping[str, bool]
    predicted_work_reduction: float
    observed_screening_speedup: float | None
    unexpectedness_score: float
    existing_independent_replications: int
    target_replications: int = 3
    is_frozen: bool = False
    paired_samples_n: int = 0
    ci_low: float | None = None
    ci_high: float | None = None


def check_stopping_rule(
    *,
    paired_samples_n: int,
    ci_low: float | None,
    ci_high: float | None,
    min_samples: int = 30,
    max_samples: int = 120,
) -> str:
    """Apply predeclared statistical stopping rules (no post-hoc peeking)."""
    if paired_samples_n < min_samples:
        return "continue_sampling"
    if ci_low is not None and ci_low > 1.0:
        return "stop_clear_gain"
    if ci_high is not None and ci_high < 1.0:
        return "stop_clear_regression"
    if paired_samples_n >= max_samples:
        return "stop_budget_cap"
    return "continue_sampling"


def evaluate_funnel_progression(candidate: FunnelCandidate) -> dict[str, object]:
    """Validate stage ordering, confirmation input freeze, and stopping rule status."""
    if candidate.current_stage not in FUNNEL_STAGES:
        raise ValueError(f"Unknown funnel stage: {candidate.current_stage!r}")
    idx = FUNNEL_STAGES.index(candidate.current_stage)
    prereqs = FUNNEL_STAGES[:idx]
    missing_prereqs = [s for s in prereqs if candidate.stage_results.get(s) is not True]

    confirmation_released = bool(
        candidate.is_frozen
        and not missing_prereqs
        and candidate.stage_results.get("formal_verification") is True
    )
    stopping = check_stopping_rule(
        paired_samples_n=candidate.paired_samples_n,
        ci_low=candidate.ci_low,
        ci_high=candidate.ci_high,
    )
    return {
        "candidate_id": candidate.candidate_id,
        "current_stage": candidate.current_stage,
        "eligible_for_current_stage": len(missing_prereqs) == 0,
        "missing_prerequisites": missing_prereqs,
        "exploratory_inputs_allowed": True,
        "confirmation_inputs_released": confirmation_released,
        "stopping_decision": stopping,
    }


def rank_and_allocate_replication(
    candidates: Sequence[FunnelCandidate],
    total_slots: int,
    *,
    exploration_budget_fraction: float = 0.20,
) -> dict[str, object]:
    """Prioritize promising/under-replicated discoveries while reserving exploration slots."""
    if type(total_slots) is not int or total_slots < 0:
        raise ValueError("total_slots must be a non-negative integer")
    if not (0.0 <= exploration_budget_fraction <= 0.50) or not math.isfinite(exploration_budget_fraction):
        raise ValueError("exploration_budget_fraction must be in [0.0, 0.50]")

    eligible: list[FunnelCandidate] = []
    withheld_unfrozen: list[str] = []
    stopping_decisions: dict[str, str] = {}

    for cand in candidates:
        prog = evaluate_funnel_progression(cand)
        stopping_decisions[cand.candidate_id] = str(prog["stopping_decision"])
        if not cand.is_frozen:
            withheld_unfrozen.append(cand.candidate_id)
            continue
        if not prog["confirmation_inputs_released"]:
            continue
        if cand.existing_independent_replications >= cand.target_replications:
            continue
        eligible.append(cand)

    if total_slots == 0 or not eligible:
        return {
            "allocated_exploitation": [],
            "allocated_exploration": [],
            "deferred": [c.candidate_id for c in eligible],
            "withheld_unfrozen_confirmation_inputs": withheld_unfrozen,
            "exploration_budget_fraction": exploration_budget_fraction,
            "stopping_decisions": stopping_decisions,
        }

    exploration_quota = math.floor(total_slots * exploration_budget_fraction)
    if exploration_quota == 0 and exploration_budget_fraction > 0.0 and total_slots >= 2:
        exploration_quota = 1
    exploitation_quota = total_slots - exploration_quota

    # Exploitation: prioritize under-replicated high-speedup / high-work-reduction candidates.
    def _exploit_score(c: FunnelCandidate) -> tuple[float, float, int, str]:
        deficit = max(0, c.target_replications - c.existing_independent_replications)
        speedup = c.observed_screening_speedup if c.observed_screening_speedup is not None else 1.0
        return (
            speedup * (1.0 + max(0.0, c.predicted_work_reduction)),
            float(deficit),
            -c.existing_independent_replications,
            c.candidate_id,
        )

    # Exploration: prioritize unusual solutions outperforming expectations.
    def _explore_score(c: FunnelCandidate) -> tuple[float, float, str]:
        speedup = c.observed_screening_speedup if c.observed_screening_speedup is not None else 1.0
        return (
            max(0.0, min(1.0, c.unexpectedness_score)),
            speedup,
            c.candidate_id,
        )

    # Reserve exploration slots FIRST so unusual breakthroughs are not starved.
    explore_ranked = sorted(eligible, key=_explore_score, reverse=True)
    allocated_exploration: list[str] = []
    chosen: set[str] = set()
    for c in explore_ranked:
        if len(allocated_exploration) >= exploration_quota:
            break
        if c.unexpectedness_score >= 0.50:
            allocated_exploration.append(c.candidate_id)
            chosen.add(c.candidate_id)

    exploit_ranked = [c for c in sorted(eligible, key=_exploit_score, reverse=True) if c.candidate_id not in chosen]
    remaining_slots = total_slots - len(allocated_exploration)
    allocated_exploitation: list[str] = []
    for c in exploit_ranked:
        if len(allocated_exploitation) >= min(exploitation_quota, remaining_slots) and len(allocated_exploration) >= exploration_quota:
            break
        if len(allocated_exploitation) >= remaining_slots:
            break
        allocated_exploitation.append(c.candidate_id)
        chosen.add(c.candidate_id)

    deferred = [c.candidate_id for c in eligible if c.candidate_id not in chosen]
    return {
        "allocated_exploitation": allocated_exploitation,
        "allocated_exploration": allocated_exploration,
        "deferred": deferred,
        "withheld_unfrozen_confirmation_inputs": withheld_unfrozen,
        "exploration_budget_fraction": exploration_budget_fraction,
        "stopping_decisions": stopping_decisions,
    }
