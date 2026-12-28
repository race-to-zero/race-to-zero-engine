# SPDX-License-Identifier: Apache-2.0
"""CPU-evaluable search framework following the Bitter Lesson.

Key guarantees:
- Separates search_mode="algorithm" (may change the frozen work metric, subject
  to independent verification) from search_mode="schedule" (explores legal
  schedules for a fixed plan; CANNOT claim an algorithmic work reduction).
- Never trusts self-reported scores from proposals; every candidate is always
  re-scored by the task evaluator.
- Logs both valid and invalid proposals honestly, retains diverse candidates,
  and shortlists at most 4 candidates per run for downstream checking/timing.
- CuBeansPTEMCAdapter probes pinned CuBeans availability (commit
  99bbba880dfc271e740c230f0dfe268a6eadc125). When pinned CuBeans algorithmic
  PT-EMC and scikit-learn are installed, it drives upstream
  PTEMCSurrogateOptimizer (resolve_optimizer("pt_emc").bind/ask/tell/stats).
  When unavailable, it fails transparently to CPU local search
  (actual_engine="cpu_local_fallback", pt_emc_available=False); fallback is
  NEVER labelled PT-EMC.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import importlib.util
import math
import os
from pathlib import Path
import random
import subprocess
import time
from typing import Any, Callable, Literal, Sequence

from checkers.bean.adapter import (
    AdapterRejectionError,
    canonical_json_bytes,
    load_upstream_pins,
    lower_plan,
    probe_host_toolchain,
    sha256_hex,
)

from .n03_exhaustive import evaluate_n03_permutation, load_n03_spec

SearchMode = Literal["algorithm", "schedule"]

DEFAULT_SHORTLIST_CAP = 4
MAX_ALLOWED_SHORTLIST_CAP = 4


@dataclass(frozen=True)
class Proposal:
    """Untrusted candidate proposal supplied to the search harness."""

    plan: Any
    self_reported_score: int | float | None = None
    origin: str = "engine"


def _require_strict_int(
    val: Any, name: str, *, min_val: int | None = None, max_val: int | None = None
) -> int:
    if type(val) is not int:
        raise ValueError(f"{name} must be an integer, got {type(val).__name__}: {val!r}")
    if min_val is not None and val < min_val:
        raise ValueError(f"{name} must be >= {min_val}, got {val}")
    if max_val is not None and val > max_val:
        raise ValueError(f"{name} must be <= {max_val}, got {val}")
    return val


def _require_strict_bool(val: Any, name: str) -> bool:
    if type(val) is not bool:
        raise ValueError(f"{name} must be a boolean, got {type(val).__name__}: {val!r}")
    return val


def _require_finite_number(val: Any, name: str, *, gt: float | None = None) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{name} must be a finite number, got {type(val).__name__}: {val!r}")
    fval = float(val)
    if not math.isfinite(fval):
        raise ValueError(f"{name} must be finite, got {val!r}")
    if gt is not None and not (fval > gt):
        raise ValueError(f"{name} must be > {gt}, got {val!r}")
    return fval


@dataclass(frozen=True)
class EvaluationResult:
    """Independent re-scoring output produced by a task evaluator."""

    valid: bool
    cost: int | float | None
    descriptor: tuple[int, ...] | None
    reason: str
    changes_work_metric: bool
    canonical_key: str

    def __post_init__(self) -> None:
        _require_strict_bool(self.valid, "EvaluationResult.valid")
        _require_strict_bool(self.changes_work_metric, "EvaluationResult.changes_work_metric")
        if self.cost is not None:
            _require_finite_number(self.cost, "EvaluationResult.cost")


@dataclass(frozen=True)
class ShortlistedCandidate:
    """Candidate retained (at most 4 per run) for downstream verification/timing."""

    rank: int
    role: str  # "best_valid", "diverse_elite", or "exploration_higher_cost"
    canonical_key: str
    plan: Any
    cost: int | float
    descriptor: tuple[int, ...] | None
    proposal_index: int
    changes_work_metric: bool


@dataclass
class SearchTask:
    """Task definition binding search mode, independent evaluator, and generators."""

    task_id: str
    spec_version: int
    search_mode: SearchMode
    changes_work_metric_allowed: bool
    metric_name: str
    baseline_plan: Any
    evaluator: Callable[[Any], EvaluationResult]
    sampler: Callable[[random.Random], Any]
    mutator: Callable[[Any, random.Random], Any]
    canonicalizer: Callable[[Any], str] = field(
        default=lambda plan: sha256_hex(canonical_json_bytes(plan))
    )

    def __post_init__(self) -> None:
        _require_strict_int(self.spec_version, "SearchTask.spec_version", min_val=1)
        _require_strict_bool(self.changes_work_metric_allowed, "SearchTask.changes_work_metric_allowed")
        if self.search_mode not in ("algorithm", "schedule"):
            raise ValueError(f"Unsupported search_mode: {self.search_mode!r}")
        if self.search_mode == "schedule" and self.changes_work_metric_allowed:
            raise ValueError(
                "Schedule search CANNOT set changes_work_metric_allowed=True; "
                "schedule tuning alone cannot claim an algorithmic work reduction."
            )

    def evaluate(self, plan: Any) -> EvaluationResult:
        result = self.evaluator(plan)
        _require_strict_bool(result.valid, "EvaluationResult.valid")
        _require_strict_bool(result.changes_work_metric, "EvaluationResult.changes_work_metric")
        if result.cost is not None:
            _require_finite_number(result.cost, "EvaluationResult.cost")
        if self.search_mode == "schedule" and result.changes_work_metric:
            raise ValueError(
                "Evaluator violated schedule-mode contract by marking changes_work_metric=True"
            )
        return result


@dataclass(frozen=True)
class SearchResult:
    """Complete auditable record of one CPU-only search run."""

    requested_engine: str
    actual_engine: str
    pt_emc_available: bool
    fallback_reason: str | None
    search_mode: SearchMode
    changes_work_metric: bool
    task_id: str
    spec_version: int
    metric_name: str
    seed: int
    starting_plan_key: str
    max_proposals: int
    max_seconds: float
    proposals_attempted: int
    distinct_proposals: int
    valid_proposals: int
    invalid_proposals: int
    ignored_self_reported_scores: int
    baseline_cost: int | float | None
    best_valid_cost: int | float | None
    best_plan: Any
    first_valid_gain_proposal: int | None
    first_valid_gain_seconds: float | None
    gains_per_proposal: float
    elapsed_seconds: float
    gpu_time_seconds: float
    shortlist: list[ShortlistedCandidate]
    history: list[dict[str, Any]]
    optimizer_stats: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "requested_engine": self.requested_engine,
            "actual_engine": self.actual_engine,
            "pt_emc_available": self.pt_emc_available,
            "fallback_reason": self.fallback_reason,
            "search_mode": self.search_mode,
            "changes_work_metric": self.changes_work_metric,
            "task_id": self.task_id,
            "spec_version": self.spec_version,
            "metric_name": self.metric_name,
            "seed": self.seed,
            "starting_plan_key": self.starting_plan_key,
            "max_proposals": self.max_proposals,
            "max_seconds": self.max_seconds,
            "proposals_attempted": self.proposals_attempted,
            "distinct_proposals": self.distinct_proposals,
            "valid_proposals": self.valid_proposals,
            "invalid_proposals": self.invalid_proposals,
            "ignored_self_reported_scores": self.ignored_self_reported_scores,
            "baseline_cost": self.baseline_cost,
            "best_valid_cost": self.best_valid_cost,
            "best_plan": self.best_plan,
            "first_valid_gain_proposal": self.first_valid_gain_proposal,
            "first_valid_gain_seconds": self.first_valid_gain_seconds,
            "gains_per_proposal": self.gains_per_proposal,
            "elapsed_seconds": self.elapsed_seconds,
            "gpu_time_seconds": self.gpu_time_seconds,
            "shortlist": [
                {
                    "rank": c.rank,
                    "role": c.role,
                    "canonical_key": c.canonical_key,
                    "plan": c.plan,
                    "cost": c.cost,
                    "descriptor": list(c.descriptor) if c.descriptor is not None else None,
                    "proposal_index": c.proposal_index,
                    "changes_work_metric": c.changes_work_metric,
                }
                for c in self.shortlist
            ],
            "history": self.history,
            "optimizer_stats": self.optimizer_stats,
        }


def _safe_canonical_key(task: SearchTask, plan: Any) -> str:
    try:
        return task.canonicalizer(plan)
    except (TypeError, ValueError):
        return sha256_hex(repr(plan).encode("utf-8", errors="replace"))


def _build_shortlist(
    valid_records: list[dict[str, Any]],
    *,
    shortlist_cap: int,
    allow_higher_cost_slot: bool,
    changes_work_metric: bool,
) -> list[ShortlistedCandidate]:
    """Shortlist at most 4 distinct valid candidates: best, diverse elites, and optional exploration."""
    shortlist_cap = _require_strict_int(
        shortlist_cap, "shortlist_cap", min_val=1, max_val=MAX_ALLOWED_SHORTLIST_CAP
    )
    _require_strict_bool(allow_higher_cost_slot, "allow_higher_cost_slot")
    _require_strict_bool(changes_work_metric, "changes_work_metric")
    if not valid_records:
        return []

    by_key: dict[str, dict[str, Any]] = {}
    for rec in valid_records:
        key = rec["canonical_key"]
        prev = by_key.get(key)
        if prev is None or rec["cost"] < prev["cost"]:
            by_key[key] = rec

    ordered = sorted(
        by_key.values(),
        key=lambda r: (r["cost"], r["proposal_index"], r["canonical_key"]),
    )

    chosen: list[tuple[str, dict[str, Any]]] = []
    used_keys: set[str] = set()
    used_descriptors: set[tuple[int, ...] | None] = set()

    # Slot 1: lowest verified cost.
    first = ordered[0]
    chosen.append(("best_valid", first))
    used_keys.add(first["canonical_key"])
    used_descriptors.add(first["descriptor"])

    reserve_explore = allow_higher_cost_slot and shortlist_cap >= 3 and len(ordered) >= 3
    diverse_budget = shortlist_cap - 1 if reserve_explore else shortlist_cap

    # Prefer distinct behavior descriptors for diversity.
    for rec in ordered[1:]:
        if len(chosen) >= diverse_budget:
            break
        if rec["canonical_key"] in used_keys:
            continue
        if rec["descriptor"] not in used_descriptors:
            chosen.append(("diverse_elite", rec))
            used_keys.add(rec["canonical_key"])
            used_descriptors.add(rec["descriptor"])

    # Optionally include a higher-cost valid candidate in the timing queue (Brief §4.3).
    if reserve_explore:
        for rec in reversed(ordered):
            if rec["canonical_key"] not in used_keys and rec["cost"] > first["cost"]:
                chosen.append(("exploration_higher_cost", rec))
                used_keys.add(rec["canonical_key"])
                break

    # Fill remaining slots by cost if still below cap.
    for rec in ordered[1:]:
        if len(chosen) >= shortlist_cap:
            break
        if rec["canonical_key"] not in used_keys:
            chosen.append(("diverse_elite", rec))
            used_keys.add(rec["canonical_key"])

    return [
        ShortlistedCandidate(
            rank=idx,
            role=role,
            canonical_key=rec["canonical_key"],
            plan=rec["plan"],
            cost=rec["cost"],
            descriptor=rec["descriptor"],
            proposal_index=rec["proposal_index"],
            changes_work_metric=changes_work_metric and rec["changes_work_metric"],
        )
        for idx, (role, rec) in enumerate(chosen[:shortlist_cap], start=1)
    ]


class SearchEngine:
    """Base class for bounded CPU-only search engines."""

    requested_engine: str = "base"
    actual_engine: str = "base"
    pt_emc_available: bool = False
    fallback_reason: str | None = None

    def _propose(
        self,
        task: SearchTask,
        rng: random.Random,
        state: dict[str, Any],
    ) -> Proposal:
        raise NotImplementedError

    def _on_evaluated(
        self,
        proposal: Proposal,
        result: EvaluationResult,
        state: dict[str, Any],
    ) -> None:
        return None

    def _init_state(
        self,
        task: SearchTask,
        start_plan: Any,
        start_eval: EvaluationResult,
    ) -> dict[str, Any]:
        return {"incumbent_plan": start_plan, "incumbent_eval": start_eval}

    def run(
        self,
        task: SearchTask,
        *,
        seed: int = 0,
        starting_plan: Any | None = None,
        max_proposals: int = 64,
        max_seconds: float = 900.0,
        shortlist_cap: int = DEFAULT_SHORTLIST_CAP,
        extra_proposals: Sequence[Proposal] = (),
        clock: Callable[[], float] | None = None,
    ) -> SearchResult:
        seed = _require_strict_int(seed, "seed")
        max_proposals = _require_strict_int(max_proposals, "max_proposals", min_val=1)
        max_seconds = _require_finite_number(max_seconds, "max_seconds", gt=0.0)
        shortlist_cap = _require_strict_int(
            shortlist_cap, "shortlist_cap", min_val=1, max_val=MAX_ALLOWED_SHORTLIST_CAP
        )

        now = clock if clock is not None else time.monotonic
        rng = random.Random(seed)
        start_time = now()

        start_plan = task.baseline_plan if starting_plan is None else starting_plan
        start_eval = task.evaluate(start_plan)
        start_key = start_eval.canonical_key if start_eval.valid else _safe_canonical_key(task, start_plan)
        baseline_cost = start_eval.cost if start_eval.valid else None

        state = self._init_state(task, start_plan, start_eval)
        seen_keys: set[str] = {start_key} if start_eval.valid else set()
        history: list[dict[str, Any]] = []
        valid_records: list[dict[str, Any]] = []

        best_cost: int | float | None = baseline_cost
        best_plan: Any = start_plan if start_eval.valid else None
        valid_count = 0
        invalid_count = 0
        ignored_self_reports = 0
        strict_gains = 0
        first_gain_proposal: int | None = None
        first_gain_seconds: float | None = None
        extra_iter = iter(extra_proposals)

        for idx in range(1, max_proposals + 1):
            elapsed = max(0.0, now() - start_time)
            if elapsed >= max_seconds:
                break

            injected = next(extra_iter, None)
            proposal = injected if injected is not None else self._propose(task, rng, state)
            if proposal.self_reported_score is not None:
                # Never trust self-reported scores; always re-score via evaluator.
                ignored_self_reports += 1

            # Always re-evaluate raw plan independently.
            result = task.evaluate(proposal.plan)
            canon_key = result.canonical_key if result.valid else _safe_canonical_key(task, proposal.plan)
            is_distinct = canon_key not in seen_keys
            if is_distinct:
                seen_keys.add(canon_key)

            entry: dict[str, Any] = {
                "proposal_index": idx,
                "origin": proposal.origin,
                "canonical_key": canon_key,
                "distinct": is_distinct,
                "valid": result.valid,
                "cost": result.cost,
                "descriptor": list(result.descriptor) if result.descriptor is not None else None,
                "reason": result.reason,
                "changes_work_metric": (
                    False if task.search_mode == "schedule" else result.changes_work_metric
                ),
                "self_reported_score_ignored": proposal.self_reported_score is not None,
            }
            history.append(entry)

            if result.valid and result.cost is not None:
                valid_count += 1
                valid_records.append(
                    {
                        "proposal_index": idx,
                        "canonical_key": canon_key,
                        "plan": proposal.plan,
                        "cost": result.cost,
                        "descriptor": result.descriptor,
                        "changes_work_metric": result.changes_work_metric,
                    }
                )
                if baseline_cost is not None and result.cost < baseline_cost:
                    if first_gain_proposal is None:
                        first_gain_proposal = idx
                        first_gain_seconds = max(0.0, now() - start_time)
                if best_cost is None or result.cost < best_cost:
                    if best_cost is not None and result.cost < best_cost:
                        strict_gains += 1
                    best_cost = result.cost
                    best_plan = proposal.plan
            else:
                invalid_count += 1

            self._on_evaluated(proposal, result, state)

        total_elapsed = max(0.0, now() - start_time)
        attempted = len(history)
        changes_work = (
            False
            if task.search_mode == "schedule"
            else bool(task.changes_work_metric_allowed and strict_gains > 0)
        )
        shortlist = _build_shortlist(
            valid_records,
            shortlist_cap=shortlist_cap,
            allow_higher_cost_slot=(task.search_mode == "schedule"),
            changes_work_metric=(task.search_mode == "algorithm" and task.changes_work_metric_allowed),
        )
        # Note: distinct_proposals counts distinct candidate proposals evaluated (excluding baseline seed).
        distinct_candidate_count = len({h["canonical_key"] for h in history})

        return SearchResult(
            requested_engine=self.requested_engine,
            actual_engine=self.actual_engine,
            pt_emc_available=self.pt_emc_available,
            fallback_reason=self.fallback_reason,
            search_mode=task.search_mode,
            changes_work_metric=changes_work,
            task_id=task.task_id,
            spec_version=task.spec_version,
            metric_name=task.metric_name,
            seed=seed,
            starting_plan_key=start_key,
            max_proposals=max_proposals,
            max_seconds=max_seconds,
            proposals_attempted=attempted,
            distinct_proposals=distinct_candidate_count,
            valid_proposals=valid_count,
            invalid_proposals=invalid_count,
            ignored_self_reported_scores=ignored_self_reports,
            baseline_cost=baseline_cost,
            best_valid_cost=best_cost,
            best_plan=best_plan,
            first_valid_gain_proposal=first_gain_proposal,
            first_valid_gain_seconds=first_gain_seconds,
            gains_per_proposal=(strict_gains / attempted) if attempted else 0.0,
            elapsed_seconds=total_elapsed,
            gpu_time_seconds=0.0,
            shortlist=shortlist,
            history=history,
        )


class RandomSearch(SearchEngine):
    """Uniform/random sampling baseline over the task grammar."""

    requested_engine = "random"
    actual_engine = "random"
    pt_emc_available = False
    fallback_reason = None

    def _propose(
        self,
        task: SearchTask,
        rng: random.Random,
        state: dict[str, Any],
    ) -> Proposal:
        return Proposal(plan=task.sampler(rng), origin="random_sample")


class LocalSearch(SearchEngine):
    """Pairwise-swap / local mutation search starting from the incumbent plan."""

    requested_engine = "local_search"
    actual_engine = "local_search"
    pt_emc_available = False
    fallback_reason = None

    def __init__(self, *, restart_after_stale: int = 16) -> None:
        self.restart_after_stale = _require_strict_int(
            restart_after_stale, "restart_after_stale", min_val=1
        )

    def _init_state(
        self,
        task: SearchTask,
        start_plan: Any,
        start_eval: EvaluationResult,
    ) -> dict[str, Any]:
        return {
            "incumbent_plan": start_plan,
            "incumbent_cost": start_eval.cost if start_eval.valid else None,
            "stale_steps": 0,
        }

    def _propose(
        self,
        task: SearchTask,
        rng: random.Random,
        state: dict[str, Any],
    ) -> Proposal:
        if state["stale_steps"] >= self.restart_after_stale:
            state["stale_steps"] = 0
            return Proposal(plan=task.sampler(rng), origin="local_restart")
        return Proposal(plan=task.mutator(state["incumbent_plan"], rng), origin="local_mutation")

    def _on_evaluated(
        self,
        proposal: Proposal,
        result: EvaluationResult,
        state: dict[str, Any],
    ) -> None:
        if result.valid and result.cost is not None:
            inc = state["incumbent_cost"]
            if inc is None or result.cost < inc:
                state["incumbent_plan"] = proposal.plan
                state["incumbent_cost"] = result.cost
                state["stale_steps"] = 0
                return
        state["stale_steps"] += 1


class MapElitesSearch(SearchEngine):
    """Simple quality-diversity archive keyed by evaluator-computed descriptors."""

    requested_engine = "map_elites"
    actual_engine = "map_elites"
    pt_emc_available = False
    fallback_reason = None

    def __init__(self, *, warmup_random: int = 4) -> None:
        self.warmup_random = _require_strict_int(warmup_random, "warmup_random", min_val=0)

    def _init_state(
        self,
        task: SearchTask,
        start_plan: Any,
        start_eval: EvaluationResult,
    ) -> dict[str, Any]:
        archive: dict[tuple[int, ...], tuple[int | float, Any]] = {}
        if start_eval.valid and start_eval.cost is not None and start_eval.descriptor is not None:
            archive[start_eval.descriptor] = (start_eval.cost, start_plan)
        return {"archive": archive, "step": 0}

    def _propose(
        self,
        task: SearchTask,
        rng: random.Random,
        state: dict[str, Any],
    ) -> Proposal:
        state["step"] += 1
        archive: dict[tuple[int, ...], tuple[int | float, Any]] = state["archive"]
        if state["step"] <= self.warmup_random or not archive:
            return Proposal(plan=task.sampler(rng), origin="map_elites_seed")
        keys = sorted(archive.keys())
        chosen_key = rng.choice(keys)
        parent_plan = archive[chosen_key][1]
        return Proposal(plan=task.mutator(parent_plan, rng), origin="map_elites_mutation")

    def _on_evaluated(
        self,
        proposal: Proposal,
        result: EvaluationResult,
        state: dict[str, Any],
    ) -> None:
        if not (result.valid and result.cost is not None and result.descriptor is not None):
            return
        archive: dict[tuple[int, ...], tuple[int | float, Any]] = state["archive"]
        existing = archive.get(result.descriptor)
        if existing is None or result.cost < existing[0]:
            archive[result.descriptor] = (result.cost, proposal.plan)


def _plan_to_numeric_features(plan: Any) -> list[float]:
    """Generic bounded numeric feature extractor for SearchTask plans."""
    if isinstance(plan, list):
        nums = [float(x) for x in plan[:32] if not isinstance(x, bool) and isinstance(x, (int, float)) and math.isfinite(float(x))]
        if nums:
            n = len(nums)
            mean = sum(nums) / n
            adj_diff = sum(abs(nums[i] - nums[i - 1]) for i in range(1, n)) / max(1, n - 1)
            return [*nums[:16], mean, adj_diff, float(n)]
    if isinstance(plan, dict):
        feats: list[float] = []
        for k in sorted(plan.keys())[:24]:
            v = plan[k]
            if isinstance(v, bool):
                feats.append(1.0 if v else 0.0)
            elif isinstance(v, (int, float)) and math.isfinite(float(v)):
                feats.append(float(v))
            elif isinstance(v, str):
                feats.append(float(int(sha256_hex(v.encode("utf-8"))[:6], 16) % 1024))
        if feats:
            return feats
    h = sha256_hex(repr(plan).encode("utf-8", errors="replace"))
    return [float(int(h[i : i + 4], 16)) / 65535.0 for i in range(0, 16, 4)]


def probe_cubeans_availability(
    *,
    cubeans_root: Path | None = None,
    pins_path: Path | None = None,
) -> dict[str, Any]:
    """Check whether pinned upstream CuBeans PT-EMC is installed and revision-matched."""
    from .cubeans_adapter import probe_cubeans_runtime

    return probe_cubeans_runtime(cubeans_root=cubeans_root, pins_path=pins_path)


class CuBeansPTEMCAdapter(LocalSearch):
    """Adapter for pinned CuBeans PT-EMC with honest fail-closed fallback.

    When pinned CuBeans algorithmic PT-EMC + scikit-learn are available, this
    engine invokes upstream ``resolve_optimizer("pt_emc")`` via
    ``EvolutionSpace`` / ``bind()`` / ``ask()`` / ``tell()`` / ``stats()``.
    Note: ``bean_kernel_evo_available`` is tracked separately and remains False
    unless ``beanc``, ``lean``, and ``nvcc`` also match upstream pins.

    When unavailable, this engine runs CPU local search and records:
        requested_engine = "cubeans_pt_emc"
        actual_engine    = "cpu_local_fallback"
        pt_emc_available = False
        fallback_reason  = "<explicit reason>"
    It NEVER labels the fallback as PT-EMC.
    """

    def __init__(
        self,
        *,
        cubeans_root: Path | None = None,
        pins_path: Path | None = None,
        restart_after_stale: int = 16,
        pt_emc_kwargs: dict[str, Any] | None = None,
    ) -> None:
        super().__init__(restart_after_stale=restart_after_stale)
        probe = probe_cubeans_availability(cubeans_root=cubeans_root, pins_path=pins_path)
        self.requested_engine = "cubeans_pt_emc"
        self.pt_emc_available = probe["pt_emc_available"] is True
        self.pt_emc_algorithmic_available = probe.get("pt_emc_algorithmic_available") is True
        self.bean_kernel_evo_available = probe.get("bean_kernel_evo_available") is True
        self.kernel_evo_reason = probe.get("kernel_evo_reason")
        self.pinned_cubeans_commit = str(probe["pinned_cubeans_commit"])
        self.observed_cubeans_commit = probe.get("observed_commit")
        self.pt_emc_kwargs = dict(pt_emc_kwargs or {})
        self.last_optimizer_stats: dict[str, Any] | None = None
        if self.pt_emc_available:
            self.actual_engine = "cubeans_pt_emc"
            self.fallback_reason = None
        else:
            self.actual_engine = "cpu_local_fallback"
            self.fallback_reason = str(probe["fallback_reason"])

    def run(
        self,
        task: SearchTask,
        *,
        seed: int = 0,
        starting_plan: Any | None = None,
        max_proposals: int = 64,
        max_seconds: float = 900.0,
        shortlist_cap: int = DEFAULT_SHORTLIST_CAP,
        extra_proposals: Sequence[Proposal] = (),
        clock: Callable[[], float] | None = None,
    ) -> SearchResult:
        if not self.pt_emc_available:
            self.last_optimizer_stats = None
            return super().run(
                task,
                seed=seed,
                starting_plan=starting_plan,
                max_proposals=max_proposals,
                max_seconds=max_seconds,
                shortlist_cap=shortlist_cap,
                extra_proposals=extra_proposals,
                clock=clock,
            )

        from .cubeans_adapter import load_cubeans_optimizer_symbols

        seed = _require_strict_int(seed, "seed")
        max_proposals = _require_strict_int(max_proposals, "max_proposals", min_val=1)
        max_seconds = _require_finite_number(max_seconds, "max_seconds", gt=0.0)
        shortlist_cap = _require_strict_int(
            shortlist_cap, "shortlist_cap", min_val=1, max_val=MAX_ALLOWED_SHORTLIST_CAP
        )

        syms = load_cubeans_optimizer_symbols()
        opt = (
            syms["PTEMCSurrogateOptimizer"](**self.pt_emc_kwargs)
            if self.pt_emc_kwargs
            else syms["resolve_optimizer"]("pt_emc")
        )
        outcome_cls = syms["CandidateOutcome"]
        now = clock if clock is not None else time.monotonic
        start_time = now()

        start_plan = task.baseline_plan if starting_plan is None else starting_plan
        start_eval = task.evaluate(start_plan)
        start_key = start_eval.canonical_key if start_eval.valid else _safe_canonical_key(task, start_plan)
        baseline_cost = start_eval.cost if start_eval.valid else None

        ev_space = syms["EvolutionSpace"](
            seeds=[start_plan],
            fingerprint_fn=lambda p: _safe_canonical_key(task, p),
            mutate_fn=task.mutator,
            schedule_mutate_fn=(task.mutator if task.search_mode == "schedule" else None),
            mechanism_fn=lambda p: f"m_{type(p).__name__}_{len(p) if hasattr(p, '__len__') else 0}",
            features_fn=_plan_to_numeric_features,
        )
        opt.bind(ev_space, seed=seed)

        seen_keys: set[str] = {start_key} if start_eval.valid else set()
        history: list[dict[str, Any]] = []
        valid_records: list[dict[str, Any]] = []
        best_cost: int | float | None = baseline_cost
        best_plan: Any = start_plan if start_eval.valid else None
        valid_count = 0
        invalid_count = 0
        ignored_self_reports = 0
        strict_gains = 0
        first_gain_proposal: int | None = None
        first_gain_seconds: float | None = None
        extra_iter = iter(extra_proposals)
        rng = random.Random(seed)

        for idx in range(1, max_proposals + 1):
            elapsed = max(0.0, now() - start_time)
            if elapsed >= max_seconds:
                break

            injected = next(extra_iter, None)
            if injected is not None:
                proposal = injected
            else:
                asked = opt.ask()
                if asked is None:
                    # Exhausted duplicate streak; draw one random fallback from task sampler
                    proposal = Proposal(plan=task.sampler(rng), origin="pt_emc_reseed")
                else:
                    cand, tag = asked
                    # Keep baseline start_plan strictly outside proposal budget if echoed as seed
                    if idx == 1 and _safe_canonical_key(task, cand) == start_key and start_eval.valid:
                        opt.tell(
                            cand,
                            outcome_cls(
                                fingerprint=start_key,
                                fitness=1.0,
                                error=0.0,
                                cosine=1.0,
                                feasible=True,
                                trainable=False,
                                mechanism=f"d_{start_eval.descriptor[0]}" if start_eval.descriptor else "default",
                                failed=False,
                            ),
                        )
                        asked2 = opt.ask()
                        if asked2 is not None:
                            cand, tag = asked2
                        else:
                            cand, tag = task.sampler(rng), "pt_emc_reseed"
                    proposal = Proposal(plan=cand, origin=f"cubeans_{tag}")

            if proposal.self_reported_score is not None:
                ignored_self_reports += 1

            result = task.evaluate(proposal.plan)
            canon_key = result.canonical_key if result.valid else _safe_canonical_key(task, proposal.plan)
            is_distinct = canon_key not in seen_keys
            if is_distinct:
                seen_keys.add(canon_key)

            if result.valid and result.cost is not None and float(result.cost) > 0.0:
                ref_base = float(baseline_cost) if (baseline_cost is not None and float(baseline_cost) > 0.0) else float(result.cost)
                fitness = ref_base / float(result.cost)
                mech = f"d_{result.descriptor[0]}" if result.descriptor else "default"
                opt.tell(
                    proposal.plan,
                    outcome_cls(
                        fingerprint=canon_key,
                        fitness=fitness,
                        error=0.0,
                        cosine=1.0,
                        feasible=True,
                        trainable=False,
                        mechanism=mech,
                        failed=False,
                    ),
                )
            else:
                opt.tell(
                    proposal.plan,
                    outcome_cls(
                        fingerprint=canon_key,
                        fitness=0.0,
                        error=99.0,
                        cosine=0.0,
                        feasible=False,
                        trainable=False,
                        mechanism="invalid",
                        failed=True,
                    ),
                )

            history.append(
                {
                    "proposal_index": idx,
                    "origin": proposal.origin,
                    "canonical_key": canon_key,
                    "distinct": is_distinct,
                    "valid": result.valid,
                    "cost": result.cost,
                    "descriptor": list(result.descriptor) if result.descriptor is not None else None,
                    "reason": result.reason,
                    "changes_work_metric": (
                        False if task.search_mode == "schedule" else result.changes_work_metric
                    ),
                    "self_reported_score_ignored": proposal.self_reported_score is not None,
                }
            )

            if result.valid and result.cost is not None:
                valid_count += 1
                valid_records.append(
                    {
                        "proposal_index": idx,
                        "canonical_key": canon_key,
                        "plan": proposal.plan,
                        "cost": result.cost,
                        "descriptor": result.descriptor,
                        "changes_work_metric": result.changes_work_metric,
                    }
                )
                if baseline_cost is not None and result.cost < baseline_cost:
                    if first_gain_proposal is None:
                        first_gain_proposal = idx
                        first_gain_seconds = max(0.0, now() - start_time)
                if best_cost is None or result.cost < best_cost:
                    if best_cost is not None and result.cost < best_cost:
                        strict_gains += 1
                    best_cost = result.cost
                    best_plan = proposal.plan
            else:
                invalid_count += 1

        total_elapsed = max(0.0, now() - start_time)
        attempted = len(history)
        changes_work = (
            False
            if task.search_mode == "schedule"
            else bool(task.changes_work_metric_allowed and strict_gains > 0)
        )
        shortlist = _build_shortlist(
            valid_records,
            shortlist_cap=shortlist_cap,
            allow_higher_cost_slot=(task.search_mode == "schedule"),
            changes_work_metric=(task.search_mode == "algorithm" and task.changes_work_metric_allowed),
        )
        distinct_candidate_count = len({h["canonical_key"] for h in history})
        opt_stats = opt.stats()
        self.last_optimizer_stats = opt_stats

        return SearchResult(
            requested_engine=self.requested_engine,
            actual_engine=self.actual_engine,
            pt_emc_available=self.pt_emc_available,
            fallback_reason=self.fallback_reason,
            search_mode=task.search_mode,
            changes_work_metric=changes_work,
            task_id=task.task_id,
            spec_version=task.spec_version,
            metric_name=task.metric_name,
            seed=seed,
            starting_plan_key=start_key,
            max_proposals=max_proposals,
            max_seconds=max_seconds,
            proposals_attempted=attempted,
            distinct_proposals=distinct_candidate_count,
            valid_proposals=valid_count,
            invalid_proposals=invalid_count,
            ignored_self_reported_scores=ignored_self_reports,
            baseline_cost=baseline_cost,
            best_valid_cost=best_cost,
            best_plan=best_plan,
            first_valid_gain_proposal=first_gain_proposal,
            first_valid_gain_seconds=first_gain_seconds,
            gains_per_proposal=(strict_gains / attempted) if attempted else 0.0,
            elapsed_seconds=total_elapsed,
            gpu_time_seconds=0.0,
            shortlist=shortlist,
            history=history,
            optimizer_stats=opt_stats,
        )


def make_n03_task(registry_path: Path | None = None) -> SearchTask:
    """Create the CPU-evaluable algorithmic permutation task for demo-spmv (N03)."""
    spec = load_n03_spec(registry_path)
    rows = tuple(tuple(int(b) for b in row) for row in spec["block_columns_by_row"])
    baseline = list(spec.get("baseline", list(range(len(rows)))))

    def evaluator(plan: Any) -> EvaluationResult:
        canon = sha256_hex(canonical_json_bytes(plan)) if isinstance(plan, list) else sha256_hex(repr(plan).encode("utf-8"))
        if not isinstance(plan, list):
            return EvaluationResult(False, None, None, "Plan must be a list of 8 ints", False, canon)
        try:
            cost = evaluate_n03_permutation(plan, rows, cache_cap=3)
        except ValueError as exc:
            return EvaluationResult(False, None, None, str(exc), False, canon)
        # Behavior descriptor: first row index and last row index bucketed (for MAP-Elites diversity).
        descriptor = (plan[0], plan[-1] // 2)
        return EvaluationResult(True, cost, descriptor, "ok", True, canon)

    def sampler(rng: random.Random) -> list[int]:
        perm = list(range(len(rows)))
        rng.shuffle(perm)
        return perm

    def mutator(plan: Any, rng: random.Random) -> list[int]:
        if not isinstance(plan, list) or len(plan) != len(rows):
            return sampler(rng)
        out = list(plan)
        i, j = rng.sample(range(len(out)), 2)
        out[i], out[j] = out[j], out[i]
        return out

    return SearchTask(
        task_id="demo-spmv",
        spec_version=1,
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        metric_name="lru_block_misses_cap3",
        baseline_plan=baseline,
        evaluator=evaluator,
        sampler=sampler,
        mutator=mutator,
    )


def make_m01_schedule_task() -> SearchTask:
    """Create a schedule-only M01 task backed by checkers.bean.adapter.lower_plan.

    Uses a transparent CPU schedule proxy (NOT a GPU measurement) solely to
    demonstrate schedule-mode separation: changes_work_metric is always False.
    """
    baseline: dict[str, Any] = {
        "out_dim": 4096,
        "in_dim": 4096,
        "row_group": 4,
        "lanes_per_row": 32,
        "block_threads": 128,
        "load_width_elems": 4,
        "reduction_layout": "warp_shuffle",
        "workspace_bytes": 16_384,
        "precision": "bf16",
    }

    def evaluator(plan: Any) -> EvaluationResult:
        try:
            lowered = lower_plan("m01_gemv_sched", plan)
        except AdapterRejectionError as exc:
            return EvaluationResult(
                valid=False,
                cost=None,
                descriptor=None,
                reason=str(exc),
                changes_work_metric=False,
                canonical_key=sha256_hex(repr(plan).encode("utf-8", errors="replace")),
            )
        sched = lowered.canonical_ir["schedule"]
        # Unmeasured CPU proxy balancing launch occupancy and workspace overhead; NOT GPU time.
        proxy_cost = int(sched["launch_blocks"] + (sched["workspace_bytes"] // 1024))
        descriptor = (int(sched["row_group"]), 0 if sched["reduction_layout"] == "warp_shuffle" else 1)
        return EvaluationResult(
            valid=True,
            cost=proxy_cost,
            descriptor=descriptor,
            reason="ok_cpu_schedule_proxy_not_gpu_time",
            changes_work_metric=False,
            canonical_key=lowered.canonical_ir_sha256,
        )

    def sampler(rng: random.Random) -> dict[str, Any]:
        return {
            "out_dim": 4096,
            "in_dim": 4096,
            "row_group": rng.choice((1, 2, 4, 8, 16)),
            "lanes_per_row": rng.choice((1, 2, 4, 8, 16, 32)),
            "block_threads": rng.choice((32, 64, 128, 256, 512)),
            "load_width_elems": rng.choice((1, 2, 4, 8)),
            "reduction_layout": rng.choice(("warp_shuffle", "shared_tree")),
            "workspace_bytes": rng.choice((0, 1024, 4096, 16_384, 65_536)),
            "precision": "bf16",
        }

    def mutator(plan: Any, rng: random.Random) -> dict[str, Any]:
        if not isinstance(plan, dict):
            return sampler(rng)
        out = dict(plan)
        field_name = rng.choice(
            ("row_group", "lanes_per_row", "block_threads", "load_width_elems", "reduction_layout", "workspace_bytes")
        )
        out[field_name] = sampler(rng)[field_name]
        return out

    return SearchTask(
        task_id="M01-schedule-proxy",
        spec_version=1,
        search_mode="schedule",
        changes_work_metric_allowed=False,
        metric_name="cpu_schedule_proxy_not_gpu_time",
        baseline_plan=baseline,
        evaluator=evaluator,
        sampler=sampler,
        mutator=mutator,
    )
