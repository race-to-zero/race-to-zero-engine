# SPDX-License-Identifier: Apache-2.0
"""Reproducible CPU-only search experiment runner matching Engineering Brief §4.

Defaults:
- max_proposals = 64 distinct proposals cap per engine/seed
- max_seconds = 900.0 (15 minutes)
- seeds = (0, 1, 2) (three fixed seeds)
- Identical starting plans across every engine per seed
- Logs invalid proposals, negative results, time to first valid gain, and gains per proposal
- Zero GPU time claimed; never weakens verification on invalid candidates.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Callable, Sequence

from .engines import (
    DEFAULT_SHORTLIST_CAP,
    MAX_ALLOWED_SHORTLIST_CAP,
    CuBeansPTEMCAdapter,
    LocalSearch,
    MapElitesSearch,
    Proposal,
    RandomSearch,
    SearchEngine,
    SearchResult,
    SearchTask,
    _require_finite_number,
    _require_strict_int,
    make_n03_task,
)

DEFAULT_MAX_PROPOSALS = 64
DEFAULT_MAX_SECONDS = 900.0
DEFAULT_SEEDS: tuple[int, ...] = (0, 1, 2)


def run_experiment(
    task: SearchTask,
    engines: Sequence[SearchEngine] | None = None,
    *,
    max_proposals: int = DEFAULT_MAX_PROPOSALS,
    max_seconds: float = DEFAULT_MAX_SECONDS,
    seeds: Sequence[int] = DEFAULT_SEEDS,
    starting_plans: Sequence[Any] | None = None,
    shortlist_cap: int = DEFAULT_SHORTLIST_CAP,
    extra_proposals: Sequence[Proposal] = (),
    clock: Callable[[], float] | None = None,
) -> dict[str, Any]:
    """Run a reproducible multi-seed comparison across search engines on CPU."""
    max_proposals = _require_strict_int(max_proposals, "max_proposals", min_val=1)
    max_seconds = _require_finite_number(max_seconds, "max_seconds", gt=0.0)
    shortlist_cap = _require_strict_int(
        shortlist_cap, "shortlist_cap", min_val=1, max_val=MAX_ALLOWED_SHORTLIST_CAP
    )
    if not seeds:
        raise ValueError("seeds must be non-empty")
    validated_seeds = [_require_strict_int(s, "seeds[]") for s in seeds]

    chosen_engines: list[SearchEngine] = (
        list(engines)
        if engines is not None
        else [
            CuBeansPTEMCAdapter(),
            RandomSearch(),
            LocalSearch(),
            MapElitesSearch(),
        ]
    )

    if starting_plans is not None:
        if len(starting_plans) != len(seeds):
            raise ValueError("starting_plans length must match seeds length")
        starts = list(starting_plans)
    else:
        starts = [task.baseline_plan for _ in seeds]

    runs: list[dict[str, Any]] = []
    by_engine: dict[str, list[SearchResult]] = {}

    for seed, start_plan in zip(validated_seeds, starts):
        for engine in chosen_engines:
            result = engine.run(
                task,
                seed=seed,
                starting_plan=start_plan,
                max_proposals=max_proposals,
                max_seconds=max_seconds,
                shortlist_cap=shortlist_cap,
                extra_proposals=extra_proposals,
                clock=clock,
            )
            entry = result.to_dict()
            improved = (
                result.baseline_cost is not None
                and result.best_valid_cost is not None
                and result.best_valid_cost < result.baseline_cost
            )
            entry["improved"] = improved
            entry["negative_result"] = not improved
            runs.append(entry)
            by_engine.setdefault(result.requested_engine, []).append(result)

    engine_summaries: list[dict[str, Any]] = []
    for req_name, engine_runs in by_engine.items():
        total_attempts = sum(r.proposals_attempted for r in engine_runs)
        total_valid = sum(r.valid_proposals for r in engine_runs)
        total_invalid = sum(r.invalid_proposals for r in engine_runs)
        total_ignored_self = sum(r.ignored_self_reported_scores for r in engine_runs)
        negative_runs = sum(
            1
            for r in engine_runs
            if not (
                r.baseline_cost is not None
                and r.best_valid_cost is not None
                and r.best_valid_cost < r.baseline_cost
            )
        )
        valid_best_costs = [r.best_valid_cost for r in engine_runs if r.best_valid_cost is not None]
        first_gains = [
            r.first_valid_gain_proposal
            for r in engine_runs
            if r.first_valid_gain_proposal is not None
        ]
        first_gain_secs = [
            r.first_valid_gain_seconds
            for r in engine_runs
            if r.first_valid_gain_seconds is not None
        ]
        engine_summaries.append(
            {
                "requested_engine": req_name,
                "actual_engine": engine_runs[0].actual_engine,
                "pt_emc_available": engine_runs[0].pt_emc_available,
                "fallback_reason": engine_runs[0].fallback_reason,
                "optimizer_stats_sample": engine_runs[0].optimizer_stats,
                "runs": len(engine_runs),
                "negative_results": negative_runs,
                "proposals_attempted": total_attempts,
                "valid_proposals": total_valid,
                "invalid_proposals": total_invalid,
                "ignored_self_reported_scores": total_ignored_self,
                "best_valid_cost_overall": min(valid_best_costs) if valid_best_costs else None,
                "mean_gains_per_proposal": (
                    sum(r.gains_per_proposal for r in engine_runs) / len(engine_runs)
                ),
                "mean_first_valid_gain_proposal": (
                    (sum(first_gains) / len(first_gains)) if first_gains else None
                ),
                "mean_first_valid_gain_seconds": (
                    (sum(first_gain_secs) / len(first_gain_secs)) if first_gain_secs else None
                ),
                "max_shortlist_len": max((len(r.shortlist) for r in engine_runs), default=0),
                "gpu_time_seconds": 0.0,
            }
        )

    return {
        "schema_version": 1,
        "task_id": task.task_id,
        "spec_version": task.spec_version,
        "search_mode": task.search_mode,
        "metric_name": task.metric_name,
        "execution_device": "cpu_only",
        "gpu_time_claimed": False,
        "gpu_time_seconds": 0.0,
        "max_proposals": max_proposals,
        "max_seconds": max_seconds,
        "seeds": validated_seeds,
        "shortlist_cap": shortlist_cap,
        "negative_results_published": True,
        "verification_weakened": False,
        "engine_summaries": engine_summaries,
        "runs": runs,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run reproducible 3-seed CPU-only search comparison on demo-spmv."
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path.")
    parser.add_argument("--max-proposals", type=int, default=DEFAULT_MAX_PROPOSALS)
    parser.add_argument("--max-seconds", type=float, default=DEFAULT_MAX_SECONDS)
    args = parser.parse_args(argv)

    task = make_n03_task()
    counter = {"t": 0.0}

    def deterministic_clock() -> float:
        counter["t"] += 0.001
        return counter["t"]

    report = run_experiment(
        task,
        max_proposals=args.max_proposals,
        max_seconds=args.max_seconds,
        seeds=DEFAULT_SEEDS,
        clock=deterministic_clock,
    )
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered, encoding="utf-8")
        print(f"Wrote {args.out}", file=sys.stderr)
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
