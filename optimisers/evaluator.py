# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Fair, anti-reward-hacking evaluator for Race to Zero optimizers.

Design guarantees:
  - Frozen per-task normalization bounds (f_baseline, f_target); never a moving leaderboard.
  - Separate evaluation-count metrics (NAUC, evals_to_first_improvement, diversity,
    valid_proposal_rate) and wall-clock metrics (wall_seconds, optimiser_overhead_s,
    evaluator_overhead_s, time_to_first_improvement_s).
  - Independent recomputation strictly through task.evaluate(candidate).
  - Invalid / out-of-bounds / non-finite proposals rejected AND charged to BudgetTracker.
  - Frozen task metadata verified unmodified before and after every run.
  - Multi-seed median/IQR and deterministic bootstrap 95% CI, plus paired deltas.
"""

from __future__ import annotations

import hashlib
import inspect
import math
import random
import statistics
import time
from typing import Any, Callable, Sequence

from optimisers.benchmarks import BenchmarkTask, suite_digest
from optimisers.interface import (
    BudgetTracker,
    EvaluationFeedback,
    EvaluationRequest,
    canonical_json_bytes,
    sha256_hex,
)

BOOTSTRAP_RESAMPLES = 1000
BOOTSTRAP_SEED = 20261228


def _normalise_score(best_so_far: float | None, f_baseline: float, f_target: float) -> float:
    """Compute clip((f_baseline - best_so_far) / (f_baseline - f_target), 0.0, 1.0)."""
    if best_so_far is None or not math.isfinite(best_so_far):
        return 0.0
    gap = f_baseline - f_target
    if abs(gap) <= 1e-12:
        return 1.0 if best_so_far <= f_target else 0.0
    raw = (f_baseline - best_so_far) / gap
    if raw < 0.0:
        return 0.0
    if raw > 1.0:
        return 1.0
    return float(raw)


def _quantile(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        return 0.0
    if n == 1:
        return float(sorted_vals[0])
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    frac = pos - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def _bootstrap_ci95(
    values: Sequence[float],
    *,
    statistic: str = "mean",
    seed: int = BOOTSTRAP_SEED,
) -> tuple[float, float]:
    n = len(values)
    if n == 0:
        return (0.0, 0.0)
    if n == 1:
        v = float(values[0])
        return (v, v)
    rng = random.Random(seed)
    stats_out: list[float] = []
    for _ in range(BOOTSTRAP_RESAMPLES):
        sample = [values[rng.randrange(n)] for _ in range(n)]
        if statistic == "median":
            stats_out.append(float(statistics.median(sample)))
        else:
            stats_out.append(sum(sample) / n)
    stats_out.sort()
    return (_quantile(stats_out, 0.025), _quantile(stats_out, 0.975))


def _canonical_candidate_key(candidate: Any) -> str:
    try:
        return sha256_hex(canonical_json_bytes(candidate))
    except (TypeError, ValueError):
        return sha256_hex(repr(candidate).encode("utf-8", errors="replace"))


def _snapshot_task_guard(task: BenchmarkTask) -> tuple[Any, ...]:
    return (
        task.task_id,
        task.family,
        task.category,
        task.split,
        task.f_baseline,
        task.f_target,
        task.direction,
        task.is_proxy,
        task.proxy_disclaimer,
        task.spec_sha256,
    )


def _instantiate_optimiser(
    optimiser_factory: Callable[..., Any],
    space: Any,
    *,
    seed: int,
    budget_evals: int,
) -> Any:
    try:
        sig = inspect.signature(optimiser_factory)
        if "budget_evals" in sig.parameters or any(
            p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.parameters.values()
        ):
            return optimiser_factory(space, seed=seed, budget_evals=budget_evals)
    except (TypeError, ValueError):
        pass
    return optimiser_factory(space, seed=seed)


def _run_single_task_seed(
    optimiser_factory: Callable[..., Any],
    task: BenchmarkTask,
    *,
    budget_evals: int,
    wall_budget_s: float,
    seed: int,
) -> dict[str, Any]:
    guard_before = _snapshot_task_guard(task)
    budget = BudgetTracker(max_evals=budget_evals, max_wall_seconds=wall_budget_s)
    t_run_start = time.perf_counter()
    optimiser_overhead_s = 0.0
    evaluator_overhead_s = 0.0
    inner_evals_used = 0

    t0 = time.perf_counter()
    opt = _instantiate_optimiser(
        optimiser_factory, task.space, seed=seed, budget_evals=budget_evals
    )
    optimiser_overhead_s += max(0.0, time.perf_counter() - t0)

    best_so_far: float | None = None
    evals_to_first_improvement: int | None = None
    time_to_first_improvement_s: float | None = None
    valid_proposals = 0
    invalid_proposals = 0
    unique_valid_keys: set[str] = set()
    convergence_curve: list[list[Any]] = []
    norm_sum = 0.0
    eval_idx = 0

    while not budget.over_budget():
        remaining = budget.remaining_evals
        if remaining <= 0:
            break

        t_ask = time.perf_counter()
        raw_requests = opt.ask(1)
        optimiser_overhead_s += max(0.0, time.perf_counter() - t_ask)

        if not raw_requests:
            break

        requests_to_eval = list(raw_requests)[:remaining]
        feedbacks: list[EvaluationFeedback] = []
        valid_requests: list[EvaluationRequest] = []

        for req in requests_to_eval:
            eval_idx += 1
            if isinstance(req, EvaluationRequest):
                cand = req.candidate
                valid_requests.append(req)
            else:
                cand = req
                valid_requests.append(EvaluationRequest(candidate=None, tag="malformed_request"))

            t_eval = time.perf_counter()
            if not isinstance(req, EvaluationRequest):
                fb = EvaluationFeedback(
                    objective=math.inf,
                    valid=False,
                    cost_charged=1,
                    metadata={"error": "non_EvaluationRequest_returned"},
                )
            else:
                nested_rem = (
                    None
                    if task.max_nested_evals is None
                    else max(0, int(task.max_nested_evals) - inner_evals_used)
                )
                fb = task.evaluate(
                    cand, eval_index=eval_idx, nested_budget_remaining=nested_rem
                )
            evaluator_overhead_s += max(0.0, time.perf_counter() - t_eval)

            # Enforce hard non-finite rejection and minimum charge of 1 eval
            if (
                not fb.valid
                or isinstance(fb.objective, bool)
                or not isinstance(fb.objective, (int, float))
                or not math.isfinite(float(fb.objective))
            ):
                fb = EvaluationFeedback(
                    objective=math.inf,
                    valid=False,
                    cost_charged=max(1, int(fb.cost_charged)),
                    metadata=dict(fb.metadata),
                )
                invalid_proposals += 1
            else:
                obj = float(fb.objective)
                fb = EvaluationFeedback(
                    objective=obj,
                    valid=True,
                    cost_charged=max(1, int(fb.cost_charged)),
                    metadata=dict(fb.metadata),
                )
                valid_proposals += 1
                unique_valid_keys.add(_canonical_candidate_key(cand))
                if best_so_far is None or obj < best_so_far:
                    best_so_far = obj
                if evals_to_first_improvement is None and obj < task.f_baseline:
                    evals_to_first_improvement = eval_idx
                    time_to_first_improvement_s = round(
                        max(0.0, time.perf_counter() - t_run_start), 6
                    )

            budget.charge(fb)
            raw_inner = fb.metadata.get("inner_evals_used", 0)
            if type(raw_inner) is int and raw_inner > 0:
                inner_evals_used += raw_inner
            feedbacks.append(fb)

            norm_score = _normalise_score(best_so_far, task.f_baseline, task.f_target)
            norm_sum += norm_score
            convergence_curve.append([eval_idx, best_so_far, round(norm_score, 6)])

        t_tell = time.perf_counter()
        opt.tell(valid_requests, feedbacks)
        optimiser_overhead_s += max(0.0, time.perf_counter() - t_tell)

    wall_seconds = max(0.0, time.perf_counter() - t_run_start)

    if _snapshot_task_guard(task) != guard_before:
        raise RuntimeError(f"BenchmarkTask {task.task_id!r} metadata was mutated during evaluation")

    final_norm = _normalise_score(best_so_far, task.f_baseline, task.f_target)
    if eval_idx < budget_evals:
        norm_sum += final_norm * (budget_evals - eval_idx)
    nauc = norm_sum / budget_evals

    total_props = valid_proposals + invalid_proposals
    valid_rate = (valid_proposals / total_props) if total_props > 0 else 0.0
    diversity = (len(unique_valid_keys) / valid_proposals) if valid_proposals > 0 else 0.0

    return {
        "task_id": task.task_id,
        "seed": int(seed),
        "best_verified_objective": best_so_far,
        "f_baseline": float(task.f_baseline),
        "f_target": float(task.f_target),
        "final_norm_score": round(final_norm, 6),
        "nauc": round(nauc, 6),
        "evals_consumed": int(budget.evals_used),
        "inner_evals_used": int(inner_evals_used),
        "evals_to_first_improvement": evals_to_first_improvement,
        "valid_proposals": valid_proposals,
        "invalid_proposals": invalid_proposals,
        "valid_proposal_rate": round(valid_rate, 6),
        "search_diversity": round(diversity, 6),
        "wall_seconds": round(wall_seconds, 6),
        "optimiser_overhead_s": round(optimiser_overhead_s, 6),
        "evaluator_overhead_s": round(evaluator_overhead_s, 6),
        "time_to_first_improvement_s": time_to_first_improvement_s,
        "convergence_curve": convergence_curve,
    }


def evaluate_optimiser(
    optimiser_factory: Callable[..., Any],
    tasks: Sequence[BenchmarkTask],
    *,
    budget_evals: int,
    wall_budget_s: float = 10.0,
    seeds: tuple[int, ...] = (1, 2, 3),
    optimiser_name: str | None = None,
) -> dict[str, Any]:
    """Evaluate one optimizer across all tasks and seeds with frozen bounds."""
    if not tasks:
        raise ValueError("tasks must be non-empty")
    if budget_evals < 1:
        raise ValueError("budget_evals must be >= 1")
    if wall_budget_s <= 0:
        raise ValueError("wall_budget_s must be > 0")
    if not seeds:
        raise ValueError("seeds must be non-empty")

    digest = suite_digest(tasks)
    name = optimiser_name or getattr(optimiser_factory, "__name__", "optimiser")
    runs: list[dict[str, Any]] = []
    per_seed_naucs: dict[int, list[float]] = {int(s): [] for s in seeds}
    per_family_runs: dict[str, list[dict[str, Any]]] = {}
    per_cat_runs: dict[str, list[dict[str, Any]]] = {}

    for task in tasks:
        for seed in seeds:
            run = _run_single_task_seed(
                optimiser_factory,
                task,
                budget_evals=budget_evals,
                wall_budget_s=wall_budget_s,
                seed=int(seed),
            )
            runs.append(run)
            per_seed_naucs[int(seed)].append(run["nauc"])
            per_family_runs.setdefault(task.family, []).append(run)
            per_cat_runs.setdefault(task.category, []).append(run)

    per_family_results: dict[str, dict[str, Any]] = {}
    for fam, f_runs in sorted(per_family_runs.items()):
        naucs = [r["nauc"] for r in f_runs]
        valid_best = [r["best_verified_objective"] for r in f_runs if r["best_verified_objective"] is not None]
        per_family_results[fam] = {
            "n_runs": len(f_runs),
            "mean_nauc": round(sum(naucs) / len(naucs), 6),
            "median_nauc": round(float(statistics.median(naucs)), 6),
            "best_verified_objective": min(valid_best) if valid_best else None,
            "mean_valid_proposal_rate": round(
                sum(r["valid_proposal_rate"] for r in f_runs) / len(f_runs), 6
            ),
            "mean_search_diversity": round(
                sum(r["search_diversity"] for r in f_runs) / len(f_runs), 6
            ),
            "mean_wall_seconds": round(
                sum(r["wall_seconds"] for r in f_runs) / len(f_runs), 6
            ),
        }

    by_category: dict[str, dict[str, Any]] = {}
    for cat, c_runs in sorted(per_cat_runs.items()):
        naucs = [r["nauc"] for r in c_runs]
        entry: dict[str, Any] = {
            "n_runs": len(c_runs),
            "mean_nauc": round(sum(naucs) / len(naucs), 6),
            "median_nauc": round(float(statistics.median(naucs)), 6),
            "is_proxy": (cat == "gpu_schedule_proxy"),
        }
        if cat == "gpu_schedule_proxy":
            entry["proxy_disclaimer"] = "CPU analytical proxy only — NOT real GPU wall-clock timing."
        by_category[cat] = entry

    seed_means = [sum(vals) / len(vals) for _, vals in sorted(per_seed_naucs.items())]
    sorted_seed_means = sorted(seed_means)
    q1 = _quantile(sorted_seed_means, 0.25)
    q3 = _quantile(sorted_seed_means, 0.75)
    ci_lo, ci_hi = _bootstrap_ci95(sorted_seed_means, statistic="median")

    # Mean normalized convergence curve across all (task, seed) runs
    agg_curve: list[list[Any]] = []
    for step in range(1, budget_evals + 1):
        vals_at_step: list[float] = []
        for r in runs:
            curve = r["convergence_curve"]
            if step <= len(curve):
                vals_at_step.append(float(curve[step - 1][2]))
            elif curve:
                vals_at_step.append(float(curve[-1][2]))
            else:
                vals_at_step.append(0.0)
        agg_curve.append([step, None, round(sum(vals_at_step) / len(vals_at_step), 6)])

    all_naucs = [r["nauc"] for r in runs]
    mean_nauc = sum(all_naucs) / len(all_naucs)
    total_wall = sum(r["wall_seconds"] for r in runs)
    total_inner = sum(r.get("inner_evals_used", 0) for r in runs)
    worst_fam_nauc = min(v["mean_nauc"] for v in per_family_results.values())
    nauc_per_second = (mean_nauc / total_wall) if total_wall > 1e-9 else 0.0
    return {
        "optimiser_name": name,
        "suite_digest": digest,
        "budget_evals": int(budget_evals),
        "wall_budget_s": float(wall_budget_s),
        "seeds": [int(s) for s in seeds],
        "per_family_results": per_family_results,
        "aggregate": {
            "mean_nauc": round(mean_nauc, 6),
            "median_nauc": round(float(statistics.median(all_naucs)), 6),
            "worst_family_nauc": round(worst_fam_nauc, 6),
            "mean_final_norm_score": round(
                sum(r["final_norm_score"] for r in runs) / len(runs), 6
            ),
            "mean_valid_proposal_rate": round(
                sum(r["valid_proposal_rate"] for r in runs) / len(runs), 6
            ),
            "mean_search_diversity": round(
                sum(r["search_diversity"] for r in runs) / len(runs), 6
            ),
            "total_evals_consumed": sum(r["evals_consumed"] for r in runs),
            "total_inner_evals_used": int(total_inner),
            "total_invalid_proposals": sum(r["invalid_proposals"] for r in runs),
            "total_wall_seconds": round(total_wall, 6),
            "nauc_per_second": round(nauc_per_second, 6),
            "mean_optimiser_overhead_s": round(
                sum(r["optimiser_overhead_s"] for r in runs) / len(runs), 6
            ),
            "mean_evaluator_overhead_s": round(
                sum(r["evaluator_overhead_s"] for r in runs) / len(runs), 6
            ),
            "by_category": by_category,
            "has_proxy_tasks": any(t.is_proxy for t in tasks),
        },
        "multi_seed_summary": {
            "median_nauc": round(float(statistics.median(sorted_seed_means)), 6),
            "iqr_nauc": round(max(0.0, q3 - q1), 6),
            "ci95_low": round(ci_lo, 6),
            "ci95_high": round(ci_hi, 6),
            "n_seeds": len(seeds),
        },
        "convergence_curve": agg_curve,
        "runs": runs,
    }


def compare_optimisers(
    factories: dict[str, Callable[..., Any]],
    tasks: Sequence[BenchmarkTask],
    *,
    budget_evals: int,
    wall_budget_s: float = 10.0,
    seeds: tuple[int, ...] = (1, 2, 3),
    reference_name: str | None = None,
) -> dict[str, Any]:
    """Run paired comparisons across matched tasks, budgets, and seeds."""
    if not factories:
        raise ValueError("factories must be non-empty")
    if not tasks:
        raise ValueError("tasks must be non-empty")

    ref_name = reference_name if reference_name is not None else next(iter(factories.keys()))
    if ref_name not in factories:
        raise ValueError(f"reference_name {ref_name!r} not in factories")

    digest = suite_digest(tasks)
    results: dict[str, dict[str, Any]] = {}
    for name, factory in factories.items():
        results[name] = evaluate_optimiser(
            factory,
            tasks,
            budget_evals=budget_evals,
            wall_budget_s=wall_budget_s,
            seeds=seeds,
            optimiser_name=name,
        )

    ref_map = {
        (r["task_id"], r["seed"]): r["nauc"] for r in results[ref_name]["runs"]
    }
    paired_deltas: dict[str, dict[str, Any]] = {}
    for name, report in results.items():
        deltas: list[float] = []
        wins = 0
        ties = 0
        losses = 0
        for r in report["runs"]:
            key = (r["task_id"], r["seed"])
            d = r["nauc"] - ref_map[key]
            deltas.append(d)
            if d > 1e-9:
                wins += 1
            elif d < -1e-9:
                losses += 1
            else:
                ties += 1
        ci_lo, ci_hi = _bootstrap_ci95(deltas, statistic="mean")
        paired_deltas[f"{name}_vs_{ref_name}"] = {
            "candidate": name,
            "reference": ref_name,
            "n_pairs": len(deltas),
            "median_delta_nauc": round(float(statistics.median(deltas)), 6),
            "mean_delta_nauc": round(sum(deltas) / len(deltas), 6),
            "ci95_low": round(ci_lo, 6),
            "ci95_high": round(ci_hi, 6),
            "wins": wins,
            "ties": ties,
            "losses": losses,
        }

    return {
        "schema_version": "rtz-optimiser-benchmark-v1",
        "suite_digest": digest,
        "budget_evals": int(budget_evals),
        "wall_budget_s": float(wall_budget_s),
        "seeds": [int(s) for s in seeds],
        "tasks": [t.to_metadata_dict() for t in tasks],
        "results": results,
        "paired_deltas": paired_deltas,
    }


def build_optimiser_eval_receipt(
    report: dict[str, Any],
    *,
    race_id: str,
    spec_version: int = 1,
    split: str,
    sbean_sha256: str,
    confirmation_salt: str | None = None,
    parent_id: str | None = None,
    verifier_commit_sha: str | None = None,
) -> dict[str, Any]:
    """Build a canonical, hash-bound `rtz-optimiser-eval-receipt-v1` (empirical only)."""
    salt_sha = (
        hashlib.sha256(confirmation_salt.encode("utf-8")).hexdigest()
        if confirmation_salt is not None
        else None
    )
    agg = report.get("aggregate", {})
    body = {
        "schema_version": "rtz-optimiser-eval-receipt-v1",
        "dimension": "optimiser_benchmark",
        "proof_verified": False,
        "eligible_for_algorithm_record": False,
        "autonomous_production_promotion_allowed": False,
        "race_id": race_id,
        "spec_version": int(spec_version),
        "split": split,
        "optimiser_name": report.get("optimiser_name"),
        "sbean_sha256": sbean_sha256,
        "parent_id": parent_id,
        "suite_digest": report.get("suite_digest"),
        "confirmation_salt_sha256": salt_sha,
        "budget_evals": int(report.get("budget_evals", 0)),
        "wall_budget_s": float(report.get("wall_budget_s", 0.0)),
        "seeds": list(report.get("seeds", [])),
        "eval_count_track": {
            "mean_nauc": agg.get("mean_nauc"),
            "median_nauc": agg.get("median_nauc"),
            "worst_family_nauc": agg.get("worst_family_nauc"),
            "mean_valid_proposal_rate": agg.get("mean_valid_proposal_rate"),
            "mean_search_diversity": agg.get("mean_search_diversity"),
            "total_evals_consumed": agg.get("total_evals_consumed"),
            "total_inner_evals_used": agg.get("total_inner_evals_used", 0),
            "total_invalid_proposals": agg.get("total_invalid_proposals", 0),
        },
        "wall_clock_track": {
            "total_wall_seconds": agg.get("total_wall_seconds"),
            "nauc_per_second": agg.get("nauc_per_second"),
            "mean_optimiser_overhead_s": agg.get("mean_optimiser_overhead_s"),
            "mean_evaluator_overhead_s": agg.get("mean_evaluator_overhead_s"),
        },
        "multi_seed_summary": report.get("multi_seed_summary", {}),
        "per_family_results": report.get("per_family_results", {}),
        "has_proxy_tasks": bool(agg.get("has_proxy_tasks", False)),
        "verifier_commit_sha": verifier_commit_sha,
    }
    digest = sha256_hex(canonical_json_bytes(body))
    body["receipt_sha256"] = digest
    return body


def _rank_values(vals: Sequence[float]) -> list[float]:
    indexed = sorted(enumerate(vals), key=lambda p: p[1])
    ranks = [0.0] * len(vals)
    i = 0
    while i < len(indexed):
        j = i
        while j + 1 < len(indexed) and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def _spearman_corr(xs: Sequence[float], ys: Sequence[float]) -> float | None:
    if len(xs) != len(ys) or len(xs) < 3:
        return None
    rx = _rank_values(xs)
    ry = _rank_values(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    if dx <= 1e-12 or dy <= 1e-12:
        return None
    return num / (dx * dy)


def audit_benchmark_discrimination(
    race_results: Sequence[dict[str, Any]],
    dev_results: Sequence[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Summarize difficulty, solver discrimination, ceiling effects, generalization gap, and task correlation."""
    naucs = [float(r["mean_nauc"]) for r in race_results if isinstance(r.get("mean_nauc"), (int, float))]
    if not naucs:
        return {
            "n_optimisers": 0,
            "difficulty_mean_nauc": 0.0,
            "min_nauc": 0.0,
            "max_nauc": 0.0,
            "solver_spread": 0.0,
            "solver_std": 0.0,
            "ceiling_rate_gt_095": 0.0,
            "dev_to_confirm_gap": None,
            "mean_inter_task_spearman": None,
        }
    mean_n = sum(naucs) / len(naucs)
    var = sum((x - mean_n) ** 2 for x in naucs) / len(naucs)
    ceiling = sum(1 for x in naucs if x > 0.95) / len(naucs)
    dev_gap: float | None = None
    if dev_results:
        dev_map = {str(r.get("optimiser")): float(r["mean_nauc"]) for r in dev_results if isinstance(r.get("mean_nauc"), (int, float))}
        pairs = [
            dev_map[str(r.get("optimiser"))] - float(r["mean_nauc"])
            for r in race_results
            if str(r.get("optimiser")) in dev_map and isinstance(r.get("mean_nauc"), (int, float))
        ]
        if pairs:
            dev_gap = round(sum(pairs) / len(pairs), 6)
    # Inter-task Spearman correlation across solvers using per_family_mean_nauc when available.
    fam_keys = sorted({
        fk
        for r in race_results
        for fk in (r.get("per_family_nauc") or {}).keys()
    })
    corrs: list[float] = []
    if len(fam_keys) >= 2 and len(race_results) >= 3:
        for i in range(len(fam_keys)):
            for j in range(i + 1, len(fam_keys)):
                xs = [float((r.get("per_family_nauc") or {}).get(fam_keys[i], 0.0)) for r in race_results]
                ys = [float((r.get("per_family_nauc") or {}).get(fam_keys[j], 0.0)) for r in race_results]
                c = _spearman_corr(xs, ys)
                if c is not None:
                    corrs.append(c)
    return {
        "n_optimisers": len(naucs),
        "difficulty_mean_nauc": round(mean_n, 6),
        "min_nauc": round(min(naucs), 6),
        "max_nauc": round(max(naucs), 6),
        "solver_spread": round(max(naucs) - min(naucs), 6),
        "solver_std": round(math.sqrt(var), 6),
        "ceiling_rate_gt_095": round(ceiling, 6),
        "dev_to_confirm_gap": dev_gap,
        "mean_inter_task_spearman": round(sum(corrs) / len(corrs), 6) if corrs else None,
    }


__all__ = [
    "BOOTSTRAP_RESAMPLES",
    "audit_benchmark_discrimination",
    "build_optimiser_eval_receipt",
    "compare_optimisers",
    "evaluate_optimiser",
]
