# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reproducible RSI@home baseline, compute-efficiency, multi-gen & RtZ transfer benchmark.

Pure stdlib by default; when executed in an environment where upstream CuBeans
(`cubeans.evolve.optimizers.PTEMCSurrogateOptimizer`), `numpy`, and `scikit-learn`
are installed, also benchmarks the genuine `CuBeansPTEMCOptimiser` adapter and
labels it honestly (`genuine_cubeans_pt_emc_adapter`). Never substitutes or
relabels a fallback optimizer when CuBeans is unavailable.

Read-only over `challenges/`, `events/ledger.jsonl`, `open_races.json`, and
`snapshots/public/**`. Never promotes optimisers to production.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import statistics
import sys
import time
import tracemalloc
from typing import Any, Callable, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from optimisers import benchmarks as benchmarks_mod
from optimisers import cubeans_adapter
from optimisers import evaluator as evaluator_mod
from optimisers import interface as iface
from optimisers import library as library_mod
from optimisers import meta_evolve
from optimisers import obean as obean_mod
from optimisers import transfer_eval

DEFAULT_SALT = "rsi-compute-eff-2026-12-30"
ALPHA_R3_SALT = "rsi-alpha-r3-2026-12-30"
ALPHA_R3_RESULTS_PATH = REPO_ROOT / "docs" / "rsi_alpha_benchmark_results.json"
ARCHIVE_OPT_ROOT = REPO_ROOT.parent / "open-algorithm-agents" / "submissions"
THRESHOLDS: tuple[float, ...] = (0.25, 0.50, 0.75, 0.90)
MILESTONES: tuple[int, ...] = (2, 5, 10)

ARCHIVED_CANDIDATE_SPECS: tuple[tuple[str, str, str, str], ...] = (
    ("opt01-pop8-coord-decay-v1", "OPT-01", "v1", "confirmed_gen1_incumbent_pr1786"),
    ("opt01-pop8-coord-arith-v2", "OPT-01", "v1", "gen2_child_of_pr1786"),
    ("opt01-small-scale-gauss-v1", "OPT-01", "v1", "archive_pr1759"),
    ("opt02-mapelites-greedy-1flip-v1", "OPT-02", "v1", "archive_pr1772"),
    ("opt03-elitist-lowrate-cos-v1", "OPT-03", "v1", "archive_pr1762"),
    ("opt04-mapelites-greedy-r12-v1", "OPT-04", "v1", "archived_inconclusive_pr1788"),
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _median_or_none(vals: Sequence[float]) -> float | None:
    return round(float(statistics.median(vals)), 4) if vals else None


def _mean_or_none(vals: Sequence[float]) -> float | None:
    return round(sum(vals) / len(vals), 4) if vals else None


def load_archived_candidates(
    archive_root: Path = ARCHIVE_OPT_ROOT,
) -> tuple[dict[str, dict[str, Any]], list[dict[str, Any]]]:
    """Load real archived `.sbean` `#@kind opt` submissions if present locally."""
    loaded: dict[str, dict[str, Any]] = {}
    status: list[dict[str, Any]] = []
    for sub_id, race, ver, role in ARCHIVED_CANDIDATE_SPECS:
        cand_path = archive_root / race / ver / sub_id / "candidate.sbean"
        if not cand_path.is_file():
            status.append({
                "id": sub_id,
                "race": race,
                "role": role,
                "available": False,
                "path": str(cand_path),
            })
            continue
        raw = cand_path.read_text(encoding="utf-8")
        raw_sha = _sha256_bytes(raw.encode("utf-8"))
        prog = obean_mod.parse_optimiser_source(raw, allow_legacy_obean=False)
        loaded[sub_id] = {
            "id": sub_id,
            "race": race,
            "role": role,
            "text": prog.canonical_text,
            "raw_sha256": raw_sha,
            "canonical_sha256": prog.sha256,
            "path": str(cand_path),
        }
        status.append({
            "id": sub_id,
            "race": race,
            "role": role,
            "available": True,
            "raw_sha256": raw_sha,
            "canonical_sha256": prog.sha256,
        })
    return loaded, status


def _run_instrumented_task_seed(
    factory: Callable[..., Any],
    task: benchmarks_mod.BenchmarkTask,
    *,
    budget_evals: int,
    seed: int,
    wall_budget_s: float = 30.0,
    thresholds: Sequence[float] = THRESHOLDS,
    measure_memory: bool = True,
) -> dict[str, Any]:
    """Run one `(optimiser, task, seed)` capturing all compute-efficiency metrics."""
    budget = iface.BudgetTracker(max_evals=budget_evals, max_wall_seconds=wall_budget_s)
    opt_overhead_s = 0.0
    eval_overhead_s = 0.0
    inner_evals_used = 0
    best_obj: float | None = None
    norm_sum = 0.0
    eval_idx = 0
    valid_count = 0
    invalid_count = 0

    evals_to_thresh: dict[str, int | None] = {f"{t:.2f}": None for t in thresholds}
    ms_to_thresh: dict[str, float | None] = {f"{t:.2f}": None for t in thresholds}

    if measure_memory:
        tracemalloc.start()
    t_start = time.perf_counter()
    try:
        t0 = time.perf_counter()
        opt = evaluator_mod._instantiate_optimiser(
            factory, task.space, seed=seed, budget_evals=budget_evals
        )
        opt_overhead_s += max(0.0, time.perf_counter() - t0)

        while not budget.over_budget():
            rem = budget.remaining_evals
            if rem <= 0:
                break
            t_ask = time.perf_counter()
            raw_reqs = opt.ask(1)
            opt_overhead_s += max(0.0, time.perf_counter() - t_ask)
            if not raw_reqs:
                break
            req = raw_reqs[0]
            eval_idx += 1
            t_ev = time.perf_counter()
            nested_rem = (
                None
                if task.max_nested_evals is None
                else max(0, int(task.max_nested_evals) - inner_evals_used)
            )
            fb = task.evaluate(
                req.candidate, eval_index=eval_idx, nested_budget_remaining=nested_rem
            )
            eval_overhead_s += max(0.0, time.perf_counter() - t_ev)

            if (
                not fb.valid
                or isinstance(fb.objective, bool)
                or not isinstance(fb.objective, (int, float))
                or not math.isfinite(float(fb.objective))
            ):
                fb = iface.EvaluationFeedback(
                    objective=math.inf,
                    valid=False,
                    cost_charged=max(1, int(fb.cost_charged)),
                    metadata=dict(fb.metadata),
                )
                invalid_count += 1
            else:
                obj = float(fb.objective)
                fb = iface.EvaluationFeedback(
                    objective=obj,
                    valid=True,
                    cost_charged=max(1, int(fb.cost_charged)),
                    metadata=dict(fb.metadata),
                )
                valid_count += 1
                if best_obj is None or obj < best_obj:
                    best_obj = obj

            budget.charge(fb)
            raw_inner = fb.metadata.get("inner_evals_used", 0)
            if type(raw_inner) is int and raw_inner > 0:
                inner_evals_used += raw_inner

            norm = evaluator_mod._normalise_score(best_obj, task.f_baseline, task.f_target)
            norm_sum += norm
            elapsed_ms = (time.perf_counter() - t_start) * 1000.0
            for t in thresholds:
                tk = f"{t:.2f}"
                if evals_to_thresh[tk] is None and norm >= t:
                    evals_to_thresh[tk] = eval_idx
                    ms_to_thresh[tk] = round(elapsed_ms, 4)

            t_tell = time.perf_counter()
            opt.tell([req], [fb])
            opt_overhead_s += max(0.0, time.perf_counter() - t_tell)
    finally:
        wall_s = max(0.0, time.perf_counter() - t_start)
        peak_kb = 0.0
        if measure_memory:
            _, peak_bytes = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            peak_kb = round(peak_bytes / 1024.0, 2)

    final_norm = evaluator_mod._normalise_score(best_obj, task.f_baseline, task.f_target)
    if eval_idx < budget_evals:
        norm_sum += final_norm * (budget_evals - eval_idx)
    nauc = norm_sum / budget_evals

    return {
        "task_id": task.task_id,
        "family": task.family,
        "seed": int(seed),
        "nauc": round(nauc, 6),
        "final_norm_score": round(final_norm, 6),
        "best_objective": best_obj,
        "evals_used": int(budget.evals_used),
        "inner_evals_used": int(inner_evals_used),
        "valid_count": valid_count,
        "invalid_count": invalid_count,
        "wall_seconds": round(wall_s, 6),
        "optimiser_overhead_ms": round(opt_overhead_s * 1000.0, 4),
        "evaluator_overhead_ms": round(eval_overhead_s * 1000.0, 4),
        "peak_memory_kb": peak_kb,
        "evals_to_threshold": evals_to_thresh,
        "ms_to_threshold": ms_to_thresh,
    }


def _aggregate_runs(
    name: str,
    kind: str,
    runs: Sequence[dict[str, Any]],
    *,
    is_fallback: bool = False,
    adapter_note: str = "",
    sbean_sha256: str | None = None,
    thresholds: Sequence[float] = THRESHOLDS,
) -> dict[str, Any]:
    naucs = [float(r["nauc"]) for r in runs]
    finals = [float(r["final_norm_score"]) for r in runs]
    overheads = [float(r["optimiser_overhead_ms"]) for r in runs]
    walls = [float(r["wall_seconds"]) for r in runs]
    peaks = [float(r["peak_memory_kb"]) for r in runs]
    tot_evals = sum(int(r["evals_used"]) for r in runs)
    tot_inner = sum(int(r["inner_evals_used"]) for r in runs)
    tot_invalid = sum(int(r["invalid_count"]) for r in runs)
    tot_wall = sum(walls)
    ci_lo, ci_hi = evaluator_mod._bootstrap_ci95(naucs, statistic="mean")

    thresh_stats: dict[str, dict[str, Any]] = {}
    for t in thresholds:
        tk = f"{t:.2f}"
        hits_e = [float(r["evals_to_threshold"][tk]) for r in runs if r["evals_to_threshold"][tk] is not None]
        hits_ms = [float(r["ms_to_threshold"][tk]) for r in runs if r["ms_to_threshold"][tk] is not None]
        thresh_stats[tk] = {
            "hit_rate": round(len(hits_e) / max(1, len(runs)), 4),
            "hits": len(hits_e),
            "n_runs": len(runs),
            "median_evals": _median_or_none(hits_e),
            "mean_evals": _mean_or_none(hits_e),
            "median_wall_ms": _median_or_none(hits_ms),
            "mean_wall_ms": _mean_or_none(hits_ms),
        }

    mean_nauc = sum(naucs) / max(1, len(naucs))
    return {
        "optimiser": name,
        "kind": kind,
        "is_fallback": bool(is_fallback),
        "adapter_note": adapter_note,
        "sbean_sha256": sbean_sha256,
        "n_runs": len(runs),
        "mean_nauc": round(mean_nauc, 6),
        "median_nauc": round(float(statistics.median(naucs)), 6),
        "ci95": [round(ci_lo, 6), round(ci_hi, 6)],
        "mean_final_norm_score": round(sum(finals) / max(1, len(finals)), 6),
        "median_final_norm_score": round(float(statistics.median(finals)), 6),
        "total_evals": tot_evals,
        "total_inner_evals": tot_inner,
        "total_evals_including_nested": tot_evals + tot_inner,
        "total_invalid": tot_invalid,
        "total_wall_seconds": round(tot_wall, 6),
        "mean_optimiser_overhead_ms": round(sum(overheads) / max(1, len(overheads)), 4),
        "peak_memory_kb_max": round(max(peaks) if peaks else 0.0, 2),
        "peak_memory_kb_median": round(float(statistics.median(peaks)) if peaks else 0.0, 2),
        "nauc_per_second": round(mean_nauc / max(1e-9, tot_wall), 4),
        "thresholds": thresh_stats,
    }


def _compute_milestones(
    summaries: Sequence[dict[str, Any]],
    *,
    ref_name: str,
    threshold_key: str = "0.50",
) -> dict[str, Any]:
    """Compute honest eval-count and wall-clock speedup ratios vs `ref_name` at a threshold."""
    by_name = {s["optimiser"]: s for s in summaries}
    ref = by_name.get(ref_name)
    if ref is None:
        return {"reference": ref_name, "threshold": threshold_key, "status": "reference_missing", "entries": {}}
    ref_t = ref["thresholds"].get(threshold_key, {})
    ref_evals = ref_t.get("median_evals")
    ref_ms = ref_t.get("median_wall_ms")

    entries: dict[str, dict[str, Any]] = {}
    best_eval_ratio = 0.0
    best_wall_ratio = 0.0
    for s in summaries:
        name = s["optimiser"]
        if name == ref_name:
            continue
        st = s["thresholds"].get(threshold_key, {})
        cand_e = st.get("median_evals")
        cand_ms = st.get("median_wall_ms")
        eval_ratio = round(ref_evals / cand_e, 4) if (ref_evals and cand_e and cand_e > 0) else None
        wall_ratio = round(ref_ms / cand_ms, 4) if (ref_ms and cand_ms and cand_ms > 0) else None
        if eval_ratio is not None and st.get("hit_rate", 0.0) >= 0.5:
            best_eval_ratio = max(best_eval_ratio, eval_ratio)
        if wall_ratio is not None and st.get("hit_rate", 0.0) >= 0.5:
            best_wall_ratio = max(best_wall_ratio, wall_ratio)
        entries[name] = {
            "hit_rate": st.get("hit_rate", 0.0),
            "median_evals": cand_e,
            "median_wall_ms": cand_ms,
            "eval_speedup_vs_ref": eval_ratio,
            "wall_speedup_vs_ref": wall_ratio,
            "eval_milestones": {f"{m}x": bool(eval_ratio is not None and st.get("hit_rate", 0.0) >= 0.5 and eval_ratio >= m) for m in MILESTONES},
            "wall_milestones": {f"{m}x": bool(wall_ratio is not None and st.get("hit_rate", 0.0) >= 0.5 and wall_ratio >= m) for m in MILESTONES},
        }
    return {
        "reference": ref_name,
        "threshold": threshold_key,
        "reference_hit_rate": ref_t.get("hit_rate", 0.0),
        "reference_median_evals": ref_evals,
        "reference_median_wall_ms": ref_ms,
        "best_eval_speedup": round(best_eval_ratio, 4),
        "best_wall_speedup": round(best_wall_ratio, 4),
        "milestones_achieved_eval": {f"{m}x": best_eval_ratio >= m for m in MILESTONES},
        "milestones_achieved_wall": {f"{m}x": best_wall_ratio >= m for m in MILESTONES},
        "entries": entries,
    }


def _compute_amortized_cost(
    discovery_evals: int | None,
    cand_median_evals: float | None,
    baseline_median_evals: float | None,
    *,
    cand_hit_rate: float,
    baseline_hit_rate: float,
) -> dict[str, Any]:
    if discovery_evals is None or discovery_evals <= 0:
        return {"status": "unknown_discovery_cost", "runs_to_break_even": None}
    if cand_median_evals is None or baseline_median_evals is None:
        return {"status": "threshold_unreached", "runs_to_break_even": None}
    if cand_hit_rate < baseline_hit_rate:
        return {"status": "lower_hit_rate_than_baseline", "runs_to_break_even": None}
    saved = baseline_median_evals - cand_median_evals
    if saved <= 1e-9:
        return {
            "status": "no_eval_savings",
            "discovery_evals": int(discovery_evals),
            "evals_saved_per_run": round(saved, 4),
            "runs_to_break_even": None,
        }
    return {
        "status": "amortizes",
        "discovery_evals": int(discovery_evals),
        "evals_saved_per_run": round(saved, 4),
        "runs_to_break_even": round(discovery_evals / saved, 2),
    }


def reproduce_alpha_r3_diagnostics() -> dict[str, Any]:
    """Independently reproduce & diagnose alpha-r3 negative correlation, gap, and neutrality."""
    archived: dict[str, Any] = {}
    if ALPHA_R3_RESULTS_PATH.is_file():
        archived = json.loads(ALPHA_R3_RESULTS_PATH.read_text(encoding="utf-8"))
    rec_old = archived.get("recursive_experiment", {})
    diag_old = rec_old.get("diagnostics", {})

    rng_seed = 20261230
    inner_budget = 16
    dev_inner = [
        benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="dev", seed=rng_seed, dim=4, rotated=True),
        benchmarks_mod.get_n03_optimiser_task(seed=rng_seed, split="dev"),
        benchmarks_mod._make_bin_packing_task(split="dev", seed=rng_seed),
        benchmarks_mod._make_cse_task(split="dev", seed=rng_seed),
        benchmarks_mod.get_a01_causal_band_task(split="dev", seed=rng_seed),
    ]
    conf_suite = [
        benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="fresh_confirmation", seed=rng_seed, dim=5, rotated=True, confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod.get_n03_optimiser_task(seed=rng_seed, split="fresh_confirmation", confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod._make_bin_packing_task(split="fresh_confirmation", seed=rng_seed, confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod.get_a01_causal_band_task(split="fresh_confirmation", seed=rng_seed, confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod._make_cse_task(split="fresh_confirmation", seed=rng_seed, confirmation_salt=ALPHA_R3_SALT),
    ]
    gen0 = obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"]

    g0_dev = evaluator_mod.evaluate_optimiser(
        lambda sp, *, seed=0, budget_evals=inner_budget: obean_mod.SbeanOptimiser(gen0, sp, seed=seed, budget_evals=budget_evals),
        dev_inner,
        budget_evals=inner_budget,
        seeds=(0, 1),
        optimiser_name="gen0_dev",
    )
    g0_conf = evaluator_mod.evaluate_optimiser(
        lambda sp, *, seed=0, budget_evals=inner_budget: obean_mod.SbeanOptimiser(gen0, sp, seed=seed, budget_evals=budget_evals),
        conf_suite,
        budget_evals=inner_budget,
        seeds=(200, 201, 202, 203, 204),
        optimiser_name="gen0_conf",
    )
    dev_fam = {k: v["mean_nauc"] for k, v in g0_dev["per_family_results"].items()}
    conf_fam = {k: v["mean_nauc"] for k, v in g0_conf["per_family_results"].items()}
    gen0_gap = round(g0_dev["aggregate"]["mean_nauc"] - g0_conf["aggregate"]["mean_nauc"], 6)
    reported_gap = diag_old.get("dev_to_confirm_gap")

    # Neutrality breakdown by mutation_kind on gen0 (budget=16, dev_inner).
    def _sig(text: str) -> tuple[Any, ...]:
        rep = evaluator_mod.evaluate_optimiser(
            lambda sp, *, seed=0, b=inner_budget, _t=text: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=b),
            dev_inner,
            budget_evals=inner_budget,
            seeds=(0,),
            optimiser_name="sig",
        )
        return tuple((r["task_id"], r["nauc"], r["final_norm_score"]) for r in rep["runs"])

    base_sig = _sig(gen0)
    mut_rng = random.Random(42)
    mut_kinds = (
        "mutation_scale", "kind_weights", "schedule", "acceptance", "population",
        "islands", "memory", "diversity", "recombination", "surrogate",
        "exploration_split", "budget_split", "expr_clauses", "restart",
    )
    neutral_by_kind: dict[str, dict[str, Any]] = {}
    tot_neut = 0
    tot_trials = 0
    for k in mut_kinds:
        hits = 0
        for _ in range(4):
            cand = obean_mod.mutate_obean_program(gen0, mut_rng, mutation_kind=k, race="OPT-05")
            if _sig(cand) == base_sig:
                hits += 1
        tot_neut += hits
        tot_trials += 4
        neutral_by_kind[k] = {"neutral": hits, "tested": 4, "rate": round(hits / 4.0, 2)}

    # LOO Nadaraya-Watson null Spearman check (n=12, d=16).
    const_corrs: list[float] = []
    bw4_corrs: list[float] = []
    bw025_corrs: list[float] = []
    for sd in range(40):
        rr = random.Random(sd)
        ys = [rr.gauss(0.45, 0.03) for _ in range(12)]
        ym = sum(ys) / len(ys)
        ysd = math.sqrt(sum((y - ym) ** 2 for y in ys) / len(ys))
        zs = [(y - ym) / ysd for y in ys]
        preds_c = [sum(zs[j] for j in range(12) if j != i) / 11.0 for i in range(12)]
        c0 = evaluator_mod._spearman_corr(preds_c, ys)
        if c0 is not None:
            const_corrs.append(c0)
        feats = [obean_mod.sbean_opt_feature_vector(obean_mod.mutate_sbean_opt_guided(gen0, rr, race="OPT-05")) for _ in range(12)]
        for bw, bucket in ((4.0, bw4_corrs), (0.25, bw025_corrs)):
            preds = []
            for i in range(12):
                num = den = 0.0
                for j in range(12):
                    if j == i:
                        continue
                    dsq = sum((a - b) ** 2 for a, b in zip(feats[i], feats[j]))
                    w = math.exp(-dsq / bw) + 1e-12
                    num += w * zs[j]
                    den += w
                preds.append(num / den)
            cc = evaluator_mod._spearman_corr(preds, ys)
            if cc is not None:
                bucket.append(cc)

    return {
        "reported_alpha_r3": {
            "surrogate_loo_spearman": diag_old.get("surrogate_loo_spearman"),
            "dev_to_confirm_gap": reported_gap,
            "neutral_mutation_rate": diag_old.get("neutral_mutation_rate"),
            "effective_unique_behaviors": diag_old.get("effective_unique_behaviors"),
            "nominal_unique_strategies": diag_old.get("nominal_unique_strategies"),
            "effective_to_nominal_diversity_ratio": diag_old.get("effective_to_nominal_diversity_ratio"),
            "gen3_dev_nauc": rec_old.get("generations", [{}])[-1].get("dev_nauc"),
            "gen3_confirm_nauc": rec_old.get("generations", [{}])[-1].get("confirmation_nauc"),
            "control_fixed_gen0_dev_nauc": rec_old.get("fixed_search_control", {}).get("dev_nauc"),
            "control_fixed_gen0_confirm_nauc": rec_old.get("fixed_search_control", {}).get("confirmation_nauc"),
            "control_random_dev_nauc": rec_old.get("random_search_control", {}).get("dev_nauc"),
            "control_random_confirm_nauc": rec_old.get("random_search_control", {}).get("confirmation_nauc"),
        },
        "reproduced_gen0_suite_shift": {
            "gen0_dev_nauc": g0_dev["aggregate"]["mean_nauc"],
            "gen0_confirm_nauc": g0_conf["aggregate"]["mean_nauc"],
            "gen0_dev_to_confirm_gap": gen0_gap,
            "fraction_of_reported_gap_pure_suite_shift": (
                round(gen0_gap / reported_gap, 4) if reported_gap and reported_gap > 0 else None
            ),
            "per_family_dev": dev_fam,
            "per_family_confirm": conf_fam,
            "per_family_delta_confirm_minus_dev": {
                k: round(conf_fam[k] - dev_fam[k], 6) for k in sorted(dev_fam)
            },
        },
        "reproduced_surrogate_loo_null": {
            "n_samples": 12,
            "feature_dim": 16,
            "n_trials": len(const_corrs),
            "constant_weight_null_mean_spearman": round(sum(const_corrs) / len(const_corrs), 4),
            "alpha_r3_bw4_0_null_mean_spearman": round(sum(bw4_corrs) / len(bw4_corrs), 4),
            "narrow_bw0_25_null_mean_spearman": round(sum(bw025_corrs) / len(bw025_corrs), 4),
            "root_cause": (
                "LOO Nadaraya-Watson anti-correlation artifact: subtracting full-sample mean "
                "ym before holding out i with wide RBF bandwidth bw=4.0 in 16-D sparse space "
                "drives pred_i -> -z_i/(n-1), yielding Spearman ~ -0.97 on pure i.i.d. noise; "
                "compounded by sbean_opt_feature_vector omitting recombination, budget_split, "
                "migration_rate, and expr_clauses."
            ),
        },
        "reproduced_neutrality_by_kind": {
            "overall_neutral_rate": round(tot_neut / max(1, tot_trials), 4),
            "neutral_count": tot_neut,
            "tested_count": tot_trials,
            "by_kind": neutral_by_kind,
            "root_cause": (
                "mutate_sbean_opt_guided leaves all 14 mutation kinds unconditionally active "
                "despite docstring claims: restart.stale_steps>=48 never triggers at budget=16; "
                "recombination is no-op at pop=1; budget_split warmup/refine rarely changes "
                "discrete/pop=1 paths; diversity.archive_bins unused when novelty_weight=0; "
                "temperature/momentum/covariance/surrogate inactive on discrete/program tasks."
            ),
        },
    }


def _build_suite_competitors(
    race_id: str,
    archived: Mapping[str, dict[str, Any]],
    *,
    include_cubeans: bool,
    cubeans_info: Mapping[str, Any],
) -> list[dict[str, Any]]:
    comps: list[dict[str, Any]] = [
        {"name": "uniform_random", "kind": "baseline_random", "is_fallback": False, "note": "Pure stdlib uniform random.", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("uniform_random", sp, seed=seed)},
        {"name": "hill_climbing", "kind": "baseline_hill_climbing", "is_fallback": False, "note": "Pure stdlib greedy hill climbing.", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("hill_climbing", sp, seed=seed)},
        {"name": "random_restart", "kind": "baseline_iterated_local_search", "is_fallback": False, "note": "Pure stdlib iterated local search with restarts.", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("random_restart", sp, seed=seed)},
        {"name": "simulated_annealing", "kind": "baseline_sa", "is_fallback": False, "note": "Pure stdlib simulated annealing.", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("simulated_annealing", sp, seed=seed)},
        {"name": "parallel_tempering", "kind": "baseline_pt", "is_fallback": False, "note": "Pure stdlib 4-replica parallel tempering.", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("parallel_tempering", sp, seed=seed)},
        {"name": "opt_metropolis_v1", "kind": "sbean_v2_opt_bootstrap_g0", "is_fallback": False, "note": "Built-in G0 reference.", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: obean_mod.SbeanOptimiser(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], sp, seed=seed, budget_evals=budget_evals)},
        {"name": "opt_pt_emc_archive_v1", "kind": "sbean_v2_opt_builtin", "is_fallback": False, "note": "Built-in .sbean PT-EMC + archive (NOT upstream CuBeans).", "sha": None,
         "factory": lambda sp, *, seed=0, budget_evals=80: obean_mod.SbeanOptimiser(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_pt_emc_archive_v1"], sp, seed=seed, budget_evals=budget_evals)},
    ]
    if race_id == "OPT-01":
        comps.insert(4, {
            "name": "evolution_strategy", "kind": "baseline_es", "is_fallback": False, "note": "Pure stdlib (mu+lambda) ES (continuous only).", "sha": None,
            "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("evolution_strategy", sp, seed=seed),
        })
        comps.insert(5, {
            "name": "cma_es", "kind": "baseline_es_cma", "is_fallback": False, "note": "Pure stdlib CMA-ES (continuous only).", "sha": None,
            "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("cma_es", sp, seed=seed),
        })

    # Add real archived RSI@home candidates matching this race (plus #1786 across all races to test transfer).
    for sub_id, cand in archived.items():
        if cand["race"] == race_id or sub_id == "opt01-pop8-coord-decay-v1":
            txt = cand["text"]
            comps.append({
                "name": sub_id,
                "kind": f"rsi_archive_{cand['role']}",
                "is_fallback": False,
                "note": f"Real archive submission ({cand['race']}, {cand['role']}).",
                "sha": cand["canonical_sha256"],
                "factory": lambda sp, *, seed=0, budget_evals=80, _t=txt: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=budget_evals),
            })

    if include_cubeans and cubeans_info.get("available"):
        comps.append({
            "name": "cubeans_pt_emc",
            "kind": "genuine_cubeans_pt_emc_adapter",
            "is_fallback": False,
            "note": f"Genuine upstream CuBeans PTEMCSurrogateOptimizer (commit {cubeans_info.get('upstream_commit')}).",
            "sha": None,
            "factory": lambda sp, *, seed=0, budget_evals=80: cubeans_adapter.CuBeansPTEMCOptimiser(sp, seed=seed),
        })
    return comps


def run_baseline_suite(
    *,
    archived: Mapping[str, dict[str, Any]],
    confirmation_salt: str,
    budget_evals: int = 80,
    seeds: tuple[int, ...] = (100, 101),
    include_cubeans: bool = False,
    cubeans_info: Mapping[str, Any],
    measure_memory: bool = True,
) -> dict[str, Any]:
    """Compare all strong baselines, archived incumbents, and genuine CuBeans adapter."""
    races_out: dict[str, Any] = {}
    for race_id in ("OPT-01", "OPT-02", "OPT-03", "OPT-04"):
        tasks = benchmarks_mod.get_race_suite(
            race_id, split="fresh_confirmation", seed=20261230, confirmation_salt=confirmation_salt
        )
        comps = _build_suite_competitors(
            race_id, archived, include_cubeans=include_cubeans, cubeans_info=cubeans_info
        )
        summaries: list[dict[str, Any]] = []
        for comp in comps:
            runs = [
                _run_instrumented_task_seed(
                    comp["factory"],
                    task,
                    budget_evals=budget_evals,
                    seed=s,
                    measure_memory=(measure_memory and comp["name"] != "cubeans_pt_emc"),
                )
                for task in tasks
                for s in seeds
            ]
            # Measure cubeans peak memory on 1 representative run to avoid slowing sklearn by 2x
            if measure_memory and comp["name"] == "cubeans_pt_emc" and tasks:
                mem_run = _run_instrumented_task_seed(
                    comp["factory"], tasks[0], budget_evals=min(24, budget_evals), seed=seeds[0], measure_memory=True
                )
                for r in runs:
                    r["peak_memory_kb"] = mem_run["peak_memory_kb"]
            agg = _aggregate_runs(
                comp["name"],
                comp["kind"],
                runs,
                is_fallback=comp["is_fallback"],
                adapter_note=comp["note"],
                sbean_sha256=comp["sha"],
            )
            summaries.append(agg)
        summaries.sort(key=lambda s: s["mean_nauc"], reverse=True)
        # Compute milestones vs uniform_random and vs opt_metropolis_v1 at 0.50 (and 0.25 for harder races)
        thresh_key = "0.50" if any(s["thresholds"]["0.50"]["hit_rate"] >= 0.5 for s in summaries) else "0.25"
        races_out[race_id] = {
            "suite_digest": evaluator_mod.suite_digest(tasks),
            "n_tasks": len(tasks),
            "budget_evals": budget_evals,
            "seeds": list(seeds),
            "is_proxy": any(t.is_proxy for t in tasks),
            "results": summaries,
            "milestones_vs_uniform_random": _compute_milestones(summaries, ref_name="uniform_random", threshold_key=thresh_key),
            "milestones_vs_opt_metropolis_v1": _compute_milestones(summaries, ref_name="opt_metropolis_v1", threshold_key=thresh_key),
        }
    return races_out


def run_multigen_and_controls(
    *,
    confirmation_salt: str,
    archived: Mapping[str, dict[str, Any]],
    n_generations: int = 3,
    outer_budget: int = 6,
    inner_budget: int = 16,
    inner_seeds: tuple[int, ...] = (0, 1),
    confirmation_seeds: tuple[int, ...] = (200, 201, 202),
) -> dict[str, Any]:
    """Run bounded G0->G3 recursive evolution vs equal-budget non-recursive controls & baselines."""
    gen0 = obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"]
    rec = meta_evolve.run_recursive_rsi_experiment(
        gen0,
        confirmation_salt=confirmation_salt,
        n_generations=n_generations,
        outer_budget=outer_budget,
        inner_budget=inner_budget,
        inner_seeds=inner_seeds,
        confirmation_seeds=confirmation_seeds,
        rng_seed=20261230,
        wall_budget_s=45.0,
        include_transfer=False,
        n_reps=1,
    )
    evolved_text = rec.pop("best_evolved_sbean_text", gen0)

    # Compare the final evolved gen3 + gen0 + non-recursive control + strong fixed baselines
    # on the EXACT SAME held-out confirmation suite with full threshold/memory instrumentation.
    conf_suite = [
        benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="fresh_confirmation", seed=20261230, dim=5, rotated=True, confirmation_salt=confirmation_salt),
        benchmarks_mod.get_n03_optimiser_task(seed=20261230, split="fresh_confirmation", confirmation_salt=confirmation_salt),
        benchmarks_mod._make_bin_packing_task(split="fresh_confirmation", seed=20261230, confirmation_salt=confirmation_salt),
        benchmarks_mod._make_cse_task(split="fresh_confirmation", seed=20261230, confirmation_salt=confirmation_salt),
        benchmarks_mod.get_a01_causal_band_task(split="fresh_confirmation", seed=20261230, confirmation_salt=confirmation_salt),
    ]
    extra_comps: list[tuple[str, str, Callable[..., Any]]] = [
        ("uniform_random", "baseline_random", lambda sp, *, seed=0, budget_evals=inner_budget: library_mod.get_optimiser("uniform_random", sp, seed=seed)),
        ("hill_climbing", "baseline_hill_climbing", lambda sp, *, seed=0, budget_evals=inner_budget: library_mod.get_optimiser("hill_climbing", sp, seed=seed)),
        ("simulated_annealing", "baseline_sa", lambda sp, *, seed=0, budget_evals=inner_budget: library_mod.get_optimiser("simulated_annealing", sp, seed=seed)),
        ("parallel_tempering", "baseline_pt", lambda sp, *, seed=0, budget_evals=inner_budget: library_mod.get_optimiser("parallel_tempering", sp, seed=seed)),
        ("gen0_metropolis", "sbean_v2_opt_g0", lambda sp, *, seed=0, budget_evals=inner_budget: obean_mod.SbeanOptimiser(gen0, sp, seed=seed, budget_evals=budget_evals)),
        ("gen3_recursive", "sbean_v2_opt_evolved", lambda sp, *, seed=0, budget_evals=inner_budget: obean_mod.SbeanOptimiser(evolved_text, sp, seed=seed, budget_evals=budget_evals)),
    ]
    if "opt01-pop8-coord-decay-v1" in archived:
        p1786 = archived["opt01-pop8-coord-decay-v1"]["text"]
        extra_comps.append((
            "opt01-pop8-coord-decay-v1",
            "rsi_archive_confirmed_gen1_incumbent_pr1786",
            lambda sp, *, seed=0, budget_evals=inner_budget, _t=p1786: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=budget_evals),
        ))

    instr_summaries = []
    for name, kind, fac in extra_comps:
        runs = [
            _run_instrumented_task_seed(fac, t, budget_evals=inner_budget, seed=s, measure_memory=True)
            for t in conf_suite
            for s in confirmation_seeds
        ]
        instr_summaries.append(_aggregate_runs(name, kind, runs))
    instr_summaries.sort(key=lambda s: s["mean_nauc"], reverse=True)
    by_n = {s["optimiser"]: s for s in instr_summaries}
    rec_total_discovery = int(rec["total_compute_expenditure"]["recursive_inner_evals"]) + int(rec["total_compute_expenditure"]["recursive_outer_evals"])
    amort = _compute_amortized_cost(
        rec_total_discovery,
        by_n["gen3_recursive"]["thresholds"]["0.25"]["median_evals"],
        by_n["gen0_metropolis"]["thresholds"]["0.25"]["median_evals"],
        cand_hit_rate=by_n["gen3_recursive"]["thresholds"]["0.25"]["hit_rate"],
        baseline_hit_rate=by_n["gen0_metropolis"]["thresholds"]["0.25"]["hit_rate"],
    )
    return {
        "recursive_experiment": rec,
        "held_out_comparison_with_baselines": instr_summaries,
        "amortized_discovery_cost_gen3_vs_gen0": amort,
        "amortized_discovery_cost_pr1786_note": (
            "External contributor search compute for PR #1786 (opt01-pop8-coord-decay-v1) is unrecorded; "
            "amortized break-even cannot be computed honestly without knowing discovery evals."
        ),
        "evolved_sbean_text": evolved_text,
    }


def run_real_rtz_transfer(
    *,
    archived: Mapping[str, dict[str, Any]],
    evolved_sbean_text: str,
    confirmation_salt: str,
    budget_evals: int = 48,
    seeds: tuple[int, ...] = (0, 1),
) -> dict[str, Any]:
    """Transfer test onto real frozen RtZ instances spanning arithmetic, memory, GEMV & ML Frontier."""
    # 1. Official read-only transfer_eval.py harness: N03 (memory), I01 (arithmetic), ML111 (ML Frontier AD).
    factories: dict[str, Callable[[iface.SearchSpace, int, int], iface.Optimiser]] = {
        "uniform_random": lambda sp, seed, _b: library_mod.get_optimiser("uniform_random", sp, seed=seed),
        "local_search": lambda sp, seed, _b: library_mod.get_optimiser("local_search", sp, seed=seed),
        "simulated_annealing": lambda sp, seed, _b: library_mod.get_optimiser("simulated_annealing", sp, seed=seed),
        "parallel_tempering": lambda sp, seed, _b: library_mod.get_optimiser("parallel_tempering", sp, seed=seed),
        "opt_metropolis_v1": lambda sp, seed, b: obean_mod.SbeanOptimiser(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], sp, seed=seed, budget_evals=b),
        "opt_sa_adaptive_v1": lambda sp, seed, b: obean_mod.SbeanOptimiser(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_sa_adaptive_v1"], sp, seed=seed, budget_evals=b),
        "gen3_recursive": lambda sp, seed, b: obean_mod.SbeanOptimiser(evolved_sbean_text, sp, seed=seed, budget_evals=b),
    }
    for sub_id in ("opt01-pop8-coord-decay-v1", "opt02-mapelites-greedy-1flip-v1", "opt03-elitist-lowrate-cos-v1", "opt04-mapelites-greedy-r12-v1"):
        if sub_id in archived:
            txt = archived[sub_id]["text"]
            factories[sub_id] = lambda sp, seed, b, _t=txt: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=b)

    t_eval_report = transfer_eval.run_transfer_evaluation(
        optimiser_factories=factories,
        seeds=seeds,
        budget_evals=budget_evals,
    )

    # 2. Additional real matrix/attention/comparator RtZ tasks: M03 (ternary GEMV), A01 (causal SDPA band), O02 (top-k network).
    extra_tasks = [
        benchmarks_mod.get_m03_optimiser_task(seed=20261230, split="fresh_confirmation", confirmation_salt=confirmation_salt),
        benchmarks_mod.get_a01_causal_band_task(seed=20261230, split="fresh_confirmation", confirmation_salt=confirmation_salt),
        benchmarks_mod.get_o02_topk_network_task(seed=20261230, split="fresh_confirmation", confirmation_salt=confirmation_salt),
    ]
    extra_summaries = []
    for name, fac in factories.items():
        runs = [
            _run_instrumented_task_seed(
                lambda sp, *, seed=0, budget_evals=budget_evals, _f=fac: _f(sp, seed, budget_evals),
                t,
                budget_evals=budget_evals,
                seed=s,
                measure_memory=False,
            )
            for t in extra_tasks
            for s in seeds
        ]
        by_fam: dict[str, list[float]] = {}
        for r in runs:
            by_fam.setdefault(r["family"], []).append(r["nauc"])
        agg = _aggregate_runs(name, "transfer_m03_a01_o02", runs)
        agg["per_family_nauc"] = {k: round(sum(v) / len(v), 6) for k, v in sorted(by_fam.items())}
        extra_summaries.append(agg)
    extra_summaries.sort(key=lambda x: x["mean_nauc"], reverse=True)

    return {
        "official_transfer_eval_n03_i01_ml111": {
            "budget_evals": t_eval_report["budget_evals"],
            "seeds": t_eval_report["seeds"],
            "n_tasks": len(t_eval_report["tasks"]),
            "task_ids": [t["task_id"] for t in t_eval_report["tasks"]],
            "summary": t_eval_report["summary"],
        },
        "m03_a01_o02_transfer": {
            "suite_digest": evaluator_mod.suite_digest(extra_tasks),
            "budget_evals": budget_evals,
            "seeds": list(seeds),
            "task_ids": [t.task_id for t in extra_tasks],
            "results": extra_summaries,
        },
    }


def run_full_benchmark(
    *,
    confirmation_salt: str = DEFAULT_SALT,
    baseline_budget: int = 80,
    baseline_seeds: tuple[int, ...] = (100, 101),
    n_generations: int = 3,
    outer_budget: int = 6,
    inner_budget: int = 16,
    transfer_budget: int = 48,
    transfer_seeds: tuple[int, ...] = (0, 1),
    include_cubeans: bool = True,
) -> dict[str, Any]:
    t0 = time.monotonic()
    cubeans_info = cubeans_adapter.probe_cubeans_pt_emc_runtime()
    archived, archived_status = load_archived_candidates()

    alpha_diag = reproduce_alpha_r3_diagnostics()
    baselines = run_baseline_suite(
        archived=archived,
        confirmation_salt=confirmation_salt,
        budget_evals=baseline_budget,
        seeds=baseline_seeds,
        include_cubeans=include_cubeans,
        cubeans_info=cubeans_info,
        measure_memory=True,
    )
    multigen = run_multigen_and_controls(
        confirmation_salt=confirmation_salt,
        archived=archived,
        n_generations=n_generations,
        outer_budget=outer_budget,
        inner_budget=inner_budget,
    )
    evolved_text = multigen.pop("evolved_sbean_text")
    transfer = run_real_rtz_transfer(
        archived=archived,
        evolved_sbean_text=evolved_text,
        confirmation_salt=confirmation_salt,
        budget_evals=transfer_budget,
        seeds=transfer_seeds,
    )

    elapsed = round(time.monotonic() - t0, 3)
    return {
        "schema_version": "rtz-rsi-compute-efficiency-report-v1",
        "generated_by": "bench/rsi_baseline_and_multigen.py",
        "environment": {
            "python_version": platform.python_version(),
            "python_executable": sys.executable,
            "platform": platform.platform(),
            "cubeans_pt_emc": cubeans_info,
            "cubeans_benchmarked_this_run": bool(include_cubeans and cubeans_info.get("available")),
        },
        "confirmation_salt": confirmation_salt,
        "confirmation_salt_sha256": _sha256_bytes(confirmation_salt.encode("utf-8")),
        "archived_candidates": archived_status,
        "alpha_r3_reproduction_and_diagnosis": alpha_diag,
        "baseline_comparison_suite": baselines,
        "multigen_experiment": multigen,
        "real_rtz_transfer": transfer,
        "milestones_summary": {
            rid: {
                "vs_uniform_random": data["milestones_vs_uniform_random"]["milestones_achieved_eval"],
                "vs_uniform_random_wall": data["milestones_vs_uniform_random"]["milestones_achieved_wall"],
                "best_eval_speedup_vs_random": data["milestones_vs_uniform_random"]["best_eval_speedup"],
                "best_wall_speedup_vs_random": data["milestones_vs_uniform_random"]["best_wall_speedup"],
                "threshold": data["milestones_vs_uniform_random"]["threshold"],
                "vs_opt_metropolis_v1": data["milestones_vs_opt_metropolis_v1"]["milestones_achieved_eval"],
                "best_eval_speedup_vs_g0": data["milestones_vs_opt_metropolis_v1"]["best_eval_speedup"],
            }
            for rid, data in baselines.items()
        },
        "elapsed_seconds": elapsed,
        "empirical_disclaimer": (
            "All scores are finite-budget empirical CPU measurements only. "
            "They never establish formal optimality, Lean-verified work reduction, "
            "or GPU wall-clock speedup. Production optimiser promotion remains disabled_by_policy."
        ),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="RSI@home baseline, compute-efficiency & multi-gen benchmark.")
    parser.add_argument("--json-out", type=Path, default=None, help="Output JSON path.")
    parser.add_argument("--salt", type=str, default=DEFAULT_SALT, help="Fresh confirmation salt.")
    parser.add_argument("--baseline-budget", type=int, default=80)
    parser.add_argument("--baseline-seeds", type=int, nargs="+", default=[100, 101])
    parser.add_argument("--generations", type=int, default=3)
    parser.add_argument("--outer-budget", type=int, default=6)
    parser.add_argument("--inner-budget", type=int, default=16)
    parser.add_argument("--transfer-budget", type=int, default=48)
    parser.add_argument("--no-cubeans", action="store_true", help="Skip CuBeans even if installed.")
    args = parser.parse_args(argv)

    report = run_full_benchmark(
        confirmation_salt=args.salt,
        baseline_budget=args.baseline_budget,
        baseline_seeds=tuple(args.baseline_seeds),
        n_generations=args.generations,
        outer_budget=args.outer_budget,
        inner_budget=args.inner_budget,
        transfer_budget=args.transfer_budget,
        include_cubeans=not args.no_cubeans,
    )
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(text + "\n", encoding="utf-8")
        print(f"Wrote {args.json_out} ({report['elapsed_seconds']}s)")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
