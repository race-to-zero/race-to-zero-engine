#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""10-lineage 2x2 RSI factorial + single-coordinate mutation study + obean reachability audit.

Runs strictly inside `/data/RaceToZero/repos/race-to-zero-engine/`.
Designed to run with `/home/hilbert/miniconda3/envs/cubeans/bin/python3` so genuine
upstream CuBeans `PTEMCSurrogateOptimizer` (`is_fallback=false`) executes cleanly.

Components:
1. Controlled 2x2 factorial across 10 paired independent lineages (`seeds=20261230..20261239`):
     - Cell A (`fixed_g0_surr_off`): Fixed G0 outer policy, outer surrogate OFF
     - Cell B (`fixed_g0_surr_on`):  Fixed G0 outer policy, outer surrogate ON
     - Cell C (`recursive_surr_off`): Recursive outer policy (G_{g-1} searches for G_g), outer surrogate OFF
     - Cell D (`recursive_surr_on`):  Recursive outer policy (G_{g-1} searches for G_g), outer surrogate ON
   Uses canonical `optimisers/alpha_r4_suite.py` strictly disjoint `dev` / `validation` /
   untouched `fresh_confirmation` pools. Final confirmation is NEVER touched during selection.
   Reports paired 95% CIs via:
     - Lineage cluster bootstrap (n=10 lineages)
     - Instance cluster bootstrap (n=10 problem instances)
     - Two-way (lineage x instance) double bootstrap (most conservative)
     - Flat cell bootstrap (for reference only)
2. Single-coordinate mutation study on the untouched confirmation pool (budget=48, paired seeds):
     - `cyclic_1coord` (`mutation.rate=0.0`, `coordinate=1.0`, `coord_cursor=True`, `adaptive_step=False`)
     - `random_1coord` (`mutation.rate=0.0`, `coordinate=1.0`, `coord_cursor=False`, `adaptive_step=False`)
     - `adaptive_1coord` (`mutation.rate=0.0`, `coordinate=1.0`, `coord_cursor=True`, `adaptive_step=True`)
     - `dim_scaled_1_over_d` (`mutation.rate=1/d`, `gaussian=1.0, swap=1.0`)
     - `pr1762_opt03_elitist_lowrate_cos` (real archived `.sbean`: `opt03-elitist-lowrate-cos-v1`)
     - `pr1786_opt01_pop8_coord_decay` (real archived `.sbean`: `opt01-pop8-coord-decay-v1`)
     - `fac_elit_off_r002_const` (PR #1762 with elitism off `pop=1, elite=1`, `rate=0.02`, `schedule=constant`)
     - `G0_opt_metropolis_v1` (baseline reference)
     - `local_search`, `simulated_annealing`, `uniform_random` (classical references)
     - `cubeans_pt_emc` (genuine upstream CuBeans `PTEMCSurrogateOptimizer`, `is_fallback=false`)
   Also reports whether evolution independently discovered low-arity / 1-coord-like policies.
3. Residual reachability & expressiveness audit of `optimisers/obean.py`.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Callable, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import rsi_baseline_and_multigen as rbm
from optimisers import alpha_r4_suite, benchmarks as bm, cubeans_adapter, evaluator, library, meta_evolve, obean

DEFAULT_OUT_JSON = REPO_ROOT / "docs" / "rsi_factorial_10lineage_report.json"
DEFAULT_OUT_MD = REPO_ROOT / "docs" / "RSI_FACTORIAL_10LINEAGE_REPORT.md"
DEFAULT_CONFIRM_SALT = "rsi-factorial-10lineage-alpha-r4-confirm-2026-12-30"
LINEAGE_SEEDS: tuple[int, ...] = tuple(20261230 + i for i in range(10))

CELL_DEFS: tuple[tuple[str, bool, bool], ...] = (
    ("A_fixed_g0_surr_off", False, False),
    ("B_fixed_g0_surr_on", False, True),
    ("C_recursive_surr_off", True, False),
    ("D_recursive_surr_on", True, True),
)


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _summarize_policy(sbean_text: str) -> dict[str, Any]:
    prog = obean.parse_optimiser_source(sbean_text, allow_legacy_obean=True)
    s = prog.spec
    kw = dict(s["mutation"]["kind_weights"])
    kw_sum = sum(float(v) for v in kw.values())
    coord_w = float(kw.get("coordinate", 0.0))
    return {
        "name": prog.header.name,
        "sha256": prog.sha256[:16],
        "population_size": int(s["population_size"]),
        "elite_count": int(s["elite_count"]),
        "num_islands": int(s["num_islands"]),
        "acceptance": str(s["acceptance"]["kind"]),
        "schedule": str(s["schedule"]["kind"]),
        "temp_start": float(s["schedule"]["temp_start"]),
        "temp_end": float(s["schedule"]["temp_end"]),
        "mutation_scale": float(s["mutation"]["scale"]),
        "mutation_rate": float(s["mutation"]["rate"]),
        "swap_count": int(s["mutation"]["swap_count"]),
        "adaptive_step": bool(s["mutation"]["adaptive_step"]),
        "coord_cursor": bool(s["mutation"].get("coord_cursor", False)),
        "coord_weight": round(coord_w, 6),
        "coord_share": round(coord_w / kw_sum, 6) if kw_sum > 1e-12 else 0.0,
        "kind_weights": {k: round(float(v), 6) for k, v in sorted(kw.items())},
        "surrogate_enabled": bool(s["surrogate"]["enabled"]),
        "surrogate_blend_weight": float(s["surrogate"]["blend_weight"]),
        "recombination_enabled": bool(s["recombination"]["enabled"]),
        "novelty_weight": float(s["diversity"]["novelty_weight"]),
        "stale_steps": int(s["restart"]["stale_steps"]),
        "covariance_adapt": bool(s["memory"]["covariance_adapt"]),
        "momentum": float(s["memory"]["momentum"]),
    }


def _disable_internal_surrogate_copy(sbean_text: str) -> tuple[str, bool]:
    """Return a canonical copy with `surrogate.enabled=False` for unconfounded OFF-cell outer execution."""
    prog = obean.parse_optimiser_source(sbean_text, allow_legacy_obean=True)
    if not bool(prog.spec["surrogate"]["enabled"]):
        return prog.canonical_text, False
    spec = copy.deepcopy(prog.spec)
    spec["surrogate"]["enabled"] = False
    spec["surrogate"]["blend_weight"] = 0.0
    out = obean._format_sbean_opt(
        name=obean._safe_opt_name(f"{prog.header.name[:40]}_nosur"),
        parent=prog.sha256[:16],
        spec=spec,
        race=prog.header.race,
        spec_version=prog.header.spec_version,
    )
    return obean.parse_optimiser_source(out, allow_legacy_obean=False).canonical_text, True


def _build_1coord_variant(
    base_text: str,
    *,
    name: str,
    coord_cursor: bool,
    adaptive_step: bool,
) -> str:
    prog = obean.parse_optimiser_source(base_text, allow_legacy_obean=True)
    spec = copy.deepcopy(prog.spec)
    spec["mutation"]["rate"] = 0.0
    spec["mutation"]["swap_count"] = 1
    spec["mutation"]["coord_cursor"] = bool(coord_cursor)
    spec["mutation"]["adaptive_step"] = bool(adaptive_step)
    spec["mutation"]["kind_weights"] = {
        "gaussian": 0.0,
        "swap": 0.0,
        "scramble": 0.0,
        "coordinate": 1.0,
        "reverse_2opt": 0.0,
    }
    raw = obean._format_sbean_opt(
        name=name,
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=prog.header.spec_version,
    )
    return obean.parse_optimiser_source(raw, allow_legacy_obean=False).canonical_text


def _build_1_over_d_variant(base_text: str, dimension: int) -> str:
    prog = obean.parse_optimiser_source(base_text, allow_legacy_obean=True)
    spec = copy.deepcopy(prog.spec)
    eff_d = max(1, int(dimension))
    spec["mutation"]["rate"] = round(1.0 / float(eff_d), 6)
    spec["mutation"]["swap_count"] = 1
    spec["mutation"]["coord_cursor"] = False
    spec["mutation"]["kind_weights"] = {
        "gaussian": 1.0,
        "swap": 1.0,
        "scramble": 0.0,
        "coordinate": 0.0,
        "reverse_2opt": 0.0,
    }
    raw = obean._format_sbean_opt(
        name=f"ctrl_1od_d{eff_d}_v1",
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=prog.header.spec_version,
    )
    return obean.parse_optimiser_source(raw, allow_legacy_obean=False).canonical_text


def build_and_verify_fac_elit_off_r002_const(pr1762_text: str) -> dict[str, Any]:
    """Construct `fac_elit_off_r002_const` from real PR #1762 and verify via `obean.parse_optimiser_source`."""
    prog = obean.parse_optimiser_source(pr1762_text, allow_legacy_obean=True)
    # Verify whether elite_count=0 is accepted or rejected by schema.
    elite_zero_spec = copy.deepcopy(prog.spec)
    elite_zero_spec["elite_count"] = 0
    elite_zero_accepted = True
    elite_zero_error: str | None = None
    try:
        bad_raw = obean._format_sbean_opt(
            name="fac_elit_zero_probe",
            parent=prog.sha256[:16],
            spec=elite_zero_spec,
            race="OPT-05",
            spec_version=2,
        )
        obean.parse_optimiser_source(bad_raw, allow_legacy_obean=False)
    except Exception as exc:
        elite_zero_accepted = False
        elite_zero_error = f"{type(exc).__name__}: {exc}"

    # Canonical elitism-off representation matching bench/rsi_pr1762_study.py:
    # population_size=1, elite_count=1, mutation.rate=0.02, schedule=constant (temp_start=temp_end=0.3).
    spec = copy.deepcopy(prog.spec)
    spec["population_size"] = 1
    spec["elite_count"] = 1
    spec["mutation"]["rate"] = 0.02
    spec["schedule"]["kind"] = "constant"
    spec["schedule"]["temp_start"] = 0.3
    spec["schedule"]["temp_end"] = 0.3
    raw = obean._format_sbean_opt(
        name="fac_elit_off_r002_const",
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=2,
    )
    verified = obean.parse_optimiser_source(raw, allow_legacy_obean=False)
    return {
        "canonical_text": verified.canonical_text,
        "sha256": verified.sha256,
        "elite_count_zero_accepted": elite_zero_accepted,
        "elite_count_zero_error": elite_zero_error,
        "canonical_note": (
            "Schema enforces elite_count >= 1; elitism-off matches bench/rsi_pr1762_study.py "
            "(population_size=1, elite_count=1, mutation.rate=0.02, schedule.kind='constant', temp=0.3)."
        ),
        "policy": _summarize_policy(verified.canonical_text),
    }


def _quantile(sorted_vals: Sequence[float], q: float) -> float:
    if not sorted_vals:
        return 0.0
    pos = max(0.0, min(1.0, q)) * (len(sorted_vals) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(sorted_vals[lo])
    frac = pos - lo
    return float(sorted_vals[lo]) * (1.0 - frac) + float(sorted_vals[hi]) * frac


def _paired_matrix_bootstrap(
    mat: Sequence[Sequence[float]],
    *,
    n_boot: int = 2000,
    seed: int = 20261230,
) -> dict[str, Any]:
    """Bootstrap a paired delta matrix `mat[lineage_idx][instance_idx]`.

    Reports:
      - Lineage cluster bootstrap (resampling independent lineages, n=L)
      - Instance cluster bootstrap (resampling problem instances, n=I)
      - Two-way (lineage x instance) double bootstrap (resampling both independently)
      - Flat cell bootstrap (for comparison only)
    """
    n_lin = len(mat)
    n_inst = len(mat[0]) if n_lin > 0 else 0
    if n_lin == 0 or n_inst == 0:
        return {"n_lineages": n_lin, "n_instances": n_inst, "mean_delta": 0.0}

    lin_means = [sum(row) / n_inst for row in mat]
    inst_means = [sum(mat[i][j] for i in range(n_lin)) / n_lin for j in range(n_inst)]
    flat = [x for row in mat for x in row]
    mean_d = sum(flat) / len(flat)

    rng = random.Random(seed)
    boot_lin: list[float] = []
    boot_inst: list[float] = []
    boot_2way: list[float] = []
    boot_flat: list[float] = []
    n_flat = len(flat)
    for _ in range(n_boot):
        l_idx = [rng.randrange(n_lin) for _ in range(n_lin)]
        j_idx = [rng.randrange(n_inst) for _ in range(n_inst)]
        boot_lin.append(sum(lin_means[i] for i in l_idx) / n_lin)
        boot_inst.append(sum(inst_means[j] for j in j_idx) / n_inst)
        s_2w = 0.0
        for i in l_idx:
            row = mat[i]
            for j in j_idx:
                s_2w += row[j]
        boot_2way.append(s_2w / (n_lin * n_inst))
        boot_flat.append(sum(flat[rng.randrange(n_flat)] for _ in range(n_flat)) / n_flat)

    boot_lin.sort()
    boot_inst.sort()
    boot_2way.sort()
    boot_flat.sort()

    def _ci(arr: Sequence[float]) -> list[float]:
        return [round(_quantile(arr, 0.025), 6), round(_quantile(arr, 0.975), 6)]

    lin_sd = (
        math.sqrt(sum((x - mean_d) ** 2 for x in lin_means) / (n_lin - 1))
        if n_lin >= 2 else 0.0
    )
    inst_sd = (
        math.sqrt(sum((x - mean_d) ** 2 for x in inst_means) / (n_inst - 1))
        if n_inst >= 2 else 0.0
    )
    return {
        "n_lineages": n_lin,
        "n_instances": n_inst,
        "mean_delta": round(mean_d, 6),
        "lineage_sd": round(lin_sd, 6),
        "instance_sd": round(inst_sd, 6),
        "ci95_lineage": _ci(boot_lin),
        "ci95_instance": _ci(boot_inst),
        "ci95_two_way": _ci(boot_2way),
        "ci95_flat_ref": _ci(boot_flat),
        "lineage_cohens_d": round(mean_d / lin_sd, 4) if lin_sd > 1e-12 else 0.0,
        "lineage_wtl": [
            sum(1 for x in lin_means if x > 1e-9),
            sum(1 for x in lin_means if abs(x) <= 1e-9),
            sum(1 for x in lin_means if x < -1e-9),
        ],
        "instance_wtl": [
            sum(1 for x in inst_means if x > 1e-9),
            sum(1 for x in inst_means if abs(x) <= 1e-9),
            sum(1 for x in inst_means if x < -1e-9),
        ],
        "per_lineage_deltas": [round(x, 6) for x in lin_means],
        "per_instance_deltas": [round(x, 6) for x in inst_means],
    }


def _paired_ci_flat_and_instance(
    scores_a: Mapping[tuple[str, int], float],
    scores_b: Mapping[tuple[str, int], float],
    *,
    n_boot: int = 2000,
    seed: int = 20261230,
) -> dict[str, Any]:
    """Paired delta `A - B` with both pair-level and instance-cluster 95% CIs."""
    keys = sorted(set(scores_a.keys()) & set(scores_b.keys()))
    if not keys:
        return {"n_pairs": 0, "mean_delta": 0.0}
    diffs = [scores_a[k] - scores_b[k] for k in keys]
    by_task: dict[str, list[float]] = {}
    for k, d in zip(keys, diffs):
        by_task.setdefault(k[0], []).append(d)
    inst_means = [sum(v) / len(v) for v in by_task.values()]
    n_p = len(diffs)
    n_i = len(inst_means)
    mean_d = sum(diffs) / n_p
    rng = random.Random(seed)
    b_flat = sorted(sum(diffs[rng.randrange(n_p)] for _ in range(n_p)) / n_p for _ in range(n_boot))
    b_inst = sorted(sum(inst_means[rng.randrange(n_i)] for _ in range(n_i)) / n_i for _ in range(n_boot))
    return {
        "n_pairs": n_p,
        "n_instances": n_i,
        "mean_delta": round(mean_d, 6),
        "ci95_pair": [round(_quantile(b_flat, 0.025), 6), round(_quantile(b_flat, 0.975), 6)],
        "ci95_instance": [round(_quantile(b_inst, 0.025), 6), round(_quantile(b_inst, 0.975), 6)],
        "cohens_d_pair": round(meta_evolve._cohens_d_paired(diffs), 4) if n_p >= 2 else 0.0,
        "wtl_pair": [
            sum(1 for d in diffs if d > 1e-9),
            sum(1 for d in diffs if abs(d) <= 1e-9),
            sum(1 for d in diffs if d < -1e-9),
        ],
    }


def _eval_factory_detailed(
    label: str,
    factory: Callable[..., Any],
    tasks: Sequence[Any],
    seeds: Sequence[int],
    budget_evals: int,
    *,
    wall_budget_s: float = 15.0,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    rep = evaluator.evaluate_optimiser(
        factory,
        list(tasks),
        budget_evals=budget_evals,
        wall_budget_s=wall_budget_s,
        seeds=tuple(seeds),
        optimiser_name=label,
    )
    wall = time.perf_counter() - t0
    runs = sorted(rep["runs"], key=lambda r: (r["task_id"], r["seed"]))
    by_pair: dict[tuple[str, int], float] = {(r["task_id"], int(r["seed"])): float(r["nauc"]) for r in runs}
    by_task: dict[str, list[float]] = {t.task_id: [] for t in tasks}
    failed = 0
    for r in runs:
        by_task[r["task_id"]].append(float(r["nauc"]))
        failed += int(r.get("invalid_evals", 0))
    task_means = [sum(by_task[t.task_id]) / max(1, len(by_task[t.task_id])) for t in tasks]
    per_fam: dict[str, float] = {
        k: round(float(v["mean_nauc"]), 6) for k, v in sorted(rep["per_family_results"].items())
    }
    total_overhead = sum(float(r.get("optimiser_overhead_s", 0.0)) for r in runs)
    all_scores = list(by_pair.values())
    n_s = max(1, len(all_scores))
    rng = random.Random(20261230)
    b_p = sorted(sum(all_scores[rng.randrange(n_s)] for _ in range(n_s)) / n_s for _ in range(1000))
    n_t = max(1, len(task_means))
    b_i = sorted(sum(task_means[rng.randrange(n_t)] for _ in range(n_t)) / n_t for _ in range(1000))
    return {
        "label": label,
        "seeds": list(seeds),
        "n_pairs": len(runs),
        "n_instances": len(tasks),
        "mean_nauc": round(float(rep["aggregate"]["mean_nauc"]), 6),
        "ci95_pair": [round(_quantile(b_p, 0.025), 6), round(_quantile(b_p, 0.975), 6)],
        "ci95_instance": [round(_quantile(b_i, 0.025), 6), round(_quantile(b_i, 0.975), 6)],
        "per_family_nauc": per_fam,
        "total_evals": int(rep["aggregate"]["total_evals_consumed"]),
        "failed_evals": int(failed),
        "wall_seconds": round(wall, 4),
        "overhead_seconds": round(total_overhead, 4),
        "mean_overhead_s": round(float(rep["aggregate"].get("mean_optimiser_overhead_s", 0.0)), 6),
        "task_means": task_means,
        "by_pair": by_pair,
    }


def _strip_eval(d: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in d.items() if k not in ("task_means", "by_pair")}


def _run_one_cell(
    *,
    cell_name: str,
    recursive: bool,
    use_outer_surrogate: bool,
    lineage_idx: int,
    lineage_seed: int,
    gen0_text: str,
    meta_task: Any,
    val_tasks: Sequence[Any],
    n_generations: int,
    outer_budget: int,
    inner_budget: int,
    inner_seeds: tuple[int, ...],
) -> dict[str, Any]:
    t0 = time.perf_counter()
    cur_text = gen0_text
    cur_sha = _sha256_text(gen0_text)
    cur_parent_id = "G0"
    cur_best_dev: float | None = None
    seed_pool = [gen0_text]
    running_archive: list[tuple[list[float], float]] = []

    total_outer_evals = 0
    total_inner_evals_search = 0
    total_search_wall = 0.0
    total_val_wall = 0.0
    total_val_overhead = 0.0
    total_val_evals = 0
    failed_attempts = 0
    accepted_gens = 0
    surrogate_selections = 0
    surrogate_changed = 0
    outer_surrogate_forced_off = 0
    outer_internal_surr_active_gens = 0
    gen_summaries: list[dict[str, Any]] = []

    for g in range(1, n_generations + 1):
        outer_base_text = cur_text if recursive else gen0_text
        if not use_outer_surrogate:
            outer_exec_text, forced_off = _disable_internal_surrogate_copy(outer_base_text)
            if forced_off:
                outer_surrogate_forced_off += 1
        else:
            outer_exec_text = outer_base_text
            if bool(obean.parse_optimiser_source(outer_exec_text, allow_legacy_obean=True).spec["surrogate"]["enabled"]):
                outer_internal_surr_active_gens += 1

        tg = time.perf_counter()
        search = meta_evolve._meta_search_with_optimiser(
            outer_exec_text,
            seed_pool,
            meta_task,
            outer_budget=outer_budget,
            rng_seed=lineage_seed + g * 1009,
            parent_id=cur_parent_id if recursive else "G0_fixed",
            generation_label=g,
            wall_budget_s=60.0,
            use_outer_surrogate=use_outer_surrogate,
            surrogate_pool_size=6,
            surrogate_min_samples=6,
            surrogate_blend_weight=0.7,
            surrogate_archive=running_archive,
        )
        g_wall = time.perf_counter() - tg
        total_search_wall += g_wall
        # Match archive availability strictly across ALL 4 cells (A/C collect it identically, B/D read it).
        running_archive = list(search.get("outer_archive") or running_archive)
        total_outer_evals += int(search["outer_evals_used"])
        total_inner_evals_search += int(search["inner_evals_used"])
        diag = search.get("opt_surrogate_diagnostics") or {}
        surrogate_selections += int(diag.get("outer_surrogate_selections", 0)) + int(diag.get("n_surrogate_selections", 0))
        surrogate_changed += int(diag.get("outer_surrogate_changed_from_first", 0)) + int(diag.get("n_changed_from_first", 0))
        failed_attempts += max(0, outer_budget - len(search.get("trace") or []))

        cand_text = obean.parse_optimiser_source(search["best_text"], allow_legacy_obean=False).canonical_text
        cand_dev = float(search["best_dev_nauc"])
        accepted = cur_best_dev is None or cand_dev > cur_best_dev
        if accepted:
            cur_text = cand_text
            cur_sha = _sha256_text(cand_text)
            cur_best_dev = cand_dev
            cur_parent_id = f"G{g}"
            accepted_gens += 1
            if cand_text not in seed_pool:
                seed_pool.append(cand_text)

        # Validation telemetry ONLY (never fed back into selection!).
        tv = time.perf_counter()
        g_val = _eval_factory_detailed(
            f"{cell_name}_L{lineage_idx}_G{g}_val",
            lambda sp, *, seed=0, _t=cur_text: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
            val_tasks,
            inner_seeds,
            inner_budget,
        )
        total_val_wall += time.perf_counter() - tv
        total_val_overhead += float(g_val["overhead_seconds"])
        total_val_evals += int(g_val["total_evals"])
        failed_attempts += int(g_val["failed_evals"])

        gen_summaries.append({
            "gen": g,
            "accepted": accepted,
            "best_dev_nauc": round(float(cur_best_dev or 0.0), 6),
            "val_mean_nauc": g_val["mean_nauc"],
            "outer_evals": int(search["outer_evals_used"]),
            "inner_evals": int(search["inner_evals_used"]),
            "archive_size_after": len(running_archive),
            "search_wall_s": round(g_wall, 4),
            "surrogate_selections_outer": int(diag.get("outer_surrogate_selections", 0)),
            "surrogate_changed_outer": int(diag.get("outer_surrogate_changed_from_first", 0)),
        })

    final_val = _eval_factory_detailed(
        f"{cell_name}_L{lineage_idx}_final_val",
        lambda sp, *, seed=0, _t=cur_text: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
        val_tasks,
        inner_seeds,
        inner_budget,
    )
    total_val_wall += float(final_val["wall_seconds"])
    total_val_overhead += float(final_val["overhead_seconds"])
    total_val_evals += int(final_val["total_evals"])

    return {
        "cell": cell_name,
        "recursive": recursive,
        "use_outer_surrogate": use_outer_surrogate,
        "lineage_idx": lineage_idx,
        "lineage_seed": lineage_seed,
        "final_sha256": cur_sha[:16],
        "final_text": cur_text,
        "final_policy": _summarize_policy(cur_text),
        "final_dev_nauc": round(float(cur_best_dev or 0.0), 6),
        "final_val_mean_nauc": final_val["mean_nauc"],
        "final_val_task_means": final_val["task_means"],
        "accepted_gens": accepted_gens,
        "total_outer_evals": total_outer_evals,
        "total_inner_evals_search": total_inner_evals_search,
        "total_val_evals": total_val_evals,
        "discovery_cost_inner_evals_per_accept": round(
            total_inner_evals_search / max(1, accepted_gens), 1
        ),
        "search_wall_seconds": round(total_search_wall, 4),
        "val_wall_seconds": round(total_val_wall, 4),
        "val_overhead_seconds": round(total_val_overhead, 4),
        "cell_wall_seconds": round(time.perf_counter() - t0, 4),
        "failed_attempts": failed_attempts,
        "surrogate_selections_total": surrogate_selections,
        "surrogate_changed_total": surrogate_changed,
        "outer_surrogate_forced_off_gens": outer_surrogate_forced_off,
        "outer_internal_surr_active_gens": outer_internal_surr_active_gens,
        "final_archive_size": len(running_archive),
        "final_seed_pool_size": len(seed_pool),
        "generations": gen_summaries,
    }


def run_residual_obean_audit(conf_tasks: Sequence[Any]) -> dict[str, Any]:
    """Programmatic residual reachability & expressiveness audit of `optimisers/obean.py`."""
    g0 = obean.parse_optimiser_source(
        obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], allow_legacy_obean=False
    ).canonical_text
    fv_len = len(obean.sbean_opt_feature_vector(g0))

    # 1. Verify zero-weight operator floor in `_choose_mut_kind`.
    c1 = _build_1coord_variant(g0, name="audit_1c", coord_cursor=True, adaptive_step=False)
    sp_cont = next(t.space for t in conf_tasks if t.space.space_type == "continuous")
    opt_1c = obean.SbeanOptimiser(c1, sp_cont, seed=7, budget_evals=48)
    op_counts: dict[str, int] = {}
    for _ in range(5000):
        k = opt_1c._choose_mut_kind()
        op_counts[k] = op_counts.get(k, 0) + 1
    zero_weight_leaks = {k: v for k, v in sorted(op_counts.items()) if k != "coordinate" and v > 0}

    # 2. Verify continuous rate floor max(rate, 1/d) using rate=0.02 on d=5.
    rng_c = random.Random(123)
    base_pt = [0.0] * sp_cont.dimension
    changed_coords_sum = 0
    trials = 400
    for _ in range(trials):
        cand = obean._mutate_by_kind(
            sp_cont, base_pt, rng_c, kind="gaussian", scale=0.1, coord_scales=None, rate=0.02, swap_count=1
        )
        changed_coords_sum += sum(1 for a, b in zip(base_pt, cand) if abs(a - b) > 1e-12)
    observed_cont_rate_at_002 = changed_coords_sum / (trials * sp_cont.dimension)

    # 3. Verify discrete 1-flip fallback at rate=0.0 under `gaussian`.
    sp_disc = next(t.space for t in conf_tasks if t.space.space_type == "discrete")
    rng_d = random.Random(123)
    d_base = sp_disc.sample(rng_d)
    d_flips = [
        sum(1 for a, b in zip(d_base, obean._mutate_by_kind(sp_disc, d_base, rng_d, kind="gaussian", scale=0.1, coord_scales=None, rate=0.0, swap_count=1)) if a != b)
        for _ in range(200)
    ]

    # 4. Verify permutation `rate` ignored and `coordinate` without `coord_cursor` falls back to swap_count random swaps.
    sp_perm = next(t.space for t in conf_tasks if t.space.space_type == "permutation")
    rng_p = random.Random(123)
    p_base = list(range(sp_perm.dimension))
    p_diffs_r0 = [
        sum(1 for a, b in zip(p_base, obean._mutate_by_kind(sp_perm, p_base, rng_p, kind="swap", scale=0.1, coord_scales=None, rate=0.0, swap_count=1)) if a != b)
        for _ in range(100)
    ]
    p_diffs_coord_nocursor = [
        sum(1 for a, b in zip(p_base, obean._mutate_by_kind(sp_perm, p_base, rng_p, kind="coordinate", scale=0.1, coord_scales=None, rate=0.0, swap_count=2, coord_index=None)) if a != b)
        for _ in range(100)
    ]

    # 5. Check which alpha-r4 OPT-05 tasks lack custom mutator / custom features.
    task_hooks = [
        {
            "family": t.family,
            "space_type": t.space.space_type,
            "dimension": t.space.dimension,
            "has_custom_mutator": callable(t.space.metadata.get("mutator")),
            "has_custom_features": callable(t.space.metadata.get("features")),
            "surrogate_active": bool(
                t.space.space_type == "continuous" or callable(t.space.metadata.get("features"))
            ),
        }
        for t in conf_tasks[:: max(1, len(conf_tasks) // 5)]
    ]

    # 6. Check mutation reachability of `coord_cursor` and `reverse_2opt` from G0.
    rng_m = random.Random(20261230)
    n_mut_samples = 1000
    n_cursor_flipped = 0
    n_rev2opt_pos = 0
    for _ in range(n_mut_samples):
        m = obean.mutate_sbean_opt_guided(g0, rng_m, active_budget=48)
        ps = obean.parse_optimiser_source(m, allow_legacy_obean=False).spec
        if bool(ps["mutation"].get("coord_cursor", False)):
            n_cursor_flipped += 1
        if float(ps["mutation"]["kind_weights"].get("reverse_2opt", 0.0)) > 0.0:
            n_rev2opt_pos += 1

    findings = [
        {
            "id": "OBE-R1",
            "severity": "medium",
            "area": "mutation.rate on continuous",
            "detail": (
                f"obean._mutate_by_kind clamps continuous gaussian/scramble rate to max(rate, 1/d). "
                f"At rate=0.02 on d={sp_cont.dimension}, observed per-coord flip rate = {observed_cont_rate_at_002:.4f} (expected 0.20, not 0.02)."
            ),
        },
        {
            "id": "OBE-R2",
            "severity": "medium",
            "area": "discrete 1-flip fallback & scramble aliasing",
            "detail": (
                f"On discrete spaces, gaussian/swap/scramble all route to library._mutate_candidate with forced 1-flip fallback. "
                f"At rate=0.0 under gaussian, flips/step = [{min(d_flips)}, {max(d_flips)}] (mean={sum(d_flips)/len(d_flips):.2f}). "
                "This explains PR #1762's A01 gain at rate=0.02. Also no discrete scramble operator exists."
            ),
        },
        {
            "id": "OBE-R3",
            "severity": "medium",
            "area": "permutation ignores rate; coordinate w/o cursor aliases swap",
            "detail": (
                f"On permutation spaces, mutation.rate is ignored (swap at rate=0.0 still alters {sum(p_diffs_r0)/len(p_diffs_r0):.2f} positions/step), "
                f"and coordinate with coord_cursor=False falls through to swap_count random swaps (mean positions changed at swap_count=2: {sum(p_diffs_coord_nocursor)/len(p_diffs_coord_nocursor):.2f})."
            ),
        },
        {
            "id": "OBE-R4",
            "severity": "high",
            "area": "program space without custom mutator (cse_expr)",
            "detail": (
                "obean._mutate_by_kind routes space_type='program' to library._mutate_candidate; when metadata['mutator'] is absent "
                "(true for alpha-r4 cse_expr), it calls space.sample(rng), ignoring op_kind, scale, rate, swap_count, coord_cursor, and coord_scales."
            ),
        },
        {
            "id": "OBE-R5",
            "severity": "medium",
            "area": "zero-weight base operator leak in _choose_mut_kind",
            "detail": (
                f"weights.append(max(1e-4, base_w * (0.5 + ucb))) prevents strictly disabling gaussian/swap/scramble/coordinate "
                f"(only reverse_2opt is gated by > 0.0). Over 5000 draws on 1-coord spec, leaked non-coord draws = {zero_weight_leaks}."
            ),
        },
        {
            "id": "OBE-R6",
            "severity": "medium",
            "area": "surrogate & momentum & covariance_adapt scope",
            "detail": (
                "In SbeanOptimiser, memory.momentum and memory.covariance_adapt apply only to continuous spaces; "
                "built-in RBF surrogate activates only on continuous spaces or spaces supplying metadata['features'] "
                "(inactive on N03, bin_packing, A01, cse_expr)."
            ),
        },
        {
            "id": "OBE-R7",
            "severity": "low",
            "area": "diversity.novelty_weight shadowed when population_size > 1",
            "detail": (
                "In _propose_one, `if pop_target > 1 and isl_pop:` takes precedence over `elif novelty_weight > 0 and self._archive:`; "
                "MAP-Elites archive parent selection is unreachable whenever population_size > 1 (also makes archive_bins unused for selection)."
            ),
        },
        {
            "id": "OBE-R8",
            "severity": "low",
            "area": "surrogate feature vector blind spots & low toggle rates",
            "detail": (
                f"sbean_opt_feature_vector ({fv_len}-D) omits coord_cursor, adaptive_step, swap_count, swap/scramble/reverse_2opt weights, "
                "temp_end, decay, migration_interval, history_window, step_adapt_rate, target_accept_rate, archive_bins, "
                f"surrogate.min_samples, surrogate.blend_weight, dynamic_shift, keep_best. From G0 ({n_mut_samples} single-step mutations): "
                f"coord_cursor flipped={n_cursor_flipped} ({100*n_cursor_flipped/n_mut_samples:.1f}%), "
                f"reverse_2opt>0={n_rev2opt_pos} ({100*n_rev2opt_pos/n_mut_samples:.1f}%)."
            ),
        },
        {
            "id": "OBE-R9",
            "severity": "low",
            "area": "schedule='constant' drops island temperature ladder after step 1 & elite_count>=1",
            "detail": (
                "schedule.kind='constant' returns base without applying ladder_factor (though _init_runtime_state initializes _island_temps geometrically). "
                "Also schema requires elite_count >= 1, so elitism-off requires population_size=1 rather than elite_count=0."
            ),
        },
    ]
    return {
        "feature_vector_dim": fv_len,
        "zero_weight_leak_draws_per_5000": zero_weight_leaks,
        "observed_cont_rate_at_002": round(observed_cont_rate_at_002, 4),
        "discrete_gaussian_rate0_flips_mean": round(sum(d_flips) / len(d_flips), 4),
        "perm_swap_rate0_positions_mean": round(sum(p_diffs_r0) / len(p_diffs_r0), 4),
        "perm_coord_nocursor_swap2_positions_mean": round(sum(p_diffs_coord_nocursor) / len(p_diffs_coord_nocursor), 4),
        "g0_mutation_coord_cursor_rate": round(n_cursor_flipped / n_mut_samples, 4),
        "g0_mutation_reverse_2opt_rate": round(n_rev2opt_pos / n_mut_samples, 4),
        "opt05_task_hooks": task_hooks,
        "findings": findings,
    }


def run_experiment(
    *,
    lineage_seeds: Sequence[int] = LINEAGE_SEEDS,
    n_generations: int = 5,
    outer_budget: int = 6,
    inner_budget: int = 48,
    inner_seeds: tuple[int, ...] = (0, 1),
    conf_seeds: tuple[int, ...] = (100, 101, 102, 103),
    cubeans_seeds_count: int = 2,
    instances_per_family: int = 2,
    confirmation_salt: str = DEFAULT_CONFIRM_SALT,
) -> dict[str, Any]:
    t_start = time.perf_counter()

    # 1. Build strictly disjoint canonical alpha-r4 pools (dev / validation / untouched confirmation).
    pools = alpha_r4_suite.build_alpha_r4_pools(
        "OPT-05",
        seed=20261230,
        instances_per_family=instances_per_family,
        confirmation_salt=confirmation_salt,
    )
    dev_tasks = pools["dev"]
    val_tasks = pools["validation"]
    conf_tasks = pools["fresh_confirmation"]

    max_nested = max(
        10_000,
        n_generations * outer_budget * inner_budget * len(dev_tasks) * len(inner_seeds) * 4,
    )
    meta_task = bm.make_meta_optimiser_task(
        dev_tasks,
        budget_evals=inner_budget,
        seed=20261230,
        split="dev",
        inner_seeds=inner_seeds,
        max_nested_evals=max_nested,
    )

    gen0_text = obean.parse_optimiser_source(
        obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], allow_legacy_obean=False
    ).canonical_text

    # 2. Run controlled 2x2 factorial across 10 paired independent lineages.
    print(
        f"[1/4] Running 2x2 factorial: {len(lineage_seeds)} lineages x 4 cells x G0->G{n_generations} "
        f"(outer={outer_budget}/gen, inner={inner_budget}, dev={len(dev_tasks)}, val={len(val_tasks)}, conf={len(conf_tasks)})",
        flush=True,
    )
    t_fac = time.perf_counter()
    cell_runs: dict[str, list[dict[str, Any]]] = {cname: [] for cname, _, _ in CELL_DEFS}
    for li, lseed in enumerate(lineage_seeds):
        tl = time.perf_counter()
        for cname, rec_flag, sur_flag in CELL_DEFS:
            res = _run_one_cell(
                cell_name=cname,
                recursive=rec_flag,
                use_outer_surrogate=sur_flag,
                lineage_idx=li,
                lineage_seed=int(lseed),
                gen0_text=gen0_text,
                meta_task=meta_task,
                val_tasks=val_tasks,
                n_generations=n_generations,
                outer_budget=outer_budget,
                inner_budget=inner_budget,
                inner_seeds=inner_seeds,
            )
            cell_runs[cname].append(res)
        print(
            f"  lineage {li + 1}/{len(lineage_seeds)} (seed={lseed}) done in {time.perf_counter() - tl:.2f}s "
            f"| dev=[A:{cell_runs['A_fixed_g0_surr_off'][-1]['final_dev_nauc']:.3f}, "
            f"B:{cell_runs['B_fixed_g0_surr_on'][-1]['final_dev_nauc']:.3f}, "
            f"C:{cell_runs['C_recursive_surr_off'][-1]['final_dev_nauc']:.3f}, "
            f"D:{cell_runs['D_recursive_surr_on'][-1]['final_dev_nauc']:.3f}]",
            flush=True,
        )
    fac_search_wall = time.perf_counter() - t_fac

    # 3. ONE-SHOT untouched confirmation evaluation for all 40 evolved final policies + G0 baseline.
    print(f"[2/4] Evaluating 40 final evolved policies + G0 on untouched confirmation pool (seeds={list(conf_seeds)})", flush=True)
    t_conf = time.perf_counter()
    g0_conf = _eval_factory_detailed(
        "G0_opt_metropolis_v1",
        lambda sp, *, seed=0: obean.SbeanOptimiser(gen0_text, sp, seed=seed, budget_evals=inner_budget),
        conf_tasks,
        conf_seeds,
        inner_budget,
    )

    # Matrices [lineage_idx][instance_idx] for confirmation and validation.
    conf_mats: dict[str, list[list[float]]] = {cname: [] for cname, _, _ in CELL_DEFS}
    val_mats: dict[str, list[list[float]]] = {cname: [] for cname, _, _ in CELL_DEFS}
    cell_conf_wall = {cname: 0.0 for cname, _, _ in CELL_DEFS}
    cell_conf_overhead = {cname: 0.0 for cname, _, _ in CELL_DEFS}
    cell_conf_evals = {cname: 0 for cname, _, _ in CELL_DEFS}

    for cname, _, _ in CELL_DEFS:
        for run in cell_runs[cname]:
            ft = run["final_text"]
            ev = _eval_factory_detailed(
                f"{cname}_L{run['lineage_idx']}_conf",
                lambda sp, *, seed=0, _t=ft: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
                conf_tasks,
                conf_seeds,
                inner_budget,
            )
            conf_mats[cname].append(ev["task_means"])
            val_mats[cname].append(run["final_val_task_means"])
            run["final_conf_mean_nauc"] = ev["mean_nauc"]
            run["final_conf_per_family"] = ev["per_family_nauc"]
            run["conf_evals"] = ev["total_evals"]
            run["conf_wall_seconds"] = ev["wall_seconds"]
            run["conf_overhead_seconds"] = ev["overhead_seconds"]
            run["failed_attempts"] += int(ev["failed_evals"])
            cell_conf_wall[cname] += ev["wall_seconds"]
            cell_conf_overhead[cname] += ev["overhead_seconds"]
            cell_conf_evals[cname] += ev["total_evals"]

    conf_eval_wall = time.perf_counter() - t_conf

    def _compute_2x2_effects(mats: Mapping[str, list[list[float]]], g0_task_means: Sequence[float] | None = None) -> dict[str, Any]:
        A, B = mats["A_fixed_g0_surr_off"], mats["B_fixed_g0_surr_on"]
        C, D = mats["C_recursive_surr_off"], mats["D_recursive_surr_on"]
        n_l, n_i = len(A), len(A[0])

        def _mat(fn: Callable[[int, int], float]) -> list[list[float]]:
            return [[fn(i, j) for j in range(n_i)] for i in range(n_l)]

        out: dict[str, Any] = {
            "cell_means": {
                k: round(sum(sum(r) for r in v) / (n_l * n_i), 6) for k, v in mats.items()
            },
            "main_effect_recursion": _paired_matrix_bootstrap(
                _mat(lambda i, j: 0.5 * ((C[i][j] - A[i][j]) + (D[i][j] - B[i][j]))), seed=20261231
            ),
            "main_effect_surrogate": _paired_matrix_bootstrap(
                _mat(lambda i, j: 0.5 * ((B[i][j] - A[i][j]) + (D[i][j] - C[i][j]))), seed=20261232
            ),
            "interaction_rec_x_surr": _paired_matrix_bootstrap(
                _mat(lambda i, j: (D[i][j] - C[i][j]) - (B[i][j] - A[i][j])), seed=20261233
            ),
            "B_minus_A_surr_given_fixed": _paired_matrix_bootstrap(_mat(lambda i, j: B[i][j] - A[i][j]), seed=20261234),
            "C_minus_A_rec_given_off": _paired_matrix_bootstrap(_mat(lambda i, j: C[i][j] - A[i][j]), seed=20261235),
            "D_minus_A_both_vs_neither": _paired_matrix_bootstrap(_mat(lambda i, j: D[i][j] - A[i][j]), seed=20261236),
            "D_minus_B_rec_given_on": _paired_matrix_bootstrap(_mat(lambda i, j: D[i][j] - B[i][j]), seed=20261237),
            "D_minus_C_surr_given_rec": _paired_matrix_bootstrap(_mat(lambda i, j: D[i][j] - C[i][j]), seed=20261238),
        }
        if g0_task_means is not None:
            for k, M in mats.items():
                out[f"{k}_minus_G0"] = _paired_matrix_bootstrap(
                    _mat(lambda i, j, _M=M: _M[i][j] - g0_task_means[j]), seed=20261240
                )
        return out

    factorial_conf_effects = _compute_2x2_effects(conf_mats, g0_task_means=g0_conf["task_means"])
    factorial_val_effects = _compute_2x2_effects(val_mats, g0_task_means=None)

    # Compute expenditure summary per cell and overall.
    compute_by_cell: dict[str, Any] = {}
    for cname, _, _ in CELL_DEFS:
        rs = cell_runs[cname]
        tot_inner_search = sum(r["total_inner_evals_search"] for r in rs)
        tot_acc = sum(r["accepted_gens"] for r in rs)
        compute_by_cell[cname] = {
            "n_lineages": len(rs),
            "total_outer_evals": sum(r["total_outer_evals"] for r in rs),
            "total_inner_evals_search": tot_inner_search,
            "total_val_evals": sum(r["total_val_evals"] for r in rs),
            "total_conf_evals": cell_conf_evals[cname],
            "total_inner_evals_all": tot_inner_search + sum(r["total_val_evals"] for r in rs) + cell_conf_evals[cname],
            "search_wall_seconds": round(sum(r["search_wall_seconds"] for r in rs), 4),
            "val_wall_seconds": round(sum(r["val_wall_seconds"] for r in rs), 4),
            "conf_wall_seconds": round(cell_conf_wall[cname], 4),
            "val_overhead_seconds": round(sum(r["val_overhead_seconds"] for r in rs), 4),
            "conf_overhead_seconds": round(cell_conf_overhead[cname], 4),
            "total_wall_seconds": round(sum(r["cell_wall_seconds"] for r in rs) + cell_conf_wall[cname], 4),
            "failed_attempts": sum(r["failed_attempts"] for r in rs),
            "accepted_gens_total": tot_acc,
            "discovery_cost_inner_evals_per_accept": round(tot_inner_search / max(1, tot_acc), 1),
            "surrogate_selections_total": sum(r["surrogate_selections_total"] for r in rs),
            "surrogate_changed_total": sum(r["surrogate_changed_total"] for r in rs),
            "outer_surrogate_forced_off_gens": sum(r["outer_surrogate_forced_off_gens"] for r in rs),
            "outer_internal_surr_active_gens": sum(r["outer_internal_surr_active_gens"] for r in rs),
        }

    # Summarize whether evolution independently discovered low-arity / 1-coord-like policies.
    evolved_policies: list[dict[str, Any]] = []
    for cname, _, _ in CELL_DEFS:
        for r in cell_runs[cname]:
            p = r["final_policy"]
            evolved_policies.append({
                "cell": cname,
                "lineage_idx": r["lineage_idx"],
                "lineage_seed": r["lineage_seed"],
                "final_sha256": r["final_sha256"],
                "final_dev_nauc": r["final_dev_nauc"],
                "final_val_mean_nauc": r["final_val_mean_nauc"],
                "final_conf_mean_nauc": r["final_conf_mean_nauc"],
                "mutation_rate": p["mutation_rate"],
                "coord_weight": p["coord_weight"],
                "coord_share": p["coord_share"],
                "coord_cursor": p["coord_cursor"],
                "adaptive_step": p["adaptive_step"],
                "population_size": p["population_size"],
                "elite_count": p["elite_count"],
                "schedule": p["schedule"],
                "acceptance": p["acceptance"],
                "surrogate_enabled": p["surrogate_enabled"],
                "is_low_rate_le_005": p["mutation_rate"] <= 0.05,
                "is_high_coord_share_ge_050": p["coord_share"] >= 0.50,
                "is_1coord_like": (p["mutation_rate"] <= 0.05 and p["coord_share"] >= 0.50),
            })

    discovery_summary = {
        "n_total_runs": len(evolved_policies),
        "n_low_rate_le_005": sum(1 for e in evolved_policies if e["is_low_rate_le_005"]),
        "n_high_coord_share_ge_050": sum(1 for e in evolved_policies if e["is_high_coord_share_ge_050"]),
        "n_coord_cursor_true": sum(1 for e in evolved_policies if e["coord_cursor"]),
        "n_1coord_like": sum(1 for e in evolved_policies if e["is_1coord_like"]),
        "n_surrogate_enabled_in_final": sum(1 for e in evolved_policies if e["surrogate_enabled"]),
        "median_final_mutation_rate": round(
            _quantile(sorted(e["mutation_rate"] for e in evolved_policies), 0.5), 6
        ),
        "median_final_coord_share": round(
            _quantile(sorted(e["coord_share"] for e in evolved_policies), 0.5), 6
        ),
        "by_cell": {
            cname: {
                "n_low_rate_le_005": sum(1 for e in evolved_policies if e["cell"] == cname and e["is_low_rate_le_005"]),
                "n_high_coord_share_ge_050": sum(1 for e in evolved_policies if e["cell"] == cname and e["is_high_coord_share_ge_050"]),
                "n_coord_cursor_true": sum(1 for e in evolved_policies if e["cell"] == cname and e["coord_cursor"]),
                "n_1coord_like": sum(1 for e in evolved_policies if e["cell"] == cname and e["is_1coord_like"]),
                "mean_conf_nauc": round(
                    sum(e["final_conf_mean_nauc"] for e in evolved_policies if e["cell"] == cname) / max(1, len(lineage_seeds)), 6
                ),
            }
            for cname, _, _ in CELL_DEFS
        },
        "runs": evolved_policies,
    }

    # 4. Single-coordinate mutation study on untouched confirmation pool (budget=48, paired seeds).
    print("[3/4] Running single-coordinate mutation study + PR #1762 / #1786 / fac_elit_off_r002_const + CuBeans PT-EMC", flush=True)
    archived, _ = rbm.load_archived_candidates()
    pr1762_text = obean.parse_optimiser_source(archived["opt03-elitist-lowrate-cos-v1"]["text"], allow_legacy_obean=True).canonical_text
    pr1786_text = obean.parse_optimiser_source(archived["opt01-pop8-coord-decay-v1"]["text"], allow_legacy_obean=True).canonical_text
    fac_info = build_and_verify_fac_elit_off_r002_const(pr1762_text)
    fac_text = fac_info["canonical_text"]

    cyclic_1c_text = _build_1coord_variant(gen0_text, name="cyclic_1coord_v1", coord_cursor=True, adaptive_step=False)
    random_1c_text = _build_1coord_variant(gen0_text, name="random_1coord_v1", coord_cursor=False, adaptive_step=False)
    adaptive_1c_text = _build_1coord_variant(gen0_text, name="adaptive_1coord_v1", coord_cursor=True, adaptive_step=True)

    def _dim_scaled_factory(sp: Any, *, seed: int = 0) -> obean.SbeanOptimiser:
        c_text = _build_1_over_d_variant(gen0_text, sp.dimension)
        return obean.SbeanOptimiser(c_text, sp, seed=seed, budget_evals=inner_budget)

    mut_study: dict[str, dict[str, Any]] = {
        "G0_opt_metropolis_v1": g0_conf,
        "cyclic_1coord": _eval_factory_detailed(
            "cyclic_1coord",
            lambda sp, *, seed=0: obean.SbeanOptimiser(cyclic_1c_text, sp, seed=seed, budget_evals=inner_budget),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "random_1coord": _eval_factory_detailed(
            "random_1coord",
            lambda sp, *, seed=0: obean.SbeanOptimiser(random_1c_text, sp, seed=seed, budget_evals=inner_budget),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "adaptive_1coord": _eval_factory_detailed(
            "adaptive_1coord",
            lambda sp, *, seed=0: obean.SbeanOptimiser(adaptive_1c_text, sp, seed=seed, budget_evals=inner_budget),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "dim_scaled_1_over_d": _eval_factory_detailed(
            "dim_scaled_1_over_d", _dim_scaled_factory, conf_tasks, conf_seeds, inner_budget,
        ),
        "pr1762_opt03_elitist_lowrate_cos": _eval_factory_detailed(
            "pr1762_opt03_elitist_lowrate_cos",
            lambda sp, *, seed=0: obean.SbeanOptimiser(pr1762_text, sp, seed=seed, budget_evals=inner_budget),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "pr1786_opt01_pop8_coord_decay": _eval_factory_detailed(
            "pr1786_opt01_pop8_coord_decay",
            lambda sp, *, seed=0: obean.SbeanOptimiser(pr1786_text, sp, seed=seed, budget_evals=inner_budget),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "fac_elit_off_r002_const": _eval_factory_detailed(
            "fac_elit_off_r002_const",
            lambda sp, *, seed=0: obean.SbeanOptimiser(fac_text, sp, seed=seed, budget_evals=inner_budget),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "local_search": _eval_factory_detailed(
            "local_search",
            lambda sp, *, seed=0: library.get_optimiser("local_search", sp, seed=seed),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "simulated_annealing": _eval_factory_detailed(
            "simulated_annealing",
            lambda sp, *, seed=0: library.get_optimiser("simulated_annealing", sp, seed=seed),
            conf_tasks, conf_seeds, inner_budget,
        ),
        "uniform_random": _eval_factory_detailed(
            "uniform_random",
            lambda sp, *, seed=0: library.get_optimiser("uniform_random", sp, seed=seed),
            conf_tasks, conf_seeds, inner_budget,
        ),
    }

    # Genuine upstream CuBeans PT-EMC (2-4 paired seeds for runtime cap, clearly labeled).
    rt_probe = cubeans_adapter.probe_cubeans_pt_emc_runtime()
    cb_seeds = tuple(conf_seeds[: max(1, min(len(conf_seeds), cubeans_seeds_count))])
    cubeans_meta: dict[str, Any] = {
        "runtime_probe": rt_probe,
        "is_fallback": True,
        "seeds_used": [],
    }
    if rt_probe.get("available"):
        t_cb = time.perf_counter()
        cb_res = _eval_factory_detailed(
            "cubeans_pt_emc",
            lambda sp, *, seed=0: cubeans_adapter.CuBeansPTEMCOptimiser(sp, seed=seed),
            conf_tasks, cb_seeds, inner_budget, wall_budget_s=30.0,
        )
        # Verify capability flag from actual instantiated optimiser.
        probe_inst = cubeans_adapter.CuBeansPTEMCOptimiser(conf_tasks[0].space, seed=0)
        is_fb = bool(probe_inst.capabilities.is_fallback)
        mut_study["cubeans_pt_emc"] = cb_res
        expected_cb_evals = len(conf_tasks) * len(cb_seeds) * inner_budget
        cubeans_meta = {
            "runtime_probe": rt_probe,
            "is_fallback": is_fb,
            "seeds_used": list(cb_seeds),
            "expected_evals": expected_cb_evals,
            "actual_evals": cb_res["total_evals"],
            "hit_wall_cap_early": cb_res["total_evals"] < expected_cb_evals,
            "seeds_note": f"{len(cb_seeds)} paired held-out seeds {list(cb_seeds)} (wall_budget_s=30.0/task); paired comparisons restrict strictly to overlapping seeds.",
            "wall_seconds": round(time.perf_counter() - t_cb, 4),
        }

    # Paired comparisons on untouched confirmation pool.
    mut_paired: dict[str, Any] = {
        "cyclic_vs_random_1coord": _paired_ci_flat_and_instance(mut_study["cyclic_1coord"]["by_pair"], mut_study["random_1coord"]["by_pair"], seed=1),
        "adaptive_vs_cyclic_1coord": _paired_ci_flat_and_instance(mut_study["adaptive_1coord"]["by_pair"], mut_study["cyclic_1coord"]["by_pair"], seed=2),
        "cyclic_1coord_vs_dim_scaled_1_over_d": _paired_ci_flat_and_instance(mut_study["cyclic_1coord"]["by_pair"], mut_study["dim_scaled_1_over_d"]["by_pair"], seed=3),
        "random_1coord_vs_dim_scaled_1_over_d": _paired_ci_flat_and_instance(mut_study["random_1coord"]["by_pair"], mut_study["dim_scaled_1_over_d"]["by_pair"], seed=4),
        "adaptive_1coord_vs_dim_scaled_1_over_d": _paired_ci_flat_and_instance(mut_study["adaptive_1coord"]["by_pair"], mut_study["dim_scaled_1_over_d"]["by_pair"], seed=5),
        "cyclic_1coord_vs_G0": _paired_ci_flat_and_instance(mut_study["cyclic_1coord"]["by_pair"], mut_study["G0_opt_metropolis_v1"]["by_pair"], seed=6),
        "pr1762_vs_G0": _paired_ci_flat_and_instance(mut_study["pr1762_opt03_elitist_lowrate_cos"]["by_pair"], mut_study["G0_opt_metropolis_v1"]["by_pair"], seed=7),
        "pr1786_vs_G0": _paired_ci_flat_and_instance(mut_study["pr1786_opt01_pop8_coord_decay"]["by_pair"], mut_study["G0_opt_metropolis_v1"]["by_pair"], seed=8),
        "fac_elit_off_r002_const_vs_pr1762": _paired_ci_flat_and_instance(mut_study["fac_elit_off_r002_const"]["by_pair"], mut_study["pr1762_opt03_elitist_lowrate_cos"]["by_pair"], seed=9),
        "fac_elit_off_r002_const_vs_G0": _paired_ci_flat_and_instance(mut_study["fac_elit_off_r002_const"]["by_pair"], mut_study["G0_opt_metropolis_v1"]["by_pair"], seed=10),
        "cyclic_1coord_vs_pr1762": _paired_ci_flat_and_instance(mut_study["cyclic_1coord"]["by_pair"], mut_study["pr1762_opt03_elitist_lowrate_cos"]["by_pair"], seed=11),
        "cyclic_1coord_vs_pr1786": _paired_ci_flat_and_instance(mut_study["cyclic_1coord"]["by_pair"], mut_study["pr1786_opt01_pop8_coord_decay"]["by_pair"], seed=12),
        "cyclic_1coord_vs_fac_elit_off_r002_const": _paired_ci_flat_and_instance(mut_study["cyclic_1coord"]["by_pair"], mut_study["fac_elit_off_r002_const"]["by_pair"], seed=13),
    }
    if "cubeans_pt_emc" in mut_study:
        for ref_k in ("G0_opt_metropolis_v1", "cyclic_1coord", "pr1762_opt03_elitist_lowrate_cos", "pr1786_opt01_pop8_coord_decay", "fac_elit_off_r002_const"):
            mut_paired[f"cubeans_pt_emc_vs_{ref_k}_overlap"] = _paired_ci_flat_and_instance(
                mut_study["cubeans_pt_emc"]["by_pair"], mut_study[ref_k]["by_pair"], seed=20
            )

    # 5. Residual reachability & expressiveness audit of optimisers/obean.py.
    print("[4/4] Running residual reachability & expressiveness audit of optimisers/obean.py", flush=True)
    obean_audit = run_residual_obean_audit(conf_tasks)

    # Honest overall verdict for 2x2 factorial (two-way bootstrap CI is the primary rigorous bar!).
    me_rec = factorial_conf_effects["main_effect_recursion"]
    me_sur = factorial_conf_effects["main_effect_surrogate"]
    me_int = factorial_conf_effects["interaction_rec_x_surr"]

    def _classify_effect(eff: Mapping[str, Any]) -> str:
        lo, hi = eff["ci95_two_way"]
        if lo > 0.0:
            return "positive_significant_2way"
        if hi < 0.0:
            return "negative_significant_2way"
        llo, lhi = eff["ci95_lineage"]
        if llo > 0.0:
            return "positive_lineage_only_not_2way"
        if lhi < 0.0:
            return "negative_lineage_only_not_2way"
        return "null_inconclusive"

    total_wall = time.perf_counter() - t_start
    total_inner_all = sum(v["total_inner_evals_all"] for v in compute_by_cell.values())
    total_inner_search = sum(v["total_inner_evals_search"] for v in compute_by_cell.values())
    total_mut_evals = sum(v["total_evals"] for v in mut_study.values())
    total_failed = sum(v["failed_attempts"] for v in compute_by_cell.values()) + sum(
        v["failed_evals"] for v in mut_study.values()
    )

    return {
        "schema_version": "rtz-rsi-factorial-10lineage-v1",
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_seconds_total": round(total_wall, 4),
        "suite_revision": "alpha-r4",
        "pool_integrity": pools["integrity"],
        "config": {
            "lineage_seeds": list(lineage_seeds),
            "n_lineages": len(lineage_seeds),
            "n_generations": int(n_generations),
            "outer_budget_per_gen": int(outer_budget),
            "total_outer_evals_per_cell_per_lineage": int(n_generations * outer_budget),
            "inner_budget": int(inner_budget),
            "inner_seeds": list(inner_seeds),
            "conf_seeds": list(conf_seeds),
            "cubeans_seeds": list(cb_seeds),
            "instances_per_family": int(instances_per_family),
            "confirmation_salt_sha256": _sha256_text(confirmation_salt),
            "dev_tasks": [t.task_id for t in dev_tasks],
            "val_tasks": [t.task_id for t in val_tasks],
            "conf_tasks": [t.task_id for t in conf_tasks],
            "off_cell_surrogate_control": (
                "Cells A & C run use_outer_surrogate=False AND strip surrogate.enabled on the outer execution copy "
                "(inner candidates remain unmodified); running_archive is collected identically in all 4 cells."
            ),
        },
        "g0_confirmation_baseline": _strip_eval(g0_conf),
        "factorial_confirmation_effects": factorial_conf_effects,
        "factorial_validation_effects": factorial_val_effects,
        "compute_expenditure": {
            "factorial_search_wall_seconds": round(fac_search_wall, 4),
            "factorial_confirmation_wall_seconds": round(conf_eval_wall, 4),
            "factorial_total_inner_evals_search": total_inner_search,
            "factorial_total_inner_evals_all": total_inner_all,
            "mutation_study_total_evals": total_mut_evals,
            "total_evals_grand": total_inner_all + total_mut_evals + g0_conf["total_evals"],
            "total_failed_attempts": total_failed,
            "by_cell": compute_by_cell,
        },
        "evolved_policy_discovery": discovery_summary,
        "fac_elit_off_r002_const_verification": {k: v for k, v in fac_info.items() if k != "canonical_text"},
        "single_coord_mutation_study": {
            "cubeans_meta": cubeans_meta,
            "policies": {
                "cyclic_1coord": _summarize_policy(cyclic_1c_text),
                "random_1coord": _summarize_policy(random_1c_text),
                "adaptive_1coord": _summarize_policy(adaptive_1c_text),
                "pr1762_opt03_elitist_lowrate_cos": _summarize_policy(pr1762_text),
                "pr1786_opt01_pop8_coord_decay": _summarize_policy(pr1786_text),
                "fac_elit_off_r002_const": fac_info["policy"],
                "G0_opt_metropolis_v1": _summarize_policy(gen0_text),
            },
            "results": {k: _strip_eval(v) for k, v in mut_study.items()},
            "paired_comparisons": mut_paired,
        },
        "obean_residual_audit": obean_audit,
        "verdict": {
            "main_effect_recursion": _classify_effect(me_rec),
            "main_effect_surrogate": _classify_effect(me_sur),
            "interaction_rec_x_surr": _classify_effect(me_int),
            "cubeans_genuine_executed": bool("cubeans_pt_emc" in mut_study and not cubeans_meta["is_fallback"]),
            "honest_summary": (
                f"Recursion={me_rec['mean_delta']:+.4f} (2-way CI {me_rec['ci95_two_way']}, {_classify_effect(me_rec)}); "
                f"Surrogate={me_sur['mean_delta']:+.4f} (2-way CI {me_sur['ci95_two_way']}, {_classify_effect(me_sur)}); "
                f"Interaction={me_int['mean_delta']:+.4f} (2-way CI {me_int['ci95_two_way']}, {_classify_effect(me_int)})."
            ),
        },
    }


def _render_md(report: dict[str, Any]) -> str:
    cfg = report["config"]
    eff = report["factorial_confirmation_effects"]
    veff = report["factorial_validation_effects"]
    comp = report["compute_expenditure"]
    disc = report["evolved_policy_discovery"]
    ms = report["single_coord_mutation_study"]
    aud = report["obean_residual_audit"]

    lines = [
        "# 10-Lineage 2×2 RSI Factorial + Single-Coordinate Mutation Study (`alpha-r4`)",
        "",
        f"Generated: `{report['generated_at_utc']}` | Total wall time: `{report['wall_seconds_total']}s` | "
        f"Grand total evals: `{comp['total_evals_grand']:,}` | Failed attempts: `{comp['total_failed_attempts']}`",
        "",
        "## Honest Verdict",
        "",
        f"- **Main effect of Recursion:** `{eff['main_effect_recursion']['mean_delta']:+.4f}` "
        f"(two-way 95% CI `{eff['main_effect_recursion']['ci95_two_way']}`, lineage `{eff['main_effect_recursion']['ci95_lineage']}`, instance `{eff['main_effect_recursion']['ci95_instance']}`) → **`{report['verdict']['main_effect_recursion']}`**",
        f"- **Main effect of Surrogate:** `{eff['main_effect_surrogate']['mean_delta']:+.4f}` "
        f"(two-way 95% CI `{eff['main_effect_surrogate']['ci95_two_way']}`, lineage `{eff['main_effect_surrogate']['ci95_lineage']}`, instance `{eff['main_effect_surrogate']['ci95_instance']}`) → **`{report['verdict']['main_effect_surrogate']}`**",
        f"- **Interaction (Recursion × Surrogate):** `{eff['interaction_rec_x_surr']['mean_delta']:+.4f}` "
        f"(two-way 95% CI `{eff['interaction_rec_x_surr']['ci95_two_way']}`, lineage `{eff['interaction_rec_x_surr']['ci95_lineage']}`, instance `{eff['interaction_rec_x_surr']['ci95_instance']}`) → **`{report['verdict']['interaction_rec_x_surr']}`**",
        f"- **Genuine CuBeans PT-EMC (`is_fallback=false`):** `{report['verdict']['cubeans_genuine_executed']}` "
        f"(seeds: `{ms['cubeans_meta'].get('seeds_used', [])}`)",
        "",
        "## 1. Controlled 2×2 Factorial (`10` paired lineages × `10` untouched confirmation instances)",
        "",
        f"Pool integrity: `disjoint={report['pool_integrity']['disjoint']}` "
        f"(`dev={report['pool_integrity']['dev_count']}`, `val={report['pool_integrity']['validation_count']}`, `conf={report['pool_integrity']['confirmation_count']}`). "
        f"Config: `G0->G{cfg['n_generations']}`, `outer={cfg['outer_budget_per_gen']}/gen`, `inner={cfg['inner_budget']}`, `inner_seeds={cfg['inner_seeds']}`, `conf_seeds={cfg['conf_seeds']}`.",
        "",
        "### Cell Means (`G0` confirmation baseline: " + f"`{report['g0_confirmation_baseline']['mean_nauc']:.4f}`" + ")",
        "",
        "| Cell | Outer Policy | Surrogate | Val NAUC | Conf NAUC | Search Evals | Total Evals | Wall (s) | Disc. Cost / Accept | Forced-OFF Gens |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for cname, rec_flag, sur_flag in CELL_DEFS:
        cb = comp["by_cell"][cname]
        lines.append(
            f"| `{cname}` | {'Recursive' if rec_flag else 'Fixed G0'} | {'ON' if sur_flag else 'OFF'} | "
            f"{veff['cell_means'][cname]:.4f} | {eff['cell_means'][cname]:.4f} | "
            f"{cb['total_inner_evals_search']:,} | {cb['total_inner_evals_all']:,} | "
            f"{cb['total_wall_seconds']:.2f} | {cb['discovery_cost_inner_evals_per_accept']:.1f} | "
            f"{cb['outer_surrogate_forced_off_gens']} |"
        )

    lines += [
        "",
        "### Factorial Effects & Simple Contrasts (Untouched Confirmation Pool)",
        "",
        "| Contrast | Mean Δ | 95% CI (Two-Way) | 95% CI (Lineage n=10) | 95% CI (Instance n=10) | Lin W/T/L | Inst W/T/L |",
        "|---|---:|---|---|---|---:|---:|",
    ]
    for key in (
        "main_effect_recursion",
        "main_effect_surrogate",
        "interaction_rec_x_surr",
        "B_minus_A_surr_given_fixed",
        "C_minus_A_rec_given_off",
        "D_minus_A_both_vs_neither",
        "D_minus_B_rec_given_on",
        "D_minus_C_surr_given_rec",
        "A_fixed_g0_surr_off_minus_G0",
        "B_fixed_g0_surr_on_minus_G0",
        "C_recursive_surr_off_minus_G0",
        "D_recursive_surr_on_minus_G0",
    ):
        st = eff[key]
        lines.append(
            f"| `{key}` | {st['mean_delta']:+.4f} | [{st['ci95_two_way'][0]:+.4f}, {st['ci95_two_way'][1]:+.4f}] | "
            f"[{st['ci95_lineage'][0]:+.4f}, {st['ci95_lineage'][1]:+.4f}] | "
            f"[{st['ci95_instance'][0]:+.4f}, {st['ci95_instance'][1]:+.4f}] | "
            f"{'/'.join(map(str, st['lineage_wtl']))} | {'/'.join(map(str, st['instance_wtl']))} |"
        )

    lines += [
        "",
        "### Did Evolution Independently Discover Low-Arity / 1-Coord-Like Policies?",
        "",
        f"- Total final evolved runs: `{disc['n_total_runs']}`",
        f"- `mutation.rate <= 0.05`: **`{disc['n_low_rate_le_005']}/{disc['n_total_runs']}`** (median final rate: `{disc['median_final_mutation_rate']}`)",
        f"- `coord_share >= 0.50`: **`{disc['n_high_coord_share_ge_050']}/{disc['n_total_runs']}`** (median coord share: `{disc['median_final_coord_share']}`)",
        f"- `coord_cursor == True`: **`{disc['n_coord_cursor_true']}/{disc['n_total_runs']}`**",
        f"- Both `rate <= 0.05` AND `coord_share >= 0.50`: **`{disc['n_1coord_like']}/{disc['n_total_runs']}`**",
        f"- `surrogate.enabled == True` in final policy: `{disc['n_surrogate_enabled_in_final']}/{disc['n_total_runs']}`",
        "",
        "| Cell | Lineage | Seed | Dev | Val | Conf | `rate` | `coord_w` | `coord_share` | `cursor` | `adapt` | `pop` | `sched` | `acc` | `surr` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---:|---|---|---|",
    ]
    for e in disc["runs"]:
        lines.append(
            f"| `{e['cell'][0]}` | {e['lineage_idx']} | {e['lineage_seed']} | {e['final_dev_nauc']:.3f} | "
            f"{e['final_val_mean_nauc']:.3f} | {e['final_conf_mean_nauc']:.3f} | {e['mutation_rate']:.4g} | "
            f"{e['coord_weight']:.3g} | {e['coord_share']:.2f} | {e['coord_cursor']} | {e['adaptive_step']} | "
            f"{e['population_size']} | `{e['schedule']}` | `{e['acceptance']}` | {e['surrogate_enabled']} |"
        )

    lines += [
        "",
        "## 2. Single-Coordinate Mutation Study (`budget=48`, Untouched Confirmation Pool)",
        "",
        f"Schema note for `fac_elit_off_r002_const`: `elite_count=0` accepted by `obean.parse_optimiser_source` = "
        f"`{report['fac_elit_off_r002_const_verification']['elite_count_zero_accepted']}` "
        f"(`{report['fac_elit_off_r002_const_verification']['elite_count_zero_error']}`). "
        f"Verified canonical elitism-off representation: `population_size=1, elite_count=1, rate=0.02, schedule=constant (temp=0.3)`.",
        "",
        "| Method | Seeds | Mean NAUC | 95% CI (Pair) | 95% CI (Instance) | `rastrigin` | `N03` | `bin_pack` | `cse_expr` | `A01` | Wall (s) | Overhd (s) |",
        "|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for k, v in ms["results"].items():
        pf = v["per_family_nauc"]
        lines.append(
            f"| `{k}` | {len(v['seeds'])} | {v['mean_nauc']:.4f} | "
            f"[{v['ci95_pair'][0]:.4f}, {v['ci95_pair'][1]:.4f}] | [{v['ci95_instance'][0]:.4f}, {v['ci95_instance'][1]:.4f}] | "
            f"{pf.get('rastrigin', 0.0):.3f} | {pf.get('N03', 0.0):.3f} | {pf.get('bin_packing', 0.0):.3f} | "
            f"{pf.get('cse_expr', 0.0):.3f} | {pf.get('A01', 0.0):.3f} | {v['wall_seconds']:.2f} | {v['overhead_seconds']:.2f} |"
        )

    lines += [
        "",
        "### Paired Comparisons (Mutation Study)",
        "",
        "| Comparison | Pairs | Mean Δ | 95% CI (Pair) | 95% CI (Instance) | Cohen's d | W/T/L |",
        "|---|---:|---:|---|---|---:|---:|",
    ]
    for k, st in ms["paired_comparisons"].items():
        lines.append(
            f"| `{k}` | {st['n_pairs']} | {st['mean_delta']:+.4f} | "
            f"[{st['ci95_pair'][0]:+.4f}, {st['ci95_pair'][1]:+.4f}] | "
            f"[{st['ci95_instance'][0]:+.4f}, {st['ci95_instance'][1]:+.4f}] | "
            f"{st['cohens_d_pair']:.3f} | {'/'.join(map(str, st['wtl_pair']))} |"
        )

    lines += [
        "",
        "## 3. Residual Reachability & Expressiveness Audit (`optimisers/obean.py`)",
        "",
        "| ID | Severity | Area | Finding |",
        "|---|---|---|---|",
    ]
    for f in aud["findings"]:
        lines.append(f"| `{f['id']}` | `{f['severity']}` | {f['area']} | {f['detail']} |")

    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="10-lineage 2x2 RSI factorial + single-coord mutation study.")
    parser.add_argument("--lineages", type=int, default=10)
    parser.add_argument("--generations", type=int, default=5)
    parser.add_argument("--outer-budget", type=int, default=6)
    parser.add_argument("--inner-budget", type=int, default=48)
    parser.add_argument("--instances-per-family", type=int, default=2)
    parser.add_argument("--conf-seeds", type=int, default=4)
    parser.add_argument("--cubeans-seeds", type=int, default=2)
    parser.add_argument("--salt", type=str, default=DEFAULT_CONFIRM_SALT)
    parser.add_argument("--out-json", type=Path, default=DEFAULT_OUT_JSON)
    parser.add_argument("--out-md", type=Path, default=DEFAULT_OUT_MD)
    args = parser.parse_args(argv)

    l_seeds = tuple(20261230 + i for i in range(max(1, args.lineages)))
    cf_seeds = tuple(100 + i for i in range(max(1, args.conf_seeds)))
    report = run_experiment(
        lineage_seeds=l_seeds,
        n_generations=args.generations,
        outer_budget=args.outer_budget,
        inner_budget=args.inner_budget,
        inner_seeds=(0, 1),
        conf_seeds=cf_seeds,
        cubeans_seeds_count=args.cubeans_seeds,
        instances_per_family=args.instances_per_family,
        confirmation_salt=args.salt,
    )
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    args.out_md.parent.mkdir(parents=True, exist_ok=True)
    args.out_md.write_text(_render_md(report), encoding="utf-8")

    print(f"\nWrote {args.out_json} and {args.out_md} ({report['wall_seconds_total']}s)", flush=True)
    print(json.dumps(report["verdict"], indent=2), flush=True)
    print("\nResidual obean.py audit findings:", flush=True)
    for f in report["obean_residual_audit"]["findings"]:
        print(f"  [{f['id']}/{f['severity']}] {f['area']}: {f['detail']}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
