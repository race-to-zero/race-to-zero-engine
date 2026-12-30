#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Genuine bounded recursive optimiser campaign (`G0 -> G1 -> ... -> G_N`) on `alpha-r4`.

Preserves `bench/rsi_g0_g5_experiment.py` untouched (non-recursive fixed-policy control).
Uses `optimisers.meta_evolve._meta_search_with_optimiser` so Generation `G` genuinely
executes AS the outer optimiser searching for `G+1` over the frozen `OPT-05` space,
backed by strictly disjoint, contract-validated `alpha-r4` pools (`dev`, `validation`,
and untouched `fresh_confirmation`).

Reports honestly (never manufactures milestones or suppresses mutation classes from
aggregate fitness ties):
  - Full proposal traces, parent SHA-256 chain, canonical digests, search policies,
    inner/outer evaluation counts, and selection decisions
  - Outer-optimiser ablation proving replacing `G0` with another outer spec measurably
    changes proposal behavior
  - Surrogate-guided vs unguided outer proposal check on real archive scores
  - Explicit `1-coord` and dimension-scaled `1/d` mutation controls
  - Matched-budget non-recursive fixed-`G0` outer control and random-search control
  - Classical baselines (`local_search`, `simulated_annealing`, `uniform_random`)
  - Tie-aware Spearman & prospective (out-of-sample) surrogate diagnostics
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
from typing import Any, Callable, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from optimisers import alpha_r4_suite, benchmarks as bm, evaluator, library, meta_evolve, obean

DEFAULT_OUT_JSON = REPO_ROOT / "docs" / "rsi_recursive_campaign_report.json"
DEFAULT_OUT_MD = REPO_ROOT / "docs" / "RSI_RECURSIVE_CAMPAIGN_REPORT.md"


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _summarize_policy(sbean_text: str) -> dict[str, Any]:
    prog = obean.parse_optimiser_source(sbean_text, allow_legacy_obean=True)
    s = prog.spec
    return {
        "name": prog.header.name,
        "sha256": prog.sha256,
        "parent": prog.header.parent,
        "population_size": int(s["population_size"]),
        "elite_count": int(s["elite_count"]),
        "num_islands": int(s["num_islands"]),
        "acceptance": str(s["acceptance"]["kind"]),
        "schedule": str(s["schedule"]["kind"]),
        "temp_start": float(s["schedule"]["temp_start"]),
        "temp_end": float(s["schedule"]["temp_end"]),
        "mutation_scale": float(s["mutation"]["scale"]),
        "mutation_rate": float(s["mutation"]["rate"]),
        "adaptive_step": bool(s["mutation"]["adaptive_step"]),
        "coord_cursor": bool(s["mutation"].get("coord_cursor", False)),
        "kind_weights": dict(s["mutation"]["kind_weights"]),
        "surrogate_enabled": bool(s["surrogate"]["enabled"]),
        "surrogate_blend_weight": float(s["surrogate"]["blend_weight"]),
        "recombination_enabled": bool(s["recombination"]["enabled"]),
        "novelty_weight": float(s["diversity"]["novelty_weight"]),
        "stale_steps": int(s["restart"]["stale_steps"]),
    }


def build_control_1coord_sbean(base_text: str) -> str:
    """Explicit single-coordinate (`1-coord`) mutation control derived from `base_text`."""
    prog = obean.parse_optimiser_source(base_text, allow_legacy_obean=True)
    spec = copy.deepcopy(prog.spec)
    spec["mutation"]["rate"] = 0.0
    spec["mutation"]["swap_count"] = 1
    spec["mutation"]["coord_cursor"] = True
    spec["mutation"]["kind_weights"] = {
        "gaussian": 0.0,
        "swap": 0.0,
        "scramble": 0.0,
        "coordinate": 1.0,
        "reverse_2opt": 0.0,
    }
    return obean._format_sbean_opt(
        name="ctrl_1coord_v1",
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=prog.header.spec_version,
    )


def build_control_1_over_d_sbean(base_text: str, dimension: int) -> str:
    """Explicit dimension-scaled (`1/d`) mutation control for a task of dimension `d`."""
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
    return obean._format_sbean_opt(
        name=f"ctrl_1od_d{eff_d}_v1",
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=prog.header.spec_version,
    )


def _paired_ci_stats(a: Sequence[float], b: Sequence[float], *, seed: int = 20261230) -> dict[str, Any]:
    diffs = [float(x) - float(y) for x, y in zip(a, b)]
    n = len(diffs)
    if n == 0:
        return {"n_pairs": 0, "mean_delta": 0.0, "ci95_low": 0.0, "ci95_high": 0.0, "cohens_d": 0.0, "wins": 0, "ties": 0, "losses": 0}
    mean_d = sum(diffs) / n
    rng = random.Random(seed)
    boots = sorted(sum(diffs[rng.randrange(n)] for _ in range(n)) / n for _ in range(1000))
    return {
        "n_pairs": n,
        "mean_delta": round(mean_d, 6),
        "ci95_low": round(boots[int(0.025 * (len(boots) - 1))], 6),
        "ci95_high": round(boots[int(0.975 * (len(boots) - 1))], 6),
        "cohens_d": round(meta_evolve._cohens_d_paired(diffs), 4) if n >= 2 else 0.0,
        "wins": sum(1 for d in diffs if d > 1e-9),
        "ties": sum(1 for d in diffs if abs(d) <= 1e-9),
        "losses": sum(1 for d in diffs if d < -1e-9),
    }


def _eval_factory_on_pool(
    label: str,
    factory: Callable[..., Any],
    tasks: Sequence[Any],
    seeds: Sequence[int],
    budget_evals: int,
    *,
    wall_budget_s: float = 15.0,
) -> dict[str, Any]:
    rep = evaluator.evaluate_optimiser(
        factory,
        list(tasks),
        budget_evals=budget_evals,
        wall_budget_s=wall_budget_s,
        seeds=tuple(seeds),
        optimiser_name=label,
    )
    runs = sorted(rep["runs"], key=lambda r: (r["task_id"], r["seed"]))
    scores = [float(r["nauc"]) for r in runs]
    per_fam: dict[str, float] = {k: round(float(v["mean_nauc"]), 6) for k, v in sorted(rep["per_family_results"].items())}
    return {
        "label": label,
        "n_pairs": len(runs),
        "mean_nauc": round(float(rep["aggregate"]["mean_nauc"]), 6),
        "median_nauc": round(float(rep["aggregate"].get("median_nauc", rep["aggregate"]["mean_nauc"])), 6),
        "ci95": [
            round(float(rep["multi_seed_summary"]["ci95_low"]), 6),
            round(float(rep["multi_seed_summary"]["ci95_high"]), 6),
        ],
        "mean_overhead_s": round(float(rep["aggregate"].get("mean_optimiser_overhead_s", 0.0)), 6),
        "total_evals": int(rep["aggregate"]["total_evals_consumed"]),
        "total_wall_seconds": round(float(rep["aggregate"]["total_wall_seconds"]), 4),
        "per_family_nauc": per_fam,
        "scores": scores,
        "pair_keys": [(r["task_id"], int(r["seed"])) for r in runs],
    }


def measure_outer_optimiser_behavior_diff(
    spec_a_text: str,
    spec_b_text: str,
    meta_task: Any,
    *,
    outer_budget: int,
    rng_seed: int,
    label_a: str = "outer_g0",
    label_b: str = "outer_alt",
) -> dict[str, Any]:
    """Experimentally prove replacing the outer optimiser measurably changes proposal behavior."""
    seed_pool = [obean.parse_optimiser_source(spec_a_text, allow_legacy_obean=True).canonical_text]
    res_a = meta_evolve._meta_search_with_optimiser(
        spec_a_text, seed_pool, meta_task,
        outer_budget=outer_budget, rng_seed=rng_seed, parent_id=label_a, generation_label=1,
    )
    res_b = meta_evolve._meta_search_with_optimiser(
        spec_b_text, seed_pool, meta_task,
        outer_budget=outer_budget, rng_seed=rng_seed, parent_id=label_b, generation_label=1,
    )
    shas_a = [row["candidate_sha256"] for row in res_a["trace"]]
    shas_b = [row["candidate_sha256"] for row in res_b["trace"]]
    ops_a = [row["op_kind"] for row in res_a["trace"]]
    ops_b = [row["op_kind"] for row in res_b["trace"]]
    rates_a = [row["mutation_rate"] for row in res_a["trace"] if row["mutation_rate"] is not None]
    rates_b = [row["mutation_rate"] for row in res_b["trace"] if row["mutation_rate"] is not None]
    first_div = None
    for idx, (sa, sb) in enumerate(zip(shas_a, shas_b)):
        if sa != sb:
            first_div = idx + 1
            break
    n_cmp = min(len(shas_a), len(shas_b))
    overlap = sum(1 for i in range(n_cmp) if shas_a[i] == shas_b[i])
    mean_abs_rate_diff = (
        sum(abs(a - b) for a, b in zip(rates_a, rates_b)) / max(1, min(len(rates_a), len(rates_b)))
        if rates_a and rates_b else 0.0
    )
    return {
        "label_a": label_a,
        "label_b": label_b,
        "sha_a": _sha256_text(spec_a_text)[:16],
        "sha_b": _sha256_text(spec_b_text)[:16],
        "outer_budget": int(outer_budget),
        "rng_seed": int(rng_seed),
        "proposal_sha_overlap": overlap,
        "proposal_count_compared": n_cmp,
        "first_divergence_step": first_div,
        "proposals_differ": bool(shas_a != shas_b or ops_a != ops_b),
        "op_kinds_a": ops_a,
        "op_kinds_b": ops_b,
        "mean_abs_mutation_rate_diff": round(mean_abs_rate_diff, 6),
        "dev_nauc_a": res_a["best_dev_nauc"],
        "dev_nauc_b": res_b["best_dev_nauc"],
        "dev_nauc_delta_b_minus_a": round(res_b["best_dev_nauc"] - res_a["best_dev_nauc"], 6),
        "surrogate_diag_a": res_a["opt_surrogate_diagnostics"],
        "surrogate_diag_b": res_b["opt_surrogate_diagnostics"],
    }


def verify_surrogate_changes_outer_proposals(
    outer_text: str,
    seed_pool: list[str],
    meta_task: Any,
    archive: list[tuple[list[float], float]],
    *,
    rng_seed: int,
    pool_size: int = 6,
) -> dict[str, Any]:
    """Compare surrogate-guided vs unguided outer selection fed with real archive scores."""
    unguided = meta_evolve._meta_search_with_optimiser(
        outer_text, seed_pool, meta_task,
        outer_budget=3, rng_seed=rng_seed, parent_id="surr_check_unguided", generation_label=0,
        use_outer_surrogate=False,
    )
    guided = meta_evolve._meta_search_with_optimiser(
        outer_text, seed_pool, meta_task,
        outer_budget=3, rng_seed=rng_seed, parent_id="surr_check_guided", generation_label=0,
        use_outer_surrogate=True,
        surrogate_pool_size=pool_size,
        surrogate_min_samples=min(6, max(2, len(archive))),
        surrogate_blend_weight=0.8,
        surrogate_archive=list(archive),
    )
    shas_u = [r["candidate_sha256"] for r in unguided["trace"]]
    shas_g = [r["candidate_sha256"] for r in guided["trace"]]
    n_changed = sum(1 for r in guided["trace"] if r.get("surrogate_changed_from_first"))
    return {
        "archive_size": len(archive),
        "pool_size": int(pool_size),
        "unguided_shas": shas_u,
        "guided_shas": shas_g,
        "selection_differs_from_unguided": bool(shas_u != shas_g),
        "n_changed_from_first_in_pool": n_changed,
        "guided_surrogate_diag": guided["opt_surrogate_diagnostics"],
        "unguided_dev_nauc": unguided["best_dev_nauc"],
        "guided_dev_nauc": guided["best_dev_nauc"],
    }


def _strip_eval(d: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in d.items() if k not in ("scores", "pair_keys")}


def run_campaign(
    *,
    n_generations: int,
    outer_budget: int,
    inner_budget: int,
    inner_seeds: tuple[int, ...],
    conf_seeds: tuple[int, ...],
    instances_per_family: int,
    rng_seed: int,
    confirmation_salt: str,
    use_outer_surrogate: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    # 1. Build & validate strictly disjoint, difficulty-matched alpha-r4 pools BEFORE execution.
    pools = alpha_r4_suite.build_alpha_r4_pools(
        "OPT-05",
        seed=rng_seed,
        instances_per_family=instances_per_family,
        confirmation_salt=confirmation_salt,
    )
    dev_inner = pools["dev"]
    val_inner = pools["validation"]
    conf_inner = pools["fresh_confirmation"]

    total_outer_ctrl = n_generations * outer_budget
    max_nested = max(
        4000,
        total_outer_ctrl * inner_budget * len(dev_inner) * len(inner_seeds) * 4,
    )
    meta_task = bm.make_meta_optimiser_task(
        dev_inner,
        budget_evals=inner_budget,
        seed=rng_seed,
        split="dev",
        inner_seeds=inner_seeds,
        max_nested_evals=max_nested,
    )

    gen0_text = obean.parse_optimiser_source(
        obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], allow_legacy_obean=False
    ).canonical_text
    alt_outer_text = obean.parse_optimiser_source(
        obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_surrogate_qd_v1"], allow_legacy_obean=False
    ).canonical_text

    # 2. Prove experimentally that replacing outer optimiser G0 changes proposal behavior.
    ablation_budget = min(outer_budget, 4)
    outer_ablation = measure_outer_optimiser_behavior_diff(
        gen0_text,
        alt_outer_text,
        meta_task,
        outer_budget=ablation_budget,
        rng_seed=rng_seed + 500,
        label_a="G0_opt_metropolis_v1",
        label_b="ALT_opt_surrogate_qd_v1",
    )

    # 3. Genuine bounded recursion: G_{g-1} operates AS the outer optimiser searching for G_g.
    cur_text = gen0_text
    cur_sha = _sha256_text(gen0_text)
    cur_parent_id = "G0"
    seed_pool = [gen0_text]
    running_archive: list[tuple[list[float], float]] = []

    gen0_val = _eval_factory_on_pool(
        "G0_val", lambda sp, *, seed=0, _t=gen0_text: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
        val_inner, inner_seeds, inner_budget,
    )
    cur_best_dev = None
    generations: list[dict[str, Any]] = [{
        "generation": 0,
        "label": "G0",
        "canonical_sha256": cur_sha,
        "parent_sha256": None,
        "discovered_by": "bootstrap_incumbent",
        "search_policy": _summarize_policy(gen0_text),
        "selection_decision": "bootstrap_seed",
        "val_mean_nauc": gen0_val["mean_nauc"],
        "outer_evals_used": 0,
        "inner_evals_used": 0,
        "proposal_trace": [],
        "opt_surrogate_diagnostics": None,
        "aggregate_tie_counts": {},
        "behavioral_neutral_counts": {},
    }]
    gen_texts: dict[str, str] = {"G0": gen0_text}
    total_rec_outer = 0
    total_rec_inner = 0

    for g in range(1, n_generations + 1):
        tg = time.perf_counter()
        search = meta_evolve._meta_search_with_optimiser(
            cur_text,
            seed_pool,
            meta_task,
            outer_budget=outer_budget,
            rng_seed=rng_seed + g,
            parent_id=cur_parent_id,
            generation_label=g,
            wall_budget_s=120.0,
            use_outer_surrogate=use_outer_surrogate,
            surrogate_pool_size=6,
            surrogate_min_samples=6,
            surrogate_blend_weight=0.7,
            surrogate_archive=running_archive,
        )
        running_archive = list(search.get("outer_archive") or running_archive)
        cand_text = obean.parse_optimiser_source(search["best_text"], allow_legacy_obean=False).canonical_text
        cand_sha = _sha256_text(cand_text)
        cand_dev = float(search["best_dev_nauc"])
        accepted = cur_best_dev is None or cand_dev > cur_best_dev
        decision = "accepted_new_best" if accepted else "retained_parent_on_dev_tie_or_regression"
        if accepted:
            next_text = cand_text
            next_sha = cand_sha
            cur_best_dev = cand_dev
        else:
            next_text = cur_text
            next_sha = cur_sha

        g_label = f"G{g}"
        g_val = _eval_factory_on_pool(
            f"{g_label}_val",
            lambda sp, *, seed=0, _t=next_text: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
            val_inner, inner_seeds, inner_budget,
        )
        generations.append({
            "generation": g,
            "label": g_label,
            "canonical_sha256": next_sha,
            "candidate_sha256": cand_sha,
            "parent_sha256": cur_sha,
            "discovered_by": f"{cur_parent_id}_outer_searching_OPT-05",
            "search_policy": _summarize_policy(cur_text),
            "candidate_policy": _summarize_policy(next_text),
            "selection_decision": decision,
            "candidate_dev_nauc": round(cand_dev, 6),
            "val_mean_nauc": g_val["mean_nauc"],
            "outer_evals_used": int(search["outer_evals_used"]),
            "inner_evals_used": int(search["inner_evals_used"]),
            "wall_seconds": round(time.perf_counter() - tg, 4),
            "proposal_trace": search["trace"],
            "opt_surrogate_diagnostics": search["opt_surrogate_diagnostics"],
            "aggregate_tie_counts": search["aggregate_tie_counts"],
            "behavioral_neutral_counts": search["behavioral_neutral_counts"],
        })
        gen_texts[g_label] = next_text
        if next_text not in seed_pool:
            seed_pool.append(next_text)
        cur_text = next_text
        cur_sha = next_sha
        cur_parent_id = g_label
        total_rec_outer += int(search["outer_evals_used"])
        total_rec_inner += int(search["inner_evals_used"])

    # 4. Verify surrogate-guided vs unguided proposal selection on real collected archive.
    surrogate_check = verify_surrogate_changes_outer_proposals(
        gen0_text,
        seed_pool,
        meta_task,
        running_archive,
        rng_seed=rng_seed + 900,
    )

    # 5. Matched-budget non-recursive controls: fixed G0 outer & pure random search.
    fixed_g0_ctrl = meta_evolve._meta_search_with_optimiser(
        gen0_text, [gen0_text], meta_task,
        outer_budget=total_outer_ctrl, rng_seed=rng_seed + 100,
        parent_id="ctrl_fixed_g0_outer", generation_label=n_generations, wall_budget_s=180.0,
    )
    rand_ctrl = meta_evolve._random_meta_search(
        gen0_text, meta_task,
        outer_budget=total_outer_ctrl, rng_seed=rng_seed + 200, wall_budget_s=180.0,
    )

    # 6. Explicit 1-coord and dimension-scaled (1/d) mutation controls.
    ctrl_1coord_text = build_control_1coord_sbean(gen0_text)

    def _ctrl_1od_factory(sp: Any, *, seed: int = 0) -> obean.SbeanOptimiser:
        c_text = build_control_1_over_d_sbean(gen0_text, sp.dimension)
        return obean.SbeanOptimiser(c_text, sp, seed=seed, budget_evals=inner_budget)

    # 7. Untouched final confirmation evaluation (ONE shot on strictly disjoint confirmation pool!).
    evals: dict[str, dict[str, Any]] = {}
    evals["G0_fixed_metropolis"] = _eval_factory_on_pool(
        "G0_fixed_metropolis", lambda sp, *, seed=0: obean.SbeanOptimiser(gen0_text, sp, seed=seed, budget_evals=inner_budget),
        conf_inner, conf_seeds, inner_budget,
    )
    final_label = f"G{n_generations}"
    evals[f"{final_label}_recursive"] = _eval_factory_on_pool(
        f"{final_label}_recursive", lambda sp, *, seed=0: obean.SbeanOptimiser(cur_text, sp, seed=seed, budget_evals=inner_budget),
        conf_inner, conf_seeds, inner_budget,
    )
    evals["equal_budget_fixed_g0_outer"] = _eval_factory_on_pool(
        "equal_budget_fixed_g0_outer", lambda sp, *, seed=0, _t=fixed_g0_ctrl["best_text"]: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
        conf_inner, conf_seeds, inner_budget,
    )
    evals["equal_budget_random_search"] = _eval_factory_on_pool(
        "equal_budget_random_search", lambda sp, *, seed=0, _t=rand_ctrl["best_text"]: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=inner_budget),
        conf_inner, conf_seeds, inner_budget,
    )
    evals["control_1coord"] = _eval_factory_on_pool(
        "control_1coord", lambda sp, *, seed=0: obean.SbeanOptimiser(ctrl_1coord_text, sp, seed=seed, budget_evals=inner_budget),
        conf_inner, conf_seeds, inner_budget,
    )
    evals["control_1_over_d"] = _eval_factory_on_pool(
        "control_1_over_d", _ctrl_1od_factory, conf_inner, conf_seeds, inner_budget,
    )
    for bname in ("local_search", "simulated_annealing", "uniform_random"):
        evals[bname] = _eval_factory_on_pool(
            bname, lambda sp, *, seed=0, _n=bname: library.get_optimiser(_n, sp, seed=seed),
            conf_inner, conf_seeds, inner_budget,
        )

    final_ev = evals[f"{final_label}_recursive"]
    paired: dict[str, Any] = {}
    for k, ev in evals.items():
        if k == f"{final_label}_recursive":
            continue
        assert final_ev["pair_keys"] == ev["pair_keys"], f"Pair key mismatch for {k}"
        paired[f"{final_label}_vs_{k}"] = _paired_ci_stats(final_ev["scores"], ev["scores"])

    # Honest verdict.
    vs_g0 = paired[f"{final_label}_vs_G0_fixed_metropolis"]
    vs_fg0 = paired[f"{final_label}_vs_equal_budget_fixed_g0_outer"]
    vs_rnd = paired[f"{final_label}_vs_equal_budget_random_search"]
    if vs_g0["ci95_low"] > 0.0 and vs_fg0["ci95_low"] > 0.0 and vs_rnd["ci95_low"] > 0.0:
        verdict = "positive"
    elif vs_g0["ci95_high"] < 0.0 and vs_fg0["ci95_high"] < 0.0:
        verdict = "negative"
    else:
        verdict = "inconclusive"

    return {
        "schema_version": "rtz-rsi-recursive-campaign-v1",
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "suite_revision": "alpha-r4",
        "pool_integrity": pools["integrity"],
        "config": {
            "n_generations": int(n_generations),
            "outer_budget_per_gen": int(outer_budget),
            "total_outer_budget_ctrl": int(total_outer_ctrl),
            "inner_budget": int(inner_budget),
            "inner_seeds": list(inner_seeds),
            "conf_seeds": list(conf_seeds),
            "instances_per_family": int(instances_per_family),
            "rng_seed": int(rng_seed),
            "confirmation_salt_sha256": _sha256_text(confirmation_salt),
            "use_outer_surrogate": bool(use_outer_surrogate),
            "preserves_fixed_policy_control": "bench/rsi_g0_g5_experiment.py",
        },
        "outer_optimiser_ablation": outer_ablation,
        "surrogate_selection_check": surrogate_check,
        "generations": generations,
        "untouched_confirmation_results": {k: _strip_eval(v) for k, v in evals.items()},
        "paired_comparisons": paired,
        "compute_expenditure": {
            "recursive_outer_evals": total_rec_outer,
            "recursive_inner_evals": total_rec_inner,
            "fixed_g0_outer_evals": int(fixed_g0_ctrl["outer_evals_used"]),
            "fixed_g0_inner_evals": int(fixed_g0_ctrl["inner_evals_used"]),
            "random_outer_evals": int(rand_ctrl["outer_evals_used"]),
            "random_inner_evals": int(rand_ctrl["inner_evals_used"]),
        },
        "verdict": verdict,
        "wall_seconds_total": round(time.perf_counter() - t0, 4),
    }


def _render_md(report: dict[str, Any]) -> str:
    lines = [
        "# Bounded Recursive Optimiser Campaign (`alpha-r4`, `G0 -> G" + str(report["config"]["n_generations"]) + "`)",
        "",
        f"Generated: `{report['generated_at_utc']}` | Wall time: `{report['wall_seconds_total']}s` | Verdict: **`{report['verdict']}`**",
        "",
        "## Outer-Optimiser Ablation (does replacing `G0` change proposals?)",
        "",
        f"- `proposals_differ`: **`{report['outer_optimiser_ablation']['proposals_differ']}`** "
        f"(first divergence step: `{report['outer_optimiser_ablation']['first_divergence_step']}`, "
        f"overlap: `{report['outer_optimiser_ablation']['proposal_sha_overlap']}/{report['outer_optimiser_ablation']['proposal_count_compared']}`)",
        f"- `mean_abs_mutation_rate_diff`: `{report['outer_optimiser_ablation']['mean_abs_mutation_rate_diff']}`",
        "",
        "## Surrogate-Guided vs Unguided Outer Selection Check",
        "",
        f"- `archive_size`: `{report['surrogate_selection_check']['archive_size']}` | "
        f"`selection_differs_from_unguided`: **`{report['surrogate_selection_check']['selection_differs_from_unguided']}`** | "
        f"`changed_from_first`: `{report['surrogate_selection_check']['n_changed_from_first_in_pool']}`",
        "",
        "## Untouched Confirmation Results (`alpha-r4` matched dims)",
        "",
        "| Method | Mean NAUC | 95% CI | Overhead (s) | Evals |",
        "|---|---:|---|---:|---:|",
    ]
    for k, v in report["untouched_confirmation_results"].items():
        lines.append(f"| `{k}` | {v['mean_nauc']:.4f} | [{v['ci95'][0]:.4f}, {v['ci95'][1]:.4f}] | {v['mean_overhead_s']:.4f} | {v['total_evals']} |")
    lines += [
        "",
        "## Paired Deltas",
        "",
        "| Comparison | Mean Δ | 95% CI | Cohen's d | W/T/L |",
        "|---|---:|---|---:|---|",
    ]
    for k, st in report["paired_comparisons"].items():
        lines.append(f"| `{k}` | {st['mean_delta']:+.4f} | [{st['ci95_low']:+.4f}, {st['ci95_high']:+.4f}] | {st['cohens_d']:.3f} | {st['wins']}/{st['ties']}/{st['losses']} |")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Genuine bounded recursive optimiser campaign on alpha-r4.")
    parser.add_argument("--smoke", action="store_true", help="Fast end-to-end smoke verification (< 45s).")
    parser.add_argument("--generations", type=int, default=5)
    parser.add_argument("--outer-budget", type=int, default=6)
    parser.add_argument("--inner-budget", type=int, default=48)
    parser.add_argument("--instances-per-family", type=int, default=2)
    parser.add_argument("--conf-seeds", type=int, default=6)
    parser.add_argument("--seed", type=int, default=20261230)
    parser.add_argument("--salt", type=str, default="rsi-alpha-r4-recursive-confirm-2026-12-30")
    parser.add_argument("--no-outer-surrogate", action="store_true")
    parser.add_argument("--out-json", type=Path, default=None)
    parser.add_argument("--out-md", type=Path, default=None)
    args = parser.parse_args(argv)

    if args.smoke:
        n_gen = 2
        outer_b = 4
        inner_b = 16
        inst = 1
        in_seeds = (0,)
        cf_seeds = (100, 101)
    else:
        n_gen = args.generations
        outer_b = args.outer_budget
        inner_b = args.inner_budget
        inst = args.instances_per_family
        in_seeds = (0, 1)
        cf_seeds = tuple(100 + i for i in range(max(1, args.conf_seeds)))

    report = run_campaign(
        n_generations=n_gen,
        outer_budget=outer_b,
        inner_budget=inner_b,
        inner_seeds=in_seeds,
        conf_seeds=cf_seeds,
        instances_per_family=inst,
        rng_seed=args.seed,
        confirmation_salt=args.salt,
        use_outer_surrogate=not args.no_outer_surrogate,
    )

    out_json = args.out_json
    out_md = args.out_md
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if out_md is not None:
        out_md.parent.mkdir(parents=True, exist_ok=True)
        out_md.write_text(_render_md(report), encoding="utf-8")

    summary = {
        "verdict": report["verdict"],
        "wall_seconds_total": report["wall_seconds_total"],
        "pool_disjoint": report["pool_integrity"]["disjoint"],
        "outer_proposals_differ": report["outer_optimiser_ablation"]["proposals_differ"],
        "outer_first_divergence_step": report["outer_optimiser_ablation"]["first_divergence_step"],
        "surrogate_selection_differs": report["surrogate_selection_check"]["selection_differs_from_unguided"],
        "confirmation_scores": {k: v["mean_nauc"] for k, v in report["untouched_confirmation_results"].items()},
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
