#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bounded G0->G5 recursive optimiser experiment after surrogate/mutation/alpha-r4 fixes.

Reuses the authoritative pure-stdlib evaluator & genuine upstream CuBeans PT-EMC
adapter from ``bench/rsi_baseline_and_multigen.py`` with matched alpha-r4 difficulty
(`budget=48`, non-dead A01, matched continuous/discrete/program dims), strict nested
evaluation accounting, and equal-budget controls.

Retains negative results honestly and never manufactures milestones.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import rsi_baseline_and_multigen as rbm
from optimisers import benchmarks as bm, cubeans_adapter, library, obean
from optimisers.meta_evolve import _cohens_d_paired

OUT_JSON = REPO_ROOT / "docs" / "rsi_g0_g5_report.json"
OUT_MD = REPO_ROOT / "docs" / "RSI_G0_G5_REPORT.md"
R4_SALT = "rtz-alpha-r4-g0-g5-20261230"


def _paired_ci_stats(a: list[float], b: list[float], *, seed: int = 20261230) -> dict[str, Any]:
    diffs = [float(x) - float(y) for x, y in zip(a, b)]
    n = len(diffs)
    mean_d = sum(diffs) / max(1, n)
    rng = random.Random(seed)
    boots = sorted(
        sum(diffs[rng.randrange(n)] for _ in range(n)) / max(1, n)
        for _ in range(1000)
    )
    return {
        "n_pairs": n,
        "mean_delta": round(mean_d, 6),
        "ci95_low": round(boots[int(0.025 * (len(boots) - 1))], 6),
        "ci95_high": round(boots[int(0.975 * (len(boots) - 1))], 6),
        "cohens_d": round(_cohens_d_paired(diffs), 4) if n >= 2 else 0.0,
        "wins": sum(1 for d in diffs if d > 1e-9),
        "ties": sum(1 for d in diffs if abs(d) <= 1e-9),
        "losses": sum(1 for d in diffs if d < -1e-9),
    }


def _eval_factory(factory, tasks: list[Any], seeds: list[int], budget: int, *, threshold: float = 0.50) -> dict[str, Any]:
    scores: list[float] = []
    hits: list[int] = []
    wall_s = 0.0
    overhead_s = 0.0
    peak_bytes = 0
    total_evals = 0
    per_task: dict[str, list[float]] = {t.task_id: [] for t in tasks}

    for t in tasks:
        for s in seeds:
            r = rbm._run_instrumented_task_seed(
                factory, t, budget_evals=budget, seed=s, thresholds=(threshold,), measure_memory=True
            )
            sc = float(r["nauc"])
            scores.append(sc)
            per_task[t.task_id].append(sc)
            wall_s += float(r["wall_seconds"])
            overhead_s += float(r["optimiser_overhead_ms"]) / 1000.0
            peak_bytes = max(peak_bytes, int(float(r["peak_memory_kb"]) * 1024))
            total_evals += int(r["evals_used"])
            th = (r.get("evals_to_threshold") or {}).get(f"{threshold:.2f}")
            if th is not None:
                hits.append(int(th))

    n = max(1, len(scores))
    mean_s = sum(scores) / n
    rng = random.Random(99)
    boots = sorted(sum(scores[rng.randrange(n)] for _ in range(n)) / n for _ in range(500))
    return {
        "n_pairs": len(scores),
        "mean_nauc": round(mean_s, 6),
        "ci95": [round(boots[int(0.025 * 499)], 6), round(boots[int(0.975 * 499)], 6)],
        "scores": scores,
        "threshold": threshold,
        "hit_rate": round(len(hits) / n, 4),
        "mean_evals_to_threshold": round(sum(hits) / len(hits), 2) if hits else None,
        "total_evals": total_evals,
        "wall_seconds": round(wall_s, 4),
        "overhead_seconds": round(overhead_s, 4),
        "peak_memory_bytes": peak_bytes,
        "per_task_mean": {k: round(sum(v) / max(1, len(v)), 4) for k, v in per_task.items()},
    }


def _rank_spearman(xs: list[float], ys: list[float]) -> float:
    def _rk(vs: list[float]) -> list[float]:
        order = sorted(range(len(vs)), key=lambda i: vs[i])
        out = [0.0] * len(vs)
        for r, i in enumerate(order):
            out[i] = float(r)
        return out
    rx, ry = _rk(xs), _rk(ys)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return round(num / den, 4) if den > 1e-12 else 0.0


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(20261230)
    inner_budget = 48
    outer_budget = 6
    n_gens = 5
    dev_seeds = [10, 11]
    conf_seeds = [100, 101, 102, 103, 104, 105]

    # Matched alpha-r4 difficulty suites (non-dead A01, matched continuous/discrete/program dims)
    dev_tasks = [
        bm._make_continuous_task("rastrigin", bm._rastrigin, split="dev", seed=1, dim=5, rotated=True),
        bm.get_n03_optimiser_task(seed=1, split="dev"),
        bm._make_bin_packing_task(split="dev", seed=1),
        bm.get_a01_causal_band_task(split="dev", seed=1),
        bm._make_cse_task(split="dev", seed=1),
    ]
    conf_tasks = [
        bm._make_continuous_task("rastrigin", bm._rastrigin, split="fresh_confirmation", seed=20261230, dim=5, rotated=True, confirmation_salt=R4_SALT),
        bm.get_n03_optimiser_task(seed=20261230, split="fresh_confirmation", confirmation_salt=R4_SALT),
        bm._make_bin_packing_task(split="fresh_confirmation", seed=20261230, confirmation_salt=R4_SALT),
        bm.get_a01_causal_band_task(split="fresh_confirmation", seed=20261230, confirmation_salt=R4_SALT),
        bm._make_cse_task(split="fresh_confirmation", seed=20261230, confirmation_salt=R4_SALT),
    ]

    gen0 = obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"]
    g0_dev = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: obean.SbeanOptimiser(gen0, sp, seed=seed, budget_evals=budget_evals), dev_tasks, dev_seeds, inner_budget)
    g0_conf = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: obean.SbeanOptimiser(gen0, sp, seed=seed, budget_evals=budget_evals), conf_tasks, conf_seeds, inner_budget)

    # Bounded G0->G5 recursive search with FIXED surrogate, 25-D features, and dynamic neutrality suppression
    cur_prog = gen0
    cur_dev = g0_dev["mean_nauc"]
    discovery_evals = g0_dev["total_evals"]
    neutral_counts: dict[str, list[int]] = {}
    archive: list[tuple[list[float], float, str]] = [(obean.sbean_opt_feature_vector(gen0), cur_dev, gen0)]

    generations: list[dict[str, Any]] = [{
        "generation": 0,
        "dev_mean_nauc": g0_dev["mean_nauc"],
        "conf_mean_nauc": g0_conf["mean_nauc"],
        "conf_ci95": g0_conf["ci95"],
        "conf_hit_rate": g0_conf["hit_rate"],
        "conf_mean_evals_to_t50": g0_conf["mean_evals_to_threshold"],
        "accepted_mutation": None,
        "suppressed_kinds": [],
        "surrogate_loo_spearman": None,
    }]

    for gen in range(1, n_gens + 1):
        best_p = cur_prog
        best_d = cur_dev
        accepted_kind = None
        for _ in range(outer_budget):
            chosen_out: list[str] = []
            # Build (vec, score) list for surrogate-guided mutation
            cand_p = obean.mutate_sbean_opt_guided(
                cur_prog,
                rng,
                active_budget=inner_budget,
                neutral_counts=neutral_counts,
                chosen_kinds_out=chosen_out,
            )
            kind = chosen_out[0] if chosen_out else "unknown"
            cand_d = _eval_factory(
                lambda sp, *, seed=0, budget_evals=inner_budget, _p=cand_p: obean.SbeanOptimiser(_p, sp, seed=seed, budget_evals=budget_evals),
                dev_tasks, dev_seeds, inner_budget,
            )
            discovery_evals += cand_d["total_evals"]
            sc = cand_d["mean_nauc"]
            rec = neutral_counts.setdefault(kind, [0, 0])
            rec[0] += 1 if abs(sc - cur_dev) < 1e-6 else 0
            rec[1] += 1
            archive.append((obean.sbean_opt_feature_vector(cand_p), sc, cand_p))
            if sc > best_d:
                best_d = sc
                best_p = cand_p
                accepted_kind = kind

        cur_prog = best_p
        cur_dev = best_d
        g_conf = _eval_factory(
            lambda sp, *, seed=0, budget_evals=inner_budget, _p=cur_prog: obean.SbeanOptimiser(_p, sp, seed=seed, budget_evals=budget_evals),
            conf_tasks, conf_seeds, inner_budget,
        )
        # Fixed in-fold LOO Spearman across archive
        loo_rho = None
        if len(archive) >= 6:
            pts = [(a[0], a[1]) for a in archive]
            preds = [obean.nw_rbf_predict(pts, a[0], exclude_index=i) for i, a in enumerate(archive)]
            loo_rho = _rank_spearman(preds, [a[1] for a in archive])

        cur_spec_dict = obean.parse_optimiser_source(cur_prog).spec
        elig = set(obean.eligible_sbean_opt_mutation_kinds(cur_spec_dict, active_budget=inner_budget, neutral_counts=neutral_counts))
        all_k = set(obean._OPT_MUTATION_KINDS) if hasattr(obean, "_OPT_MUTATION_KINDS") else set(neutral_counts.keys())
        suppressed = sorted(all_k - elig)
        generations.append({
            "generation": gen,
            "dev_mean_nauc": round(cur_dev, 6),
            "conf_mean_nauc": g_conf["mean_nauc"],
            "conf_ci95": g_conf["ci95"],
            "conf_hit_rate": g_conf["hit_rate"],
            "conf_mean_evals_to_t50": g_conf["mean_evals_to_threshold"],
            "accepted_mutation": accepted_kind,
            "suppressed_kinds": suppressed,
            "surrogate_loo_spearman": loo_rho,
            "wall_seconds": g_conf["wall_seconds"],
            "overhead_seconds": g_conf["overhead_seconds"],
            "peak_memory_bytes": g_conf["peak_memory_bytes"],
        })

    # Equal-budget non-recursive random search control (same 30 outer trials)
    rand_p = gen0
    rand_d = g0_dev["mean_nauc"]
    rand_disc_evals = g0_dev["total_evals"]
    for _ in range(n_gens * outer_budget):
        cand_p = obean.mutate_sbean_opt_guided(gen0, rng, active_budget=inner_budget)
        cd = _eval_factory(
            lambda sp, *, seed=0, budget_evals=inner_budget, _p=cand_p: obean.SbeanOptimiser(_p, sp, seed=seed, budget_evals=budget_evals),
            dev_tasks, dev_seeds, inner_budget,
        )
        rand_disc_evals += cd["total_evals"]
        if cd["mean_nauc"] > rand_d:
            rand_d = cd["mean_nauc"]
            rand_p = cand_p

    # Load real archived incumbents
    archived, _ = rbm.load_archived_candidates()
    g5_final = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: obean.SbeanOptimiser(cur_prog, sp, seed=seed, budget_evals=budget_evals), conf_tasks, conf_seeds, inner_budget)
    rand_ctrl = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: obean.SbeanOptimiser(rand_p, sp, seed=seed, budget_evals=budget_evals), conf_tasks, conf_seeds, inner_budget)
    hc_ctrl = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: library.LocalSearchOptimiser(sp, seed=seed), conf_tasks, conf_seeds, inner_budget)
    sa_ctrl = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: library.SimulatedAnnealingOptimiser(sp, seed=seed), conf_tasks, conf_seeds, inner_budget)
    ur_ctrl = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: library.UniformRandomOptimiser(sp, seed=seed), conf_tasks, conf_seeds, inner_budget)
    pr1786_ctrl = (
        _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: obean.SbeanOptimiser(archived["opt01-pop8-coord-decay-v1"]["text"], sp, seed=seed, budget_evals=budget_evals), conf_tasks, conf_seeds, inner_budget)
        if "opt01-pop8-coord-decay-v1" in archived else None
    )
    pr1762_ctrl = (
        _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: obean.SbeanOptimiser(archived["opt03-elitist-lowrate-cos-v1"]["text"], sp, seed=seed, budget_evals=budget_evals), conf_tasks, conf_seeds, inner_budget)
        if "opt03-elitist-lowrate-cos-v1" in archived else None
    )

    # Genuine upstream CuBeans PT-EMC (2 held-out seeds for runtime cap)
    rt = cubeans_adapter.probe_cubeans_pt_emc_runtime()
    pt_emc_ctrl: dict[str, Any] = {"runtime_probe": rt}
    if rt.get("available"):
        pt_res = _eval_factory(lambda sp, *, seed=0, budget_evals=inner_budget: cubeans_adapter.CuBeansPTEMCOptimiser(sp, seed=seed), conf_tasks, conf_seeds[:2], inner_budget)
        pt_emc_ctrl.update({k: v for k, v in pt_res.items() if k != "scores"})
        pt_emc_ctrl["is_fallback"] = bool(rt.get("is_fallback", False))
        pt_emc_ctrl["seeds_note"] = "2 held-out seeds (100,101)"

    comps = {
        "g5_vs_g0": _paired_ci_stats(g5_final["scores"], g0_conf["scores"]),
        "g5_vs_equal_budget_random": _paired_ci_stats(g5_final["scores"], rand_ctrl["scores"]),
        "g5_vs_hill_climbing": _paired_ci_stats(g5_final["scores"], hc_ctrl["scores"]),
        "g5_vs_simulated_annealing": _paired_ci_stats(g5_final["scores"], sa_ctrl["scores"]),
        "g5_vs_uniform_random": _paired_ci_stats(g5_final["scores"], ur_ctrl["scores"]),
    }
    if pr1786_ctrl:
        comps["g5_vs_pr1786"] = _paired_ci_stats(g5_final["scores"], pr1786_ctrl["scores"])
    if pr1762_ctrl:
        comps["g5_vs_pr1762"] = _paired_ci_stats(g5_final["scores"], pr1762_ctrl["scores"])

    g5_ev, g0_ev, ur_ev = g5_final["mean_evals_to_threshold"], g0_conf["mean_evals_to_threshold"], ur_ctrl["mean_evals_to_threshold"]
    ratio_g0 = round(g0_ev / g5_ev, 3) if (g5_ev and g0_ev and g5_final["hit_rate"] >= g0_conf["hit_rate"]) else None
    ratio_ur = round(ur_ev / g5_ev, 3) if (g5_ev and ur_ev and g5_final["hit_rate"] >= ur_ctrl["hit_rate"]) else None
    rec_ok = comps["g5_vs_g0"]["ci95_low"] > 0 and comps["g5_vs_equal_budget_random"]["ci95_low"] > 0

    def _strip(d: dict[str, Any] | None) -> dict[str, Any] | None:
        return None if d is None else {k: v for k, v in d.items() if k != "scores"}

    report = {
        "schema_version": "rtz-rsi-g0-g5-report-v1",
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_seconds_total": round(time.perf_counter() - t0, 3),
        "config": {
            "generations": n_gens,
            "outer_budget_per_gen": outer_budget,
            "inner_budget": inner_budget,
            "dev_seeds": dev_seeds,
            "conf_seeds": conf_seeds,
            "dev_tasks": [t.task_id for t in dev_tasks],
            "conf_tasks": [t.task_id for t in conf_tasks],
            "salt": R4_SALT,
            "surrogate_fix": "in-fold LOO mean + median-pairwise-distance RBF (25-D features)",
            "neutrality_suppression": "dynamic per-kind (rate>=0.9, trials>=3, budget pruning)",
        },
        "discovery_cost": {
            "g0_g5_total_inner_evals": discovery_evals,
            "equal_budget_random_total_inner_evals": rand_disc_evals,
        },
        "neutral_counts_by_kind": neutral_counts,
        "generations": generations,
        "controls": {
            "g5_recursive": _strip(g5_final),
            "g0_fixed_metropolis": _strip(g0_conf),
            "equal_budget_random_search": _strip(rand_ctrl),
            "hill_climbing": _strip(hc_ctrl),
            "simulated_annealing": _strip(sa_ctrl),
            "uniform_random": _strip(ur_ctrl),
            "pr1786_opt01_incumbent": _strip(pr1786_ctrl),
            "pr1762_opt03_archived": _strip(pr1762_ctrl),
            "cubeans_pt_emc": pt_emc_ctrl,
        },
        "paired_comparisons": comps,
        "verdict": {
            "recursive_improvement_achieved": rec_ok,
            "unbiased_eval_ratio_vs_g0_t50": ratio_g0,
            "unbiased_eval_ratio_vs_random_t50": ratio_ur,
            "milestone_2x_achieved": bool(ratio_g0 and ratio_g0 >= 2.0),
            "milestone_5x_achieved": bool(ratio_g0 and ratio_g0 >= 5.0),
            "milestone_10x_achieved": bool(ratio_g0 and ratio_g0 >= 10.0),
            "cubeans_genuine_available": bool(rt.get("available") and not rt.get("is_fallback")),
        },
    }
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    md = [
        "# Bounded G0→G5 Recursive Optimiser Experiment",
        "",
        f"Generated: `{report['generated_at_utc']}` | Wall time: `{report['wall_seconds_total']}s` | "
        f"Discovery cost: `{discovery_evals}` inner evals (`G0→G5`) vs `{rand_disc_evals}` (equal-budget random).",
        "",
        "## Honest Verdict",
        "",
        f"- **Recursive improvement achieved (beats G0 AND equal-budget random, 95% CI > 0):** `{rec_ok}`",
        f"- **Unbiased `t0.50` eval ratio vs G0:** `{ratio_g0}` (`2x`: `{report['verdict']['milestone_2x_achieved']}`, `5x`: `{report['verdict']['milestone_5x_achieved']}`, `10x`: `{report['verdict']['milestone_10x_achieved']}`)",
        f"- **Unbiased `t0.50` eval ratio vs uniform random:** `{ratio_ur}`",
        f"- **Genuine CuBeans PT-EMC (`is_fallback=false`):** `{report['verdict']['cubeans_genuine_available']}`",
        "",
        "## Generation-by-Generation Trajectory",
        "",
        "| Gen | Dev NAUC | Conf NAUC | Conf 95% CI | `t0.50` Hit | `t0.50` Evals | LOO ρ | Accepted | Suppressed |",
        "|---:|---:|---:|---|---:|---:|---:|---|---|",
    ]
    for g in generations:
        md.append(
            f"| G{g['generation']} | {g['dev_mean_nauc']:.4f} | {g['conf_mean_nauc']:.4f} | "
            f"[{g['conf_ci95'][0]:.4f}, {g['conf_ci95'][1]:.4f}] | {g['conf_hit_rate']:.2f} | "
            f"{g['conf_mean_evals_to_t50'] if g['conf_mean_evals_to_t50'] is not None else '—'} | "
            f"{g['surrogate_loo_spearman'] if g['surrogate_loo_spearman'] is not None else '—'} | "
            f"{g['accepted_mutation'] or '—'} | {', '.join(g['suppressed_kinds']) or '—'} |"
        )
    md += [
        "",
        "## Held-Out Comparison vs All Controls (`budget=48`, 6 held-out seeds)",
        "",
        "| Method | Mean NAUC | 95% CI | `t0.50` Hit | `t0.50` Evals | Wall (s) | Overhead (s) | Peak RAM (KB) |",
        "|---|---:|---|---:|---:|---:|---:|---:|",
    ]
    for name, c in report["controls"].items():
        if not c or "mean_nauc" not in c:
            continue
        md.append(
            f"| `{name}` | {c['mean_nauc']:.4f} | [{c['ci95'][0]:.4f}, {c['ci95'][1]:.4f}] | "
            f"{c['hit_rate']:.2f} | {c['mean_evals_to_threshold'] if c['mean_evals_to_threshold'] is not None else '—'} | "
            f"{c['wall_seconds']:.3f} | {c['overhead_seconds']:.3f} | {c['peak_memory_bytes'] / 1024:.1f} |"
        )
    md += [
        "",
        "## Paired Deltas (G5 − Control)",
        "",
        "| Comparison | Mean Δ | 95% CI | Cohen's d | W/T/L |",
        "|---|---:|---|---:|---|",
    ]
    for k, st in comps.items():
        md.append(
            f"| `{k}` | {st['mean_delta']:+.4f} | [{st['ci95_low']:+.4f}, {st['ci95_high']:+.4f}] | "
            f"{st['cohens_d']:.3f} | {st['wins']}/{st['ties']}/{st['losses']} |"
        )
    OUT_MD.write_text("\n".join(md) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} and {OUT_MD} ({report['wall_seconds_total']}s)")
    print(json.dumps(report["verdict"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
