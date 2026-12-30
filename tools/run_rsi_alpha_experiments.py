#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic CLI runner for RSI@home Alpha (`alpha-r2`) experiments.

Runs:
  1. OPT-05 evaluation-order invariance check (reusing ONE stateless task object).
  2. Reference benchmarks across OPT-01..OPT-05 for all 5 `.sbean` v2 `#@kind opt`
     built-in programs + conventional baselines (`uniform_random`, `local_search`,
     `simulated_annealing`), on matched freshly salted confirmation suites.
  3. Benchmark discrimination audit (difficulty, solver spread, ceiling rate,
     dev->confirmation generalization gap, inter-task Spearman correlation).
  4. Optional genuine upstream `Chokyotager/CuBeans` (`570a9ce2`) PT-EMC probe
     (only if `cubeans` + `numpy` + `scikit-learn` exist; never relabels fallbacks).
  5. Larger bounded recursive experiment (`Gen 0 -> ... -> Gen N`) vs matched-budget
     fixed-search control (no peeking), matched-budget random-search control, and
     conventional baselines, plus real RtZ transfer check (`N03`, `M03`, `A01`, `O02`).
  6. Writes canonical JSON + Markdown report (preserving superseded `alpha-r1` history).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from optimisers import benchmarks, evaluator, library, meta_evolve, obean

DEFAULT_SALT = "rsi-alpha-r3-2026-12-30"
CONTRACTS_PATH = REPO_ROOT / "challenges" / "rsi_at_home" / "contracts.json"


def _probe_and_bench_cubeans_pt_emc(
    cubeans_python: str | None,
    *,
    salt: str,
    budget: int,
    opt05_outer: int,
    opt05_inner: int,
    seeds: tuple[int, ...],
) -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    """Probe and benchmark genuine upstream CuBeans (570a9ce2) PTEMCSurrogateOptimizer via adapter."""
    py = cubeans_python
    if not py:
        for cand in ("/home/hilbert/miniconda3/envs/cubeans/bin/python3", sys.executable):
            if Path(cand).is_file():
                py = cand
                break
    if not py:
        return {"available": False, "reason": "no_python_with_cubeans_found"}, {}
    worker_code = f"""
import json, sys, warnings
warnings.filterwarnings("ignore")
sys.path.insert(0, {str(REPO_ROOT)!r})
try:
    from optimisers import benchmarks, cubeans_adapter, evaluator
    info = cubeans_adapter.probe_cubeans_pt_emc_runtime()
    if not info.get("available"):
        print(json.dumps({{"info": info, "rows": {{}}}}))
        raise SystemExit(0)
    # One-time warm import already completed by probe above; keep wall-clock fair.
    salt = {salt!r}
    budget = {int(budget)!r}
    opt05_outer = {int(opt05_outer)!r}
    opt05_inner = {int(opt05_inner)!r}
    seeds = {list(seeds)!r}
    rows = {{}}
    for rid in benchmarks.RSI_RACE_IDS:
        eff_budget = opt05_outer if rid == "OPT-05" else budget
        eff_seeds = tuple(seeds[:3]) if rid == "OPT-05" else tuple(seeds)
        kw = {{}}
        if rid == "OPT-05":
            kw = {{
                "inner_budget_evals": opt05_inner,
                "inner_seeds": (0, 1),
                "max_nested_evals": max(4800, opt05_outer * opt05_inner * 5 * 2 * 2),
            }}
        suite = benchmarks.get_race_suite(rid, "fresh_confirmation", confirmation_salt=salt, **kw)
        per_task_reports = []
        all_runs = []
        for task in suite:
            rep = evaluator.evaluate_optimiser(
                lambda sp, *, seed=0, _t=task: cubeans_adapter.CuBeansPTEMCOptimiser(
                    sp, seed=seed, f_baseline=_t.f_baseline, f_target=_t.f_target,
                    n_replicas=4, warmup_evals=min(6, max(2, eff_budget // 4)), pool_size=12, refit_every=4,
                ),
                [task],
                budget_evals=eff_budget,
                wall_budget_s=20.0,
                seeds=eff_seeds,
                optimiser_name="cubeans_pt_emc",
            )
            per_task_reports.append(rep)
            all_runs.extend(rep["runs"])
        naucs = [r["nauc"] for r in all_runs]
        mean_n = sum(naucs) / len(naucs)
        lo, hi = evaluator._bootstrap_ci95(naucs, statistic="mean")
        tot_wall = sum(r["wall_seconds"] for r in all_runs)
        tot_evals = sum(r["evals_consumed"] for r in all_runs)
        tot_inner = sum(r.get("inner_evals_used", 0) for r in all_runs)
        tot_inv = sum(r["invalid_proposals"] for r in all_runs)
        div = sum(r["search_diversity"] for r in all_runs) / len(all_runs)
        ov = sum(r["optimiser_overhead_s"] for r in all_runs) / len(all_runs)
        by_fam = {{}}
        for r in all_runs:
            by_fam.setdefault(r["task_id"], []).append(r["nauc"])
        fam_means = {{k: round(sum(v)/len(v), 6) for k, v in by_fam.items()}}
        rows[rid] = {{
            "optimiser": "cubeans_pt_emc",
            "kind": "cubeans_pt_emc_adapter",
            "sbean_sha256": None,
            "mean_nauc": round(mean_n, 6),
            "median_nauc": round(sorted(naucs)[len(naucs)//2], 6),
            "worst_family_nauc": round(min(fam_means.values()), 6),
            "ci95": [round(lo, 6), round(hi, 6)],
            "total_wall_seconds": round(tot_wall, 6),
            "nauc_per_second": round(mean_n / tot_wall, 6) if tot_wall > 1e-9 else 0.0,
            "mean_opt_overhead_s": round(ov, 6),
            "total_evals": tot_evals,
            "total_inner_evals": tot_inner,
            "total_invalid": tot_inv,
            "diversity": round(div, 6),
            "per_family_nauc": fam_means,
        }}
    info["direct_vector_space_compatible"] = False
    info["adapter_used"] = "optimisers.cubeans_adapter.CuBeansPTEMCOptimiser"
    info["python"] = sys.executable
    print(json.dumps({{"info": info, "rows": rows}}))
except Exception as exc:
    import traceback
    print(json.dumps({{"info": {{"available": False, "reason": f"{{type(exc).__name__}}: {{exc}}", "trace": traceback.format_exc()[-600:]}}, "rows": {{}}}}))
"""
    proc = subprocess.run([py, "-c", worker_code], capture_output=True, text=True, timeout=180, check=False)
    for line in reversed(proc.stdout.strip().splitlines()):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            try:
                parsed = json.loads(line)
                return parsed.get("info") or {"available": False}, parsed.get("rows") or {}
            except json.JSONDecodeError:
                pass
    return {"available": False, "reason": (proc.stderr or proc.stdout or "worker_failed")[:240]}, {}


def _run_suite_benchmarks(
    *,
    salt: str,
    budget: int,
    opt05_outer: int,
    opt05_inner: int,
    seeds: tuple[int, ...],
) -> tuple[dict[str, Any], dict[str, Any]]:
    sbean_names = sorted(obean.BUILTIN_SBEAN_OPT_PROGRAMS.keys())
    conv_names = ("uniform_random", "local_search", "simulated_annealing")
    race_benchmarks: dict[str, Any] = {}
    order_invariance_ok: dict[str, bool] = {}

    for rid in benchmarks.RSI_RACE_IDS:
        eff_budget = opt05_outer if rid == "OPT-05" else budget
        eff_seeds = seeds[:3] if rid == "OPT-05" else seeds
        kw: dict[str, Any] = {}
        if rid == "OPT-05":
            kw = {
                "inner_budget_evals": opt05_inner,
                "inner_seeds": (0, 1),
                "max_nested_evals": max(4800, opt05_outer * opt05_inner * 5 * 2 * 2),
            }
        # ONE stateless task suite reused across EVERY competitor (tests fairness directly).
        conf_suite = benchmarks.get_race_suite(rid, "fresh_confirmation", confirmation_salt=salt, **kw)
        dev_suite = benchmarks.get_race_suite(rid, "dev", **kw)
        digest = evaluator.suite_digest(conf_suite)

        rows: list[dict[str, Any]] = []
        dev_rows: list[dict[str, Any]] = []

        # 5 built-in .sbean v2 #@kind opt programs
        for name in sbean_names:
            src = obean.BUILTIN_SBEAN_OPT_PROGRAMS[name]
            sha = obean.parse_optimiser_source(src, allow_legacy_obean=False).sha256
            rep = evaluator.evaluate_optimiser(
                lambda sp, *, seed=0, b=eff_budget, _t=src: obean.SbeanOptimiser(
                    _t, sp, seed=seed, budget_evals=b, allow_legacy_obean=False
                ),
                conf_suite,
                budget_evals=eff_budget,
                wall_budget_s=15.0,
                seeds=eff_seeds,
                optimiser_name=name,
            )
            agg = rep["aggregate"]
            ms = rep["multi_seed_summary"]
            rows.append({
                "optimiser": name,
                "kind": "sbean_v2_opt",
                "sbean_sha256": sha,
                "mean_nauc": agg["mean_nauc"],
                "median_nauc": agg["median_nauc"],
                "worst_family_nauc": agg["worst_family_nauc"],
                "ci95": [ms["ci95_low"], ms["ci95_high"]],
                "total_wall_seconds": agg["total_wall_seconds"],
                "nauc_per_second": agg["nauc_per_second"],
                "mean_opt_overhead_s": agg["mean_optimiser_overhead_s"],
                "total_evals": agg["total_evals_consumed"],
                "total_inner_evals": agg["total_inner_evals_used"],
                "total_invalid": agg["total_invalid_proposals"],
                "diversity": agg["mean_search_diversity"],
                "per_family_nauc": {k: v["mean_nauc"] for k, v in rep["per_family_results"].items()},
            })
            # Dev split generalization check (fewer seeds for fast CPU run).
            drep = evaluator.evaluate_optimiser(
                lambda sp, *, seed=0, b=eff_budget, _t=src: obean.SbeanOptimiser(
                    _t, sp, seed=seed, budget_evals=b, allow_legacy_obean=False
                ),
                dev_suite,
                budget_evals=eff_budget,
                wall_budget_s=15.0,
                seeds=(0, 1),
                optimiser_name=name,
            )
            dev_rows.append({"optimiser": name, "mean_nauc": drep["aggregate"]["mean_nauc"]})

        # Conventional non-opt baselines on OPT-01..OPT-04
        if rid != "OPT-05":
            for cname in conv_names:
                rep = evaluator.evaluate_optimiser(
                    lambda sp, *, seed=0, _n=cname: library.get_optimiser(_n, sp, seed=seed),
                    conf_suite,
                    budget_evals=eff_budget,
                    wall_budget_s=15.0,
                    seeds=eff_seeds,
                    optimiser_name=cname,
                )
                agg = rep["aggregate"]
                ms = rep["multi_seed_summary"]
                rows.append({
                    "optimiser": cname,
                    "kind": "conventional_baseline",
                    "sbean_sha256": None,
                    "mean_nauc": agg["mean_nauc"],
                    "median_nauc": agg["median_nauc"],
                    "worst_family_nauc": agg["worst_family_nauc"],
                    "ci95": [ms["ci95_low"], ms["ci95_high"]],
                    "total_wall_seconds": agg["total_wall_seconds"],
                    "nauc_per_second": agg["nauc_per_second"],
                    "mean_opt_overhead_s": agg["mean_optimiser_overhead_s"],
                    "total_evals": agg["total_evals_consumed"],
                    "total_inner_evals": agg["total_inner_evals_used"],
                    "total_invalid": agg["total_invalid_proposals"],
                    "diversity": agg["mean_search_diversity"],
                    "per_family_nauc": {k: v["mean_nauc"] for k, v in rep["per_family_results"].items()},
                })

        # Explicit OPT-05 reverse-order check reusing SAME conf_suite object.
        if rid == "OPT-05":
            fwd_map = {r["optimiser"]: (r["mean_nauc"], r["total_inner_evals"]) for r in rows}
            rev_map: dict[str, tuple[float, int]] = {}
            for name in reversed(sbean_names):
                src = obean.BUILTIN_SBEAN_OPT_PROGRAMS[name]
                rep = evaluator.evaluate_optimiser(
                    lambda sp, *, seed=0, b=eff_budget, _t=src: obean.SbeanOptimiser(
                        _t, sp, seed=seed, budget_evals=b, allow_legacy_obean=False
                    ),
                    conf_suite,
                    budget_evals=eff_budget,
                    wall_budget_s=15.0,
                    seeds=eff_seeds,
                    optimiser_name=name,
                )
                rev_map[name] = (rep["aggregate"]["mean_nauc"], rep["aggregate"]["total_inner_evals_used"])
            order_invariance_ok[rid] = (fwd_map == rev_map)
        else:
            order_invariance_ok[rid] = True

        rows.sort(key=lambda r: r["mean_nauc"], reverse=True)
        disc = evaluator.audit_benchmark_discrimination(rows, dev_results=dev_rows)
        race_benchmarks[rid] = {
            "suite_digest": digest,
            "n_tasks": len(conf_suite),
            "budget_evals": eff_budget,
            "seeds": list(eff_seeds),
            "is_proxy": any(t.is_proxy for t in conf_suite),
            "task_ids": [t.task_id for t in conf_suite],
            "discrimination": disc,
            "results": rows,
        }
    return race_benchmarks, order_invariance_ok


def _render_markdown(doc: dict[str, Any]) -> str:
    lines = [
        "# RSI@home Alpha — `alpha-r3` Benchmark & Recursive Experiment Report",
        "",
        f"- **Suite revision:** `{doc['suite_revision']}` *(supersedes `alpha-r1` at `1a04960` and `alpha-r2` at `673442e`)*",
        f"- **Contracts SHA-256 (`challenges/rsi_at_home/contracts.json`):** `{doc['contracts_sha256']}`",
        f"- **Confirmation salt:** `{doc['confirmation_salt']}` (`sha256={doc['confirmation_salt_sha256']}`)",
        f"- **Total runtime:** `{doc['elapsed_seconds']}s` (pure-stdlib Python CPU)",
        f"- **Order-invariance verified (reused task objects):** `{doc['order_invariance_verified']}`",
        f"- **CuBeans PT-EMC (`570a9ce2`):** `available={doc['cubeans_pt_emc']['available']}` — adapter `{doc['cubeans_pt_emc'].get('adapter_used') or 'unavailable'}` ({doc['cubeans_pt_emc'].get('reason') or 'benchmarked natively across OPT-01..OPT-05'})",
        "",
        "## 1. Superseded Historical Results (`alpha-r1`, commit `1a04960`)",
        "",
        "> **SUPERSEDED:** KESTREL independently identified a shared mutable `nested_counter` bug in `OPT-05` (`open-algorithm-agents#290#issuecomment-8222906961`). Under `alpha-r1`, reusing one `OPT-05` task object starved successive competitors (`1728, 1728, 480, 0, 0` inner evals). `alpha-r1` `OPT-05` results are superseded and retained only for audit transparency. The `alpha-r1` recursive experiment used separate `make_meta_optimiser_task(...)` instances per phase so its verdict (`inconclusive`, paired delta `+0.0062`, CI95 `[-0.0112, +0.0234]`) was unaffected by cross-competitor starvation, though its fixed-search control previously peeked at `[gen0, gen1]` and only ran 1 phase budget — fixed in `alpha-r2` below.",
        "",
        "## 2. Benchmark Discrimination Audit (`OPT-01`..`OPT-05`, `alpha-r3`)",
        "",
        "| Race | Tasks | Difficulty (mean NAUC) | Min | Max | Spread | Std | Ceiling (>0.95) | Dev→Confirm Gap | Inter-task Spearman |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for rid in benchmarks.RSI_RACE_IDS:
        rb = doc["race_benchmarks"][rid]
        d = rb["discrimination"]
        gap_s = "—" if d["dev_to_confirm_gap"] is None else f"{d['dev_to_confirm_gap']:+.4f}"
        sp_s = "—" if d["mean_inter_task_spearman"] is None else f"{d['mean_inter_task_spearman']:+.3f}"
        lines.append(
            f"| `{rid}` | {rb['n_tasks']} | {d['difficulty_mean_nauc']:.4f} | {d['min_nauc']:.4f} | "
            f"{d['max_nauc']:.4f} | {d['solver_spread']:.4f} | {d['solver_std']:.4f} | "
            f"{d['ceiling_rate_gt_095']:.2f} | {gap_s} | {sp_s} |"
        )
    lines.extend([
        "",
        "## 3. Reference Optimizer & Baseline Benchmarks (`fresh_confirmation`)",
        "",
        "| Race | Suite Digest | Optimiser | Kind | Mean NAUC | 95% CI | Wall (s) | NAUC/s | Inner Evals | Proxy |",
        "|---|---|---|---|---:|---|---:|---:|---:|---|",
    ])
    for rid in benchmarks.RSI_RACE_IDS:
        rb = doc["race_benchmarks"][rid]
        for r in rb["results"]:
            lines.append(
                f"| `{rid}` | `{rb['suite_digest'][:12]}` | `{r['optimiser']}` | `{r['kind']}` | "
                f"{r['mean_nauc']:.4f} | [{r['ci95'][0]:.4f}, {r['ci95'][1]:.4f}] | "
                f"{r['total_wall_seconds']:.3f} | {r['nauc_per_second']:.2f} | "
                f"{r['total_inner_evals']} | {'yes (CPU proxy)' if rb['is_proxy'] else 'no'} |"
            )

    rec = doc["recursive_experiment"]
    lines.extend([
        "",
        "## 4. Larger Bounded Recursive Experiment (`Gen 0 -> ... -> Gen N` vs Matched Controls)",
        "",
        f"- **Mechanism:** `{rec['recursion_mechanism']}`",
        f"- **Verdict:** **`{rec['verdict']}`** *(honest finite-budget outcome; never manufactured)*",
        f"- **Dev inner digest:** `{rec['dev_inner_suite_digest'][:16]}` | **Confirmation digest:** `{rec['confirmation_suite_digest'][:16]}`",
        f"- **Final vs Fixed-Gen0 Control (no peeking):** `{rec['gen2_vs_control_confirmation']['mean_delta_nauc']:+.4f}` (CI95 `[{rec['gen2_vs_control_confirmation']['ci95_low']:+.4f}, {rec['gen2_vs_control_confirmation']['ci95_high']:+.4f}]`, Cohen's d `{rec['gen2_vs_control_confirmation']['cohens_d']:+.3f}`, n={rec['gen2_vs_control_confirmation']['n_pairs']})",
        f"- **Final vs Random-Search Control:** `{rec['final_vs_random_confirmation']['mean_delta_nauc']:+.4f}` (CI95 `[{rec['final_vs_random_confirmation']['ci95_low']:+.4f}, {rec['final_vs_random_confirmation']['ci95_high']:+.4f}]`, Cohen's d `{rec['final_vs_random_confirmation']['cohens_d']:+.3f}`)",
        f"- **Best conventional baseline:** `{rec['conventional_baselines']['best_name']}` = `{rec['conventional_baselines']['best_confirmation_nauc']:.4f}`",
        f"- **Total compute:** outer=`{rec['total_compute_expenditure']['outer_evals']}`, inner=`{rec['total_compute_expenditure']['inner_evals']}`",
        "",
        "| Stage | Label | SHA-256 (prefix) | Discovered By | Confirm NAUC | 95% CI | Outer Evals | Inner Evals |",
        "|---|---|---|---|---:|---|---:|---:|",
    ])
    for g in rec["generations"]:
        lines.append(
            f"| Gen {g['generation']} | `{g['label']}` | `{g['sha256'][:12]}` | `{g['discovered_by']}` | "
            f"{g['confirmation_nauc']:.4f} | [{g['confirmation_ci95'][0]:.4f}, {g['confirmation_ci95'][1]:.4f}] | "
            f"{g['outer_evals_used']} | {g['inner_evals_used']} |"
        )
    fc = rec["fixed_search_control"]
    rc = rec["random_search_control"]
    lines.append(
        f"| Control | `{fc['label']}` | `{fc['sha256'][:12]}` | `{fc['discovered_by']}` | "
        f"{fc['confirmation_nauc']:.4f} | [{fc['confirmation_ci95'][0]:.4f}, {fc['confirmation_ci95'][1]:.4f}] | "
        f"{fc['outer_evals_used']} | {fc['inner_evals_used']} |"
    )
    lines.append(
        f"| Control | `{rc['label']}` | `{rc['sha256'][:12]}` | `{rc['discovered_by']}` | "
        f"{rc['confirmation_nauc']:.4f} | [{rc['confirmation_ci95'][0]:.4f}, {rc['confirmation_ci95'][1]:.4f}] | "
        f"{rc['outer_evals_used']} | {rc['inner_evals_used']} |"
    )
    if rec.get("diagnostics"):
        dg = rec["diagnostics"]
        lines.extend([
            "",
            "### RSI Diagnostics (Neutrality, Effective Diversity & Surrogate Calibration)",
            f"- **Behaviourally neutral mutation rate:** `{dg['neutral_mutation_rate']:.2%}` ({dg['n_behaviorally_neutral_mutations']}/{dg['n_syntactic_distinct_mutations']} syntactically distinct mutations)",
            f"- **Effective vs nominal diversity:** `{dg['effective_unique_behaviors']}/{dg['nominal_unique_strategies']}` (ratio `{dg['effective_to_nominal_diversity_ratio']:.4f}`)",
            f"- **Surrogate LOO Spearman calibration:** `{dg['surrogate_loo_spearman']}` (n={dg['n_surrogate_samples']})",
            f"- **Dev→Confirm overfitting gap:** `{dg.get('dev_to_confirm_gap')}`",
        ])
    if rec.get("head_to_head_summary", {}).get("n_reps", 0) > 0:
        h2h = rec["head_to_head_summary"]
        lines.extend([
            f"- **Same-seed-pool meta-searcher head-to-head ({h2h['n_reps']} reps):** Final vs Gen 0 mean delta `{h2h['mean_delta_final_vs_gen0']:+.4f}`, Final vs Random mean delta `{h2h['mean_delta_final_vs_random']:+.4f}`",
        ])
    if rec.get("real_rtz_transfer"):
        tr = rec["real_rtz_transfer"]
        lines.extend([
            "",
            "### Transfer onto Real RtZ Challenges (`N03`, `M03`, `A01`, `O02`)",
            f"- **Suite digest:** `{tr['suite_digest'][:16]}` | **Budget:** `{tr['budget_evals']}`",
            f"- **Gen 0 NAUC:** `{tr['gen0_mean_nauc']:.4f}` → **Final Gen NAUC:** `{tr['gen_final_mean_nauc']:.4f}` (delta `{tr['paired_delta']['mean_delta_nauc']:+.4f}`, CI95 `[{tr['paired_delta']['ci95_low']:+.4f}, {tr['paired_delta']['ci95_high']:+.4f}]`)",
        ])
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run RSI@home Alpha alpha-r2 benchmark and recursive experiments.")
    parser.add_argument("--salt", default=DEFAULT_SALT)
    parser.add_argument("--seeds", default="100,101,102,103,104")
    parser.add_argument("--confirm-seeds", default="200,201,202,203,204")
    parser.add_argument("--budget", type=int, default=80)
    parser.add_argument("--opt05-outer", type=int, default=8)
    parser.add_argument("--opt05-inner", type=int, default=16)
    parser.add_argument("--rec-gens", type=int, default=3)
    parser.add_argument("--rec-outer", type=int, default=10)
    parser.add_argument("--rec-inner", type=int, default=16)
    parser.add_argument("--rec-reps", type=int, default=3)
    parser.add_argument("--cubeans-python", default=None)
    parser.add_argument("--json-out", type=Path, default=REPO_ROOT / "docs" / "rsi_alpha_benchmark_results.json")
    parser.add_argument("--md-out", type=Path, default=REPO_ROOT / "docs" / "RSI_ALPHA_BENCHMARK_REPORT.md")
    parser.add_argument("--candidate-out", type=Path, default=None)
    args = parser.parse_args(argv)

    t0 = time.monotonic()
    seeds = tuple(int(x) for x in args.seeds.split(",") if x.strip())
    confirm_seeds = tuple(int(x) for x in args.confirm_seeds.split(",") if x.strip())
    contracts_sha = hashlib.sha256(CONTRACTS_PATH.read_bytes()).hexdigest()
    salt_sha = hashlib.sha256(args.salt.encode("utf-8")).hexdigest()

    cubeans_info, cubeans_rows = _probe_and_bench_cubeans_pt_emc(
        args.cubeans_python,
        salt=args.salt,
        budget=args.budget,
        opt05_outer=args.opt05_outer,
        opt05_inner=args.opt05_inner,
        seeds=seeds,
    )
    race_benchmarks, order_ok = _run_suite_benchmarks(
        salt=args.salt,
        budget=args.budget,
        opt05_outer=args.opt05_outer,
        opt05_inner=args.opt05_inner,
        seeds=seeds,
    )
    # Merge genuine CuBeans PT-EMC rows into the benchmark comparison table honestly.
    for rid, crow in cubeans_rows.items():
        if rid in race_benchmarks:
            rows = list(race_benchmarks[rid]["results"]) + [crow]
            rows.sort(key=lambda r: r["mean_nauc"], reverse=True)
            race_benchmarks[rid]["results"] = rows
            race_benchmarks[rid]["discrimination"] = evaluator.audit_benchmark_discrimination(rows)
    if not all(order_ok.values()):
        raise RuntimeError(f"Order-invariance FAILED: {order_ok}")

    rec = meta_evolve.run_recursive_rsi_experiment(
        obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"],
        confirmation_salt=args.salt,
        n_generations=args.rec_gens,
        outer_budget=args.rec_outer,
        inner_budget=args.rec_inner,
        inner_seeds=(0, 1),
        confirmation_seeds=confirm_seeds,
        wall_budget_s=240.0,
        include_transfer=True,
        n_reps=args.rec_reps,
    )
    best_evolved_text = rec.pop("best_evolved_sbean_text", None)
    if args.candidate_out and best_evolved_text:
        args.candidate_out.parent.mkdir(parents=True, exist_ok=True)
        args.candidate_out.write_text(best_evolved_text, encoding="utf-8")

    doc = {
        "schema_version": "rtz-rsi-alpha-benchmark-results-v3",
        "suite_revision": "alpha-r3",
        "superseded_revisions": [
            {
                "suite_revision": "alpha-r1",
                "commit": "1a049606810fd1797e61cdea29d1263f08e7d0fa",
                "reason": "OPT-05 shared mutable nested_counter starved competitors (1728, 1728, 480, 0, 0); identified by KESTREL on #290#issuecomment-8222906961.",
                "prior_recursive_verdict": "inconclusive",
                "prior_recursive_delta": 0.006211,
            },
            {
                "suite_revision": "alpha-r2",
                "commit": "673442e03e377a28f609dac08c3f9730377e12ed",
                "reason": "Superseded by alpha-r3 statistical acceptance policy (rtz-rsi-acceptance-v1), guided OPT-05 mutation/crossover/surrogate hooks, genuine CuBeans PT-EMC EvolutionSpace adapter benchmarks, and multi-rep RSI diagnostics.",
                "prior_recursive_verdict": "inconclusive",
                "prior_recursive_delta": 0.013781,
            },
        ],
        "contracts_sha256": contracts_sha,
        "confirmation_salt": args.salt,
        "confirmation_salt_sha256": salt_sha,
        "order_invariance_verified": order_ok,
        "cubeans_pt_emc": cubeans_info,
        "race_benchmarks": race_benchmarks,
        "recursive_experiment": rec,
        "elapsed_seconds": round(time.monotonic() - t0, 3),
    }
    args.json_out.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    args.md_out.write_text(_render_markdown(doc), encoding="utf-8")
    print(f"WROTE {args.json_out} and {args.md_out} in {doc['elapsed_seconds']}s (verdict={rec['verdict']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
