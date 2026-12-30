# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib smoke tests for bench/rsi_baseline_and_multigen.py (determinism & metric keys)."""

from __future__ import annotations

import unittest

from bench import rsi_baseline_and_multigen as mod
from optimisers import benchmarks, library


class TestRSIBaselineAndMultigen(unittest.TestCase):
    def test_instrumented_run_determinism_and_keys(self) -> None:
        tasks = benchmarks.get_race_suite("OPT-02", split="dev", seed=7)
        task = tasks[0]
        fac = lambda sp, *, seed=0, budget_evals=12: library.get_optimiser("local_search", sp, seed=seed)
        r1 = mod._run_instrumented_task_seed(fac, task, budget_evals=12, seed=42, measure_memory=True)
        r2 = mod._run_instrumented_task_seed(fac, task, budget_evals=12, seed=42, measure_memory=True)
        self.assertEqual(r1["nauc"], r2["nauc"])
        self.assertEqual(r1["final_norm_score"], r2["final_norm_score"])
        self.assertEqual(r1["evals_to_threshold"], r2["evals_to_threshold"])
        for key in (
            "nauc",
            "final_norm_score",
            "evals_used",
            "inner_evals_used",
            "optimiser_overhead_ms",
            "peak_memory_kb",
            "evals_to_threshold",
            "ms_to_threshold",
        ):
            self.assertIn(key, r1)
        agg = mod._aggregate_runs("local_search", "baseline_ils", [r1, r2])
        for key in (
            "mean_nauc",
            "mean_final_norm_score",
            "mean_optimiser_overhead_ms",
            "peak_memory_kb_max",
            "total_evals_including_nested",
            "thresholds",
        ):
            self.assertIn(key, agg)

    def test_milestones_and_amortized_cost_honest(self) -> None:
        s_ref = {
            "optimiser": "uniform_random",
            "thresholds": {"0.50": {"hit_rate": 1.0, "median_evals": 40.0, "median_wall_ms": 10.0}},
        }
        s_fast = {
            "optimiser": "fast_opt",
            "thresholds": {"0.50": {"hit_rate": 1.0, "median_evals": 8.0, "median_wall_ms": 2.0}},
        }
        s_miss = {
            "optimiser": "miss_opt",
            "thresholds": {"0.50": {"hit_rate": 0.0, "median_evals": None, "median_wall_ms": None}},
        }
        ms = mod._compute_milestones([s_ref, s_fast, s_miss], ref_name="uniform_random", threshold_key="0.50")
        self.assertEqual(ms["best_eval_speedup"], 5.0)
        self.assertTrue(ms["milestones_achieved_eval"]["2x"])
        self.assertTrue(ms["milestones_achieved_eval"]["5x"])
        self.assertFalse(ms["milestones_achieved_eval"]["10x"])
        self.assertIsNone(ms["entries"]["miss_opt"]["eval_speedup_vs_ref"])

        amort = mod._compute_amortized_cost(
            160, 8.0, 40.0, cand_hit_rate=1.0, baseline_hit_rate=1.0
        )
        self.assertEqual(amort["status"], "amortizes")
        self.assertEqual(amort["runs_to_break_even"], 5.0)
        amort_none = mod._compute_amortized_cost(
            160, 45.0, 40.0, cand_hit_rate=1.0, baseline_hit_rate=1.0
        )
        self.assertEqual(amort_none["status"], "no_eval_savings")
        self.assertIsNone(amort_none["runs_to_break_even"])

    def test_mini_report_schema_pure_stdlib(self) -> None:
        report = mod.run_full_benchmark(
            confirmation_salt="smoke-test-salt",
            baseline_budget=10,
            baseline_seeds=(100,),
            n_generations=2,
            outer_budget=2,
            inner_budget=8,
            transfer_budget=8,
            transfer_seeds=(0,),
            include_cubeans=False,
        )
        for key in (
            "schema_version",
            "environment",
            "alpha_r3_reproduction_and_diagnosis",
            "baseline_comparison_suite",
            "multigen_experiment",
            "real_rtz_transfer",
            "milestones_summary",
        ):
            self.assertIn(key, report)
        self.assertFalse(report["environment"]["cubeans_benchmarked_this_run"])
        self.assertIn(
            report["multigen_experiment"]["recursive_experiment"]["verdict"],
            {"positive", "inconclusive", "negative"},
        )


if __name__ == "__main__":
    unittest.main()
