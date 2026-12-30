# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib unit tests for `bench/rsi_historical_replay.py` (< 10s).

Verifies anti-leakage guarantees, read-only ledger extraction, exact
Kaplan-Meier censoring math, replay determinism, independent checker
re-verification, and atomic checkpoint/resume behavior.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import rsi_historical_replay as rhr
from optimisers.interface import SearchSpace


class TestHistoricalReplayAntiLeakage(unittest.TestCase):
    def test_all_six_replay_problems_are_leak_free_and_distinct_domains(self) -> None:
        problems = rhr.load_replay_problems(REPO_ROOT)
        self.assertEqual(len(problems), 6)
        domains = {p.domain for p in problems}
        families = {p.checker_family for p in problems}
        self.assertEqual(len(domains), 6)
        self.assertEqual(len(families), 6)
        for p in problems:
            rhr.assert_no_target_leakage(p)
            self.assertEqual(p.space.space_type, "permutation")
            self.assertEqual(p.space.metadata, {})
            self.assertGreater(p.space.dimension, 0)
            for bad_attr in rhr.FORBIDDEN_LEAK_FIELDS:
                self.assertFalse(hasattr(p, bad_attr), f"Unexpected attr {bad_attr} on {p.task_id}")

    def test_leakage_guard_rejects_metadata_injection(self) -> None:
        leaky = rhr.ReplayProblemSpec(
            task_id="leaky-1",
            race_id="X",
            spec_version=1,
            case_id="X-1",
            domain="test",
            checker_family="test",
            space=SearchSpace(space_type="permutation", dimension=4, metadata={"target_cost": 1}),
            evaluate_fn=lambda _c: (True, 10, {}),
            spec_sha256="0" * 64,
        )
        with self.assertRaises(ValueError):
            rhr.assert_no_target_leakage(leaky)


class TestHistoricalLedgerExtraction(unittest.TestCase):
    def test_ledger_extracts_strictly_improving_verified_chains(self) -> None:
        raw = rhr.load_ledger_raw()
        withheld = rhr.parse_withheld_targets_from_ledger(raw)
        self.assertEqual(len(withheld), 6)
        for tid, tgt in withheld.items():
            self.assertGreaterEqual(len(tgt.target_costs), 1, tid)
            # Strictly decreasing community improvement chain
            for a, b in zip(tgt.target_costs, tgt.target_costs[1:]):
                self.assertGreater(a, b, f"{tid} chain not strictly decreasing: {tgt.target_costs}")
            self.assertEqual(tgt.first_community_cost, tgt.target_costs[0])
            self.assertEqual(tgt.final_community_cost, tgt.target_costs[-1])
            self.assertLess(tgt.first_community_cost, tgt.baseline_cost)
            if tgt.shipped_reference_cost is not None:
                self.assertLess(tgt.first_community_cost, tgt.shipped_reference_cost)
            self.assertTrue(tgt.theorem)


class TestReplayDeterminismAndVerification(unittest.TestCase):
    def test_single_replay_deterministic_and_checker_verified(self) -> None:
        problems = {p.task_id: p for p in rhr.load_replay_problems(REPO_ROOT)}
        factories, _prov = rhr.build_optimiser_registry()
        prob = problems["I01-3-v1"]
        for opt_name in ("opt_metropolis_v1", "opt03-elitist-lowrate-cos-v1", "cyclic_1coord", "uniform_random"):
            r1 = rhr.run_single_replay(prob, factories[opt_name], optimiser_name=opt_name, seed=3, budget_evals=16)
            r2 = rhr.run_single_replay(prob, factories[opt_name], optimiser_name=opt_name, seed=3, budget_evals=16)
            self.assertTrue(r1["verified_best_cost_matches_trace"], opt_name)
            self.assertTrue(r2["verified_best_cost_matches_trace"], opt_name)
            self.assertEqual(r1["best_cost"], r2["best_cost"], opt_name)
            self.assertEqual(r1["evals_used"], 16)
            self.assertEqual(
                [(step, cost) for step, cost, _ms in r1["trace"]],
                [(step, cost) for step, cost, _ms in r2["trace"]],
                opt_name,
            )

    def test_all_optimiser_registry_entries_present(self) -> None:
        factories, prov = rhr.build_optimiser_registry()
        self.assertEqual(set(factories.keys()), set(rhr.OPTIMISER_ORDER))
        self.assertEqual(set(prov.keys()), set(rhr.OPTIMISER_ORDER))
        for k in ("opt03-elitist-lowrate-cos-v1", "opt01-pop8-coord-decay-v1", "fac_elit_off_r002_const", "cyclic_1coord", "random_1coord"):
            self.assertIsNotNone(prov[k]["sha256"])

    def test_cubeans_missing_python_never_falls_back(self) -> None:
        raw = rhr.load_ledger_raw()
        withheld = rhr.parse_withheld_targets_from_ledger(raw)
        res = rhr.run_cubeans_paired_slice("/nonexistent/python3", withheld, seeds=(0,), budget_evals=4)
        self.assertFalse(res["available"])
        self.assertFalse(res["is_fallback"])


class TestKaplanMeierAndCensoring(unittest.TestCase):
    def test_kaplan_meier_exact_with_censoring(self) -> None:
        # 4 runs, max_budget=10: hits at t=2 and t=6, censored at 10 (x2)
        # At t=2: S = 1 - 1/4 = 0.75; area [0,2] = 2*1.0 = 2.0
        # At t=6: S = 0.75 * (1 - 1/3) = 0.50 -> median=6; area [2,6] = 4*0.75 = 3.0
        # Tail [6,10]: area = 4*0.50 = 2.0 -> RMST = 7.0
        km = rhr.kaplan_meier_summary([(2, True), (6, True), (10, False), (10, False)], max_budget=10)
        self.assertEqual(km["n"], 4)
        self.assertEqual(km["n_events"], 2)
        self.assertEqual(km["n_censored"], 2)
        self.assertAlmostEqual(km["censored_rate"], 0.5, places=4)
        self.assertAlmostEqual(km["survival_at_budget"], 0.5, places=4)
        self.assertEqual(km["km_median_evals"], 6)
        self.assertAlmostEqual(km["rmst_evals"], 7.0, places=2)

    def test_all_censored_reports_none_median_and_full_rmst(self) -> None:
        km = rhr.kaplan_meier_summary([(20, False), (20, False), (20, False)], max_budget=20)
        self.assertEqual(km["n_events"], 0)
        self.assertEqual(km["censored_rate"], 1.0)
        self.assertEqual(km["survival_at_budget"], 1.0)
        self.assertIsNone(km["km_median_evals"])
        self.assertAlmostEqual(km["rmst_evals"], 20.0, places=2)


class TestAtomicCheckpointAndResume(unittest.TestCase):
    def test_resume_reuses_completed_checkpoint(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_json = Path(td) / "replay.json"
            out_md = Path(td) / "replay.md"
            rc1 = rhr.main([
                "--budget", "6",
                "--seeds", "0",
                "--skip-cubeans",
                "--out-json", str(out_json),
                "--out-md", str(out_md),
            ])
            self.assertEqual(rc1, 0)
            rep1 = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertTrue(rep1["complete"])
            self.assertEqual(len(rep1["races"]), 6)

            rc2 = rhr.main([
                "--budget", "6",
                "--seeds", "0",
                "--skip-cubeans",
                "--resume",
                "--out-json", str(out_json),
                "--out-md", str(out_md),
            ])
            self.assertEqual(rc2, 0)
            rep2 = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(rep1["config_sha256"], rep2["config_sha256"])
            self.assertEqual(rep1["aggregate"], rep2["aggregate"])
            self.assertTrue(out_md.is_file())


if __name__ == "__main__":
    unittest.main()
