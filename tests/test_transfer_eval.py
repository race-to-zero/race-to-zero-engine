# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the read-only RSI@home empirical transfer harness (`optimisers/transfer_eval.py`)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import unittest

from optimisers.transfer_eval import (
    DEFAULT_OPT01_SBEAN,
    REPO_ROOT,
    _jacobian_elim_replay,
    build_optimiser_factories,
    load_real_transfer_tasks,
    run_transfer_evaluation,
)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestTransferEval(unittest.TestCase):
    def test_loads_three_families_and_three_splits(self) -> None:
        tasks = load_real_transfer_tasks()
        self.assertEqual(len(tasks), 9)
        families = {t.family for t in tasks}
        splits = {t.split for t in tasks}
        self.assertEqual(families, {"PermutationCache", "ArithmeticCircuit", "GraphElimination"})
        self.assertEqual(splits, {"dev", "val", "fresh"})
        task_ids = {t.task_id for t in tasks}
        self.assertIn("N03-1-v2", task_ids)
        self.assertIn("I01-1-v1", task_ids)
        self.assertIn("ML111-1-v1", task_ids)

    def test_ml111_jacobian_replay_matches_frozen_baselines(self) -> None:
        ml111 = json.loads((REPO_ROOT / "challenges/ML111/v1/cases.json").read_text(encoding="utf-8"))
        for c in ml111["cases"]:
            sd = c["spec_data"]
            valid, cost, _ = _jacobian_elim_replay(sd, sd["intermediates"])
            self.assertTrue(valid)
            self.assertEqual(cost, c["baseline_cost"])
        # Invalid permutation fails closed.
        sd0 = ml111["cases"][0]["spec_data"]
        valid_bad, cost_bad, _ = _jacobian_elim_replay(sd0, sd0["intermediates"][:-1])
        self.assertFalse(valid_bad)
        self.assertIsNone(cost_bad)

    def test_transfer_eval_runs_deterministically_without_mutation(self) -> None:
        open_races_path = REPO_ROOT / "challenges/open_races.json"
        ledger_path = REPO_ROOT / "events/ledger.jsonl"
        before_open = _sha256_file(open_races_path) if open_races_path.is_file() else None
        before_ledger = _sha256_file(ledger_path) if ledger_path.is_file() else None

        tasks = load_real_transfer_tasks()
        factories = build_optimiser_factories(include_default_opt01=True)
        for required in ("opt_metropolis_v1", "opt_sa_adaptive_v1", "local_search", "simulated_annealing"):
            self.assertIn(required, factories)
        if DEFAULT_OPT01_SBEAN.is_file():
            self.assertIn("opt01-pop8-coord-decay-v1", factories)

        r1 = run_transfer_evaluation(tasks=tasks, optimiser_factories=factories, seeds=(0,), budget_evals=25)
        r2 = run_transfer_evaluation(tasks=tasks, optimiser_factories=factories, seeds=(0,), budget_evals=25)

        self.assertEqual(r1["schema_version"], "rtz-rsi-transfer-eval-v1")
        self.assertEqual(r1["production_promotion"], "disabled_by_policy")
        self.assertFalse(r1["ledger_mutated"])
        self.assertEqual(r1["compute_mode"], "cpu_only")

        # Deterministic scores across repeated runs.
        for name in factories:
            s1 = r1["summary"][name]
            s2 = r2["summary"][name]
            self.assertEqual(s1["mean_normalized_gain"], s2["mean_normalized_gain"])
            self.assertEqual(s1["total_verified_discoveries"], s2["total_verified_discoveries"])
            self.assertEqual(s1["regressions_vs_conv"], s2["regressions_vs_conv"])
            self.assertEqual(s1["mean_search_diversity"], s2["mean_search_diversity"])
            self.assertEqual(s1["transfer_unseen_family_means"], s2["transfer_unseen_family_means"])
            self.assertIn("verified_discoveries_per_eval", s1)
            self.assertIn("median_time_to_first_improvement_s", s1)
            self.assertIn("mean_improvement_vs_conv", s1)
            self.assertGreater(s1["mean_valid_proposal_rate"], 0.0)

        # Ensure zero mutation of open_races.json or events/ledger.jsonl.
        if before_open is not None:
            self.assertEqual(_sha256_file(open_races_path), before_open)
        if before_ledger is not None:
            self.assertEqual(_sha256_file(ledger_path), before_ledger)


if __name__ == "__main__":
    unittest.main()
