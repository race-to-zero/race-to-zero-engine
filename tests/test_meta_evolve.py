# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for bounded recursive self-improvement (`optimisers.meta_evolve`) and `optimisers.verify`."""

from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from optimisers import meta_evolve, obean, verify  # noqa: E402

M03_48_PATH = REPO_ROOT / "challenges" / "corpus" / "sbean" / "m03_candidate_48ops.sbean"


def _assert_no_collapsed_verified(obj, tc: unittest.TestCase) -> None:
    if isinstance(obj, dict):
        tc.assertNotIn("verified", obj, msg=f"Collapsed 'verified' flag found: {obj.keys()}")
        for v in obj.values():
            _assert_no_collapsed_verified(v, tc)
    elif isinstance(obj, list):
        for item in obj:
            _assert_no_collapsed_verified(item, tc)


class TestOptimiserVerification(unittest.TestCase):
    """Structural/formal verification strictly separated from empirical metrics."""

    def test_verify_valid_obean_plus_real_lean4_m03_downstream(self) -> None:
        obean_text = obean.BUILTIN_OBEAN_PROGRAMS["obean_sa_adaptive_v1"]
        m03_text = M03_48_PATH.read_text(encoding="utf-8")
        res = verify.verify_optimiser_submission(
            obean_text,
            m03_candidate_sbean=m03_text,
            replay_lean=True,
        )
        _assert_no_collapsed_verified(res, self)
        self.assertEqual(res["status"], "checks_passed", res)
        self.assertTrue(res["structural_checks_passed"])
        self.assertEqual(res["empirical_status"], "not_evaluated_here")
        self.assertIn("NEVER prove universal optimality", res["empirical_disclaimer"])
        props = res["verified_properties"]
        self.assertEqual(set(props.keys()), verify.ALLOWED_OPT_DIMS)
        for key in (
            "obean_syntax_valid",
            "bounded_state_transitions",
            "bounded_execution_and_memory",
            "bounds_and_index_safety",
            "external_budget_compliance",
            "candidate_representation_valid",
        ):
            self.assertEqual(props[key]["status"], "passed", msg=f"{key}: {props[key]}")
        self.assertEqual(props["downstream_m03_sbean_lean_check"]["status"], "proved")
        self.assertEqual(res["downstream_m03_result"]["derived_cost"], 48)

    def test_verify_rejects_malicious_obean(self) -> None:
        bad = "#@obean version=1\n#@kind obean\n#@name evil\n#@parent none\n#@capabilities eval_objective\n{\"x\": \"eval('1+1')\"}\n"
        res = verify.verify_optimiser_submission(bad)
        self.assertEqual(res["status"], "failed")
        self.assertFalse(res["structural_checks_passed"])
        self.assertEqual(res["verified_properties"]["obean_syntax_valid"]["status"], "failed")


class TestMetaEvolve(unittest.TestCase):
    """Full 11-step bounded recursive self-improvement tests."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_meta_")
        self.td = pathlib.Path(self.tmp.name)
        self.parent_text = obean.BUILTIN_OBEAN_PROGRAMS["obean_metropolis_v1"]

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_full_11_step_run_reproducible_and_rollback(self) -> None:
        state_a = self.td / "run_a"
        cfg_a = meta_evolve.MetaEvolveConfig(
            parent_id="obean_metropolis_v1",
            max_generations=3,
            candidates_per_gen=3,
            budget_evals=20,
            wall_budget_s=60.0,
            dev_seeds=(0, 1),
            confirmation_seeds=(100, 101),
            shortlist_size=2,
            state_dir=state_a,
            rng_seed=7,
        )
        ev_a = meta_evolve.run_meta_evolution(self.parent_text, cfg_a)
        _assert_no_collapsed_verified(ev_a, self)
        self.assertFalse(ev_a["stopped_early"])
        self.assertEqual(ev_a["generations_completed"], 3)
        self.assertFalse(ev_a["auto_deployed_to_production"])
        self.assertFalse(ev_a["modified_evaluator"])
        self.assertFalse(ev_a["modified_limits"])
        self.assertIn(ev_a["outcome"], ("promoted_in_research_archive", "no_improvement_over_incumbent"))
        self.assertEqual(len(ev_a["convergence_curves"]), 4)  # gen 0..3
        self.assertEqual(len(ev_a["reference_comparison"]), 5)
        self.assertGreaterEqual(len(ev_a["lineage"]), 2)
        self.assertNotEqual(ev_a["frozen_dev_suite_digest"], ev_a["frozen_confirmation_suite_digest"])

        # Confirm append-only JSONL checkpoints written for all 3 generations.
        cp_lines = (state_a / "checkpoints.jsonl").read_text(encoding="utf-8").splitlines()
        self.assertEqual(len(cp_lines), 3)

        # Verify reproducibility across identical seed!
        state_b = self.td / "run_b"
        cfg_b = meta_evolve.MetaEvolveConfig(
            parent_id="obean_metropolis_v1",
            max_generations=3,
            candidates_per_gen=3,
            budget_evals=20,
            wall_budget_s=60.0,
            dev_seeds=(0, 1),
            confirmation_seeds=(100, 101),
            shortlist_size=2,
            state_dir=state_b,
            rng_seed=7,
        )
        ev_b = meta_evolve.run_meta_evolution(self.parent_text, cfg_b)
        self.assertEqual(ev_a["incumbent"]["confirmation_nauc"], ev_b["incumbent"]["confirmation_nauc"])
        self.assertEqual(ev_a["convergence_curves"], ev_b["convergence_curves"])
        self.assertEqual(ev_a["outcome"], ev_b["outcome"])

        # Roll back research archive head to generation 0 while preserving checkpoint history!
        rb = meta_evolve.rollback_to_generation(state_a, 0)
        self.assertEqual(rb["active_head"]["generation"], 0)
        self.assertEqual(rb["active_head"]["sha256"], ev_a["parent_sha256"])
        self.assertFalse(rb["auto_deployed_to_production"])
        cp_lines_after = (state_a / "checkpoints.jsonl").read_text(encoding="utf-8").splitlines()
        self.assertEqual(len(cp_lines_after), 4)
        self.assertEqual(json.loads(cp_lines_after[-1])["action"], "rollback")

    def test_stop_file_halts_cleanly(self) -> None:
        stop = self.td / "STOP"
        stop.write_text("halt\n", encoding="utf-8")
        cfg = meta_evolve.MetaEvolveConfig(
            parent_id="obean_metropolis_v1",
            max_generations=5,
            candidates_per_gen=2,
            budget_evals=15,
            dev_seeds=(0,),
            confirmation_seeds=(100,),
            stop_file=stop,
            state_dir=self.td / "stopped",
            rng_seed=1,
        )
        ev = meta_evolve.run_meta_evolution(self.parent_text, cfg)
        self.assertTrue(ev["stopped_early"])
        self.assertEqual(ev["generations_completed"], 0)
        self.assertIn("stop_file", ev["stop_reason"])

    def test_dev_overfit_candidate_not_promoted_on_confirmation(self) -> None:
        """Honesty test: dev-only gains that tie/regress on confirmation emit negative result."""
        call_counter = {"n": 0}

        def fake_eval(eval_mod, factory, tasks, seeds, budget_evals, wall_budget_s, name):
            call_counter["n"] += 1
            if name == "obean_metropolis_v1":
                return {"nauc": 0.50}
            # On dev suite (before shortlist), pretend candidate looks amazing (0.99)!
            if getattr(tasks[0], "split", "") == "dev":
                return {"nauc": 0.99}
            # On fresh_confirmation suite, candidate ties incumbent (0.50) -> MUST NOT promote!
            return {"nauc": 0.50}

        cfg = meta_evolve.MetaEvolveConfig(
            parent_id="obean_metropolis_v1",
            max_generations=2,
            candidates_per_gen=2,
            budget_evals=15,
            dev_seeds=(0,),
            confirmation_seeds=(100,),
            shortlist_size=2,
            state_dir=self.td / "negative",
            rng_seed=3,
        )
        with mock.patch.object(meta_evolve, "_eval_factory", side_effect=fake_eval):
            ev = meta_evolve.run_meta_evolution(self.parent_text, cfg)

        self.assertEqual(ev["outcome"], "no_improvement_over_incumbent")
        self.assertIsNone(ev["promoted_in_research_archive"])
        self.assertFalse(ev["auto_deployed_to_production"])
        # Confirm dev score was 0.99 while confirmation score was 0.50 (delta 0.0).
        non_inc_rows = [r for r in ev["dev_vs_confirmation"] if not r["is_incumbent"]]
        self.assertTrue(non_inc_rows)
        self.assertEqual(non_inc_rows[0]["dev_nauc"], 0.99)
        self.assertEqual(non_inc_rows[0]["confirmation_nauc"], 0.50)


if __name__ == "__main__":
    unittest.main()
