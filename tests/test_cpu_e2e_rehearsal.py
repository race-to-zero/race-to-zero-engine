# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the genuine 16-step CPU-only end-to-end Race to Zero rehearsal (§12)."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import sys
import unittest
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import cpu_e2e_rehearsal  # noqa: E402


def _lean_available() -> bool:
    if shutil.which("lean"):
        return True
    return (Path.home() / ".elan" / "bin" / "lean").is_file()


class TestCpuE2ERehearsal(unittest.TestCase):
    @unittest.skipUnless(
        _lean_available() or os.environ.get("RTZ_REQUIRE_LEAN") == "1",
        "Lean 4.14.0 binary absent on this runner",
    )
    def test_full_16_step_cpu_only_rehearsal(self) -> None:
        report = cpu_e2e_rehearsal.run_cpu_e2e_rehearsal()
        self.assertTrue(report["passed"], report)
        self.assertEqual(report["cuda_visible_devices"], "")
        self.assertEqual(report["gpu_modules_loaded"], [])

        steps = report["steps"]
        self.assertFalse(steps["2_challenge_selection"]["primary_licence_hold_gm"])
        self.assertTrue(steps["2_challenge_selection"]["isolated_dev_demo_licence_hold_gm"])
        self.assertFalse(steps["2_challenge_selection"]["isolated_dev_demo_activated"])

        self.assertEqual(steps["4_cpu_search"]["total_permutations_evaluated"], 40_320)
        self.assertEqual(steps["4_cpu_search"]["tied_optimal_count"], 17)

        costs = steps["6_7_lean_replay_and_axioms"]["n03_costs"]
        self.assertEqual(costs, {"baseline": 21, "A": 18, "B": 15, "C": 12})
        self.assertEqual(steps["6_7_lean_replay_and_axioms"]["m03_dev_only_demo"]["baseline_ops"], 80)
        self.assertEqual(steps["6_7_lean_replay_and_axioms"]["m03_dev_only_demo"]["candidate_ops"], 48)
        self.assertFalse(steps["6_7_lean_replay_and_axioms"]["m03_dev_only_demo"]["activated"])

        self.assertFalse(steps["8_work_reduction_claim"]["uses_faster_wording"])
        self.assertIn("fewer reads", steps["8_work_reduction_claim"]["n03_work_reduction"])
        self.assertIn("fewer operations", steps["8_work_reduction_claim"]["m03_dev_only_work_reduction"])

        self.assertTrue(steps["9_independent_cpu_subprocess"]["accepted"])
        self.assertEqual(steps["9_independent_cpu_subprocess"]["cost"], 12)
        self.assertFalse(steps["13_temp_snapshot_export"]["contains_faster_pct"])
        self.assertTrue(steps["15_fresh_subprocess_ledger_replay"]["byte_identical_replay"])

        s11 = steps["11_12_ledger_and_scoring"]
        self.assertEqual(s11["replay_mode"], "production")
        self.assertEqual(s11["C_status"], "verified")
        self.assertEqual(s11["C_formal_status"], "verified")
        self.assertEqual(s11["C_performance_evidence"], "T0")
        self.assertEqual(s11["C_gpu_benchmarking"], "disabled_by_policy")

        s16 = steps["16_cascading_withdrawal_revalidation"]
        self.assertEqual(s16["after_withdraw_B"]["C_status"], "suspended")
        self.assertEqual(s16["after_withdraw_B"]["C_points"], 0)
        self.assertEqual(s16["after_revalidate_C"]["C_status"], "verified")
        self.assertEqual(s16["after_revalidate_C"]["C_formal_status"], "verified")
        self.assertEqual(s16["after_revalidate_C"]["C_performance_evidence"], "T0")
        self.assertEqual(s16["after_revalidate_C"]["C_gpu_benchmarking"], "disabled_by_policy")
        self.assertEqual(s16["after_revalidate_C"]["C_points"], 100)
        self.assertEqual(s16["after_revalidate_C"]["assist_points"], 25)
        self.assertEqual(s16["after_revalidate_C"]["repro_points"], 10)
        self.assertEqual(s16["after_revalidate_C"]["incumbent"], "E-N03-C")
        self.assertEqual(s16["after_withdraw_A_through_B"]["C_status"], "suspended")
        self.assertEqual(s16["after_withdraw_A_through_B"]["C_points"], 0)
        self.assertEqual(s16["after_withdraw_A_through_B"]["assist_points"], 0)
        self.assertEqual(s16["after_withdraw_A_through_B"]["repro_points"], 0)
        self.assertFalse(s16["after_withdraw_A_through_B"]["incumbent_active"])

    @unittest.skipUnless(
        _lean_available() or os.environ.get("RTZ_REQUIRE_LEAN") == "1",
        "Lean 4.14.0 binary absent on this runner",
    )
    def test_standalone_checkout_without_sibling_website_or_handoff(self) -> None:
        missing = Path("/nonexistent/rtz-ci-absent")
        with (
            mock.patch.object(cpu_e2e_rehearsal, "WEBSITE_DIST", missing / "dist"),
            mock.patch.object(cpu_e2e_rehearsal, "WEBSITE_PUBLIC", missing / "public"),
            mock.patch.object(cpu_e2e_rehearsal, "CANONICAL_JOIN_TXT", missing / "join.txt"),
        ):
            report = cpu_e2e_rehearsal.run_cpu_e2e_rehearsal()
        self.assertTrue(report["passed"], report)
        s1 = report["steps"]["1_onboarding_files"]
        self.assertEqual(s1["onboarding_source"], "repo_snapshot_fallback")
        self.assertIn("Reorder rows 0\u20137", s1["join_txt_preview"])
        s14 = report["steps"]["14_website_dist_check"]
        self.assertTrue(s14["checked"])
        self.assertFalse(s14["site_dist_checked"])
        self.assertTrue(s14["snapshot_fallback_checked"])
        self.assertTrue(s14["n03_no_gm_hold"])
        self.assertTrue(s14["m03_has_gm_hold"])
        self.assertTrue(s14["zero_faster_pct"])


if __name__ == "__main__":
    unittest.main()
