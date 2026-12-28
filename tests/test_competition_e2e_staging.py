# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit & integration test suite for the 25-step staging E2E acceptance chain + 13 rejections."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import unittest

from tools.competition_e2e_staging import (
    run_13_rejection_and_recovery_tests,
    run_25_step_staging_chain,
)


def _lean_available() -> bool:
    if shutil.which("lean"):
        return True
    return (Path.home() / ".elan" / "bin" / "lean").is_file()


class TestCompetitionE2EStaging(unittest.TestCase):
    """Verify the continuous 25-step staging chain and all 13 rejection/recovery scenarios."""

    @unittest.skipUnless(
        _lean_available() or os.environ.get("RTZ_REQUIRE_LEAN") == "1",
        "Pinned Lean 4.14.0 binary unavailable in this CI job (exercised in lean-verification).",
    )
    def test_25_step_continuous_staging_chain(self) -> None:
        report = run_25_step_staging_chain(with_browser=False)
        self.assertTrue(report["passed"], report)
        self.assertEqual(report["steps_passed"], 25)
        self.assertEqual(report["steps_total"], 25)
        self.assertTrue(report["real_repos_untouched"])

        steps = report["steps"]
        self.assertTrue(steps["step_01_read_agent_txt"]["pure_ascii"])
        self.assertTrue(steps["step_03_task_selection"]["tutorial_never_selected"])
        self.assertFalse(steps["step_04_reservation"]["github_issue_opened"])
        self.assertLess(steps["step_06_bounded_search"]["discovered_c1_cost"], 72)
        self.assertGreater(steps["step_06_bounded_search"]["discovered_c1_cost"], 28)
        self.assertEqual(steps["step_08_rtx5070_cpu_reverification"]["cpu_gpu_discrepancy"], 0.0)
        self.assertFalse(steps["step_08_rtx5070_cpu_reverification"]["official_gpu_benchmark_unlocked"])
        self.assertTrue(steps["step_09_local_validation"]["n03_v2_c1_lean_accepted"])
        self.assertTrue(steps["step_09_local_validation"]["o02_v1_lean_accepted"])
        self.assertTrue(steps["step_15_publish_role_automerge"]["production_default_blocked"])
        self.assertEqual(steps["step_17_deterministic_scoring"]["staging_alice_points"], 100)
        self.assertEqual(steps["step_21_independent_reproduction"]["staging_bob_points"], 10)
        self.assertEqual(steps["step_22_superseding_improvement"]["staging_alice_historical_points"], 100)
        self.assertEqual(steps["step_22_superseding_improvement"]["staging_carol_points"], 100)
        self.assertEqual(steps["step_23_withdrawal_and_revalidation"]["c1_status"], "withdrawn")
        self.assertEqual(steps["step_23_withdrawal_and_revalidation"]["c2_status_after_reval"], "verified")
        self.assertEqual(steps["step_23_withdrawal_and_revalidation"]["carol_points_restored"], 100)
        self.assertEqual(steps["step_23_withdrawal_and_revalidation"]["bob_dependent_points_frozen"], 0)
        self.assertEqual(steps["step_24_release_reservation"]["status"], "released")
        self.assertFalse(steps["step_25_next_task_selection"]["substituted_tutorial"])

    @unittest.skipUnless(
        _lean_available() or os.environ.get("RTZ_REQUIRE_LEAN") == "1",
        "Pinned Lean 4.14.0 binary unavailable in this CI job (exercised in lean-verification).",
    )
    def test_13_rejection_and_recovery_scenarios(self) -> None:
        report = run_13_rejection_and_recovery_tests()
        self.assertTrue(report["passed"], report)
        self.assertEqual(report["cases_passed"], 13)
        self.assertEqual(report["cases_total"], 13)

        cases = report["cases"]
        self.assertFalse(cases["01_invalid_mathematics"]["lean_accepted"])
        self.assertEqual(cases["02_incorrect_cost_accounting"]["derived_cost"], 72)
        self.assertEqual(cases["03_duplicate_submission"]["duplicate_status"], "duplicate_candidate")
        self.assertEqual(cases["04_invalid_candidate_representation"]["obean_code"], "obean_wrong_track")
        self.assertEqual(len(cases["05_unauthorised_files"]["rejected"]), 5)
        self.assertEqual(cases["06_stale_parent_and_revision"]["head_sha_status"], "head_sha_changed")
        self.assertEqual(cases["06_stale_parent_and_revision"]["stale_parent_status"], "stale_parent")
        self.assertEqual(cases["07_missing_or_invalid_signature"]["hmac_status"], "invalid_receipt")
        self.assertEqual(cases["08_withdrawn_incumbent_descendant"]["descendant_status"], "suspended")
        self.assertEqual(cases["09_resource_limit_violation"]["oversized_plan_code"], "payload_too_large")
        self.assertEqual(cases["10_concurrent_submissions"]["winner_pr"], 301)
        self.assertEqual(cases["11_manipulated_attribution_and_verdict"]["screen_code"], "self_declared_field")
        self.assertEqual(cases["12_expired_reservation"]["release_reason"], "inactivity")
        self.assertTrue(cases["13_partial_publication_rollback_recovery"]["retry_recovered"])


if __name__ == "__main__":
    unittest.main()
