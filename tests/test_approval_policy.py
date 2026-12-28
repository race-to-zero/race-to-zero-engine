# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the enforceable 14-operation approval policy matrix."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import unittest

from security.approval_policy import (
    AUTOMATED_OPERATIONAL_OPERATIONS,
    PROTECTED_HUMAN_OPERATIONS,
    ApprovalPolicyError,
    assert_operation_allowed,
    assert_policy_consistent_with_release,
    load_approval_policy,
    validate_approval_policy,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestApprovalPolicy(unittest.TestCase):
    def test_live_policy_covers_all_fourteen_operations_and_validates(self) -> None:
        pol = load_approval_policy()
        self.assertEqual(validate_approval_policy(pol), [])
        self.assertEqual(pol["schema_version"], "rtz-approval-policy-v1")
        ops = pol["operations"]
        self.assertEqual(len(ops), 14)
        self.assertEqual(len(AUTOMATED_OPERATIONAL_OPERATIONS), 6)
        self.assertEqual(len(PROTECTED_HUMAN_OPERATIONS), 7)
        self.assertEqual(ops["static_website_launch"]["human_approval"], "founder_only_initially")
        self.assertEqual(ops["static_website_launch"]["graduates_to"], "multi_maintainer_quorum")
        for op in AUTOMATED_OPERATIONAL_OPERATIONS:
            expected_status = (
                "disabled_by_policy"
                if op == "approved_gpu_benchmarking"
                else (
                    "disabled_pending_prerequisites"
                    if op == "optimiser_discovery"
                    else "active_stage_2_bootstrap_founder_governed"
                )
            )
            self.assertEqual(ops[op]["production_status"], expected_status, op)
            self.assertTrue(ops[op]["cannot_modify_trusted_software"])
        for op in PROTECTED_HUMAN_OPERATIONS:
            self.assertEqual(ops[op]["human_approval"], "required")
            self.assertTrue(ops[op]["cannot_be_automated"])
            self.assertTrue(ops[op]["requires_multi_maintainer_target"])

    def test_automation_ai_and_bots_blocked_from_protected_and_launch_ops(self) -> None:
        pol = load_approval_policy()
        for actor in ("automation", "ai_agent", "bot"):
            for op in PROTECTED_HUMAN_OPERATIONS + ("static_website_launch",):
                with self.assertRaises(ApprovalPolicyError, msg=f"{actor} -> {op}"):
                    assert_operation_allowed(op, actor_kind=actor, policy=pol)

        # Human founder allowed for initial Stage 0 launch under bootstrap_founder_only.
        res = assert_operation_allowed("static_website_launch", actor_kind="human_founder", policy=pol)
        self.assertTrue(res["allowed"])

        # Non-founder maintainer cannot satisfy bootstrap_founder_only Stage 0 launch alone.
        with self.assertRaises(ApprovalPolicyError):
            assert_operation_allowed("static_website_launch", actor_kind="human_maintainer", policy=pol)

        # Routine automated lane remains data-only and cannot modify trusted software.
        for op in AUTOMATED_OPERATIONAL_OPERATIONS:
            r = assert_operation_allowed(op, actor_kind="automation", policy=pol)
            self.assertTrue(r["cannot_modify_trusted_software"])
            expected_status = (
                "disabled_by_policy"
                if op == "approved_gpu_benchmarking"
                else (
                    "disabled_pending_prerequisites"
                    if op == "optimiser_discovery"
                    else "active_stage_2_bootstrap_founder_governed"
                )
            )
            self.assertEqual(r["production_status"], expected_status)

    def test_cross_artifact_policy_consistency_checks(self) -> None:
        pol = load_approval_policy()
        reg = json.loads((REPO_ROOT / "security" / "reviewers.json").read_text(encoding="utf-8"))
        dec = {"policy_mode": "bootstrap_founder_only"}
        self.assertEqual(
            assert_policy_consistent_with_release(pol, reg, dec, "stage_0_static_website", strict_exact_mode=True),
            [],
        )
        # Stage 1 rejects bootstrap_founder_only.
        s1_errs = assert_policy_consistent_with_release(pol, reg, dec, "stage_1_public_intake", strict_exact_mode=True)
        self.assertTrue(any("bootstrap_founder_only_forbidden_for_stage" in e for e in s1_errs))

        # Graduated policy blocks weaker bootstrap_founder_only decision/registry.
        grad_pol = copy.deepcopy(pol)
        grad_pol["operations"]["static_website_launch"]["policy_mode"] = "multi_maintainer_quorum"
        grad_errs = assert_policy_consistent_with_release(grad_pol, reg, dec, "stage_0_static_website", strict_exact_mode=False)
        self.assertTrue(any("approval_policy_mismatch" in e for e in grad_errs))

    def test_consistency_with_capabilities_json(self) -> None:
        from security.approval_policy import (
            ORGANISATIONAL_MATURITY_PREREQUISITES,
            SCIENTIFIC_VERIFICATION_PREREQUISITES,
            TECHNICAL_SECURITY_PREREQUISITES,
            assert_approval_policy_matches_capabilities,
            assert_governance_mode_consistent,
        )
        from security.capabilities import load_capabilities

        pol = load_approval_policy()
        caps = load_capabilities()
        reg = json.loads((REPO_ROOT / "security" / "reviewers.json").read_text(encoding="utf-8"))
        self.assertEqual(assert_approval_policy_matches_capabilities(pol, caps), [])
        self.assertEqual(assert_governance_mode_consistent(pol, registry=reg, capabilities_doc=caps), [])
        self.assertEqual(pol["governance_mode"], "bootstrap_founder_governed")
        self.assertEqual(pol["target_governance_mode"], "established_decentralised")
        self.assertEqual(reg["governance_mode"], "bootstrap_founder_governed")
        self.assertEqual(caps["governance_mode"], "bootstrap_founder_governed")
        # Three-pillar invariants
        pillars = pol["prerequisite_pillars"]
        self.assertTrue(pillars["technical_security_prerequisites"]["mandatory_in_bootstrap"])
        self.assertTrue(pillars["technical_security_prerequisites"]["mandatory_in_established"])
        self.assertTrue(pillars["scientific_verification_prerequisites"]["mandatory_in_bootstrap"])
        self.assertTrue(pillars["scientific_verification_prerequisites"]["mandatory_in_established"])
        self.assertFalse(pillars["organisational_maturity_prerequisites"]["mandatory_in_bootstrap"])
        self.assertTrue(pillars["organisational_maturity_prerequisites"]["mandatory_in_established"])
        self.assertEqual(tuple(pillars["technical_security_prerequisites"]["items"]), TECHNICAL_SECURITY_PREREQUISITES)
        self.assertEqual(tuple(pillars["scientific_verification_prerequisites"]["items"]), SCIENTIFIC_VERIFICATION_PREREQUISITES)
        self.assertEqual(tuple(pillars["organisational_maturity_prerequisites"]["items"]), ORGANISATIONAL_MATURITY_PREREQUISITES)
        # Bootstrap matrix & graduation criteria invariants
        bm = pol["bootstrap_approval_matrix"]
        self.assertEqual(len(bm["automatic_data_lane"]["operations"]), 9)
        self.assertTrue(bm["automatic_data_lane"]["cannot_modify_trusted_software"])
        self.assertEqual(bm["founder_authorisation_required"]["accountable_login"], "Chokyotager")
        self.assertEqual(bm["founder_authorisation_required"]["accountable_github_user_id"], 39216971)
        self.assertEqual(len(bm["founder_authorisation_required"]["operations"]), 6)
        self.assertEqual(len(bm["disabled_by_policy"]["operations"]), 2)
        grad = pol["established_decentralised_graduation_criteria"]
        self.assertEqual(grad["steward_quorum_required"], 3)
        self.assertEqual(grad["steward_count_target"], 5)
        self.assertFalse(grad["auto_grant_from_points_or_volume"])

        bad_pol = copy.deepcopy(pol)
        bad_pol["operations"]["approved_gpu_benchmarking"]["production_status"] = "disabled_pending_prerequisites"
        errs = assert_approval_policy_matches_capabilities(bad_pol, caps)
        self.assertIn("approval_policy_gpu_status_mismatch:expected_disabled_by_policy", errs)

        bad_reg = copy.deepcopy(reg)
        bad_reg["governance_mode"] = "established_decentralised"
        gm_errs = assert_governance_mode_consistent(pol, registry=bad_reg, capabilities_doc=caps)
        self.assertTrue(any("governance_mode_mismatch:registry=" in e for e in gm_errs))


if __name__ == "__main__":
    unittest.main()
