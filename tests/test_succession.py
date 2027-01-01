# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for multi-maintainer governance and all 7 succession scenarios."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import unittest

from security.succession import (
    SUCCESSION_SCENARIOS,
    SuccessionError,
    assert_succession_cannot_bypass_verification,
    evaluate_registry_maturity,
    evaluate_steward_quorum,
    evaluate_succession_scenario,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _stewards() -> list[dict[str, object]]:
    return [
        {
            "github_user_id": 100,
            "org_id": "org-founder",
            "operator_id": "op-founder",
            "roles": ["founder", "org_owner"],
            "is_founder": True,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
        {
            "github_user_id": 201,
            "org_id": "org-alpha",
            "operator_id": "op-alpha",
            "roles": ["security_reviewer", "org_owner"],
            "is_founder": False,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
        {
            "github_user_id": 202,
            "org_id": "org-beta",
            "operator_id": "op-beta",
            "roles": ["maintainer", "transparency_witness"],
            "is_founder": False,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
        {
            "github_user_id": 203,
            "org_id": "org-gamma",
            "operator_id": "op-gamma",
            "roles": ["security_reviewer"],
            "is_founder": False,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
    ]


class TestSuccessionGovernance(unittest.TestCase):
    def test_bootstrap_registry_assessed_honestly(self) -> None:
        live = json.loads((REPO_ROOT / "security" / "reviewers.json").read_text(encoding="utf-8"))
        mat = evaluate_registry_maturity(live, now_utc="2026-12-28T17:40:00Z")
        self.assertEqual(mat["policy_mode"], "bootstrap_founder_only")
        self.assertFalse(mat["meets_target_multi_maintainer"])
        # @riatzukiza (10676925) is nominated in security/reviewers.json pending independent attestation;
        # steward_count=2, independent_security_reviewers=1 (structural org check only; still bootstrap_founder_only).
        self.assertEqual(mat["steward_count"], 2)
        self.assertEqual(mat["independent_security_reviewers"], 1)
        self.assertEqual(mat["org_owners_verified"], 0)
        self.assertFalse(mat["hardware_mfa_enforced"])

    def test_quorum_distinct_ids_mfa_role_separation_and_no_unilateral(self) -> None:
        st = _stewards()[1:]  # 3 distinct non-founder stewards
        # 2-of-3 passes
        ok = evaluate_steward_quorum(
            st,
            [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}],
            action={"operation": "policy_update"},
        )
        self.assertTrue(ok["allowed"], ok["blockers"])

        # Unilateral permanent governance change rejected
        uni = evaluate_steward_quorum(
            st,
            [{"github_user_id": 201, "approved": True}],
            action={"operation": "policy_update"},
        )
        self.assertFalse(uni["allowed"])

        # Same org_id / operator_id blocked
        same_org = copy.deepcopy(st)
        same_org[1]["org_id"] = "org-alpha"
        res_org = evaluate_steward_quorum(
            same_org,
            [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}],
        )
        self.assertFalse(res_org["allowed"])

        # Missing hardware MFA blocked
        no_mfa = copy.deepcopy(st)
        no_mfa[0]["hardware_mfa_verified"] = False
        res_mfa = evaluate_steward_quorum(
            no_mfa,
            [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}],
        )
        self.assertFalse(res_mfa["allowed"])

        # L-13: Role separation enforced by default (without passing require_role_separation=True).
        conflicted = copy.deepcopy(st)
        conflicted[2]["roles"] = ["security_reviewer", "release_operator"]
        res_sep = evaluate_steward_quorum(
            conflicted,
            [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}],
        )
        self.assertFalse(res_sep["allowed"])
        self.assertTrue(any("role_separation_violation" in b for b in res_sep["blockers"]))

        # Self-approval (initiator_id) blocked
        res_self = evaluate_steward_quorum(
            st,
            [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}],
            initiator_id=201,
        )
        self.assertFalse(res_self["allowed"])

    def test_all_seven_succession_scenarios(self) -> None:
        self.assertEqual(len(SUCCESSION_SCENARIOS), 7)
        st = _stewards()
        two_ok = [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}]

        # 1. permanent_founder_absence
        r1 = evaluate_succession_scenario("permanent_founder_absence", {"stewards": st, "approvals": two_ok})
        self.assertTrue(r1["allowed"])
        self.assertEqual(r1["status"], "TRANSFERRED")

        # 2. compromised_founder_credentials (unilateral pause allowed; resume needs 2-of-3)
        r2p = evaluate_succession_scenario(
            "compromised_founder_credentials",
            {"stewards": st, "approvals": [{"github_user_id": 201, "approved": True}], "action": {"operation": "pause"}},
        )
        self.assertTrue(r2p["allowed"])
        self.assertEqual(r2p["status"], "FROZEN_SAFE")
        r2r_bad = evaluate_succession_scenario(
            "compromised_founder_credentials",
            {"stewards": st, "approvals": [{"github_user_id": 201, "approved": True}], "action": {"operation": "resume"}},
        )
        self.assertFalse(r2r_bad["allowed"])

        # 3. signing_key_loss_or_compromise
        r3_ok = evaluate_succession_scenario(
            "signing_key_loss_or_compromise",
            {
                "stewards": st,
                "approvals": two_ok,
                "old_key_revoked": True,
                "history_resigned": False,
                "witness_attested": True,
            },
        )
        self.assertTrue(r3_ok["allowed"])
        r3_resign = evaluate_succession_scenario(
            "signing_key_loss_or_compromise",
            {
                "stewards": st,
                "approvals": two_ok,
                "old_key_revoked": True,
                "history_resigned": True,
                "witness_attested": True,
            },
        )
        self.assertFalse(r3_resign["allowed"])

        # 4. revoked_or_unavailable_maintainer
        r4 = evaluate_succession_scenario(
            "revoked_or_unavailable_maintainer",
            {"stewards": st[:2], "approvals": [{"github_user_id": 100, "approved": True}]},
        )
        self.assertFalse(r4["allowed"])
        self.assertEqual(r4["status"], "FROZEN_BELOW_QUORUM")

        # 5. governance_dispute
        r5 = evaluate_succession_scenario(
            "governance_dispute",
            {"stewards": st, "approvals": [{"github_user_id": 201, "approved": True}]},
        )
        self.assertFalse(r5["allowed"])
        self.assertEqual(r5["status"], "FROZEN_DISPUTE")

        # 6. expired_reviewer_registry
        r6 = evaluate_succession_scenario(
            "expired_reviewer_registry",
            {"stewards": st, "approvals": two_ok, "registry_expired": True},
        )
        self.assertFalse(r6["allowed"])

        # 7. canonical_github_org_loss
        r7_bad = evaluate_succession_scenario(
            "canonical_github_org_loss",
            {
                "stewards": st,
                "approvals": two_ok,
                "continuity_manifest_signed_by_offline_keys": False,
                "new_org_verified_out_of_band": True,
            },
        )
        self.assertFalse(r7_bad["allowed"])
        r7_ok = evaluate_succession_scenario(
            "canonical_github_org_loss",
            {
                "stewards": st,
                "approvals": two_ok,
                "continuity_manifest_signed_by_offline_keys": True,
                "new_org_verified_out_of_band": True,
            },
        )
        self.assertTrue(r7_ok["allowed"])

    def test_succession_cannot_bypass_verification(self) -> None:
        for flag in (
            "skip_lean_proofs",
            "accept_unverified_records",
            "disable_axiom_checks",
            "allow_self_approval",
            "enable_autonomous_production_promotion",
            "bypass_quorum",
            "self_approved",
            "autonomous_production_promotion_allowed",
        ):
            with self.assertRaises(SuccessionError):
                assert_succession_cannot_bypass_verification({flag: True})
            res = evaluate_succession_scenario(
                "permanent_founder_absence",
                {
                    "stewards": _stewards(),
                    "approvals": [{"github_user_id": 201, "approved": True}, {"github_user_id": 202, "approved": True}],
                    "action": {flag: True},
                },
            )
            self.assertFalse(res["allowed"])
            self.assertEqual(res["status"], "BLOCKED")


if __name__ == "__main__":
    unittest.main()
