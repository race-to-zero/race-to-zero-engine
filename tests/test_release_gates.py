# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for mandatory Stage 0–4 fail-closed security release gates."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
import unittest
from unittest.mock import patch

from security.release_gates import (
    STAGE_CHECKS,
    STAGES,
    audit_current_repo_gates,
    evaluate_release_gate,
    main as gates_main,
)


def _passing_evidence(stage: str, *, autonomous: bool = False) -> dict[str, object]:
    checks = {name: True for name in STAGE_CHECKS[stage]}
    return {
        "author_id": "author-dev",
        "author_operator_id": "op-author",
        "author_org_id": "org-author",
        "security_approver_id": "human-sec-lead",
        "security_approver_operator_id": "op-sec",
        "security_approver_org_id": "org-sec",
        "security_approver_is_human": True,
        "ai_security_review_passed": True,
        "human_reviewers": [
            {"id": "rev-1", "operator_id": "op-rev-1", "org_id": "org-rev-1", "is_human": True},
            {"id": "rev-2", "operator_id": "op-rev-2", "org_id": "org-rev-2", "is_human": True},
        ],
        "findings": [],
        "checks": checks,
        "autonomous_production_promotion_allowed": autonomous,
    }


class TestSecurityReleaseGates(unittest.TestCase):
    def test_every_stage_passes_only_with_distinct_human_security_approver_and_checks(self) -> None:
        self.assertEqual(len(STAGES), 5)
        for stage in STAGES:
            ev = _passing_evidence(stage, autonomous=False)
            res = evaluate_release_gate(stage, ev)
            self.assertEqual(res["decision"], "PASS", f"{stage}: {res}")
            self.assertEqual(res["status"], "PASS")
            self.assertTrue(res["allowed"])
            self.assertEqual(res["functionality_state"], "eligible")
            self.assertEqual(res["ai_security_review_status"], "passed")
            self.assertEqual(res["independent_human_security_approvals"], 1)

    def test_ai_only_security_review_never_satisfies_human_security_approval(self) -> None:
        for stage in STAGES:
            # Case A: AI passed, independent_human_security_approval False.
            ev = _passing_evidence(stage)
            ev["checks"]["independent_human_security_approval"] = False  # type: ignore[index]
            ev["security_approver_is_human"] = False
            res = evaluate_release_gate(stage, ev)
            self.assertEqual(res["decision"], "BLOCKED", stage)
            self.assertEqual(res["ai_security_review_status"], "passed")
            self.assertEqual(res["independent_human_security_approvals"], 0)
            self.assertTrue(
                any("independent_human_security_approval_required" in b for b in res["blockers"])
            )

            # Case B: check flag True but no human approver identity.
            ev_missing_id = _passing_evidence(stage)
            ev_missing_id["security_approver_id"] = ""
            res2 = evaluate_release_gate(stage, ev_missing_id)
            self.assertEqual(res2["decision"], "BLOCKED", stage)
            self.assertTrue(
                any("independent_human_security_approval_required" in b for b in res2["blockers"])
            )

    def test_self_approval_and_same_operator_ai_self_approval_blocked(self) -> None:
        for stage in STAGES:
            ev_same_id = _passing_evidence(stage)
            ev_same_id["security_approver_id"] = "author-dev"
            res = evaluate_release_gate(stage, ev_same_id)
            self.assertEqual(res["decision"], "BLOCKED")
            self.assertEqual(res["functionality_state"], "disabled")
            self.assertTrue(any("self_approval_forbidden" in b for b in res["blockers"]))

            ev_same_op = _passing_evidence(stage)
            ev_same_op["security_approver_operator_id"] = "op-author"
            res_op = evaluate_release_gate(stage, ev_same_op)
            self.assertEqual(res_op["decision"], "BLOCKED")
            self.assertTrue(any("self_approval_forbidden" in b for b in res_op["blockers"]))

            ev_same_org = _passing_evidence(stage)
            ev_same_org["human_reviewers"] = [
                {"id": "other-agent", "operator_id": "op-author", "org_id": "org-author", "is_human": True},
                {"id": "rev-2", "operator_id": "op-rev-2", "org_id": "org-rev-2", "is_human": True},
            ]
            res_org = evaluate_release_gate(stage, ev_same_org)
            self.assertEqual(res_org["decision"], "BLOCKED")
            self.assertTrue(any("self_approval_forbidden" in b for b in res_org["blockers"]))

    def test_unresolved_critical_and_high_findings_blocked(self) -> None:
        for sev in ("critical", "high"):
            ev = _passing_evidence("stage_0_static_website")
            ev["findings"] = [{"id": "SEC-1", "severity": sev, "resolved": False}]
            res = evaluate_release_gate("stage_0_static_website", ev)
            self.assertEqual(res["decision"], "BLOCKED")
            self.assertTrue(any("unresolved_critical_or_high_finding" in b for b in res["blockers"]))

        ev_ok = _passing_evidence("stage_0_static_website")
        ev_ok["findings"] = [{"id": "SEC-1", "severity": "critical", "resolved": True}]
        self.assertEqual(evaluate_release_gate("stage_0_static_website", ev_ok)["decision"], "PASS")

    def test_missing_human_reviewer_and_missing_evidence_blocked(self) -> None:
        ev_no_rev = _passing_evidence("stage_1_public_intake")
        ev_no_rev["human_reviewers"] = []
        res1 = evaluate_release_gate("stage_1_public_intake", ev_no_rev)
        self.assertEqual(res1["decision"], "BLOCKED")
        self.assertTrue(any("independent_human_review_required" in b for b in res1["blockers"]))

        ev_dup_org = _passing_evidence("stage_2_competitive_race")
        ev_dup_org["human_reviewers"] = [
            {"id": "rev-1", "operator_id": "op-1", "org_id": "org-same", "is_human": True},
            {"id": "rev-2", "operator_id": "op-2", "org_id": "org-same", "is_human": True},
        ]
        res2 = evaluate_release_gate("stage_2_competitive_race", ev_dup_org)
        self.assertEqual(res2["decision"], "BLOCKED")
        self.assertTrue(any("independent_human_review_required" in b for b in res2["blockers"]))

        ev_missing = _passing_evidence("stage_0_static_website")
        del ev_missing["checks"]["helpers_byte_identical"]  # type: ignore[index]
        res_m = evaluate_release_gate("stage_0_static_website", ev_missing)
        self.assertEqual(res_m["decision"], "BLOCKED")
        self.assertIn("helpers_byte_identical", res_m["missing_checks"])
        self.assertEqual(evaluate_release_gate("stage_0_static_website", None)["decision"], "BLOCKED")

        ev_bot = _passing_evidence("stage_1_public_intake")
        ev_bot["human_reviewers"] = [{"id": "ai-agent", "operator_id": "op-x", "org_id": "org-x", "is_human": False}]
        self.assertEqual(evaluate_release_gate("stage_1_public_intake", ev_bot)["decision"], "BLOCKED")

    def test_stage_4_autonomous_self_promotion_unconditionally_blocked(self) -> None:
        ev_auto = _passing_evidence("stage_4_optimiser_promotion", autonomous=True)
        res = evaluate_release_gate("stage_4_optimiser_promotion", ev_auto)
        self.assertEqual(res["decision"], "BLOCKED")
        self.assertFalse(res["allowed"])
        self.assertTrue(any("autonomous_production_promotion_forbidden" in b for b in res["blockers"]))

        ev_missing = _passing_evidence("stage_4_optimiser_promotion")
        del ev_missing["autonomous_production_promotion_allowed"]
        self.assertEqual(evaluate_release_gate("stage_4_optimiser_promotion", ev_missing)["decision"], "BLOCKED")

    def test_audit_current_repo_gates_and_expect_blocked_cli(self) -> None:
        audit = audit_current_repo_gates()
        self.assertTrue(audit["snapshot"]["intake_paused"])
        self.assertEqual(audit["snapshot"]["open_races_count"], 0)
        self.assertTrue(audit["gpu_default_dispatch_disabled"])
        self.assertFalse(audit["autonomous_production_promotion_allowed"])
        self.assertEqual(audit["independent_human_security_approvals"], 0)

        for stage in STAGES:
            self.assertEqual(audit["stages"][stage]["decision"], "BLOCKED", stage)
            self.assertEqual(audit["stages"][stage]["functionality_state"], "disabled")

        all_csv = ",".join(STAGES)
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = gates_main(["--stage", "all", "--expect-blocked-stages", all_csv, "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertTrue(parsed["expected_blocked_check"]["passed"])

        # Confirm CLI exits 1 if a stage unexpectedly reports PASS.
        fake_audit = json.loads(json.dumps(audit))
        fake_audit["stages"]["stage_1_public_intake"]["status"] = "PASS"
        fake_audit["stages"]["stage_1_public_intake"]["decision"] = "PASS"
        fake_audit["stages"]["stage_1_public_intake"]["allowed"] = True
        buf2 = io.StringIO()
        with patch("security.release_gates.audit_current_repo_gates", return_value=fake_audit):
            with redirect_stdout(buf2):
                rc_fail = gates_main(["--stage", "all", "--expect-blocked-stages", "stage_1_public_intake"])
        self.assertEqual(rc_fail, 1)


if __name__ == "__main__":
    unittest.main()
