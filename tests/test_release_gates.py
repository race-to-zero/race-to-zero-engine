# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for mandatory Stage 0–4 fail-closed security release gates."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
import unittest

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
        "security_approver_id": "sec-lead",
        "security_approver_operator_id": "op-sec",
        "security_approver_org_id": "org-sec",
        "security_approver_is_human": True,
        "human_reviewers": [
            {"id": "rev-1", "operator_id": "op-rev-1", "org_id": "org-rev-1", "is_human": True},
            {"id": "rev-2", "operator_id": "op-rev-2", "org_id": "org-rev-2", "is_human": True},
        ],
        "findings": [],
        "checks": checks,
        "autonomous_production_promotion_allowed": autonomous,
    }


class TestSecurityReleaseGates(unittest.TestCase):
    def test_every_stage_passes_only_with_all_genuine_checks(self) -> None:
        self.assertEqual(len(STAGES), 5)
        for stage in STAGES:
            ev = _passing_evidence(stage, autonomous=False)
            res = evaluate_release_gate(stage, ev)
            self.assertEqual(res["status"], "PASS", f"{stage}: {res}")
            self.assertTrue(res["allowed"])
            self.assertEqual(res["functionality_state"], "eligible")

    def test_self_approval_and_same_operator_ai_self_approval_blocked(self) -> None:
        for stage in STAGES:
            ev_same_id = _passing_evidence(stage)
            ev_same_id["security_approver_id"] = "author-dev"
            res = evaluate_release_gate(stage, ev_same_id)
            self.assertEqual(res["status"], "BLOCKED")
            self.assertEqual(res["functionality_state"], "disabled")
            self.assertTrue(any("self_approval_forbidden" in b for b in res["blockers"]))

            ev_same_op = _passing_evidence(stage)
            ev_same_op["security_approver_operator_id"] = "op-author"
            res_op = evaluate_release_gate(stage, ev_same_op)
            self.assertEqual(res_op["status"], "BLOCKED")
            self.assertTrue(any("self_approval_forbidden" in b for b in res_op["blockers"]))

            ev_same_org = _passing_evidence(stage)
            ev_same_org["human_reviewers"] = [
                {"id": "other-agent", "operator_id": "op-author", "org_id": "org-author", "is_human": True},
                {"id": "rev-2", "operator_id": "op-rev-2", "org_id": "org-rev-2", "is_human": True},
            ]
            res_org = evaluate_release_gate(stage, ev_same_org)
            self.assertEqual(res_org["status"], "BLOCKED")
            self.assertTrue(any("self_approval_forbidden" in b for b in res_org["blockers"]))

    def test_unresolved_critical_and_high_findings_blocked(self) -> None:
        for sev in ("critical", "high"):
            ev = _passing_evidence("stage_0_static_website")
            ev["findings"] = [{"id": "SEC-1", "severity": sev, "resolved": False}]
            res = evaluate_release_gate("stage_0_static_website", ev)
            self.assertEqual(res["status"], "BLOCKED")
            self.assertTrue(any("unresolved_critical_or_high_finding" in b for b in res["blockers"]))

        # Resolved critical finding does not block.
        ev_ok = _passing_evidence("stage_0_static_website")
        ev_ok["findings"] = [{"id": "SEC-1", "severity": "critical", "resolved": True}]
        self.assertEqual(evaluate_release_gate("stage_0_static_website", ev_ok)["status"], "PASS")

    def test_missing_human_reviewer_and_missing_evidence_blocked(self) -> None:
        # Missing reviewer blocks Stage 1 (needs 1) and Stage 2/3 (need 2).
        ev_no_rev = _passing_evidence("stage_1_public_intake")
        ev_no_rev["human_reviewers"] = []
        res1 = evaluate_release_gate("stage_1_public_intake", ev_no_rev)
        self.assertEqual(res1["status"], "BLOCKED")
        self.assertTrue(any("independent_human_review_required" in b for b in res1["blockers"]))

        # Two reviewers sharing the same org only count as 1 -> blocked at Stage 2.
        ev_dup_org = _passing_evidence("stage_2_competitive_race")
        ev_dup_org["human_reviewers"] = [
            {"id": "rev-1", "operator_id": "op-1", "org_id": "org-same", "is_human": True},
            {"id": "rev-2", "operator_id": "op-2", "org_id": "org-same", "is_human": True},
        ]
        res2 = evaluate_release_gate("stage_2_competitive_race", ev_dup_org)
        self.assertEqual(res2["status"], "BLOCKED")
        self.assertTrue(any("independent_human_review_required" in b for b in res2["blockers"]))

        # Missing single check or None evidence fails closed.
        ev_missing = _passing_evidence("stage_0_static_website")
        del ev_missing["checks"]["helpers_byte_identical"]  # type: ignore[index]
        res_m = evaluate_release_gate("stage_0_static_website", ev_missing)
        self.assertEqual(res_m["status"], "BLOCKED")
        self.assertIn("helpers_byte_identical", res_m["missing_checks"])
        self.assertEqual(evaluate_release_gate("stage_0_static_website", None)["status"], "BLOCKED")

        # Non-human reviewer rejected.
        ev_bot = _passing_evidence("stage_1_public_intake")
        ev_bot["human_reviewers"] = [{"id": "ai-agent", "operator_id": "op-x", "org_id": "org-x", "is_human": False}]
        self.assertEqual(evaluate_release_gate("stage_1_public_intake", ev_bot)["status"], "BLOCKED")

    def test_stage_4_autonomous_self_promotion_unconditionally_blocked(self) -> None:
        ev_auto = _passing_evidence("stage_4_optimiser_promotion", autonomous=True)
        res = evaluate_release_gate("stage_4_optimiser_promotion", ev_auto)
        self.assertEqual(res["status"], "BLOCKED")
        self.assertFalse(res["allowed"])
        self.assertTrue(any("autonomous_production_promotion_forbidden" in b for b in res["blockers"]))

        ev_missing = _passing_evidence("stage_4_optimiser_promotion")
        del ev_missing["autonomous_production_promotion_allowed"]
        res_missing = evaluate_release_gate("stage_4_optimiser_promotion", ev_missing)
        self.assertEqual(res_missing["status"], "BLOCKED")

    def test_audit_current_repo_gates_honest_live_output_and_cli(self) -> None:
        audit = audit_current_repo_gates()
        self.assertTrue(audit["snapshot"]["intake_paused"])
        self.assertEqual(audit["snapshot"]["open_races_count"], 0)
        self.assertTrue(audit["gpu_default_dispatch_disabled"])
        self.assertFalse(audit["autonomous_production_promotion_allowed"])
        # All stages lacking human sign-offs remain honestly BLOCKED today.
        for stage in (
            "stage_0_static_website",
            "stage_1_public_intake",
            "stage_2_competitive_race",
            "stage_3_gpu_benchmarking",
            "stage_4_optimiser_promotion",
        ):
            self.assertEqual(audit["stages"][stage]["status"], "BLOCKED", stage)
            self.assertEqual(audit["stages"][stage]["functionality_state"], "disabled")

        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(gates_main(["--stage", "all", "--json"]), 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(set(parsed["stages"].keys()), set(STAGES))


if __name__ == "__main__":
    unittest.main()
