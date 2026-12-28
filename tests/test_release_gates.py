# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for behavioural Stage 0–4 release gates and GitHub approval verifier."""

from __future__ import annotations

import copy
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from security.release_gates import (
    STAGE_CHECKS,
    STAGES,
    audit_current_repo_gates,
    evaluate_release_gate,
    evaluate_release_readiness,
    main as gates_main,
    verify_github_approval_evidence,
)
from security.release_rehearsal import _build_baseline_fixture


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
    def test_every_stage_passes_only_with_full_reconciled_prerequisites(self) -> None:
        self.assertEqual(len(STAGES), 5)
        # Stage 4 must include all Stage 2 prerequisites.
        self.assertTrue(set(STAGE_CHECKS["stage_2_competitive_race"]).issubset(set(STAGE_CHECKS["stage_4_optimiser_promotion"])))
        for stage in STAGES:
            ev = _passing_evidence(stage, autonomous=False)
            res = evaluate_release_gate(stage, ev)
            self.assertEqual(res["decision"], "PASS", f"{stage}: {res}")
            self.assertTrue(res["allowed"])
            self.assertEqual(res["functionality_state"], "eligible")
            self.assertEqual(res["ai_security_review_status"], "passed")
            self.assertEqual(res["independent_human_security_approvals"], 1)

    def test_ai_only_review_never_satisfies_human_security_approval(self) -> None:
        for stage in STAGES:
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

    def test_self_approval_and_unresolved_findings_blocked(self) -> None:
        for stage in STAGES:
            ev_same = _passing_evidence(stage)
            ev_same["security_approver_id"] = "author-dev"
            res = evaluate_release_gate(stage, ev_same)
            self.assertEqual(res["decision"], "BLOCKED")
            self.assertTrue(any("self_approval_forbidden" in b for b in res["blockers"]))

        for sev in ("critical", "high"):
            ev_f = _passing_evidence("stage_0_static_website")
            ev_f["findings"] = [{"id": "SEC-1", "severity": sev, "resolved": False}]
            self.assertEqual(evaluate_release_gate("stage_0_static_website", ev_f)["decision"], "BLOCKED")

    def test_stage_4_blocks_autonomous_promo_and_missing_stage_2(self) -> None:
        ev_auto = _passing_evidence("stage_4_optimiser_promotion", autonomous=True)
        res = evaluate_release_gate("stage_4_optimiser_promotion", ev_auto)
        self.assertEqual(res["decision"], "BLOCKED")
        self.assertTrue(any("autonomous_production_promotion_forbidden" in b for b in res["blockers"]))

        ev_no_s2 = _passing_evidence("stage_4_optimiser_promotion", autonomous=False)
        del ev_no_s2["checks"]["maturity_level_4_plus"]  # type: ignore[index]
        res2 = evaluate_release_gate("stage_4_optimiser_promotion", ev_no_s2)
        self.assertEqual(res2["decision"], "BLOCKED")
        self.assertIn("maturity_level_4_plus", res2["missing_checks"])

    def test_github_approval_verifier_and_readiness_cli(self) -> None:
        fix = _build_baseline_fixture()
        gh = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            fix["github_reviews"],
            dispatcher_login=fix["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertTrue(gh["verified"])
        self.assertTrue(gh["security_approver_approved"])
        self.assertTrue(gh["founder_approved"])
        self.assertEqual(gh["qualifying_count"], 2)

        # Duplicate org review is rejected as duplicate_user_or_org.
        dup_fix = copy.deepcopy(fix)
        dup_fix["decision"]["authorized_human_reviewers"][1]["org_id"] = "org-security"
        gh_dup = verify_github_approval_evidence(
            dup_fix["decision"],
            dup_fix["github_pr"],
            dup_fix["github_reviews"],
            dispatcher_login=dup_fix["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(gh_dup["qualifying_count"], 1)
        self.assertFalse(gh_dup["verified"])

        # M-06: Subsequent CHANGES_REQUESTED or DISMISSED revokes earlier APPROVED; COMMENTED does not.
        rev_cr = copy.deepcopy(fix["github_reviews"])
        rev_cr[0]["submitted_at"] = "2026-12-28T15:10:00Z"
        rev_cr.append(
            {
                "id": 99,
                "state": "CHANGES_REQUESTED",
                "commit_id": fix["decision"]["site_repo_commit_sha"],
                "submitted_at": "2026-12-28T15:20:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_cr = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_cr,
            dispatcher_login=fix["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertFalse(gh_cr["verified"])
        self.assertEqual(gh_cr["qualifying_count"], 1)
        self.assertTrue(
            any(r["reason"] == "revoked_by_latest_review:CHANGES_REQUESTED" for r in gh_cr["rejected_reviews"])
        )

        rev_dis = copy.deepcopy(fix["github_reviews"])
        rev_dis[0]["submitted_at"] = "2026-12-28T15:10:00Z"
        rev_dis.append(
            {
                "id": 100,
                "state": "DISMISSED",
                "commit_id": fix["decision"]["site_repo_commit_sha"],
                "submitted_at": "2026-12-28T15:21:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_dis = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_dis,
            dispatcher_login=fix["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertFalse(gh_dis["verified"])
        self.assertTrue(
            any(r["reason"] == "revoked_by_latest_review:DISMISSED" for r in gh_dis["rejected_reviews"])
        )

        rev_cmt = copy.deepcopy(fix["github_reviews"])
        rev_cmt[0]["submitted_at"] = "2026-12-28T15:10:00Z"
        rev_cmt.append(
            {
                "id": 101,
                "state": "COMMENTED",
                "commit_id": fix["decision"]["site_repo_commit_sha"],
                "submitted_at": "2026-12-28T15:22:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_cmt = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_cmt,
            dispatcher_login=fix["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertTrue(gh_cmt["verified"])
        self.assertEqual(gh_cmt["qualifying_count"], 2)

        # Re-approval after CHANGES_REQUESTED restores APPROVED.
        rev_reapp = copy.deepcopy(rev_cr)
        rev_reapp.append(
            {
                "id": 102,
                "state": "APPROVED",
                "commit_id": fix["decision"]["site_repo_commit_sha"],
                "submitted_at": "2026-12-28T15:25:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_reapp = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_reapp,
            dispatcher_login=fix["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertTrue(gh_reapp["verified"])

        # CLI evaluate-release returns 0 on valid synthetic Stage 0 fixture.
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            def _canon_bytes(obj: object) -> bytes:
                return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")

            (p / "decision.json").write_bytes(_canon_bytes(fix["decision"]))
            (p / "pr.json").write_bytes(_canon_bytes(fix["github_pr"]))
            (p / "reviews.json").write_bytes(_canon_bytes(fix["github_reviews"]))
            (p / "test_evidence.json").write_bytes(_canon_bytes(fix["test_evidence"]))
            (p / "artifact_manifest.json").write_bytes(_canon_bytes(fix["artifact_manifest"]))
            (p / "artifact_evidence.json").write_bytes(_canon_bytes(fix["artifact_evidence"]))
            (p / "snapshot.json").write_bytes(fix["snapshot_bytes"])
            (p / "dist.tar").write_bytes(fix["artifact_tar_bytes"])
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = gates_main(
                    [
                        "--mode", "evaluate-release",
                        "--stage", "stage_0_static_website",
                        "--decision", str(p / "decision.json"),
                        "--pr", str(p / "pr.json"),
                        "--reviews", str(p / "reviews.json"),
                        "--test-evidence", str(p / "test_evidence.json"),
                        "--artifact-manifest", str(p / "artifact_manifest.json"),
                        "--artifact-evidence", str(p / "artifact_evidence.json"),
                        "--snapshot", str(p / "snapshot.json"),
                        "--artifact-tar", str(p / "dist.tar"),
                        "--dispatcher", fix["dispatcher_login"],
                        "--now-utc", "2026-12-28T15:30:00Z",
                        "--json",
                    ]
                )
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(buf.getvalue())["decision"], "PASS")

    def test_audit_current_repo_gates_runs_real_behavioural_probes(self) -> None:
        audit = audit_current_repo_gates()
        obs = audit["observations"]
        # Real behavioural probes ran and passed!
        self.assertIn("behaviourally", obs["comms_safety_behaviour_verified"])
        self.assertIn("reduced to 0", obs["privacy_sanitizer_behaviour_verified"])
        self.assertIn("dup/over-cost/over-window", obs["fairness_caps_behaviour_verified"])
        self.assertIn("35 training backward races match", obs["contract_drift_zero"])
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("comms_safety_behaviour_verified"))
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("privacy_sanitizer_behaviour_verified"))
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("fairness_caps_behaviour_verified"))
        self.assertEqual(audit["independent_human_security_approvals"], 0)
        for stage in STAGES:
            self.assertEqual(audit["stages"][stage]["decision"], "BLOCKED", stage)

        all_csv = ",".join(STAGES)
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(gates_main(["--stage", "all", "--expect-blocked-stages", all_csv]), 0)

        fake_audit = json.loads(json.dumps(audit))
        fake_audit["stages"]["stage_1_public_intake"]["status"] = "PASS"
        fake_audit["stages"]["stage_1_public_intake"]["allowed"] = True
        buf2 = io.StringIO()
        with patch("security.release_gates.audit_current_repo_gates", return_value=fake_audit):
            with redirect_stdout(buf2):
                self.assertEqual(gates_main(["--stage", "all", "--expect-blocked-stages", "stage_1_public_intake"]), 1)


if __name__ == "__main__":
    unittest.main()
