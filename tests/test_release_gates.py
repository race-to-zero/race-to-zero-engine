# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for behavioural Stage 0–4 release gates and GitHub approval verifier."""

from __future__ import annotations

import copy
import hashlib
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from security.release_gates import (
    REVIEWER_REGISTRY_SCHEMA_VERSION,
    STAGE_0_REQUIRED_TEST_CHECKS,
    STAGE_CHECKS,
    STAGES,
    TRUSTED_CANDIDATE_WORKFLOW,
    audit_current_repo_gates,
    evaluate_release_gate,
    evaluate_release_readiness,
    main as gates_main,
    validate_reviewer_registry,
    verify_attestation_statement,
    verify_github_approval_evidence,
)
from security.release_rehearsal import _build_baseline_fixture


def _canon_bytes(obj: object) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def _sample_registry(*, alice_status: str = "active", include_alice: bool = True) -> dict[str, object]:
    reviewers: list[dict[str, object]] = []
    if include_alice:
        reviewers.append(
            {
                "github_login": "sec-human-alice",
                "github_user_id": 1001,
                "org_id": "org-security",
                "roles": ["security_approver", "reviewer"],
                "status": alice_status,
                "added_by_pr": 1,
                "revoked_utc": "2026-12-28T15:15:00Z" if alice_status == "revoked" else None,
            }
        )
    reviewers.append(
        {
            "github_login": "founder-human-bob",
            "github_user_id": 1002,
            "org_id": "org-founder",
            "roles": ["founder", "reviewer"],
            "status": "active",
            "added_by_pr": None,
            "revoked_utc": None,
        }
    )
    return {
        "schema_version": REVIEWER_REGISTRY_SCHEMA_VERSION,
        "governance_policy": {
            "min_distinct_orgs": 2,
            "ai_or_bot_allowed": False,
            "self_approval_allowed": False,
            "require_reviewed_pr": True,
        },
        "reviewers": reviewers,
    }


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
            (p / "decision.json").write_bytes(_canon_bytes(fix["decision"]))
            (p / "pr.json").write_bytes(_canon_bytes(fix["github_pr"]))
            (p / "reviews.json").write_bytes(_canon_bytes(fix["github_reviews"]))
            (p / "test_evidence.json").write_bytes(_canon_bytes(fix["test_evidence"]))
            (p / "artifact_manifest.json").write_bytes(_canon_bytes(fix["artifact_manifest"]))
            (p / "artifact_evidence.json").write_bytes(_canon_bytes(fix["artifact_evidence"]))
            (p / "reviewer_registry.json").write_bytes(_canon_bytes(_sample_registry()))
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
                        "--reviewer-registry", str(p / "reviewer_registry.json"),
                        "--snapshot", str(p / "snapshot.json"),
                        "--artifact-tar", str(p / "dist.tar"),
                        "--dispatcher", fix["dispatcher_login"],
                        "--now-utc", "2026-12-28T15:30:00Z",
                        "--json",
                    ]
                )
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(buf.getvalue())["decision"], "PASS")

    def test_stage0_required_test_checks_and_findings_enforced(self) -> None:
        base = _build_baseline_fixture()
        for req_chk in STAGE_0_REQUIRED_TEST_CHECKS:
            for mode in ("omit", "false"):
                fix = copy.deepcopy(base)
                if mode == "omit":
                    del fix["test_evidence"]["checks"][req_chk]
                else:
                    fix["test_evidence"]["checks"][req_chk] = False
                fix["decision"]["test_evidence_sha256"] = hashlib.sha256(_canon_bytes(fix["test_evidence"])).hexdigest()
                res = evaluate_release_readiness(
                    "stage_0_static_website",
                    decision=fix["decision"],
                    github_pr=fix["github_pr"],
                    github_reviews=fix["github_reviews"],
                    test_evidence=fix["test_evidence"],
                    artifact_manifest=fix["artifact_manifest"],
                    artifact_evidence=fix["artifact_evidence"],
                    reviewer_registry=_sample_registry(),
                    snapshot_bytes=fix["snapshot_bytes"],
                    artifact_tar_bytes=fix["artifact_tar_bytes"],
                    dispatcher_login=fix["dispatcher_login"],
                    now_utc="2026-12-28T15:30:00Z",
                )
                self.assertEqual(res["decision"], "BLOCKED", f"{req_chk}:{mode}")
                self.assertTrue(
                    any(f"mandatory_stage0_test_check_failed_or_missing:{req_chk}" in b for b in res["blockers"]),
                    res["blockers"],
                )

        fix_hi = copy.deepcopy(base)
        fix_hi["test_evidence"]["findings"] = [{"id": "SEC-HI-9", "severity": "high", "resolved": False}]
        fix_hi["decision"]["test_evidence_sha256"] = hashlib.sha256(_canon_bytes(fix_hi["test_evidence"])).hexdigest()
        res_hi = evaluate_release_readiness(
            "stage_0_static_website",
            decision=fix_hi["decision"],
            github_pr=fix_hi["github_pr"],
            github_reviews=fix_hi["github_reviews"],
            test_evidence=fix_hi["test_evidence"],
            artifact_manifest=fix_hi["artifact_manifest"],
            artifact_evidence=fix_hi["artifact_evidence"],
            reviewer_registry=_sample_registry(),
            snapshot_bytes=fix_hi["snapshot_bytes"],
            artifact_tar_bytes=fix_hi["artifact_tar_bytes"],
            dispatcher_login=fix_hi["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_hi["decision"], "BLOCKED")
        self.assertTrue(any("unresolved_critical_or_high_finding:SEC-HI-9" in b for b in res_hi["blockers"]))

    def test_verify_attestation_statement_slsa_v1_strict(self) -> None:
        repo = "race-to-zero/race-to-zero.github.io"
        sha = "a" * 40
        digest = "b" * 64
        run_id = 123
        valid_stmt = {
            "predicateType": "https://slsa.dev/provenance/v1",
            "subject": [{"name": "artifact.tar", "digest": {"sha256": digest}}],
            "predicate": {
                "buildDefinition": {
                    "externalParameters": {
                        "workflow": {
                            "repository": repo,
                            "path": TRUSTED_CANDIDATE_WORKFLOW,
                            "ref": sha,
                        }
                    },
                    "resolvedDependencies": [
                        {"uri": f"git+https://github.com/{repo}", "digest": {"gitCommit": sha}}
                    ],
                },
                "runDetails": {
                    "metadata": {
                        "invocationId": f"https://github.com/{repo}/actions/runs/{run_id}/attempts/1"
                    }
                },
            },
        }
        ok = verify_attestation_statement(
            valid_stmt,
            expected_repo=repo,
            expected_commit_sha=sha,
            expected_run_id=run_id,
            expected_digest=digest,
        )
        self.assertTrue(ok["verified"], ok["blockers"])

        # Wrong predicateType
        s_pred = copy.deepcopy(valid_stmt)
        s_pred["predicateType"] = "https://example.invalid/fake"
        self.assertFalse(verify_attestation_statement(s_pred, expected_repo=repo, expected_commit_sha=sha, expected_run_id=run_id, expected_digest=digest)["verified"])

        # Wrong workflow.path
        s_wf = copy.deepcopy(valid_stmt)
        s_wf["predicate"]["buildDefinition"]["externalParameters"]["workflow"]["path"] = ".github/workflows/other.yml"
        self.assertFalse(verify_attestation_statement(s_wf, expected_repo=repo, expected_commit_sha=sha, expected_run_id=run_id, expected_digest=digest)["verified"])

        # Wrong workflow.repository
        s_repo = copy.deepcopy(valid_stmt)
        s_repo["predicate"]["buildDefinition"]["externalParameters"]["workflow"]["repository"] = "evil/fork"
        self.assertFalse(verify_attestation_statement(s_repo, expected_repo=repo, expected_commit_sha=sha, expected_run_id=run_id, expected_digest=digest)["verified"])

        # Wrong commit_sha
        s_sha = copy.deepcopy(valid_stmt)
        s_sha["predicate"]["buildDefinition"]["externalParameters"]["workflow"]["ref"] = "c" * 40
        s_sha["predicate"]["buildDefinition"]["resolvedDependencies"] = []
        self.assertFalse(verify_attestation_statement(s_sha, expected_repo=repo, expected_commit_sha=sha, expected_run_id=run_id, expected_digest=digest)["verified"])

        # Substring-colliding run_id (123 must NOT match 12345!)
        s_run = copy.deepcopy(valid_stmt)
        s_run["predicate"]["runDetails"]["metadata"]["invocationId"] = f"https://github.com/{repo}/actions/runs/12345/attempts/1"
        self.assertFalse(verify_attestation_statement(s_run, expected_repo=repo, expected_commit_sha=sha, expected_run_id=run_id, expected_digest=digest)["verified"])

        # Wrong digest.sha256
        s_dig = copy.deepcopy(valid_stmt)
        s_dig["subject"][0]["digest"]["sha256"] = "d" * 64
        self.assertFalse(verify_attestation_statement(s_dig, expected_repo=repo, expected_commit_sha=sha, expected_run_id=run_id, expected_digest=digest)["verified"])

    def test_governed_reviewer_registry_and_revocation_enforcement(self) -> None:
        reg_path = Path(__file__).resolve().parent.parent / "security" / "reviewers.json"
        repo_reg = json.loads(reg_path.read_text(encoding="utf-8"))
        self.assertEqual(validate_reviewer_registry(repo_reg), [])
        active = [r for r in repo_reg["reviewers"] if r["status"] == "active" and r["revoked_utc"] is None]
        self.assertEqual(len(active), 1)
        self.assertEqual(active[0]["github_login"], "Chokyotager")
        self.assertEqual(active[0]["github_user_id"], 39216971)
        orgs = {r["org_id"] for r in active}
        self.assertEqual(len(orgs), 1)

        base = _build_baseline_fixture()
        res_unreg = evaluate_release_readiness(
            "stage_0_static_website",
            decision=base["decision"],
            github_pr=base["github_pr"],
            github_reviews=base["github_reviews"],
            test_evidence=base["test_evidence"],
            artifact_manifest=base["artifact_manifest"],
            artifact_evidence=base["artifact_evidence"],
            reviewer_registry=_sample_registry(include_alice=False),
            snapshot_bytes=base["snapshot_bytes"],
            artifact_tar_bytes=base["artifact_tar_bytes"],
            dispatcher_login=base["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_unreg["decision"], "BLOCKED")
        self.assertTrue(any("reviewer_not_registered_active:sec-human-alice" in b for b in res_unreg["blockers"]))

        res_rev = evaluate_release_readiness(
            "stage_0_static_website",
            decision=base["decision"],
            github_pr=base["github_pr"],
            github_reviews=base["github_reviews"],
            test_evidence=base["test_evidence"],
            artifact_manifest=base["artifact_manifest"],
            artifact_evidence=base["artifact_evidence"],
            reviewer_registry=_sample_registry(alice_status="revoked"),
            snapshot_bytes=base["snapshot_bytes"],
            artifact_tar_bytes=base["artifact_tar_bytes"],
            dispatcher_login=base["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_rev["decision"], "BLOCKED")
        self.assertTrue(any("reviewer_revoked_in_registry:sec-human-alice" in b for b in res_rev["blockers"]))

    def test_audit_current_repo_gates_runs_real_behavioural_probes(self) -> None:
        audit = audit_current_repo_gates()
        obs = audit["observations"]
        # Real behavioural probes ran and passed!
        self.assertIn("behaviourally", obs["comms_safety_behaviour_verified"])
        self.assertIn("reduced to 0", obs["privacy_sanitizer_behaviour_verified"])
        self.assertIn("dup/over-cost/over-window", obs["fairness_caps_behaviour_verified"])
        from challenges.contracts import training_races_requiring_backward
        expected_bwd_n = len(training_races_requiring_backward())
        self.assertIn(f"{expected_bwd_n} training backward races match", obs["contract_drift_zero"])
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("comms_safety_behaviour_verified"))
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("privacy_sanitizer_behaviour_verified"))
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("fairness_caps_behaviour_verified"))
        self.assertTrue(audit["autonomous_pipeline_disabled"])
        self.assertEqual(
            audit["reviewer_registry"],
            {
                "present": True,
                "schema_valid": True,
                "active_reviewers": 1,
                "distinct_orgs": 1,
                "second_org_reviewer_present": False,
            },
        )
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
