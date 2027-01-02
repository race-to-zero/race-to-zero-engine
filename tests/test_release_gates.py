# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for behavioral Stage 0–4 release gates and GitHub approval verifier."""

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


def _sample_registry(
    *,
    alice_status: str = "active",
    include_alice: bool = True,
    policy_mode: str = "bootstrap_founder_plus_security",
    alice_roles: list[str] | None = None,
    bob_roles: list[str] | None = None,
    expires_utc: str = "2027-03-28T15:00:00Z",
    alice_appointed_by: int | None = 1002,
    alice_added_by_pr: int | None = 1,
    alice_expires_utc: str | None = None,
    bob_org: str = "org-founder",
    bob_operator: str = "op-bob",
) -> dict[str, object]:
    reviewers: list[dict[str, object]] = []
    if include_alice:
        reviewers.append(
            {
                "github_login": "sec-human-alice",
                "github_user_id": 1001,
                "org_id": "org-security",
                "operator_id": "op-alice",
                "roles": list(alice_roles) if alice_roles is not None else ["security_reviewer"],
                "status": alice_status,
                "added_by_pr": alice_added_by_pr,
                "appointed_by": alice_appointed_by,
                "revoked_utc": "2026-12-28T15:15:00Z" if alice_status == "revoked" else None,
                "expires_utc": alice_expires_utc,
            }
        )
    reviewers.append(
        {
            "github_login": "founder-human-bob",
            "github_user_id": 1002,
            "org_id": bob_org,
            "operator_id": bob_operator,
            "roles": list(bob_roles) if bob_roles is not None else ["founder"],
            "status": "active",
            "added_by_pr": None,
            "appointed_by": None,
            "revoked_utc": None,
            "expires_utc": None,
        }
    )
    return {
        "schema_version": REVIEWER_REGISTRY_SCHEMA_VERSION,
        "registry_version": 1,
        "updated_utc": "2026-12-28T15:00:00Z",
        "expires_utc": expires_utc,
        "governance_source_repo": "race-to-zero/race-to-zero-engine",
        "governance_source_repo_id": 1515109377,
        "governance_commit_sha": "1" * 40,
        "governance_policy": {
            "stage_0_policy_mode": policy_mode,
            "min_distinct_orgs": 2,
            "ai_or_bot_allowed": False,
            "self_approval_allowed": False,
            "require_reviewed_pr": True,
            "allow_self_appointment": False,
        },
        "reviewers": reviewers,
    }


def _rebind_fix_registry(fix: dict[str, object], reg: dict[str, object]) -> None:
    reg_sha = hashlib.sha256(_canon_bytes(reg)).hexdigest()
    fix["reviewer_registry"] = reg
    fix["decision"]["reviewer_registry_sha256"] = reg_sha  # type: ignore[index]
    fix["artifact_evidence"]["cross_repo_provenance"]["reviewer_registry_sha256"] = reg_sha  # type: ignore[index]
    fix["decision"]["artifact_evidence_sha256"] = hashlib.sha256(  # type: ignore[index]
        _canon_bytes(fix["artifact_evidence"])
    ).hexdigest()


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
        pr_head_b = fix["github_pr"]["head"]["sha"]
        gh = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            fix["github_reviews"],
            dispatcher_login=fix["dispatcher_login"],
            reviewer_registry=fix["reviewer_registry"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertTrue(gh["verified"], gh["blockers"])
        self.assertTrue(gh["security_approver_approved"])
        self.assertTrue(gh["founder_approved"])
        self.assertEqual(gh["qualifying_count"], 2)

        # Duplicate org review is rejected as duplicate_user_operator_or_org.
        dup_fix = copy.deepcopy(fix)
        dup_reg = _sample_registry(bob_org="org-security")
        dup_fix["decision"]["authorized_human_reviewers"][1]["org_id"] = "org-security"
        _rebind_fix_registry(dup_fix, dup_reg)
        gh_dup = verify_github_approval_evidence(
            dup_fix["decision"],
            dup_fix["github_pr"],
            dup_fix["github_reviews"],
            dispatcher_login=dup_fix["dispatcher_login"],
            reviewer_registry=dup_fix["reviewer_registry"],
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
                "commit_id": pr_head_b,
                "submitted_at": "2026-12-28T15:20:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_cr = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_cr,
            dispatcher_login=fix["dispatcher_login"],
            reviewer_registry=fix["reviewer_registry"],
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
                "commit_id": pr_head_b,
                "submitted_at": "2026-12-28T15:21:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_dis = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_dis,
            dispatcher_login=fix["dispatcher_login"],
            reviewer_registry=fix["reviewer_registry"],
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
                "commit_id": pr_head_b,
                "submitted_at": "2026-12-28T15:22:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_cmt = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_cmt,
            dispatcher_login=fix["dispatcher_login"],
            reviewer_registry=fix["reviewer_registry"],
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
                "commit_id": pr_head_b,
                "submitted_at": "2026-12-28T15:25:00Z",
                "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
            }
        )
        gh_reapp = verify_github_approval_evidence(
            fix["decision"],
            fix["github_pr"],
            rev_reapp,
            dispatcher_login=fix["dispatcher_login"],
            reviewer_registry=fix["reviewer_registry"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertTrue(gh_reapp["verified"])

        # CLI evaluate-release returns 0 on valid synthetic Stage 0 fixture,
        # and fails closed (SystemExit 2) when --reviewer-registry is omitted.
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            (p / "decision.json").write_bytes(_canon_bytes(fix["decision"]))
            (p / "pr.json").write_bytes(_canon_bytes(fix["github_pr"]))
            (p / "reviews.json").write_bytes(_canon_bytes(fix["github_reviews"]))
            (p / "test_evidence.json").write_bytes(_canon_bytes(fix["test_evidence"]))
            (p / "artifact_manifest.json").write_bytes(_canon_bytes(fix["artifact_manifest"]))
            (p / "artifact_evidence.json").write_bytes(_canon_bytes(fix["artifact_evidence"]))
            (p / "reviewer_registry.json").write_bytes(_canon_bytes(fix["reviewer_registry"]))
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

            with self.assertRaises(SystemExit) as cm:
                gates_main(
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
                    ]
                )
            self.assertEqual(cm.exception.code, 2)

    def test_wave_c1_two_commit_roles_registry_and_provenance(self) -> None:
        base = _build_baseline_fixture()

        def _run(fix: dict[str, object], *, reg: object = "__USE_FIX__", source: str = "trusted_eng_repo") -> dict[str, object]:
            return evaluate_release_readiness(
                "stage_0_static_website",
                decision=fix["decision"],  # type: ignore[arg-type]
                github_pr=fix["github_pr"],  # type: ignore[arg-type]
                github_reviews=fix["github_reviews"],  # type: ignore[arg-type]
                test_evidence=fix["test_evidence"],  # type: ignore[arg-type]
                artifact_manifest=fix["artifact_manifest"],  # type: ignore[arg-type]
                artifact_evidence=fix["artifact_evidence"],  # type: ignore[arg-type]
                reviewer_registry=fix["reviewer_registry"] if reg == "__USE_FIX__" else reg,  # type: ignore[arg-type]
                reviewer_registry_source=source,
                snapshot_bytes=fix["snapshot_bytes"],  # type: ignore[arg-type]
                artifact_tar_bytes=fix["artifact_tar_bytes"],  # type: ignore[arg-type]
                dispatcher_login=fix["dispatcher_login"],  # type: ignore[arg-type]
                now_utc="2026-12-28T15:30:00Z",
            )

        # Missing reviewer_registry -> BLOCKED
        r_none = _run(copy.deepcopy(base), reg=None)
        self.assertEqual(r_none["decision"], "BLOCKED")
        self.assertIn("missing_reviewer_registry", r_none["blockers"])

        # Untrusted registry source ("evidence_pr") -> BLOCKED
        r_src = _run(copy.deepcopy(base), source="evidence_pr")
        self.assertEqual(r_src["decision"], "BLOCKED")
        self.assertTrue(any("evidence_pr_untrusted_source" in b for b in r_src["blockers"]))

        # Circular B == A -> BLOCKED
        f_circ = copy.deepcopy(base)
        site_a = f_circ["decision"]["site_repo_commit_sha"]
        f_circ["github_pr"]["head"]["sha"] = site_a
        for rev in f_circ["github_reviews"]:
            rev["commit_id"] = site_a
        r_circ = _run(f_circ)
        self.assertEqual(r_circ["decision"], "BLOCKED")
        self.assertIn("circular_pr_head_equals_candidate_a", r_circ["blockers"])

        # Renewed approval required when B1 -> B2
        f_b2 = copy.deepcopy(base)
        f_b2["github_pr"]["head"]["sha"] = "5" * 40
        r_b2 = _run(f_b2)
        self.assertEqual(r_b2["decision"], "BLOCKED")
        self.assertTrue(all(x["reason"] == "stale_commit_id" for x in r_b2["github_approval_audit"]["rejected_reviews"]))

        # 2 founders, 0 security_reviewer -> BLOCKED
        f_no_sec = copy.deepcopy(base)
        _rebind_fix_registry(f_no_sec, _sample_registry(alice_roles=["founder"], bob_roles=["founder"]))
        r_no_sec = _run(f_no_sec)
        self.assertEqual(r_no_sec["decision"], "BLOCKED")
        self.assertIn("missing_required_role:security_reviewer", r_no_sec["blockers"])

        # 2 security_reviewers, 0 founder -> BLOCKED
        f_no_f = copy.deepcopy(base)
        _rebind_fix_registry(f_no_f, _sample_registry(alice_roles=["security_reviewer"], bob_roles=["security_reviewer"]))
        r_no_f = _run(f_no_f)
        self.assertEqual(r_no_f["decision"], "BLOCKED")
        self.assertIn("missing_required_role:founder", r_no_f["blockers"])

        # Dual-role single person cannot satisfy both founder and security_reviewer alone.
        f_dual = copy.deepcopy(base)
        _rebind_fix_registry(
            f_dual,
            _sample_registry(alice_roles=["founder", "security_reviewer"], bob_roles=["release_maintainer"]),
        )
        # Only alice approves -> BLOCKED (distinct_founder_and_security_reviewer_required)
        f_dual["github_reviews"] = f_dual["github_reviews"][:1]
        r_dual = _run(f_dual)
        self.assertEqual(r_dual["decision"], "BLOCKED")
        self.assertIn("distinct_founder_and_security_reviewer_required", r_dual["blockers"])

        # multi_maintainer_quorum: 2 distinct-org security_reviewer/release_maintainer -> PASS; 1 founder + 1 sec -> BLOCKED.
        f_mm_ok = copy.deepcopy(base)
        f_mm_ok["decision"]["policy_mode"] = "multi_maintainer_quorum"
        _rebind_fix_registry(
            f_mm_ok,
            _sample_registry(
                policy_mode="multi_maintainer_quorum",
                alice_roles=["security_reviewer"],
                bob_roles=["release_maintainer"],
            ),
        )
        self.assertEqual(_run(f_mm_ok)["decision"], "PASS")

        f_mm_bad = copy.deepcopy(base)
        f_mm_bad["decision"]["policy_mode"] = "multi_maintainer_quorum"
        _rebind_fix_registry(
            f_mm_bad,
            _sample_registry(
                policy_mode="multi_maintainer_quorum",
                alice_roles=["security_reviewer"],
                bob_roles=["founder"],
            ),
        )
        self.assertEqual(_run(f_mm_bad)["decision"], "BLOCKED")
        self.assertTrue(any("multi_maintainer_quorum_not_met" in b for b in _run(f_mm_bad)["blockers"]))

        # Same operator_id across different orgs -> BLOCKED
        f_same_op = copy.deepcopy(base)
        _rebind_fix_registry(f_same_op, _sample_registry(bob_operator="op-alice"))
        r_same_op = _run(f_same_op)
        self.assertEqual(r_same_op["decision"], "BLOCKED")
        self.assertTrue(any(x["reason"] == "duplicate_user_operator_or_org" for x in r_same_op["github_approval_audit"]["rejected_reviews"]))

        # Expired registry, expired reviewer, self-appointed reviewer, missing appointer -> BLOCKED
        f_exp = copy.deepcopy(base)
        _rebind_fix_registry(f_exp, _sample_registry(expires_utc="2026-12-28T15:10:00Z"))
        self.assertIn("reviewer_registry_expired", _run(f_exp)["blockers"])

        f_rexp = copy.deepcopy(base)
        _rebind_fix_registry(f_rexp, _sample_registry(alice_expires_utc="2026-12-28T15:10:00Z"))
        self.assertIn("reviewer_expired_in_registry:sec-human-alice", _run(f_rexp)["blockers"])

        f_self_app = copy.deepcopy(base)
        _rebind_fix_registry(f_self_app, _sample_registry(alice_appointed_by=1001))
        self.assertIn("reviewer_self_appointed:sec-human-alice", _run(f_self_app)["blockers"])

        f_no_app = copy.deepcopy(base)
        _rebind_fix_registry(f_no_app, _sample_registry(alice_added_by_pr=5, alice_appointed_by=None))
        self.assertIn("reviewer_missing_appointer:sec-human-alice", _run(f_no_app)["blockers"])

        # cross_repo_provenance eng SHA & reviewer_registry_sha256 mismatch -> BLOCKED
        f_prov = copy.deepcopy(base)
        f_prov["artifact_evidence"]["cross_repo_provenance"]["eng_repo_commit_sha"] = "9" * 40
        f_prov["artifact_evidence"]["cross_repo_provenance"]["reviewer_registry_sha256"] = "e" * 64
        f_prov["decision"]["artifact_evidence_sha256"] = hashlib.sha256(
            _canon_bytes(f_prov["artifact_evidence"])
        ).hexdigest()
        r_prov = _run(f_prov)
        self.assertEqual(r_prov["decision"], "BLOCKED")
        self.assertIn("cross_repo_provenance_eng_sha_mismatch", r_prov["blockers"])
        self.assertIn("cross_repo_provenance_reviewer_registry_sha256_mismatch", r_prov["blockers"])

        # Snapshot schema_version must strictly equal "rtz-snapshot-v1".
        f_bad_snap = copy.deepcopy(base)
        bad_snap_obj = json.loads(f_bad_snap["snapshot_bytes"].decode("utf-8"))  # type: ignore[union-attr]
        bad_snap_obj["schema_version"] = "rtz-public-snapshot-v1"
        bad_snap_bytes = _canon_bytes(bad_snap_obj)
        bad_snap_sha = hashlib.sha256(bad_snap_bytes).hexdigest()
        f_bad_snap["snapshot_bytes"] = bad_snap_bytes
        f_bad_snap["decision"]["snapshot_sha256"] = bad_snap_sha  # type: ignore[index]
        f_bad_snap["artifact_evidence"]["snapshot_sha256"] = bad_snap_sha  # type: ignore[index]
        f_bad_snap["test_evidence"]["snapshot_sha256"] = bad_snap_sha  # type: ignore[index]
        f_bad_snap["decision"]["test_evidence_sha256"] = hashlib.sha256(  # type: ignore[index]
            _canon_bytes(f_bad_snap["test_evidence"])
        ).hexdigest()
        f_bad_snap["decision"]["artifact_evidence_sha256"] = hashlib.sha256(  # type: ignore[index]
            _canon_bytes(f_bad_snap["artifact_evidence"])
        ).hexdigest()
        r_bad_snap = _run(f_bad_snap)
        self.assertEqual(r_bad_snap["decision"], "BLOCKED")
        self.assertTrue(
            any("invalid_snapshot_schema_version:'rtz-public-snapshot-v1'" in b for b in r_bad_snap["blockers"]),
            r_bad_snap["blockers"],
        )

        # Current live governance registry: revoked or expired reviewer blocks even if historical registry was valid.
        cur_rev = _sample_registry(alice_status="revoked")
        cur_rev["registry_version"] = 2
        res_cur_rev = evaluate_release_readiness(
            "stage_0_static_website",
            decision=base["decision"],  # type: ignore[arg-type]
            github_pr=base["github_pr"],  # type: ignore[arg-type]
            github_reviews=base["github_reviews"],  # type: ignore[arg-type]
            test_evidence=base["test_evidence"],  # type: ignore[arg-type]
            artifact_manifest=base["artifact_manifest"],  # type: ignore[arg-type]
            artifact_evidence=base["artifact_evidence"],  # type: ignore[arg-type]
            reviewer_registry=base["reviewer_registry"],  # type: ignore[arg-type]
            current_governance_registry=cur_rev,  # type: ignore[arg-type]
            snapshot_bytes=base["snapshot_bytes"],  # type: ignore[arg-type]
            artifact_tar_bytes=base["artifact_tar_bytes"],  # type: ignore[arg-type]
            dispatcher_login=base["dispatcher_login"],  # type: ignore[arg-type]
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_cur_rev["decision"], "BLOCKED")
        self.assertIn("reviewer_revoked_in_current_governance:sec-human-alice", res_cur_rev["blockers"])

        cur_exp = _sample_registry(expires_utc="2026-12-28T15:10:00Z")
        res_cur_exp = evaluate_release_readiness(
            "stage_0_static_website",
            decision=base["decision"],  # type: ignore[arg-type]
            github_pr=base["github_pr"],  # type: ignore[arg-type]
            github_reviews=base["github_reviews"],  # type: ignore[arg-type]
            test_evidence=base["test_evidence"],  # type: ignore[arg-type]
            artifact_manifest=base["artifact_manifest"],  # type: ignore[arg-type]
            artifact_evidence=base["artifact_evidence"],  # type: ignore[arg-type]
            reviewer_registry=base["reviewer_registry"],  # type: ignore[arg-type]
            current_governance_registry=cur_exp,  # type: ignore[arg-type]
            snapshot_bytes=base["snapshot_bytes"],  # type: ignore[arg-type]
            artifact_tar_bytes=base["artifact_tar_bytes"],  # type: ignore[arg-type]
            dispatcher_login=base["dispatcher_login"],  # type: ignore[arg-type]
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_cur_exp["decision"], "BLOCKED")
        self.assertIn("current_governance_registry_expired", res_cur_exp["blockers"])

        # Open race citing uncleared gm source (M01) MUST be blocked on provenance.
        f_gm = copy.deepcopy(base)
        gm_snap = json.loads(f_gm["snapshot_bytes"].decode("utf-8"))  # type: ignore[union-attr]
        gm_snap["open_races"] = ["M01"]
        gm_snap_bytes = _canon_bytes(gm_snap)
        gm_snap_sha = hashlib.sha256(gm_snap_bytes).hexdigest()
        f_gm["snapshot_bytes"] = gm_snap_bytes
        f_gm["decision"]["snapshot_sha256"] = gm_snap_sha  # type: ignore[index]
        f_gm["artifact_evidence"]["snapshot_sha256"] = gm_snap_sha  # type: ignore[index]
        f_gm["test_evidence"]["snapshot_sha256"] = gm_snap_sha  # type: ignore[index]
        f_gm["decision"]["test_evidence_sha256"] = hashlib.sha256(_canon_bytes(f_gm["test_evidence"])).hexdigest()  # type: ignore[index]
        f_gm["decision"]["artifact_evidence_sha256"] = hashlib.sha256(_canon_bytes(f_gm["artifact_evidence"])).hexdigest()  # type: ignore[index]
        r_gm = _run(f_gm)
        self.assertEqual(r_gm["decision"], "BLOCKED")
        self.assertTrue(
            any("uncleared_licence_in_open_races" in b and "M01" in b for b in r_gm["blockers"]),
            r_gm["blockers"],
        )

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
        self.assertEqual(len(active), 2)
        by_login = {r["github_login"]: r for r in active}
        self.assertEqual(by_login["Chokyotager"]["github_user_id"], 39216971)
        self.assertEqual(by_login["riatzukiza"]["github_user_id"], 10676925)
        self.assertEqual(by_login["riatzukiza"]["roles"], ["security_reviewer"])
        self.assertEqual(by_login["riatzukiza"]["appointed_by"], 39216971)
        orgs = {r["org_id"] for r in active}
        self.assertEqual(len(orgs), 2)

        base = _build_baseline_fixture()
        fix_unreg = copy.deepcopy(base)
        _rebind_fix_registry(fix_unreg, _sample_registry(include_alice=False))
        res_unreg = evaluate_release_readiness(
            "stage_0_static_website",
            decision=fix_unreg["decision"],
            github_pr=fix_unreg["github_pr"],
            github_reviews=fix_unreg["github_reviews"],
            test_evidence=fix_unreg["test_evidence"],
            artifact_manifest=fix_unreg["artifact_manifest"],
            artifact_evidence=fix_unreg["artifact_evidence"],
            reviewer_registry=fix_unreg["reviewer_registry"],
            snapshot_bytes=fix_unreg["snapshot_bytes"],
            artifact_tar_bytes=fix_unreg["artifact_tar_bytes"],
            dispatcher_login=fix_unreg["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_unreg["decision"], "BLOCKED")
        self.assertTrue(any("reviewer_not_registered_active:sec-human-alice" in b for b in res_unreg["blockers"]))

        fix_rev = copy.deepcopy(base)
        _rebind_fix_registry(fix_rev, _sample_registry(alice_status="revoked"))
        res_rev = evaluate_release_readiness(
            "stage_0_static_website",
            decision=fix_rev["decision"],
            github_pr=fix_rev["github_pr"],
            github_reviews=fix_rev["github_reviews"],
            test_evidence=fix_rev["test_evidence"],
            artifact_manifest=fix_rev["artifact_manifest"],
            artifact_evidence=fix_rev["artifact_evidence"],
            reviewer_registry=fix_rev["reviewer_registry"],
            snapshot_bytes=fix_rev["snapshot_bytes"],
            artifact_tar_bytes=fix_rev["artifact_tar_bytes"],
            dispatcher_login=fix_rev["dispatcher_login"],
            now_utc="2026-12-28T15:30:00Z",
        )
        self.assertEqual(res_rev["decision"], "BLOCKED")
        self.assertTrue(any("reviewer_revoked_in_registry:sec-human-alice" in b for b in res_rev["blockers"]))

    def test_bootstrap_founder_only_and_approval_policy_matrix(self) -> None:
        from challenges.registry.validator import ValidationError, validate_against_schema

        schemas_dir = Path(__file__).resolve().parent.parent / "challenges" / "schemas"
        pol_path = Path(__file__).resolve().parent.parent / "security" / "approval_policy.json"
        policy = json.loads(pol_path.read_text(encoding="utf-8"))
        ops = policy["operations"]
        self.assertEqual(len(ops), 14)
        self.assertEqual(ops["static_website_launch"]["human_approval"], "founder_only_initially")
        self.assertEqual(ops["static_website_launch"]["graduates_to"], "multi_maintainer_quorum")
        for auto_op in (
            "routine_website_updates",
            "sbean_submissions",
            "formal_verification",
            "leaderboard_and_points",
            "approved_gpu_benchmarking",
            "optimiser_discovery",
        ):
            self.assertEqual(ops[auto_op]["human_approval"], "automated", auto_op)
            expected_status = (
                "disabled_by_policy"
                if auto_op == "approved_gpu_benchmarking"
                else (
                    "disabled_pending_prerequisites"
                    if auto_op == "optimiser_discovery"
                    else "active_stage_2_bootstrap_founder_governed"
                )
            )
            self.assertEqual(ops[auto_op]["production_status"], expected_status, auto_op)
            self.assertTrue(ops[auto_op]["cannot_modify_trusted_software"], auto_op)
        for prot_op in (
            "changes_to_verification_logic",
            "changes_to_sandbox_isolation",
            "changes_to_deployment_permissions",
            "changes_to_governance_or_trust_roots",
            "scoring_rule_changes",
            "new_competitive_race_activation",
            "production_optimiser_promotion_policy",
        ):
            self.assertEqual(ops[prot_op]["human_approval"], "required", prot_op)
            self.assertTrue(ops[prot_op]["cannot_be_automated"], prot_op)
            self.assertTrue(ops[prot_op]["requires_multi_maintainer_target"], prot_op)

        # Schema if/then still forces min_distinct_orgs >= 2 and minItems >= 2 for non-bootstrap modes.
        rr_schema = json.loads((schemas_dir / "reviewer-registry.schema.json").read_text(encoding="utf-8"))
        dec_schema = json.loads((schemas_dir / "release-decision.schema.json").read_text(encoding="utf-8"))
        bad_rr = _sample_registry(policy_mode="bootstrap_founder_plus_security")
        bad_rr["governance_policy"]["min_distinct_orgs"] = 1  # type: ignore[index]
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_rr, rr_schema)
        base = _build_baseline_fixture()
        bad_dec = copy.deepcopy(base["decision"])
        bad_dec["authorized_human_reviewers"] = bad_dec["authorized_human_reviewers"][:1]
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_dec, dec_schema)

        # Helper building valid bootstrap_founder_only fixture.
        def _bf_fix() -> dict[str, object]:
            f = copy.deepcopy(base)
            reg = _sample_registry(policy_mode="bootstrap_founder_only", include_alice=False)
            reg["governance_policy"]["min_distinct_orgs"] = 1  # type: ignore[index]
            f["decision"]["policy_mode"] = "bootstrap_founder_only"  # type: ignore[index]
            f["decision"]["authorized_human_reviewers"] = [  # type: ignore[index]
                {"github_login": "founder-human-bob", "github_user_id": 1002, "org_id": "org-founder"}
            ]
            f["github_reviews"] = [r for r in f["github_reviews"] if r["user"]["id"] == 1002]  # type: ignore[index]
            _rebind_fix_registry(f, reg)
            return f

        def _eval(f: dict[str, object], stage: str = "stage_0_static_website") -> dict[str, object]:
            return evaluate_release_readiness(
                stage,
                decision=f["decision"],  # type: ignore[arg-type]
                github_pr=f["github_pr"],  # type: ignore[arg-type]
                github_reviews=f["github_reviews"],  # type: ignore[arg-type]
                test_evidence=f["test_evidence"],  # type: ignore[arg-type]
                artifact_manifest=f["artifact_manifest"],  # type: ignore[arg-type]
                artifact_evidence=f["artifact_evidence"],  # type: ignore[arg-type]
                reviewer_registry=f["reviewer_registry"],  # type: ignore[arg-type]
                snapshot_bytes=f["snapshot_bytes"],  # type: ignore[arg-type]
                artifact_tar_bytes=f["artifact_tar_bytes"],  # type: ignore[arg-type]
                dispatcher_login=f["dispatcher_login"],  # type: ignore[arg-type]
                now_utc="2026-12-28T15:30:00Z",
            )

        ok = _eval(_bf_fix())
        self.assertEqual(ok["decision"], "PASS", ok["blockers"])
        # Clean 5-way evidence separation: founder approval NEVER fakes independent security approval!
        self.assertTrue(ok["founder_authorization_verified"])
        self.assertFalse(ok["independent_human_security_approval_verified"])
        self.assertEqual(ok["independent_human_security_approvals"], 0)
        self.assertFalse(ok["multi_maintainer_quorum_verified"])
        self.assertTrue(ok["automated_verification_passed"])

        # Blocked on Stages 1–4.
        for st in STAGES[1:]:
            f_st = _bf_fix()
            f_st["decision"]["stage"] = st  # type: ignore[index]
            r_st = _eval(f_st, stage=st)
            self.assertEqual(r_st["decision"], "BLOCKED", st)
            self.assertIn(f"bootstrap_founder_only_forbidden_for_stage:{st}", r_st["blockers"])

        # Blocked on intake_status="open".
        f_open = _bf_fix()
        f_open["decision"]["intake_status"] = "open"  # type: ignore[index]
        r_open = _eval(f_open)
        self.assertEqual(r_open["decision"], "BLOCKED")
        self.assertIn("bootstrap_founder_only_requires_paused_intake", r_open["blockers"])

        # Blocked on non-empty open_races.
        f_races = _bf_fix()
        snap = json.loads(f_races["snapshot_bytes"].decode("utf-8"))  # type: ignore[union-attr]
        snap["open_races"] = ["N03"]
        snap_b = _canon_bytes(snap)
        snap_sha = hashlib.sha256(snap_b).hexdigest()
        f_races["snapshot_bytes"] = snap_b
        f_races["decision"]["snapshot_sha256"] = snap_sha  # type: ignore[index]
        f_races["artifact_evidence"]["snapshot_sha256"] = snap_sha  # type: ignore[index]
        f_races["test_evidence"]["snapshot_sha256"] = snap_sha  # type: ignore[index]
        f_races["decision"]["test_evidence_sha256"] = hashlib.sha256(_canon_bytes(f_races["test_evidence"])).hexdigest()  # type: ignore[index]
        f_races["decision"]["artifact_evidence_sha256"] = hashlib.sha256(_canon_bytes(f_races["artifact_evidence"])).hexdigest()  # type: ignore[index]
        r_races = _eval(f_races)
        self.assertEqual(r_races["decision"], "BLOCKED")
        self.assertIn("bootstrap_founder_only_requires_no_open_races", r_races["blockers"])

        # In pr_review_approval mode, PR-author self-approval is still blocked,
        # while founder may also dispatch deploy.yml under bootstrap_founder_only!
        f_self = _bf_fix()
        f_self["github_pr"]["user"] = {"login": "founder-human-bob", "id": 1002, "type": "User"}  # type: ignore[index]
        r_self = _eval(f_self)
        self.assertEqual(r_self["decision"], "BLOCKED")
        self.assertTrue(any(x["reason"] == "pr_author_self_approval" for x in r_self["github_approval_audit"]["rejected_reviews"]))  # type: ignore[index]

        f_disp_ok = _bf_fix()
        f_disp_ok["dispatcher_login"] = "founder-human-bob"
        r_disp_ok = _eval(f_disp_ok)
        self.assertEqual(r_disp_ok["decision"], "PASS", r_disp_ok["blockers"])
        self.assertEqual(r_disp_ok["independent_human_security_approvals"], 0)

        # Strict boolean rejection in evaluate_release_gate checks & findings.
        ev_bad_bool = _passing_evidence("stage_0_static_website")
        ev_bad_bool["checks"]["verify_dist_clean"] = "false"  # type: ignore[index]
        r_bad_bool = evaluate_release_gate("stage_0_static_website", ev_bad_bool)
        self.assertEqual(r_bad_bool["decision"], "BLOCKED")
        self.assertIn("invalid_check_boolean_type:verify_dist_clean", r_bad_bool["blockers"])

        ev_bad_res = _passing_evidence("stage_0_static_website")
        ev_bad_res["findings"] = [{"id": "F1", "severity": "low", "resolved": "true"}]
        r_bad_res = evaluate_release_gate("stage_0_static_website", ev_bad_res)
        self.assertEqual(r_bad_res["decision"], "BLOCKED")
        self.assertIn("invalid_finding_resolved_type:F1", r_bad_res["blockers"])

    def test_audit_current_repo_gates_runs_real_behavioral_probes(self) -> None:
        audit = audit_current_repo_gates()
        obs = audit["observations"]
        # Real behavioral probes ran and passed!
        self.assertIn("behaviorally", obs["comms_safety_behaviour_verified"])
        self.assertIn("reduced to 0", obs["privacy_sanitizer_behaviour_verified"])
        self.assertIn("dup/over-cost/over-window", obs["fairness_caps_behaviour_verified"])
        from challenges.contracts import training_races_requiring_backward
        expected_bwd_n = len(training_races_requiring_backward())
        # Live snapshot is Stage 2 open (N03 v2, O02 v1); website sync runs after eng snapshot export.
        self.assertEqual(audit["snapshot"]["fixture_mode"], "production")
        self.assertFalse(audit["snapshot"]["intake_paused"])
        self.assertEqual(audit["snapshot"]["open_races_count"], 391)
        self.assertTrue(
            f"{expected_bwd_n} training backward races match" in obs["contract_drift_zero"]
            or "website src/data/snapshot.json SHA-256 differs" in obs["contract_drift_zero"]
        )
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("comms_safety_behaviour_verified"))
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("privacy_sanitizer_behaviour_verified"))
        self.assertTrue(audit["stages"]["stage_1_public_intake"]["passed_checks"].__contains__("fairness_caps_behaviour_verified"))
        self.assertTrue(audit["autonomous_pipeline_disabled"])
        self.assertEqual(
            audit["reviewer_registry"],
            {
                "present": True,
                "schema_valid": True,
                "policy_mode": "bootstrap_founder_only",
                "active_reviewers": 2,
                "founders_count": 1,
                "security_reviewers_count": 1,
                "distinct_orgs": 2,
                "second_org_reviewer_present": True,
                "stage_0_quorum_possible": True,
            },
        )
        self.assertEqual(audit["independent_human_security_approvals"], 0)
        self.assertEqual(audit["governance_mode"], "bootstrap_founder_governed")
        self.assertEqual(audit["target_governance_mode"], "established_decentralised")
        self.assertIsNotNone(audit["prerequisite_pillars"])
        self.assertIsNotNone(audit["established_decentralised_graduation_criteria"])
        for stage in STAGES:
            self.assertEqual(audit["stages"][stage]["decision"], "BLOCKED", stage)
        self.assertIn(
            "two_independent_human_reviewers",
            audit["stages"]["stage_2_competitive_race"]["deferred_organisational_prerequisites"],
        )
        self.assertEqual(
            audit["stages"]["stage_2_competitive_race"]["independent_human_security_approvals"],
            0,
        )
        self.assertFalse(
            audit["stages"]["stage_2_competitive_race"]["independent_human_security_approval_verified"]
        )

        # Stage 0 founder-only readiness reporting (§10) and Stage 0–4 classifications (§11).
        eng_root = Path(__file__).resolve().parent.parent
        dist_dir = eng_root.parent / "race-to-zero.github.io" / "dist"
        helpers_root = eng_root / "security" / "helpers"
        expected_unavailable: list[str] = []
        if not dist_dir.is_dir():
            expected_unavailable.extend(["verify_dist_clean", "zero_practice_routes", "helpers_byte_identical"])
        elif not all(
            (helpers_root / h).is_file() and (dist_dir / h).is_file()
            for h in ("join.txt", "join.sh")
        ):
            expected_unavailable.append("helpers_byte_identical")
        expected_s0_class = (
            "BLOCKED BY UNAVAILABLE EVIDENCE"
            if expected_unavailable
            else "READY FOR EXPLICIT FOUNDER AUTHORISATION"
        )
        expected_s0_blockers = [
            f"failed_prerequisite:{k}"
            for k, v in (
                ("contract_drift_zero", audit["evidence_states"]["failed"]),
                ("snapshot_paused_and_empty", audit["evidence_states"]["failed"]),
            )
            if k in v
        ] + [f"unavailable_prerequisite:{k}" for k in expected_unavailable] + [
            "founder_authorisation_pending",
            "candidate_artifact_not_yet_generated",
            "live_provenance_not_yet_verified",
            "external_configuration_pending",
        ]
        expected_s0_class = (
            "BLOCKED BY IMPLEMENTATION"
            if any(b.startswith("failed_prerequisite:") for b in expected_s0_blockers)
            else expected_s0_class
        )

        s0 = audit["stages"]["stage_0_static_website"]
        self.assertNotIn("independent_human_security_approval_required", s0["blockers"])
        self.assertIn("failed_prerequisite:snapshot_paused_and_empty", s0["blockers"])
        self.assertIn("founder_authorisation_pending", s0["blockers"])
        self.assertFalse(s0["independent_human_security_approval_verified"])
        self.assertEqual(s0["independent_human_security_approvals"], 0)
        # Live snapshot is Stage 2 open (not Stage 0 paused+empty), so Stage 0 scope reports True honestly.
        self.assertTrue(s0["independent_security_approval_required_for_current_scope"])
        self.assertTrue(s0["independent_security_approval_required_for_future_scopes"])

        sc = audit["stage_classification"]
        self.assertEqual(sc["stage_0_static_website"]["classification"], expected_s0_class)
        self.assertFalse(sc["stage_0_static_website"]["policy_disabled"])
        self.assertEqual(sc["stage_1_public_intake"]["classification"], "BLOCKED BY EXTERNAL PREREQUISITES")
        self.assertFalse(sc["stage_1_public_intake"]["gpu_required"])
        self.assertEqual(sc["stage_2_competitive_race"]["classification"], "BLOCKED BY IMPLEMENTATION AND EXTERNAL PREREQUISITES")
        self.assertFalse(sc["stage_2_competitive_race"]["gpu_required"])
        self.assertEqual(sc["stage_3_gpu_benchmarking"]["classification"], "INTENTIONALLY DISABLED BY PRODUCT POLICY")
        self.assertTrue(sc["stage_3_gpu_benchmarking"]["policy_disabled"])
        self.assertEqual(sc["stage_4_optimiser_promotion"]["classification"], "INTENTIONALLY DISABLED BY PRODUCT POLICY")
        self.assertTrue(sc["stage_4_optimiser_promotion"]["policy_disabled"])

        rb = audit["readiness_breakdown"]
        self.assertTrue(rb["founder_authorisation_pending"])
        self.assertTrue(rb["candidate_artifact_not_yet_generated"])
        self.assertTrue(rb["live_provenance_not_yet_verified"])
        self.assertTrue(rb["external_configuration_pending"])
        self.assertTrue(rb["independent_security_approval_required_for_current_stage_0_scope"])
        self.assertTrue(rb["independent_security_approval_required_for_protected_future_scopes"])
        self.assertTrue(audit["capabilities"]["runtime_consistent"])

        all_csv = ",".join(STAGES)
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(gates_main(["--stage", "all", "--expect-blocked-stages", all_csv]), 0)
        cli_out = buf.getvalue()
        self.assertIn(expected_s0_class, cli_out)
        self.assertIn("INTENTIONALLY DISABLED BY PRODUCT POLICY", cli_out)
        self.assertIn("Independent human security approval required for current Stage 0 scope: True", cli_out)
        self.assertIn("Independent human security approval required for protected future scopes: True", cli_out)

        fake_audit = json.loads(json.dumps(audit))
        fake_audit["stages"]["stage_1_public_intake"]["status"] = "PASS"
        fake_audit["stages"]["stage_1_public_intake"]["allowed"] = True
        buf2 = io.StringIO()
        with patch("security.release_gates.audit_current_repo_gates", return_value=fake_audit):
            with redirect_stdout(buf2):
                self.assertEqual(gates_main(["--stage", "all", "--expect-blocked-stages", "stage_1_public_intake"]), 1)

    def test_stage0_classification_blocks_every_failed_and_unavailable_prerequisite(self) -> None:
        # First confirm 5-state evidence classification & sandbox assurance on live audit.
        live = audit_current_repo_gates()
        es = live["evidence_states"]
        self.assertEqual(set(es.keys()), {"passed", "failed", "missing", "unavailable", "pending"})
        sa = live["sandbox_assurance"]
        self.assertTrue(sa["sandbox_implementation_present"])
        self.assertIsNone(sa["sandbox_unit_tests_passed"])
        self.assertIsNone(sa["live_isolation_test_passed"])
        self.assertIsInstance(sa["live_isolation_demonstrated"], bool)
        self.assertFalse(sa["production_host_approved"])
        self.assertEqual(len(sa["remaining_stage1_requirements"]), 5)

        # Helper to patch individual local probe return values cleanly.
        probe_cases: list[tuple[str, str]] = [
            ("_check_dist_clean", "verify_dist_clean"),
            ("_check_zero_practice_routes", "zero_practice_routes"),
            ("_check_helpers_byte_identical", "helpers_byte_identical"),
            ("_check_workflows_sha_pinned", "actions_all_sha_pinned"),
            ("_probe_contract_drift_behavior", "contract_drift_zero"),
            ("_probe_comms_safety_behavior", "comms_safety_behaviour_verified"),
            ("_probe_privacy_sanitizer_behavior", "privacy_sanitizer_behaviour_verified"),
            ("_probe_fairness_caps_behavior", "fairness_caps_behaviour_verified"),
        ]
        # Each probe returning False -> BLOCKED BY IMPLEMENTATION + failed_prerequisite:<name>.
        for fn_name, check_name in probe_cases:
            with patch(f"security.release_gates.{fn_name}", return_value=(False, f"simulated fail {check_name}")):
                res = audit_current_repo_gates()
            self.assertFalse(res["readiness_breakdown"]["software_prerequisites_satisfied"], check_name)
            self.assertEqual(
                res["stage_classification"]["stage_0_static_website"]["classification"],
                "BLOCKED BY IMPLEMENTATION",
                check_name,
            )
            self.assertIn(f"failed_prerequisite:{check_name}", res["stages"]["stage_0_static_website"]["blockers"])
            self.assertIn(check_name, res["evidence_states"]["failed"])
            self.assertNotIn(check_name, res["evidence_states"]["passed"])

        # Build temp Stage 0 paused-empty eng_root so Stage 0 failure/unavailable precedence is isolated
        # from live Stage 2 open snapshot and pending website snapshot sync.
        import shutil
        eng_src = Path(__file__).resolve().parent.parent
        web_root = eng_src.parent / "race-to-zero.github.io"

        def _make_temp_eng(td: Path, *, pause_snapshot: bool = True) -> Path:
            (td / "security" / "helpers").mkdir(parents=True)
            (td / "snapshots" / "public").mkdir(parents=True)
            (td / ".github" / "workflows").mkdir(parents=True)
            for rel in (
                "security/reviewers.json",
                "security/approval_policy.json",
                "security/capabilities.json",
                "security/helpers/join.txt",
                "security/helpers/join.sh",
                "snapshots/public/snapshot.json",
            ):
                src = eng_src / rel
                if src.is_file():
                    shutil.copy2(src, td / rel)
            if pause_snapshot:
                sn_p = td / "snapshots" / "public" / "snapshot.json"
                sn = json.loads(sn_p.read_text(encoding="utf-8"))
                sn["intake_paused"] = True
                sn["open_races"] = []
                if isinstance(sn.get("counts"), dict):
                    sn["counts"]["open_races"] = 0
                    sn["counts"]["draft_families"] = 144
                sn_p.write_text(json.dumps(sn), encoding="utf-8")
            return td

        # Each probe returning None (unavailable) -> BLOCKED BY UNAVAILABLE EVIDENCE + unavailable_prerequisite:<name>.
        for fn_name, check_name in (
            ("_check_dist_clean", "verify_dist_clean"),
            ("_check_zero_practice_routes", "zero_practice_routes"),
            ("_check_helpers_byte_identical", "helpers_byte_identical"),
        ):
            with tempfile.TemporaryDirectory() as td:
                root = _make_temp_eng(Path(td), pause_snapshot=True)
                with patch("security.release_gates._probe_contract_drift_behavior", return_value=(True, "ok")), \
                     patch("security.release_gates._check_workflows_sha_pinned", return_value=(True, "ok")), \
                     patch(f"security.release_gates.{fn_name}", return_value=(None, f"dist absent {check_name}")):
                    res = audit_current_repo_gates(repo_root=root, site_root=web_root)
            self.assertFalse(res["readiness_breakdown"]["software_prerequisites_satisfied"], check_name)
            self.assertEqual(
                res["stage_classification"]["stage_0_static_website"]["classification"],
                "BLOCKED BY UNAVAILABLE EVIDENCE",
                check_name,
            )
            self.assertIn(f"unavailable_prerequisite:{check_name}", res["stages"]["stage_0_static_website"]["blockers"])
            self.assertIn(check_name, res["evidence_states"]["unavailable"])
            self.assertNotIn(check_name, res["evidence_states"]["passed"])

        # Combined failure + unavailable: failure takes precedence and BOTH blockers preserved!
        with patch("security.release_gates._check_dist_clean", return_value=(None, "dist absent")), \
             patch("security.release_gates._check_workflows_sha_pinned", return_value=(False, "unpinned")):
            res_combo = audit_current_repo_gates()
        self.assertFalse(res_combo["readiness_breakdown"]["software_prerequisites_satisfied"])
        self.assertEqual(
            res_combo["stage_classification"]["stage_0_static_website"]["classification"],
            "BLOCKED BY IMPLEMENTATION",
        )
        combo_blockers = res_combo["stages"]["stage_0_static_website"]["blockers"]
        self.assertIn("failed_prerequisite:actions_all_sha_pinned", combo_blockers)
        self.assertIn("unavailable_prerequisite:verify_dist_clean", combo_blockers)
        self.assertIn("founder_authorisation_pending", combo_blockers)

        # 1. capabilities runtime mismatch
        with tempfile.TemporaryDirectory() as td:
            root = _make_temp_eng(Path(td))
            bad_cap = json.loads((root / "security" / "capabilities.json").read_text(encoding="utf-8"))
            bad_cap["capabilities"]["gpu_benchmarking"]["status"] = "available_locally"
            (root / "security" / "capabilities.json").write_text(json.dumps(bad_cap), encoding="utf-8")
            with patch("security.release_gates._probe_contract_drift_behavior", return_value=(True, "ok")), \
                 patch("security.release_gates._check_workflows_sha_pinned", return_value=(True, "ok")):
                r_cap = audit_current_repo_gates(repo_root=root, site_root=web_root)
            self.assertFalse(r_cap["readiness_breakdown"]["software_prerequisites_satisfied"])
            self.assertEqual(r_cap["stage_classification"]["stage_0_static_website"]["classification"], "BLOCKED BY IMPLEMENTATION")
            self.assertIn("failed_prerequisite:capabilities_runtime_consistent", r_cap["stages"]["stage_0_static_website"]["blockers"])
            self.assertIn("capabilities_runtime_mismatch", r_cap["stages"]["stage_0_static_website"]["blockers"])

        # 2. invalid approval_policy.json
        with tempfile.TemporaryDirectory() as td:
            root = _make_temp_eng(Path(td))
            (root / "security" / "approval_policy.json").write_text("{corrupt", encoding="utf-8")
            with patch("security.release_gates._probe_contract_drift_behavior", return_value=(True, "ok")), \
                 patch("security.release_gates._check_workflows_sha_pinned", return_value=(True, "ok")):
                r_ap = audit_current_repo_gates(repo_root=root, site_root=web_root)
            self.assertFalse(r_ap["readiness_breakdown"]["software_prerequisites_satisfied"])
            self.assertEqual(r_ap["stage_classification"]["stage_0_static_website"]["classification"], "BLOCKED BY IMPLEMENTATION")
            self.assertIn("failed_prerequisite:approval_policy_valid", r_ap["stages"]["stage_0_static_website"]["blockers"])
            self.assertIn("invalid_approval_policy", r_ap["stages"]["stage_0_static_website"]["blockers"])

        # 3. invalid reviewers.json
        with tempfile.TemporaryDirectory() as td:
            root = _make_temp_eng(Path(td))
            (root / "security" / "reviewers.json").write_text("{corrupt", encoding="utf-8")
            with patch("security.release_gates._probe_contract_drift_behavior", return_value=(True, "ok")), \
                 patch("security.release_gates._check_workflows_sha_pinned", return_value=(True, "ok")):
                r_rr = audit_current_repo_gates(repo_root=root, site_root=web_root)
            self.assertFalse(r_rr["readiness_breakdown"]["software_prerequisites_satisfied"])
            self.assertEqual(r_rr["stage_classification"]["stage_0_static_website"]["classification"], "BLOCKED BY IMPLEMENTATION")
            self.assertIn("failed_prerequisite:reviewer_registry_valid", r_rr["stages"]["stage_0_static_website"]["blockers"])
            self.assertIn("invalid_reviewer_registry", r_rr["stages"]["stage_0_static_website"]["blockers"])

        # 4. snapshot unpaused or non-empty open_races
        for mutate_label, mut in (
            ("unpaused", lambda s: s.__setitem__("intake_paused", False)),
            ("open_race", lambda s: s.__setitem__("open_races", ["N03"])),
        ):
            with tempfile.TemporaryDirectory() as td:
                root = _make_temp_eng(Path(td))
                snap = json.loads((root / "snapshots" / "public" / "snapshot.json").read_text(encoding="utf-8"))
                mut(snap)
                (root / "snapshots" / "public" / "snapshot.json").write_text(json.dumps(snap), encoding="utf-8")
                with patch("security.release_gates._probe_contract_drift_behavior", return_value=(True, "ok")), \
                     patch("security.release_gates._check_workflows_sha_pinned", return_value=(True, "ok")):
                    r_sn = audit_current_repo_gates(repo_root=root, site_root=web_root)
                self.assertFalse(r_sn["readiness_breakdown"]["software_prerequisites_satisfied"], mutate_label)
                self.assertEqual(r_sn["stage_classification"]["stage_0_static_website"]["classification"], "BLOCKED BY IMPLEMENTATION", mutate_label)
                self.assertIn("failed_prerequisite:snapshot_paused_and_empty", r_sn["stages"]["stage_0_static_website"]["blockers"], mutate_label)
                self.assertIn("snapshot_not_paused_or_empty", r_sn["stages"]["stage_0_static_website"]["blockers"], mutate_label)

        # 5. snapshot absent -> unavailable
        with tempfile.TemporaryDirectory() as td:
            root = _make_temp_eng(Path(td))
            (root / "snapshots" / "public" / "snapshot.json").unlink()
            with patch("security.release_gates._probe_contract_drift_behavior", return_value=(True, "ok")), \
                 patch("security.release_gates._check_workflows_sha_pinned", return_value=(True, "ok")):
                r_sn_miss = audit_current_repo_gates(repo_root=root, site_root=web_root)
            self.assertFalse(r_sn_miss["readiness_breakdown"]["software_prerequisites_satisfied"])
            self.assertEqual(r_sn_miss["stage_classification"]["stage_0_static_website"]["classification"], "BLOCKED BY UNAVAILABLE EVIDENCE")
            self.assertIn("unavailable_prerequisite:snapshot_paused_and_empty", r_sn_miss["stages"]["stage_0_static_website"]["blockers"])

    def test_progressive_decentralization_stage12_pillars_and_stage34_locked(self) -> None:
        base_checks = {
            k: True
            for k in STAGE_CHECKS["stage_2_competitive_race"]
            if k not in {
                "independent_human_security_approval",
                "independent_human_reviewer",
                "two_independent_human_reviewers",
                "dedicated_non_runner_host_cgroups_v2",
                "signed_transparency_checkpoint_and_witness",
            }
        }
        base_checks["ephemeral_runner_cpu_isolation_verified"] = True
        base_checks["founder_challenge_activation_approval"] = True

        # 1. Under bootstrap_founder_governed, Stage 1 & 2 pass with Pillar A+B + founder activation
        #    while honestly keeping independent_human_security_approvals == 0 and listing deferred Pillar C.
        ev_boot = {
            "governance_mode": "bootstrap_founder_governed",
            "ai_security_review_status": "non_authoritative_separate_from_human_approval",
            "findings": [],
            "checks": dict(base_checks),
            "autonomous_production_promotion_allowed": False,
        }
        for st in ("stage_1_public_intake", "stage_2_competitive_race"):
            res = evaluate_release_gate(st, ev_boot)
            self.assertEqual(res["decision"], "PASS", f"{st}: {res['blockers']}")
            self.assertEqual(res["governance_mode"], "bootstrap_founder_governed")
            self.assertFalse(res["independent_human_security_approval_verified"])
            self.assertEqual(res["independent_human_security_approvals"], 0)
            self.assertFalse(res["multi_maintainer_quorum_verified"])
            self.assertTrue(res["deferred_organisational_prerequisites"])

        # 2. Removing ANY Pillar A/B check or founder activation or ephemeral isolation STILL fails closed.
        for drop_key in (
            "lean_axioms_clean",
            "maturity_level_4_plus",
            "frozen_baseline_verified",
            "ephemeral_runner_cpu_isolation_verified",
        ):
            bad_ev = copy.deepcopy(ev_boot)
            bad_ev["checks"][drop_key] = False  # type: ignore[index]
            bad_res = evaluate_release_gate("stage_2_competitive_race", bad_ev)
            self.assertEqual(bad_res["decision"], "BLOCKED", f"missing {drop_key} must block")

        no_act = copy.deepcopy(ev_boot)
        no_act["checks"]["founder_challenge_activation_approval"] = False  # type: ignore[index]
        no_act["checks"]["founder_launch_approval"] = False  # type: ignore[index]
        self.assertEqual(
            evaluate_release_gate("stage_2_competitive_race", no_act)["decision"],
            "BLOCKED",
        )

        # 3. Under established_decentralised, the same evidence FAILS CLOSED because Pillar C is mandatory.
        ev_est = copy.deepcopy(ev_boot)
        ev_est["governance_mode"] = "established_decentralised"
        res_est = evaluate_release_gate("stage_2_competitive_race", ev_est)
        self.assertEqual(res_est["decision"], "BLOCKED")
        self.assertIn("independent_human_security_approval_required", " ".join(res_est["blockers"]))
        self.assertEqual(res_est["deferred_organisational_prerequisites"], [])

        # 4. Stage 3 & 4 NEVER defer Pillar C even under bootstrap_founder_governed.
        for locked_st in ("stage_3_gpu_benchmarking", "stage_4_optimiser_promotion"):
            ev_lock = copy.deepcopy(ev_boot)
            res_lock = evaluate_release_gate(locked_st, ev_lock)
            self.assertEqual(res_lock["decision"], "BLOCKED", locked_st)
            self.assertEqual(res_lock["deferred_organisational_prerequisites"], [])


    def test_stage2_bootstrap_open_n03_o02_and_blocks_m03_gm_hold(self) -> None:
        from security.release_gates import _check_open_races_license_clearance

        # Clean-room versioned specs N03 v2 and O02 v1 pass license clearance.
        ok_blockers: list[str] = []
        _check_open_races_license_clearance(
            [{"id": "N03", "spec_version": 2}, {"id": "O02", "spec_version": 1}],
            ok_blockers,
        )
        self.assertEqual(ok_blockers, [])

        # M03 (gm hold), M01 (gm hold), and N03 v1 (unexempt tutorial) MUST fail closed!
        for bad_races, expected_id in (
            ([{"id": "M03", "spec_version": 1}], "M03"),
            ([{"id": "M01", "spec_version": 1}], "M01"),
            ([{"id": "N03", "spec_version": 1}], "N03"),
            (["N03"], "N03"),
        ):
            bad_blockers: list[str] = []
            _check_open_races_license_clearance(bad_races, bad_blockers)
            self.assertTrue(
                any("uncleared_licence_in_open_races" in b and expected_id in b for b in bad_blockers),
                f"{bad_races}: {bad_blockers}",
            )

    def test_stage2_bootstrap_founder_governed_readiness_pass_and_guards(self) -> None:
        from security.approval_policy import load_approval_policy
        from security.release_rehearsal import _make_attestation_entries, _make_synthetic_dist_and_tar

        eng_root = Path(__file__).resolve().parent.parent
        snap_bytes = (eng_root / "snapshots" / "public" / "snapshot.json").read_bytes()
        snap_sha = hashlib.sha256(snap_bytes).hexdigest()
        tar_bytes, dm = _make_synthetic_dist_and_tar(snap_bytes)
        dm_bytes = _canon_bytes(dm)
        tar_sha = hashlib.sha256(tar_bytes).hexdigest()
        dm_sha = hashlib.sha256(dm_bytes).hexdigest()

        policy = load_approval_policy()
        reg = json.loads((eng_root / "security" / "reviewers.json").read_text(encoding="utf-8"))
        reg_bytes = (eng_root / "security" / "reviewers.json").read_bytes()
        reg_sha = hashlib.sha256(reg_bytes).hexdigest()

        eng_sha = "1" * 40
        site_a = "2" * 40
        pr_b = "3" * 40
        run_id = 999001
        repo_name = "race-to-zero/race-to-zero.github.io"
        ae = {
            "schema_version": "rtz-artifact-evidence-v1",
            "eng_repo_commit_sha": eng_sha,
            "site_repo_commit_sha": site_a,
            "snapshot_sha256": snap_sha,
            "dist_manifest_sha256": dm_sha,
            "artifact_tar_sha256": tar_sha,
            "candidate_run_id": run_id,
            "candidate_workflow": TRUSTED_CANDIDATE_WORKFLOW,
            "candidate_repository": repo_name,
            "deterministic_tar": True,
            "created_utc": "2026-12-29T22:05:00Z",
            "cross_repo_provenance": {
                "eng_repo": "race-to-zero/race-to-zero-engine",
                "eng_repo_id": 1515109377,
                "eng_repo_commit_sha": eng_sha,
                "snapshot_manifest_sha256": "a" * 64,
                "expansion_catalogue_sha256": "b" * 64,
                "contracts_sha256": "c" * 64,
                "reviewer_registry_sha256": reg_sha,
            },
            "attestations": _make_attestation_entries(
                tar_sha=tar_sha,
                manifest_sha=dm_sha,
                snapshot_sha=snap_sha,
                commit_sha=site_a,
                run_id=run_id,
            ),
        }
        ae_bytes = _canon_bytes(ae)
        ae_sha = hashlib.sha256(ae_bytes).hexdigest()

        stage2_checks = {
            "verify_dist_clean": True,
            "zero_practice_routes": True,
            "helpers_byte_identical": True,
            "actions_all_sha_pinned": True,
            "contract_drift_zero": True,
            "sbean_conformance_13_of_13": True,
            "invariants_15_of_15": True,
            "comms_safety_behaviour_verified": True,
            "privacy_sanitizer_behaviour_verified": True,
            "fairness_caps_behaviour_verified": True,
            "instruction_manifest_schema_aligned": True,
            "ephemeral_runner_cpu_isolation_verified": True,
            "intake_paused_explicitly_reviewed": True,
            "maturity_level_4_plus": True,
            "frozen_baseline_verified": True,
            "lean_axioms_clean": True,
            "upstream_cbean_strict_verified_or_not_cbean": True,
            "founder_challenge_activation_approval": True,
        }

        def _eval(stage: str, checks_map: dict[str, bool]) -> dict[str, object]:
            te = {
                "schema_version": "rtz-test-evidence-v1",
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_a,
                "snapshot_sha256": snap_sha,
                "generated_utc": "2026-12-29T22:05:00Z",
                "expires_utc": "2026-12-30T01:00:00Z",
                "ai_security_review_status": "non_authoritative_passed",
                "autonomous_production_promotion_allowed": False,
                "checks": dict(checks_map),
                "findings": [],
            }
            te_bytes = _canon_bytes(te)
            te_sha = hashlib.sha256(te_bytes).hexdigest()
            dec = {
                "schema_version": "rtz-release-decision-v1",
                "detached": True,
                "stage": stage,
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_a,
                "candidate_run_id": run_id,
                "snapshot_sha256": snap_sha,
                "artifact_tar_sha256": tar_sha,
                "dist_manifest_sha256": dm_sha,
                "artifact_evidence_sha256": ae_sha,
                "reviewer_registry_sha256": reg_sha,
                "policy_mode": "bootstrap_founder_only",
                "governance_mode": "bootstrap_founder_governed",
                "authorization_mode": "sole_founder_dispatch_and_commit",
                "intake_status": "open",
                "release_pr_repo": repo_name,
                "release_pr_number": 11,
                "authorized_human_reviewers": [
                    {"github_login": "Chokyotager", "github_user_id": 39216971, "org_id": "race-to-zero-founder"}
                ],
                "test_evidence_sha256": te_sha,
                "created_utc": "2026-12-29T22:05:00Z",
                "expires_utc": "2026-12-30T01:00:00Z",
            }
            pr = {
                "number": 11,
                "base": {"repo": {"full_name": repo_name}},
                "head": {"sha": pr_b},
                "user": {"login": "Chokyotager", "id": 39216971, "type": "User"},
            }
            return evaluate_release_readiness(
                stage,
                decision=dec,
                github_pr=pr,
                github_reviews=[],
                test_evidence=te,
                artifact_manifest=dm,
                artifact_evidence=ae,
                reviewer_registry=reg,
                reviewer_registry_bytes=reg_bytes,
                approval_policy=policy,
                expected_artifact_tar_sha256=tar_sha,
                dispatcher_login="Chokyotager",
                dispatcher_user_id=39216971,
                snapshot_bytes=snap_bytes,
                artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes,
                artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes,
                now_utc="2026-12-29T22:25:00Z",
            )

        res_ok = _eval("stage_2_competitive_race", stage2_checks)
        self.assertEqual(res_ok["decision"], "PASS", res_ok["blockers"])
        self.assertEqual(res_ok["blockers"], [])
        self.assertFalse(res_ok["independent_human_security_approval_verified"])
        self.assertEqual(res_ok["independent_human_security_approvals"], 0)

        # Dropping ANY Pillar A/B check MUST block Stage 2 fail-closed.
        for drop_key in ("lean_axioms_clean", "maturity_level_4_plus", "frozen_baseline_verified", "invariants_15_of_15"):
            bad_ch = dict(stage2_checks)
            bad_ch[drop_key] = False
            res_bad = _eval("stage_2_competitive_race", bad_ch)
            self.assertEqual(res_bad["decision"], "BLOCKED", drop_key)

        # Stage 3 MUST stay unconditionally BLOCKED under bootstrap_founder_only / sole_founder_dispatch_and_commit.
        res_s3 = _eval("stage_3_gpu_benchmarking", stage2_checks)
        self.assertEqual(res_s3["decision"], "BLOCKED", res_s3["blockers"])

        # Flagship submissions repo (race-to-zero/open-algorithm-agents, repo_id 1515721584)
        # MUST NEVER be accepted as governance_source_repo or cross_repo_provenance.eng_repo!
        def _eval_with_overrides(*, reg_obj, ae_obj):
            r_bytes = _canon_bytes(reg_obj)
            a_bytes = _canon_bytes(ae_obj)
            r_sha = hashlib.sha256(r_bytes).hexdigest()
            a_sha = hashlib.sha256(a_bytes).hexdigest()
            te_obj = {
                "schema_version": "rtz-test-evidence-v1",
                "stage": "stage_2_competitive_race",
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_a,
                "checks": dict(stage2_checks),
                "unresolved_high_findings": 0,
                "unresolved_critical_findings": 0,
                "autonomous_production_promotion_allowed": False,
                "recorded_utc": "2026-12-28T23:20:00Z",
            }
            t_bytes = _canon_bytes(te_obj)
            dec_obj = {
                "schema_version": "rtz-release-decision-v1",
                "detached": True,
                "stage": "stage_2_competitive_race",
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_a,
                "candidate_run_id": run_id,
                "snapshot_sha256": snap_sha,
                "artifact_tar_sha256": tar_sha,
                "dist_manifest_sha256": dm_sha,
                "artifact_evidence_sha256": a_sha,
                "reviewer_registry_sha256": r_sha,
                "policy_mode": "bootstrap_founder_only",
                "governance_mode": "bootstrap_founder_governed",
                "authorization_mode": "sole_founder_dispatch_and_commit",
                "intake_status": "open",
                "release_pr_repo": repo_name,
                "release_pr_number": 11,
                "authorized_human_reviewers": [
                    {"github_login": "Chokyotager", "github_user_id": 39216971, "org_id": "race-to-zero-founder"}
                ],
                "test_evidence_sha256": hashlib.sha256(t_bytes).hexdigest(),
                "created_utc": "2026-12-28T23:00:00Z",
                "expires_utc": "2026-12-29T01:00:00Z",
            }
            pr_obj = {
                "number": 11,
                "base": {"repo": {"full_name": repo_name}},
                "head": {"sha": pr_b},
                "user": {"login": "Chokyotager", "id": 39216971, "type": "User"},
            }
            return evaluate_release_readiness(
                "stage_2_competitive_race",
                decision=dec_obj,
                github_pr=pr_obj,
                github_reviews=[],
                test_evidence=te_obj,
                artifact_manifest=dm,
                artifact_evidence=ae_obj,
                reviewer_registry=reg_obj,
                reviewer_registry_bytes=r_bytes,
                approval_policy=policy,
                expected_artifact_tar_sha256=tar_sha,
                dispatcher_login="Chokyotager",
                dispatcher_user_id=39216971,
                snapshot_bytes=snap_bytes,
                artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes,
                artifact_evidence_bytes=a_bytes,
                test_evidence_bytes=t_bytes,
                now_utc="2026-12-29T22:25:00Z",
            )

        bad_reg = copy.deepcopy(reg)
        bad_reg["governance_source_repo"] = "race-to-zero/open-algorithm-agents"
        bad_reg["governance_source_repo_id"] = 1515721584
        res_bad_gov = _eval_with_overrides(reg_obj=bad_reg, ae_obj=ae)
        self.assertEqual(res_bad_gov["decision"], "BLOCKED")
        self.assertTrue(
            any("governance_source_repo" in b for b in res_bad_gov["blockers"]),
            res_bad_gov["blockers"],
        )

        bad_reg_id = copy.deepcopy(reg)
        bad_reg_id["governance_source_repo_id"] = 1515721584
        res_bad_gov_id = _eval_with_overrides(reg_obj=bad_reg_id, ae_obj=ae)
        self.assertEqual(res_bad_gov_id["decision"], "BLOCKED")
        self.assertTrue(
            any("governance_source_repo_id" in b for b in res_bad_gov_id["blockers"]),
            res_bad_gov_id["blockers"],
        )

        bad_ae = copy.deepcopy(ae)
        bad_ae["cross_repo_provenance"]["eng_repo"] = "race-to-zero/open-algorithm-agents"
        bad_ae["cross_repo_provenance"]["eng_repo_id"] = 1515721584
        res_bad_eng = _eval_with_overrides(reg_obj=reg, ae_obj=bad_ae)
        self.assertEqual(res_bad_eng["decision"], "BLOCKED")
        self.assertTrue(
            any("eng_repo" in b for b in res_bad_eng["blockers"]),
            res_bad_eng["blockers"],
        )


if __name__ == "__main__":
    unittest.main()
