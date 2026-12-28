# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Offline unit tests for the 8-scenario synthetic release rehearsal."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
from pathlib import Path
import unittest

from challenges.registry.validator import validate_against_schema
from security.release_rehearsal import (
    REHEARSAL_BANNER,
    _build_baseline_fixture,
    main as rehearsal_main,
    run_all_rehearsals,
    run_detached_release_lifecycle_demo,
    run_sole_founder_stage0_rehearsal,
)


class TestReleaseRehearsal(unittest.TestCase):
    def test_baseline_docs_validate_against_all_five_canonical_schemas(self) -> None:
        schemas_dir = Path(__file__).resolve().parent.parent / "challenges" / "schemas"
        fix = _build_baseline_fixture()
        for doc, schema_name in (
            (fix["decision"], "release-decision.schema.json"),
            (fix["artifact_manifest"], "dist-manifest.schema.json"),
            (fix["artifact_evidence"], "artifact-evidence.schema.json"),
            (fix["test_evidence"], "test-evidence.schema.json"),
            (fix["reviewer_registry"], "reviewer-registry.schema.json"),
        ):
            schema = json.loads((schemas_dir / schema_name).read_text(encoding="utf-8"))
            self.assertIsNone(validate_against_schema(doc, schema), schema_name)

    def test_all_eight_rehearsal_scenarios_match_expected_verdicts(self) -> None:
        report = run_all_rehearsals()
        self.assertEqual(report["banner"], REHEARSAL_BANNER)
        sc = report["scenarios"]
        self.assertEqual(len(sc), 8)
        for name, item in sc.items():
            self.assertTrue(item["ok"], f"{name}: {item}")

        self.assertEqual(sc["1_valid_synthetic_stage0_rehearsal"]["decision"], "PASS")
        for blocked_key in (
            "2_missing_github_approval",
            "3_stale_commit_and_expired_decision",
            "4_inconsistent_eng_sha_snapshot_and_tampered_tar",
            "5_self_approval_dispatcher_bot_ai_unauthorised",
            "6_stale_or_failing_test_evidence",
            "7_stage1_missing_cgroups_v2_isolation",
            "8_stage4_missing_stage2_maturity_and_autonomous_promo_true",
        ):
            self.assertEqual(sc[blocked_key]["decision"], "BLOCKED", blocked_key)

        variants = sc["5_self_approval_dispatcher_bot_ai_unauthorised"]["variants"]
        self.assertEqual(
            set(variants.keys()),
            {"pr_author_self", "dispatcher_self", "bot_account", "ai_agent_login", "unauthorised_user"},
        )
        self.assertTrue(all(v == "BLOCKED" for v in variants.values()))

    def test_detached_release_lifecycle_demo(self) -> None:
        res = run_detached_release_lifecycle_demo()
        self.assertEqual(res["banner"], REHEARSAL_BANNER)
        self.assertTrue(res["all_ok"], res)
        self.assertNotEqual(res["candidate_commit_a"], res["approval_pr_head_b"])
        self.assertTrue(res["slsa_statement_verified"])
        self.assertEqual(res["clean_decision"], "PASS")
        self.assertTrue(res["deployed_tar_matches_attested"])
        self.assertEqual(
            res["negative_checks"],
            {
                "circular_pr_head_equals_a": "BLOCKED",
                "stale_approval_after_b2_push": "BLOCKED",
                "missing_founder_role": "BLOCKED",
                "missing_security_role": "BLOCKED",
                "evidence_pr_untrusted_registry": "BLOCKED",
                "untrusted_workflow_slsa": "BLOCKED",
                "revoked_reviewer": "BLOCKED",
                "missing_mandatory_check": "BLOCKED",
                "tampered_tar_1byte": "BLOCKED",
            },
        )

    def test_sole_founder_stage0_rehearsal(self) -> None:
        res = run_sole_founder_stage0_rehearsal()
        self.assertTrue(res["all_ok"], res)
        u = res["item_u_valid_stage0"]
        self.assertEqual(u["decision"], "PASS")
        self.assertTrue(u["founder_authorization_verified"])
        self.assertFalse(u["independent_human_security_approval_verified"])
        self.assertEqual(u["independent_human_security_approvals"], 0)
        self.assertFalse(u["multi_maintainer_quorum_verified"])
        self.assertTrue(u["automated_verification_passed"])
        for k, v in res["negative_checks"].items():
            self.assertEqual(v, "BLOCKED", k)

    def test_cli_json_exits_zero(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = rehearsal_main(["--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["banner"], REHEARSAL_BANNER)
        self.assertEqual(len(parsed["scenarios"]), 8)


if __name__ == "__main__":
    unittest.main()
