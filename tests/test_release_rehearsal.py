# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Offline unit tests for the 8-scenario synthetic release rehearsal."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
import unittest

from challenges.registry.validator import validate_against_schema
from security.release_rehearsal import (
    REHEARSAL_BANNER,
    _build_baseline_fixture,
    main as rehearsal_main,
    run_all_rehearsals,
)


class TestReleaseRehearsal(unittest.TestCase):
    def test_baseline_decision_validates_against_canonical_schema(self) -> None:
        from pathlib import Path
        import json as _json

        schema_path = (
            Path(__file__).resolve().parent.parent
            / "challenges"
            / "schemas"
            / "release-decision.schema.json"
        )
        schema = _json.loads(schema_path.read_text(encoding="utf-8"))
        fix = _build_baseline_fixture()
        # validate_against_schema returns None on success and raises on schema violation.
        self.assertIsNone(validate_against_schema(fix["decision"], schema))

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
        self.assertEqual(set(variants.keys()), {"pr_author_self", "dispatcher_self", "bot_account", "ai_agent_login", "unauthorised_user"})
        self.assertTrue(all(v == "BLOCKED" for v in variants.values()))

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
