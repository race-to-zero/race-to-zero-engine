# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the 10-scenario offline disaster-recovery and continuity rehearsal."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
import unittest

from security.continuity_rehearsal import (
    REHEARSAL_BANNER,
    REQUIRED_SCENARIO_IDS,
    main as rehearsal_main,
    run_all_continuity_rehearsals,
)

REQUIRED_METRIC_KEYS = (
    "scenario_id",
    "reconstructed",
    "recovery_time_seconds",
    "missing_dependencies",
    "historical_proof_reproducible",
    "ledger_leaderboard_consistent",
    "remaining_founder_dependencies",
    "unsupported_recovery_paths",
    "readiness_class",
    "status",
)


class TestContinuityRehearsal(unittest.TestCase):
    def test_all_ten_scenarios_report_honest_metrics(self) -> None:
        report = run_all_continuity_rehearsals()
        self.assertEqual(report["banner"], REHEARSAL_BANNER)
        rows = report["continuity_readiness_matrix"]
        self.assertEqual(len(rows), 10)
        self.assertEqual(tuple(r["scenario_id"] for r in rows), REQUIRED_SCENARIO_IDS)
        for row in rows:
            for key in REQUIRED_METRIC_KEYS:
                self.assertIn(key, row, f"{row['scenario_id']} missing {key}")
            self.assertIn(row["readiness_class"], ("operational", "simulated", "unprovisioned"))
            self.assertIn(row["status"], ("PASS", "DEGRADED_FAIL_CLOSED"))
            self.assertIsInstance(row["recovery_time_seconds"], float)
            self.assertGreaterEqual(row["recovery_time_seconds"], 0.0)

        by_id = {r["scenario_id"]: r for r in rows}
        self.assertEqual(by_id["mirror_unavailable_or_inconsistent"]["readiness_class"], "unprovisioned")
        self.assertEqual(by_id["reviewer_registry_expiration"]["readiness_class"], "operational")
        self.assertEqual(by_id["malicious_or_stale_checkpoint"]["readiness_class"], "operational")
        self.assertTrue(by_id["primary_domain_unavailable_or_compromised"]["reconstructed"])
        self.assertTrue(by_id["signing_key_loss_or_compromise"]["reconstructed"])

    def test_cli_json_exits_zero(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = rehearsal_main(["--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["summary"]["total_scenarios"], 10)


if __name__ == "__main__":
    unittest.main()
