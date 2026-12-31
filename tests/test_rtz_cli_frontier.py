# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for `rtz-agent frontier` CLI command (with and without a ledger)."""

from __future__ import annotations

import io
import json
import unittest
from contextlib import redirect_stdout
from unittest import mock

from tools import rtz_cli


class TestRtzCliFrontier(unittest.TestCase):
    def test_frontier_without_ledger_preserves_unknowns(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = rtz_cli.main(["frontier"])
        self.assertEqual(rc, 0)
        data = json.loads(buf.getvalue())
        self.assertEqual(data["schema_version"], "rtz-frontier-summary-v1")
        # Unknown ledger-derived metrics MUST remain None, never fabricated as 0!
        self.assertIsNone(data["case_depth_buckets"]["zero_record"])
        self.assertIsNone(data["case_depth_buckets"]["one_record"])
        self.assertIsNone(data["case_depth_buckets"]["multi_improvement"])
        self.assertIsNone(data["ml_vs_classical"]["ml_frontier"]["unbeaten"])
        self.assertIsNone(data["estimated_runway_days"])
        self.assertEqual(data["proven_optimal_cases_count"], 59)
        self.assertEqual(data["release_ready_cases"], 0)
        self.assertIn("ML132", data["proof_verified_awaiting_review"])

    def test_frontier_with_synthetic_ledger_counts_accurately(self) -> None:
        fake_events = [
            {
                "event_id": "evt-f1",
                "type": "plan_evaluated",
                "race_id": "N03",
                "spec_version": 2,
                "case_id": "N03-1",
                "work_cost": 12,
                "proof_verified": True,
                "pr_number": 999,
                "owner_handle": "alice",
                "recorded_at": "2026-12-31T10:00:00Z",
            }
        ]
        buf = io.StringIO()
        with mock.patch("tools.inventory_replenishment._load_ledger_from_git", return_value=fake_events):
            with redirect_stdout(buf):
                rc = rtz_cli.main(["frontier", "--ledger-git-ref", "origin/competition-data"])
        self.assertEqual(rc, 0)
        data = json.loads(buf.getvalue())
        self.assertEqual(data["case_depth_buckets"]["one_record"], 1)
        self.assertEqual(data["case_depth_buckets"]["zero_record"], data["assignable_cases_excl_optimal"] - 1)


if __name__ == "__main__":
    unittest.main()
