# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools.inventory_replenishment."""

from __future__ import annotations

from datetime import datetime, timezone
import unittest

from tools.inventory_replenishment import compute_inventory_report


def _sample_open() -> dict:
    return {
        "races": [
            {
                "race_id": "ML901",
                "source": "ml_frontier",
                "domain": "ml",
                "checker_family": "ArithmeticCircuit",
                "cases": [
                    {"case_id": "ML901-1", "baseline_cost": 100, "reference_cost": 50, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                    {"case_id": "ML901-2", "baseline_cost": 100, "reference_cost": 50, "bot_eligible": True, "headroom_status": "COMPUTATIONALLY_EXHAUSTED"},
                    {"case_id": "ML901-3", "baseline_cost": 100, "reference_cost": 50, "bot_eligible": False, "headroom_status": "PROVEN_OPTIMAL", "lower_bound": 50},
                ],
            }
        ]
    }


class InventoryReplenishmentTests(unittest.TestCase):
    def test_missing_ledger_stays_none(self) -> None:
        r = compute_inventory_report(_sample_open(), ledger_events=None, reserve_families=None)
        inv = r["inventory"]
        vel = r["velocity"]
        self.assertIsNone(inv["verified_with_record"])
        self.assertIsNone(inv["no_record_count"])
        self.assertIsNone(inv["fresh_ml_cases"])
        self.assertIsNone(inv["reserve_families"])
        self.assertIsNone(inv["pending_only_cases"])
        self.assertIsNone(vel["recent_first_discoveries"])
        self.assertIsNone(vel["estimated_runway_days"])
        self.assertEqual(inv["assignable_cases"], 2)
        self.assertEqual(inv["proven_optimal_cases"], 1)
        self.assertEqual(inv["exhausted_cases"], 1)

    def test_triggers_and_marginal_repeat_share(self) -> None:
        now = datetime(2026, 12, 30, 19, 30, tzinfo=timezone.utc)
        events = [
            {"case_id": "ML901-1", "work_cost": 40, "proof_verified": True, "owner_handle": "alice", "recorded_at": "2026-12-30T10:00:00Z"},
            {"case_id": "ML901-1", "work_cost": 39, "proof_verified": True, "owner_handle": "bob", "recorded_at": "2026-12-30T12:00:00Z"},
            {"case_id": "ML901-1", "work_cost": 38, "proof_verified": True, "owner_handle": "alice", "recorded_at": "2026-12-30T14:00:00Z"},
            # Fixture and zero-cost must be ignored.
            {"case_id": "ML901-2", "work_cost": 10, "is_fixture": True, "proof_verified": True, "recorded_at": "2026-12-30T15:00:00Z"},
            {"case_id": "ML901-2", "work_cost": 0, "proof_verified": True, "recorded_at": "2026-12-30T15:00:00Z"},
        ]
        r = compute_inventory_report(
            _sample_open(),
            ledger_events=events,
            reserve_families=5,
            now_utc=now,
        )
        self.assertEqual(r["inventory"]["verified_with_record"], 1)
        self.assertEqual(r["inventory"]["fresh_ml_cases"], 0)
        self.assertEqual(r["inventory"]["effective_remaining_cases"], 0)
        self.assertEqual(r["velocity"]["recent_first_discoveries"], 1)
        self.assertEqual(r["velocity"]["recent_repeat_improvements"], 2)
        self.assertEqual(r["velocity"]["marginal_repeat_share"], 1.0)
        self.assertEqual(r["velocity"]["distinct_recent_operators"], 2)
        self.assertTrue(r["replenishment_needed"])
        codes = {a["code"] for a in r["alerts"]}
        self.assertIn("LOW_FRESH_ML_CASES", codes)
        self.assertIn("LOW_RESERVE_FAMILIES", codes)
        self.assertIn("LOW_RUNWAY_DAYS", codes)
        self.assertIn("HIGH_MARGINAL_REPEAT_SHARE", codes)


if __name__ == "__main__":
    unittest.main()
