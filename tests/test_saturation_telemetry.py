# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for evidence-derived saturation telemetry in tools/export_snapshot.py."""

from __future__ import annotations

import unittest

from tools.export_snapshot import _attach_task_index, _classify_saturation_state


class TestSaturationTelemetry(unittest.TestCase):
    def test_8_state_classification_plateau_is_never_optimal(self) -> None:
        self.assertEqual(
            _classify_saturation_state(
                headroom_status="PROVEN_OPTIMAL",
                lifecycle_state="optimal",
                unique_verified_discoveries=3,
                days_since_improvement=10.0,
                outstanding_verifications=0,
                distinct_operators=2,
            ),
            "PROVEN_OPTIMAL",
        )
        self.assertEqual(
            _classify_saturation_state(
                headroom_status="VERIFIER_LIMITED",
                lifecycle_state="open",
                unique_verified_discoveries=2,
                days_since_improvement=5.0,
                outstanding_verifications=0,
                distinct_operators=2,
            ),
            "VERIFIER_LIMITED",
        )
        # Plateau with 1 operator after 5 days -> SEARCH_PLATEAU (NOT PROVEN_OPTIMAL).
        self.assertEqual(
            _classify_saturation_state(
                headroom_status="HEADROOM_DEMONSTRATED",
                lifecycle_state="open",
                unique_verified_discoveries=2,
                days_since_improvement=5.0,
                outstanding_verifications=0,
                distinct_operators=1,
            ),
            "SEARCH_PLATEAU",
        )
        # 2+ operators converged without lower bound -> LOWER_BOUND_PENDING.
        self.assertEqual(
            _classify_saturation_state(
                headroom_status="HEADROOM_DEMONSTRATED",
                lifecycle_state="open",
                unique_verified_discoveries=4,
                days_since_improvement=4.0,
                outstanding_verifications=0,
                distinct_operators=2,
            ),
            "LOWER_BOUND_PENDING",
        )
        self.assertEqual(
            _classify_saturation_state(
                headroom_status="HEADROOM_DEMONSTRATED",
                lifecycle_state="open",
                unique_verified_discoveries=0,
                days_since_improvement=None,
                outstanding_verifications=0,
                distinct_operators=0,
            ),
            "UNEXPLORED",
        )
        self.assertEqual(
            _classify_saturation_state(
                headroom_status="HEADROOM_DEMONSTRATED",
                lifecycle_state="open",
                unique_verified_discoveries=0,
                days_since_improvement=None,
                outstanding_verifications=2,
                distinct_operators=0,
            ),
            "ACTIVE_SEARCH",
        )

    def test_real_ledger_derivation_and_unknown_none_when_offline(self) -> None:
        snap = {
            "fixture_mode": "production",
            "generated_at": "2026-12-29T21:00:00Z",
            "intake_paused": False,
            "families": [{"id": "O02", "domain": "Classical"}, {"id": "ML005", "domain": "ML"}],
            "capabilities": {"capabilities": {"gpu_benchmarking": {"enabled_in_production": False}}},
            "open_races": [
                {
                    "id": "O02",
                    "spec_version": 1,
                    "family": "Comparator networks",
                    "checker_family": "ComparatorNetwork",
                    "status": "open",
                    "record_enabled": True,
                    "lifecycle_state": "open",
                    "bot_eligible": True,
                    "assignable_case_ids": ["O02-1", "O02-3"],
                    "case_incumbents": {
                        "O02-1": {
                            "cost": 31,
                            "baseline_cost": 42,
                            "bot_eligible": True,
                            "headroom_status": "HEADROOM_DEMONSTRATED",
                        },
                        "O02-3": {
                            "cost": 292,
                            "baseline_cost": 476,
                            "bot_eligible": True,
                            "headroom_status": "HEADROOM_DEMONSTRATED",
                        },
                    },
                }
            ],
        }
        events = [
            {
                "race_id": "O02",
                "spec_version": 1,
                "case_id": "O02-1",
                "owner_id": 39216971,
                "authorship_mode": "ai_assisted",
                "proof_verified": True,
                "recorded_at": "2026-12-25T21:00:00Z",
            },
            {
                "race_id": "O02",
                "spec_version": 1,
                "case_id": "O02-1",
                "owner_id": 39216971,
                "authorship_mode": "agent",
                "proof_verified": True,
                "recorded_at": "2026-12-25T22:00:00Z",
            },
        ]
        # Offline (no open_prs or research_issues_snapshot) -> unavailable metrics MUST be None, never fake 0!
        _attach_task_index(snap, events=events)
        tasks = {t["case_id"]: t for t in snap["task_index"]["tasks"]}
        t1 = tasks["O02-1"]
        t3 = tasks["O02-3"]
        self.assertEqual(t1["exploration_count"], 2)
        self.assertEqual(t1["first_improvement_count"], 1)
        self.assertEqual(t1["subsequent_improvement_count"], 1)
        self.assertEqual(t1["absolute_improvement"], 11)
        self.assertAlmostEqual(t1["relative_improvement_pct"], 26.19, places=2)
        self.assertEqual(t1["distinct_operators"], 1)
        self.assertEqual(t1["search_method_diversity"], 2)
        self.assertEqual(t1["saturation_state"], "SEARCH_PLATEAU")
        self.assertIsNone(t1["outstanding_verifications"])
        self.assertIsNone(t1["prior_unsuccessful_attempts"])
        self.assertIsNone(t1["missing_reproductions"])
        self.assertEqual(t3["exploration_count"], 0)
        self.assertIsNone(t3["days_since_improvement"])
        self.assertEqual(t3["saturation_state"], "UNEXPLORED")
        # UNEXPLORED O02-3 MUST be prioritized ahead of already-explored O02-1!
        self.assertEqual(snap["task_index"]["tasks"][0]["case_id"], "O02-3")
        self.assertEqual(snap["saturation_summary"]["unique_verified_discoveries"], 2)
        self.assertIn("ComparatorNetwork", snap["saturation_summary"]["by_verifier_class"])

        # With live open_prs and research_issues_snapshot -> real counts populate!
        _attach_task_index(
            snap,
            events=events,
            open_prs=[{"title": "[O02 v1 (O02-3)] o02-v1-case3-opt-250"}],
            research_issues_snapshot={
                "issues": [
                    {
                        "race_id": "O02",
                        "spec_version": 1,
                        "case_id": "O02-3",
                        "recent_notes": [
                            {"tag": "NEGATIVE RESULT", "timestamp_utc": "2026-12-29T20:00:00Z"},
                        ],
                    }
                ]
            },
        )
        t3_live = {t["case_id"]: t for t in snap["task_index"]["tasks"]}["O02-3"]
        self.assertEqual(t3_live["outstanding_verifications"], 1)
        self.assertEqual(t3_live["prior_unsuccessful_attempts"], 1)
        self.assertEqual(t3_live["recent_activity_count"], 1)
        self.assertEqual(t3_live["saturation_state"], "ACTIVE_SEARCH")


if __name__ == "__main__":
    unittest.main()
