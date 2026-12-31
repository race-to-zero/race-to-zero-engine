# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools.inventory_replenishment."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import tempfile
import unittest

from tools.inventory_replenishment import (
    compute_family_lifecycle,
    compute_inventory_report,
    compute_rolling_reserve_target,
    reconcile_with_snapshot,
)


def _sample_open() -> dict:
    return {
        "races": [
            {
                "race_id": "ML901",
                "spec_version": 1,
                "activation_status": "open",
                "source": "ml_frontier",
                "domain": "ml",
                "checker_family": "ArithmeticCircuit",
                "cases": [
                    {"case_id": "ML901-1", "baseline_cost": 100, "reference_cost": 50, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                    {"case_id": "ML901-2", "baseline_cost": 100, "reference_cost": 50, "bot_eligible": True, "headroom_status": "COMPUTATIONALLY_EXHAUSTED"},
                    {"case_id": "ML901-3", "baseline_cost": 100, "reference_cost": 50, "bot_eligible": False, "headroom_status": "PROVEN_OPTIMAL", "lower_bound": 50},
                    {"case_id": "ML901-4", "baseline_cost": 10, "reference_cost": 6, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                ],
            },
            # Alias race must be excluded from active counts.
            {
                "race_id": "ML901-ALIAS",
                "spec_version": 1,
                "activation_status": "open",
                "alias_of": "ML901",
                "source": "ml_frontier",
                "domain": "ml",
                "cases": [
                    {"case_id": "ML901-ALIAS-1", "baseline_cost": 10, "reference_cost": 5, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                ],
            },
            # Superseded v1 of ML902 must be excluded in favor of v2.
            {
                "race_id": "ML902",
                "spec_version": 1,
                "activation_status": "open",
                "source": "ml_frontier",
                "domain": "ml",
                "cases": [
                    {"case_id": "ML902-1", "baseline_cost": 20, "reference_cost": 10, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                ],
            },
            {
                "race_id": "ML902",
                "spec_version": 2,
                "activation_status": "open",
                "source": "ml_frontier",
                "domain": "ml",
                "cases": [
                    {"case_id": "ML902-1", "baseline_cost": 30, "reference_cost": 15, "bot_eligible": True, "headroom_status": "HEADROOM_DEMONSTRATED"},
                ],
            },
        ]
    }


class InventoryReplenishmentTests(unittest.TestCase):
    def test_missing_ledger_stays_none(self) -> None:
        r = compute_inventory_report(_sample_open(), ledger_events=None, reserve_families=None)
        inv = r["inventory"]
        vel = r["velocity"]
        self.assertIsNone(inv["verified_with_record"])
        self.assertIsNone(inv["zero_incumbent_cases"])
        self.assertIsNone(inv["no_record_count"])
        self.assertIsNone(inv["fresh_ml_cases"])
        self.assertIsNone(inv["reserve_families"])
        self.assertIsNone(inv["family_lifecycle"])
        self.assertIsNone(inv["pending_only_cases"])
        self.assertIsNone(inv["revoked_records_excluded"])
        self.assertIsNone(inv["unverified_or_unpublished_excluded"])
        self.assertIsNone(vel["recent_first_discoveries"])
        self.assertIsNone(vel["first_discoveries"])
        self.assertIsNone(vel["incumbent_improvements"])
        self.assertIsNone(vel["marginal_improvement_distribution"])
        self.assertIsNone(vel["daily_discovery_velocity"])
        self.assertIsNone(vel["estimated_runway_days"])
        self.assertIsNone(inv["certified_gap_cases"])
        self.assertIsNone(inv["distinct_productive_cases"])
        self.assertIsNone(inv["recordless_saturated_cases"])
        self.assertIsNone(inv["release_ready_cases"])
        self.assertIsNone(inv["target_reserve_cases"])
        self.assertIsNone(inv["reserve_deficit_cases"])
        self.assertEqual(r["recommended_action"], "unknown")
        self.assertIsNone(r["snapshot_reconciliation"])
        # ML901 (3 assignable) + ML902 v2 (1 assignable); alias & ML902 v1 excluded.
        self.assertEqual(inv["open_races"], 2)
        self.assertEqual(inv["assignable_cases"], 4)
        self.assertEqual(inv["excluded_aliases"], 1)
        self.assertEqual(inv["excluded_superseded"], 1)
        self.assertEqual(inv["proven_optimal_cases"], 1)
        self.assertEqual(inv["exhausted_cases"], 1)

    def test_triggers_zero_cost_strict_tuple_auth_and_revocations(self) -> None:
        now = datetime(2026, 12, 30, 19, 30, tzinfo=timezone.utc)
        events = [
            # Valid verified + published records on ML901 v1 ML901-1.
            {
                "event_id": "evt-1",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 40,
                "proof_verified": True,
                "pr_number": 101,
                "owner_handle": "alice",
                "recorded_at": "2026-12-30T10:00:00Z",
            },
            {
                "event_id": "evt-2",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 39,
                "proof_verified": True,
                "merge_commit_sha": "abc123",
                "owner_handle": "bob",
                "recorded_at": "2026-12-30T12:00:00Z",
            },
            {
                "event_id": "evt-3",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 38,
                "proof_verified": True,
                "receipt_signature_algorithm": "hybrid-ed25519-ml-dsa-65",
                "owner_handle": "alice",
                "recorded_at": "2026-12-30T14:00:00Z",
            },
            # Valid verified cost == 0 MUST be preserved in verified_with_record AND excluded from fresh_ml_cases.
            {
                "event_id": "evt-zero",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-4",
                "work_cost": 0,
                "proof_verified": True,
                "pr_number": 102,
                "owner_handle": "alice",
                "recorded_at": "2026-12-30T14:30:00Z",
            },
            # Revoked record via record_revoked referencing revoked_event_id MUST be excluded.
            {
                "event_id": "evt-rev-target",
                "type": "plan_evaluated",
                "race_id": "ML902",
                "spec_version": 2,
                "case_id": "ML902-1",
                "work_cost": 12,
                "proof_verified": True,
                "pr_number": 103,
                "owner_handle": "charlie",
                "recorded_at": "2026-12-30T15:00:00Z",
            },
            {
                "event_id": "evt-rev-notice",
                "type": "record_revoked",
                "revoked_event_id": "evt-rev-target",
                "recorded_at": "2026-12-30T15:05:00Z",
            },
            # Superseded version (ML902 v1 != current v2) with matching bare case_id MUST be excluded.
            {
                "event_id": "evt-old-ver",
                "type": "plan_evaluated",
                "race_id": "ML902",
                "spec_version": 1,
                "case_id": "ML902-1",
                "work_cost": 5,
                "proof_verified": True,
                "pr_number": 104,
                "recorded_at": "2026-12-30T15:10:00Z",
            },
            # Missing publication evidence (no merge_commit_sha / receipt_signature_algorithm / pr_number).
            {
                "event_id": "evt-unpub",
                "type": "plan_evaluated",
                "race_id": "ML902",
                "spec_version": 2,
                "case_id": "ML902-1",
                "work_cost": 11,
                "proof_verified": True,
                "recorded_at": "2026-12-30T15:20:00Z",
            },
            # Missing proof_verified must NOT default to True.
            {
                "event_id": "evt-unver",
                "type": "plan_evaluated",
                "race_id": "ML902",
                "spec_version": 2,
                "case_id": "ML902-1",
                "work_cost": 10,
                "pr_number": 105,
                "recorded_at": "2026-12-30T15:25:00Z",
            },
            # Bare case_id without race_id/spec_version MUST be ignored.
            {
                "event_id": "evt-bare",
                "case_id": "ML902-1",
                "work_cost": 9,
                "proof_verified": True,
                "pr_number": 106,
                "recorded_at": "2026-12-30T15:30:00Z",
            },
            # Fixture must be ignored.
            {
                "event_id": "evt-fix",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-2",
                "work_cost": 10,
                "is_fixture": True,
                "proof_verified": True,
                "pr_number": 107,
                "recorded_at": "2026-12-30T15:35:00Z",
            },
            # Inline revoked event type must be ignored.
            {
                "event_id": "evt-inline-rev",
                "type": "revoked",
                "race_id": "ML902",
                "spec_version": 2,
                "case_id": "ML902-1",
                "work_cost": 8,
                "proof_verified": True,
                "pr_number": 108,
                "recorded_at": "2026-12-30T15:40:00Z",
            },
        ]
        r = compute_inventory_report(
            _sample_open(),
            ledger_events=events,
            reserve_families=5,
            now_utc=now,
        )
        inv = r["inventory"]
        # ML901-1 (cost 38) + ML901-4 (cost 0) = 2 verified records; ML902-1 remains fresh!
        self.assertEqual(inv["verified_with_record"], 2)
        self.assertEqual(inv["zero_incumbent_cases"], 1)
        self.assertEqual(inv["fresh_ml_cases"], 1)
        self.assertEqual(inv["effective_remaining_cases"], 1)
        self.assertEqual(inv["revoked_records_excluded"], 1)
        self.assertEqual(inv["unverified_or_unpublished_excluded"], 2)
        self.assertEqual(inv["unmatched_or_superseded_events"], 2)
        self.assertEqual(r["velocity"]["recent_first_discoveries"], 2)
        self.assertEqual(r["velocity"]["recent_repeat_improvements"], 2)
        self.assertEqual(r["velocity"]["first_discoveries"], 2)
        self.assertEqual(r["velocity"]["incumbent_improvements"], 2)
        self.assertEqual(
            r["velocity"]["marginal_improvement_distribution"],
            {"delta_1": 2, "delta_2_to_5": 0, "delta_gt_5": 0},
        )
        self.assertEqual(inv["distinct_productive_cases"], 2)
        self.assertIsNone(inv["certified_gap_cases"])  # headroom_doc not supplied and no proved LB status
        self.assertEqual(inv["recordless_saturated_cases"], 2)  # ML901-2 exhausted + ML901-3 PO w/o record
        self.assertEqual(r["velocity"]["marginal_repeat_share"], 1.0)
        self.assertEqual(r["velocity"]["distinct_recent_operators"], 2)
        self.assertTrue(r["replenishment_needed"])
        codes = {a["code"] for a in r["alerts"]}
        self.assertIn("LOW_FRESH_ML_CASES", codes)
        self.assertIn("LOW_RESERVE_FAMILIES", codes)
        self.assertIn("LOW_RUNWAY_DAYS", codes)
        self.assertIn("HIGH_MARGINAL_REPEAT_SHARE", codes)

    def test_family_lifecycle_never_counts_portfolio_ready_or_planned_gen3_as_release_ready(self) -> None:
        open_doc = {
            "races": [
                {"race_id": "ML101", "spec_version": 1, "activation_status": "open"},
                {"race_id": "ML111", "spec_version": 2, "activation_status": "open"},
            ]
        }
        gen2_doc = {
            "families": [
                {"id": "ML106", "status": "ready_gen2_wave"},
                {"id": "BLOCKED-X", "status": "verifier_blocked"},
                {"id": "ML113", "status": "verifier_extension_needed"},
            ]
        }
        gen3_doc = {
            "families": [
                {"id": "ML113", "status": "portfolio_ready"},
                {"id": "ML114", "status": "planned_gen3"},
                {"id": "ML115", "status": "release_ready"},
            ]
        }
        with tempfile.TemporaryDirectory() as td:
            cdir = Path(td)
            # Real release-ready evidence record (proof_replayed_ok + negative_fixture_rejected).
            rr = cdir / "ML200" / "v1"
            rr.mkdir(parents=True)
            (rr / "evidence_record.json").write_text(json.dumps({
                "race_id": "ML200",
                "version": "v1",
                "recorded_checks": {"proof_replayed_ok": True, "independent_readiness_reviewed": False},
                "lean_verification": {"negative_fixture_rejected": True},
            }), encoding="utf-8")
            # Evidence record without negative_fixture_rejected -> independently_verified only.
            iv = cdir / "ML201" / "v1"
            iv.mkdir(parents=True)
            (iv / "evidence_record.json").write_text(json.dumps({
                "race_id": "ML201",
                "version": "v1",
                "recorded_checks": {"proof_replayed_ok": True, "independent_readiness_reviewed": True},
                "lean_verification": {"negative_fixture_rejected": False},
            }), encoding="utf-8")
            # Superseded ML111 v1 evidence record (v2 already open!) must NOT count as release_ready.
            sup = cdir / "ML111" / "v1"
            sup.mkdir(parents=True)
            (sup / "evidence_record.json").write_text(json.dumps({
                "race_id": "ML111",
                "version": "v1",
                "recorded_checks": {"proof_replayed_ok": True},
                "lean_verification": {"negative_fixture_rejected": True},
            }), encoding="utf-8")

            res = compute_family_lifecycle(
                open_doc,
                challenges_dir=cdir,
                gen2_backlog_doc=gen2_doc,
                gen3_portfolio_doc=gen3_doc,
            )
            counts = res["counts"]
            self.assertEqual(counts["production_active"], 2)  # ML101, ML111
            self.assertEqual(counts["release_ready"], 0)  # Self-declared ML115 & unreviewed ML200 MUST NOT count as release_ready!
            self.assertEqual(res["release_ready_ids"], [])
            self.assertEqual(counts["proof_verified"], 1)  # ML200 (proof + neg OK, NOT yet reviewed/authorised)
            self.assertEqual(counts["independently_verified"], 1)  # ML201
            self.assertEqual(counts["implemented"], 0)
            self.assertEqual(counts["specified"], 3)  # ML106 (no pkg dir), ML113 (portfolio_ready), ML115 (self-declared advisory only)
            self.assertEqual(counts["proposed"], 2)  # BLOCKED-X, ML114 (planned_gen3)
            self.assertEqual(res["excluded_superseded"], 1)  # ML111 v1

    def test_reconcile_with_snapshot_preserves_none_pending_and_reports_deltas(self) -> None:
        rep = compute_inventory_report(_sample_open(), ledger_events=[
            {
                "event_id": "e1",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 40,
                "proof_verified": True,
                "pr_number": 1,
                "recorded_at": "2026-12-30T10:00:00Z",
            }
        ])
        snap = {
            "entries": [],
            "task_index": {
                "tasks": [
                    {"bot_eligible": True, "revoked": False, "status": "open", "unique_verified_discoveries": 0, "headroom_status": "HEADROOM_UNKNOWN", "saturation_state": "UNEXPLORED"},
                    {"bot_eligible": True, "revoked": False, "status": "open", "unique_verified_discoveries": 0, "headroom_status": "HEADROOM_UNKNOWN", "saturation_state": "COMPUTATIONALLY_EXHAUSTED"},
                    {"bot_eligible": True, "revoked": False, "status": "open", "unique_verified_discoveries": 0, "headroom_status": "HEADROOM_UNKNOWN", "saturation_state": "UNEXPLORED"},
                    {"bot_eligible": True, "revoked": False, "status": "open", "unique_verified_discoveries": 0, "headroom_status": "HEADROOM_DEMONSTRATED", "saturation_state": "UNEXPLORED"},
                ]
            },
        }
        rec = reconcile_with_snapshot(rep, snap)
        self.assertIsNone(rec["pending_pr_count"])
        self.assertEqual(rec["task_index_assignable"], 4)
        self.assertEqual(rec["assignable_delta"], 0)
        self.assertEqual(rec["verified_record_delta"], 1)
        self.assertEqual(rec["exhausted_delta"], 0)
        self.assertFalse(rec["consistent"])
        self.assertEqual(len(rec["discrepancies"]), 1)

    def test_submission_revoked_and_headroom_by_race_id(self) -> None:
        hr_doc = {
            "by_race_id": {
                "ML902": {
                    "race_id": "ML902",
                    "spec_version": 2,
                    "cases": {
                        "ML902-1": {"case_id": "ML902-1", "headroom_status": "COMPUTATIONALLY_EXHAUSTED"},
                    },
                },
                # Wrong version (v1) must NOT affect v2.
                "ML902-old": {
                    "race_id": "ML902",
                    "spec_version": 1,
                    "cases": {
                        "ML902-1": {"case_id": "ML902-1", "headroom_status": "PROVEN_OPTIMAL"},
                    },
                },
            }
        }
        events = [
            {
                "event_id": "evt-s1",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 40,
                "proof_verified": True,
                "pr_number": 200,
                "recorded_at": "2026-12-30T10:00:00Z",
            },
            {
                "event_id": "evt-s2",
                "type": "submission_revoked",
                "target_event_id": "evt-s1",
                "recorded_at": "2026-12-30T11:00:00Z",
            },
        ]
        rep = compute_inventory_report(_sample_open(), headroom_doc=hr_doc, ledger_events=events)
        self.assertEqual(rep["inventory"]["exhausted_cases"], 2)  # ML901-2 + ML902-1 (v2)
        self.assertEqual(rep["inventory"]["proven_optimal_cases"], 1)  # ML901-3 only
        self.assertEqual(rep["inventory"]["verified_with_record"], 0)
        self.assertEqual(rep["inventory"]["revoked_records_excluded"], 1)

    def test_rolling_reserve_target_scaling_and_recommended_actions(self) -> None:
        self.assertIsNone(compute_rolling_reserve_target(None))
        self.assertEqual(compute_rolling_reserve_target(0.0), 100)
        self.assertEqual(compute_rolling_reserve_target(10.0), 100)
        self.assertEqual(compute_rolling_reserve_target(25.0), 175)
        self.assertEqual(compute_rolling_reserve_target(60.0), 420)
        self.assertEqual(compute_rolling_reserve_target(200.0), 500)

        now = datetime(2026, 12, 31, 9, 0, tzinfo=timezone.utc)
        # Single fresh first discovery (low velocity -> target=20); release_ready_cases=0 -> replenish_now.
        events = [
            {
                "event_id": "evt-r1",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 40,
                "proof_verified": True,
                "pr_number": 10,
                "recorded_at": "2026-12-31T08:00:00Z",
            },
            {
                "event_id": "evt-r2",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 37,
                "proof_verified": True,
                "pr_number": 11,
                "recorded_at": "2026-12-31T08:10:00Z",
            },
            {
                "event_id": "evt-r3",
                "type": "plan_evaluated",
                "race_id": "ML901",
                "spec_version": 1,
                "case_id": "ML901-1",
                "work_cost": 29,
                "proof_verified": True,
                "pr_number": 12,
                "recorded_at": "2026-12-31T08:20:00Z",
            },
        ]
        rep_now = compute_inventory_report(
            _sample_open(),
            ledger_events=events,
            reserve_families=0,
            release_ready_cases=0,
            now_utc=now,
        )
        self.assertEqual(rep_now["rolling_reserve"]["target_reserve_cases"], 100)
        self.assertEqual(rep_now["rolling_reserve"]["reserve_deficit_cases"], 100)
        self.assertEqual(rep_now["recommended_action"], "replenish_now")
        self.assertEqual(
            rep_now["velocity"]["marginal_improvement_distribution"],
            {"delta_1": 0, "delta_2_to_5": 1, "delta_gt_5": 1},
        )
        self.assertIn("LOW_RESERVE_CASES", {a["code"] for a in rep_now["alerts"]})

        # Sufficient release_ready_cases with adequate fresh ML cases and runway -> stage_next_batch / healthy.
        big_open = {
            "races": [
                {
                    "race_id": f"ML9{i:02d}",
                    "spec_version": 1,
                    "activation_status": "open",
                    "source": "ml_frontier",
                    "domain": "ml",
                    "checker_family": "ArithmeticCircuit",
                    "cases": [
                        {
                            "case_id": f"ML9{i:02d}-1",
                            "baseline_cost": 100,
                            "reference_cost": 50,
                            "bot_eligible": True,
                            "headroom_status": "HEADROOM_UNKNOWN",
                        }
                    ],
                }
                for i in range(110)
            ]
        }
        ev_big = [
            {
                "event_id": "evt-b1",
                "type": "plan_evaluated",
                "race_id": "ML900",
                "spec_version": 1,
                "case_id": "ML900-1",
                "work_cost": 40,
                "proof_verified": True,
                "pr_number": 50,
                "recorded_at": "2026-12-31T08:00:00Z",
            }
        ]
        rep_stage = compute_inventory_report(
            big_open,
            ledger_events=ev_big,
            reserve_families=5,
            release_ready_cases=15,
            now_utc=now,
        )
        self.assertEqual(rep_stage["recommended_action"], "stage_next_batch")

        rep_healthy = compute_inventory_report(
            big_open,
            ledger_events=ev_big,
            reserve_families=15,
            release_ready_cases=100,
            now_utc=now,
        )
        self.assertEqual(rep_healthy["recommended_action"], "healthy")
        self.assertEqual(rep_healthy["rolling_reserve"]["reserve_deficit_cases"], 0)

    def test_release_ready_cases_and_saturation_doc_recordless_count(self) -> None:
        open_doc = {
            "races": [
                {
                    "race_id": "ML901",
                    "spec_version": 1,
                    "activation_status": "open",
                    "source": "ml_frontier",
                    "domain": "ml",
                    "cases": [
                        {"case_id": "ML901-1", "baseline_cost": 10, "reference_cost": 8, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                        {"case_id": "ML901-2", "baseline_cost": 10, "reference_cost": 8, "bot_eligible": True, "headroom_status": "HEADROOM_UNKNOWN"},
                    ],
                }
            ]
        }
        sat_doc = {
            "cases": [
                {"race_id": "ML901", "spec_version": 1, "case_id": "ML901-2", "classification": "suspected_optimal"},
            ]
        }
        rep = compute_inventory_report(open_doc, ledger_events=[], saturation_doc=sat_doc)
        self.assertEqual(rep["inventory"]["recordless_saturated_cases"], 1)
        self.assertIsNone(rep["inventory"]["certified_gap_cases"])

        # Certified positive lower-bound gap when headroom_doc reports proved lower_bound < incumbent/ref.
        hr_gap = {
            "by_race_id": {
                "ML901": {
                    "race_id": "ML901",
                    "spec_version": 1,
                    "cases": {
                        "ML901-1": {"case_id": "ML901-1", "lower_bound": 4, "lower_bound_status": "proved"},
                        "ML901-2": {"case_id": "ML901-2", "lower_bound": 8, "lower_bound_status": "proved"},
                    },
                }
            }
        }
        rep_gap = compute_inventory_report(open_doc, headroom_doc=hr_gap, ledger_events=[])
        self.assertEqual(rep_gap["inventory"]["certified_gap_cases"], 1)  # ML901-1: ref 8 > lb 4

        with tempfile.TemporaryDirectory() as td:
            cdir = Path(td)
            pkg = cdir / "ML200" / "v1"
            pkg.mkdir(parents=True)
            (pkg / "evidence_record.json").write_text(json.dumps({
                "race_id": "ML200",
                "version": "v1",
                "recorded_checks": {
                    "proof_replayed_ok": True,
                    "independent_readiness_reviewed": True,
                    "release_authorised": True,
                },
                "lean_verification": {"negative_fixture_rejected": True},
            }), encoding="utf-8")
            (pkg / "cases.json").write_text(json.dumps({
                "cases": [{"case_id": "ML200-1"}, {"case_id": "ML200-2"}, {"case_id": "ML200-3"}],
            }), encoding="utf-8")
            lc = compute_family_lifecycle({"races": []}, challenges_dir=cdir)
            self.assertEqual(lc["release_ready_cases"], 3)
            self.assertEqual(lc["release_ready_cases_by_family"], {"ML200": 3})

            # Without independent_readiness_reviewed & release_authorised -> proof_verified ONLY, NOT release_ready!
            pkg2 = cdir / "ML202" / "v1"
            pkg2.mkdir(parents=True)
            (pkg2 / "evidence_record.json").write_text(json.dumps({
                "race_id": "ML202",
                "version": "v1",
                "recorded_checks": {"proof_replayed_ok": True, "independent_readiness_reviewed": False},
                "lean_verification": {"negative_fixture_rejected": True},
            }), encoding="utf-8")
            lc2 = compute_family_lifecycle({"races": []}, challenges_dir=cdir)
            self.assertEqual(lc2["counts"]["proof_verified"], 1)
            self.assertEqual(lc2["counts"]["release_ready"], 1)
            self.assertEqual(lc2["release_ready_ids"], ["ML200"])


if __name__ == "__main__":
    unittest.main()
