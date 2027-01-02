# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for deterministic, rotating, family-diverse assignment recommendations."""

from __future__ import annotations

import io
import json
import unittest
from contextlib import redirect_stdout

from rtz_mcp.config import MCPPolicy
from rtz_mcp.core import RaceToZeroMCP
from tools import export_snapshot, rtz_cli
from tools.assignment_diversity import (
    DIVERSE_ASSIGNMENTS_SCHEMA_VERSION,
    build_diverse_recommendations,
    compute_rotation_epoch,
)


def _skewed_task_pool() -> list[dict]:
    """50 BilinearTensor cases + 15 cases across 5 other families (3 each)."""
    tasks: list[dict] = []
    # 50 BilinearTensor cases (mix of zero-record, improved, plateaued, hard)
    for i in range(1, 51):
        disc = 0 if i <= 25 else (2 if i <= 40 else 1)
        sat = "UNEXPLORED" if disc == 0 else ("SEARCH_PLATEAU" if i > 40 else "ACTIVE_SEARCH")
        tasks.append(
            {
                "task_id": f"ML{i:03d}-1-v1",
                "race_id": f"ML{i:03d}",
                "case_id": f"ML{i:03d}-1",
                "spec_version": 1,
                "checker_family": "BilinearTensor",
                "family": "Matrix & Tensor",
                "domain": "Machine learning",
                "status": "open",
                "bot_eligible": True,
                "headroom_status": "HEADROOM_DEMONSTRATED" if i % 2 == 0 else "HEADROOM_UNKNOWN",
                "saturation_state": sat,
                "difficulty_tier": 4,
                "unique_verified_discoveries": disc,
                "baseline_cost": 100 + i,
                "incumbent_cost": 80 + i if disc > 0 else 100 + i,
                "relative_improvement_pct": 20.0 if disc > 0 else None,
                "verified_lower_bound": 70 if i > 40 else None,
                "remaining_provable_gap": (10 + i) if i > 40 else None,
                "prior_unsuccessful_attempts": None,
                "recent_activity_count": None,
            }
        )

    other_families = [
        ("ArithmeticCircuit", "AC"),
        ("BitwiseCircuit", "BC"),
        ("FusionRematDAG", "FR"),
        ("GraphElimination", "GE"),
        ("QuantizedLinear", "QL"),
    ]
    for fam, prefix in other_families:
        for j in range(1, 4):
            disc = 0 if j == 1 else 1
            sat = "UNEXPLORED" if j == 1 else ("LOWER_BOUND_PENDING" if j == 3 else "ACTIVE_SEARCH")
            tasks.append(
                {
                    "task_id": f"{prefix}0{j}-1-v1",
                    "race_id": f"{prefix}0{j}",
                    "case_id": f"{prefix}0{j}-1",
                    "spec_version": 1,
                    "checker_family": fam,
                    "family": fam,
                    "domain": "Machine learning",
                    "status": "open",
                    "bot_eligible": True,
                    "headroom_status": "HEADROOM_DEMONSTRATED" if j != 1 else "HEADROOM_UNKNOWN",
                    "saturation_state": sat,
                    "difficulty_tier": 3 + (j % 3),
                    "unique_verified_discoveries": disc,
                    "baseline_cost": 200 + j * 10,
                    "incumbent_cost": 160 + j * 10 if disc > 0 else 200 + j * 10,
                    "relative_improvement_pct": 18.0 if disc > 0 else None,
                    "verified_lower_bound": 150 if j == 3 else None,
                    "remaining_provable_gap": 10 if j == 3 else None,
                    "prior_unsuccessful_attempts": None,
                    "recent_activity_count": None,
                }
            )
    return tasks


class TestAssignmentDiversity(unittest.TestCase):
    def test_determinism_and_hourly_rotation(self) -> None:
        pool = _skewed_task_pool()
        t0 = "2027-01-02T10:15:00Z"
        t1 = "2027-01-02T11:15:00Z"

        r_a = build_diverse_recommendations(pool, generated_at=t0)
        r_b = build_diverse_recommendations(pool, generated_at=t0)
        self.assertEqual(r_a, r_b)
        self.assertEqual(r_a["schema_version"], DIVERSE_ASSIGNMENTS_SCHEMA_VERSION)
        self.assertEqual(r_a["rotation_epoch"], compute_rotation_epoch(t0))

        r_next = build_diverse_recommendations(pool, generated_at=t1)
        self.assertEqual(r_next["rotation_epoch"], r_a["rotation_epoch"] + 1)
        ids_a = [x["case_id"] for x in r_a["balanced_rotation"]]
        ids_next = [x["case_id"] for x in r_next["balanced_rotation"]]
        self.assertNotEqual(ids_a, ids_next)

        # Unparseable timestamp uses stable SHA-256 fallback cleanly
        r_fb1 = build_diverse_recommendations(pool, generated_at="not-a-timestamp")
        r_fb2 = build_diverse_recommendations(pool, generated_at="not-a-timestamp")
        self.assertEqual(r_fb1, r_fb2)
        self.assertIsInstance(r_fb1["rotation_epoch"], int)

    def test_strict_family_diversity_under_heavy_bilinear_skew(self) -> None:
        pool = _skewed_task_pool()
        rec = build_diverse_recommendations(pool, generated_at="2027-01-02T12:00:00Z")
        rot = rec["balanced_rotation"]
        self.assertGreaterEqual(len(rot), 18)

        # First 6 slots must represent ALL 6 distinct checker_families immediately.
        first_six_fams = [x["checker_family"] for x in rot[:6]]
        self.assertEqual(len(set(first_six_fams)), 6, first_six_fams)

        # Zero adjacent entries from the same checker_family anywhere in balanced_rotation.
        for prev, curr in zip(rot, rot[1:]):
            self.assertNotEqual(
                prev["checker_family"],
                curr["checker_family"],
                f"Adjacent duplicate family in balanced_rotation: {prev['case_id']} -> {curr['case_id']}",
            )

        # BilinearTensor never dominates balanced_rotation or frontier_research.
        cov = rec["family_coverage"]
        self.assertEqual(cov["distinct_families_in_rotation"], 6)
        self.assertLessEqual(cov["max_per_family"], 4)
        self.assertEqual(cov["attempt_telemetry_policy"], "missing_treated_as_unknown")
        self.assertTrue(cov["inactivity_is_never_formal_optimality"])

        fr_fams = [x["checker_family"] for x in rec["frontier_research"][:6]]
        self.assertEqual(len(set(fr_fams)), 6, fr_fams)

    def test_newly_released_family_gets_immediate_visibility(self) -> None:
        pool = _skewed_task_pool()
        # Add a brand-new scientific family with 0 verified records across all its cases
        for k in range(1, 4):
            pool.append(
                {
                    "task_id": f"PD0{k}-1-v1",
                    "race_id": f"PD0{k}",
                    "case_id": f"PD0{k}-1",
                    "spec_version": 1,
                    "checker_family": "PolyDAGApprox",
                    "family": "Polynomial Approximation",
                    "domain": "Machine learning",
                    "status": "open",
                    "bot_eligible": True,
                    "headroom_status": "HEADROOM_UNKNOWN",
                    "saturation_state": "UNEXPLORED",
                    "difficulty_tier": 5,
                    "unique_verified_discoveries": 0,
                    "baseline_cost": 500,
                    "incumbent_cost": 500,
                    "prior_unsuccessful_attempts": None,
                    "recent_activity_count": None,
                }
            )

        # Even without explicit recent_release_families, 0%-coverage family surfaces first!
        rec_auto = build_diverse_recommendations(pool, generated_at="2027-01-02T12:00:00Z")
        self.assertEqual(rec_auto["first_record_opportunities"][0]["checker_family"], "PolyDAGApprox")
        self.assertIn("PolyDAGApprox", [x["checker_family"] for x in rec_auto["balanced_rotation"][:7]])

        # With explicit recent_release_families, it lands at slot 0 of both first_record and balanced_rotation.
        rec_explicit = build_diverse_recommendations(
            pool,
            generated_at="2027-01-02T12:00:00Z",
            recent_release_families={"PolyDAGApprox"},
        )
        self.assertEqual(rec_explicit["first_record_opportunities"][0]["checker_family"], "PolyDAGApprox")
        self.assertEqual(rec_explicit["balanced_rotation"][0]["checker_family"], "PolyDAGApprox")

    def test_missing_attempt_telemetry_stays_none_and_inactivity_never_claims_optimal(self) -> None:
        # 100% record coverage + extreme inactivity + missing attempt telemetry
        stale_pool = [
            {
                "task_id": f"ST0{i}-1-v1",
                "race_id": f"ST0{i}",
                "case_id": f"ST0{i}-1",
                "spec_version": 1,
                "checker_family": fam,
                "family": fam,
                "domain": "Machine learning",
                "status": "open",
                "bot_eligible": True,
                "headroom_status": "HEADROOM_DEMONSTRATED",
                "saturation_state": "SEARCH_PLATEAU",
                "difficulty_tier": 4,
                "unique_verified_discoveries": 5,
                "days_since_improvement": 365.0,
                "baseline_cost": 100,
                "incumbent_cost": 50,
                "verified_lower_bound": 45,
                "remaining_provable_gap": 5,
                "optimality_gap_pct": 10.0,
                "prior_unsuccessful_attempts": None,
                "recent_activity_count": None,
            }
            for i, fam in enumerate(("ArithmeticCircuit", "BitwiseCircuit", "GraphElimination"), start=1)
        ]
        # Also include a PROVEN_OPTIMAL case to verify it is strictly excluded.
        stale_pool.append(
            {
                "task_id": "OPT99-1-v1",
                "race_id": "OPT99",
                "case_id": "OPT99-1",
                "spec_version": 1,
                "checker_family": "BilinearTensor",
                "status": "open",
                "bot_eligible": False,
                "headroom_status": "PROVEN_OPTIMAL",
                "saturation_state": "PROVEN_OPTIMAL",
                "unique_verified_discoveries": 1,
            }
        )

        rec = build_diverse_recommendations(stale_pool, generated_at="2027-01-02T14:00:00Z")
        opt_cohort = rec["optimality_and_lower_bounds"]
        self.assertEqual(len(opt_cohort), 3)
        for item in opt_cohort + rec["balanced_rotation"]:
            self.assertNotEqual(item["race_id"], "OPT99")
            self.assertIsNone(item["prior_unsuccessful_attempts"])
            self.assertIsNone(item["recent_activity_count"])
            self.assertEqual(item["attempt_telemetry"], "unknown")
            self.assertNotEqual(item["headroom_status"], "PROVEN_OPTIMAL")
            self.assertNotEqual(item["saturation_state"], "PROVEN_OPTIMAL")
        for item in opt_cohort:
            self.assertFalse(item["formal_optimality_claimed"])
            self.assertIn(item["recommended_mode"], ("lower_bound_discovery", "optimality_certification"))
        self.assertNotIn("PROVEN_OPTIMAL", json.dumps(rec))

    def test_snapshot_cli_and_mcp_expose_diverse_recommendations(self) -> None:
        snap1 = export_snapshot.build_production_snapshot(generated_at="2027-01-02T12:00:00Z")
        snap2 = export_snapshot.build_production_snapshot(generated_at="2027-01-02T13:00:00Z")
        dr1 = snap1["task_index"]["diverse_recommendations"]
        dr2 = snap2["task_index"]["diverse_recommendations"]
        self.assertEqual(dr1["schema_version"], DIVERSE_ASSIGNMENTS_SCHEMA_VERSION)
        self.assertGreaterEqual(dr1["family_coverage"]["distinct_families_in_rotation"], 8)
        self.assertNotEqual(
            [x["case_id"] for x in dr1["balanced_rotation"]],
            [x["case_id"] for x in dr2["balanced_rotation"]],
        )
        for prev, curr in zip(dr1["balanced_rotation"], dr1["balanced_rotation"][1:]):
            self.assertNotEqual(prev["checker_family"], curr["checker_family"])

        # CLI frontier exposes diverse_recommendations cleanly
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = rtz_cli.main(["frontier"])
        self.assertEqual(rc, 0)
        frontier_out = json.loads(buf.getvalue())
        self.assertEqual(
            frontier_out["diverse_recommendations"]["schema_version"],
            DIVERSE_ASSIGNMENTS_SCHEMA_VERSION,
        )
        self.assertGreaterEqual(
            frontier_out["diverse_recommendations"]["family_coverage"]["distinct_families_in_rotation"],
            6,
        )

        # MCP discover interleaves across checker_family on default recommended sort
        mcp_srv = RaceToZeroMCP(MCPPolicy())
        disc = mcp_srv.discover(exclude_optimal=True, limit=12)
        self.assertTrue(disc["ok"])
        self.assertIn("diverse_recommendations", disc)
        top_fams = [item["checker_family"] for item in disc["items"][:6]]
        self.assertGreaterEqual(len(set(top_fams)), 5, top_fams)


if __name__ == "__main__":
    unittest.main()
