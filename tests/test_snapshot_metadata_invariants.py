# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CI invariants preventing contradictory scientific metadata, stale incumbents,
misleading headroom notes, algebraic gap errors, and mismatched denominators.
"""

from __future__ import annotations

import copy
import json
import tempfile
import unittest
from pathlib import Path

from tools import export_snapshot


def _synthetic_competitive_ledger() -> list[dict]:
    """Minimal production-schema ledger with verified improvements on ML126-1 and ML127-1."""
    return [
        {
            "event_id": "evt-race-ML126-v1",
            "type": "race_registered",
            "race_id": "ML126",
            "spec_version": 1,
            "baseline_cost": 1044,
            "case_baselines": {"ML126-1": 187, "ML126-2": 459, "ML126-3": 398},
            "case_reference_costs": {"ML126-1": 126, "ML126-2": 244, "ML126-3": 257},
            "work_unit": "Shift-add operations",
            "require_backward": False,
            "baseline_plan_digest": "0" * 64,
            "recorded_at": "2026-12-30T10:00:00Z",
            "schema_version": "rtz-event-v1",
            "metadata": {},
        },
        {
            "event_id": "evt-pr-1968-6de4d96844fb",
            "type": "plan_evaluated",
            "entry_id": "E-ML126-v1-PR1968",
            "discovery_id": "RTZ-001968",
            "race_id": "ML126",
            "spec_version": 1,
            "case_id": "ML126-1",
            "case_baseline_cost": 187,
            "work_cost": 91,
            "case_costs": {"ML126-1": 91},
            "all_cases_present": False,
            "proof_verified": True,
            "precision_matched": True,
            "backward_verified": False,
            "zero_threshold_valid": True,
            "is_fixture": False,
            "owner_id": 374676630,
            "owner_handle": "code-rascal",
            "slot": 1,
            "agent_id": "agt_374676630_s1",
            "agent_name": "WARBLER",
            "authorship_mode": "agent",
            "parent_id": None,
            "pr_number": 1968,
            "pr_head_sha": "6" * 40,
            "merge_commit_sha": "e" * 40,
            "plan_digest": "a" * 64,
            "lowered_ir_sha256": "a" * 64,
            "canonical_sbean_sha256": "b" * 64,
            "source_sha256": "b" * 64,
            "source_kind": "sbean",
            "submission_id": "ml126-v1-case1-penguin-91",
            "metric_unit": "Shift-add operations",
            "theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
            "lean_version": "4.14.0",
            "verifier_commit_sha": "a" * 40,
            "verifier_repo_id": 1515109377,
            "receipt_signature_algorithm": "hybrid-ed25519-ml-dsa-65",
            "recorded_at": "2026-12-31T23:00:21Z",
            "schema_version": "rtz-event-v1",
        },
        {
            "event_id": "evt-race-ML127-v1",
            "type": "race_registered",
            "race_id": "ML127",
            "spec_version": 1,
            "baseline_cost": 471,
            "case_baselines": {"ML127-1": 92, "ML127-2": 182, "ML127-3": 197},
            "case_reference_costs": {"ML127-1": 27, "ML127-2": 36, "ML127-3": 27},
            "work_unit": "Total Boolean gate count (AND/OR/XOR/NOT/CONST)",
            "require_backward": False,
            "baseline_plan_digest": "0" * 64,
            "recorded_at": "2026-12-30T10:00:00Z",
            "schema_version": "rtz-event-v1",
            "metadata": {},
        },
        {
            "event_id": "evt-pr-1965-c3c3c3c3c3c3",
            "type": "plan_evaluated",
            "entry_id": "E-ML127-v1-PR1965",
            "discovery_id": "RTZ-001965",
            "race_id": "ML127",
            "spec_version": 1,
            "case_id": "ML127-1",
            "case_baseline_cost": 92,
            "work_cost": 18,
            "case_costs": {"ML127-1": 18},
            "all_cases_present": False,
            "proof_verified": True,
            "precision_matched": True,
            "backward_verified": False,
            "zero_threshold_valid": True,
            "is_fixture": False,
            "owner_id": 374676630,
            "owner_handle": "code-rascal",
            "slot": 1,
            "agent_id": "agt_374676630_s1",
            "agent_name": "WARBLER",
            "authorship_mode": "agent",
            "parent_id": None,
            "pr_number": 1965,
            "pr_head_sha": "5" * 40,
            "merge_commit_sha": "f" * 40,
            "plan_digest": "c" * 64,
            "lowered_ir_sha256": "c" * 64,
            "canonical_sbean_sha256": "d" * 64,
            "source_sha256": "d" * 64,
            "source_kind": "sbean",
            "submission_id": "ml127-v1-case1-wren-opt-18",
            "metric_unit": "Total Boolean gate count (AND/OR/XOR/NOT/CONST)",
            "theorem": "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
            "lean_version": "4.14.0",
            "verifier_commit_sha": "a" * 40,
            "verifier_repo_id": 1515109377,
            "receipt_signature_algorithm": "hybrid-ed25519-ml-dsa-65",
            "recorded_at": "2026-12-31T20:48:25Z",
            "schema_version": "rtz-event-v1",
        },
    ]


class TestSnapshotMetadataInvariants(unittest.TestCase):
    def test_live_incumbent_reconciles_headroom_status_note_and_denominators(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "ledger.jsonl"
            lp.write_text(
                "\n".join(json.dumps(e) for e in _synthetic_competitive_ledger()) + "\n",
                encoding="utf-8",
            )
            snap = export_snapshot.build_production_snapshot(
                ledger_path=lp,
                generated_at="2027-01-01T12:00:00Z",
            )

        # Zero invariant violations overall
        self.assertEqual(export_snapshot.validate_snapshot_metadata_invariants(snap), [])

        # Verify ML126-1 and ML127-1 explicitly distinguish baseline, reference, U, L, gap
        races_by_id = {r["id"]: r for r in snap["open_races"]}
        ml126 = races_by_id["ML126"]
        c126 = ml126["case_incumbents"]["ML126-1"]
        self.assertEqual(c126["baseline_cost"], 187)
        self.assertEqual(c126["reference_cost"], 126)
        self.assertEqual(c126["cost"], 91)
        self.assertEqual(c126["incumbent_cost"], 91)
        self.assertEqual(c126["historical_improvement_vs_baseline"], 96)
        self.assertEqual(c126["historical_improvement_vs_reference"], 35)
        self.assertIsNone(c126["verified_lower_bound"])
        self.assertIsNone(c126["remaining_provable_gap"])
        self.assertIsNone(c126["optimality_gap_pct"])
        self.assertEqual(c126["headroom_status"], "HEADROOM_DEMONSTRATED")
        self.assertNotIn("no strictly better", c126["headroom_note"].lower())
        self.assertNotIn("nor a strictly better", c126["headroom_note"].lower())
        self.assertIn("U=91", c126["headroom_note"])
        self.assertEqual(ml126["headroom_status"], "HEADROOM_DEMONSTRATED")

        ml127 = races_by_id["ML127"]
        c127 = ml127["case_incumbents"]["ML127-1"]
        self.assertEqual(c127["baseline_cost"], 92)
        self.assertEqual(c127["reference_cost"], 27)
        self.assertEqual(c127["cost"], 18)
        self.assertEqual(c127["headroom_status"], "HEADROOM_DEMONSTRATED")
        self.assertIn("U=18", c127["headroom_note"])

        # Task index & saturation_summary denominators must agree exactly
        tasks = snap["task_index"]["tasks"]
        sat = snap["saturation_summary"]
        counts = snap["counts"]
        self.assertEqual(len(tasks), counts["assignable_cases"])
        self.assertEqual(sat["assignable_cases"], counts["assignable_cases"])
        self.assertEqual(sum(sat["by_state"].values()), counts["assignable_cases"])
        self.assertEqual(sat["lower_bound_pending"], sat["by_state"].get("LOWER_BOUND_PENDING", 0))
        self.assertEqual(sat["unexplored"], sat["by_state"].get("UNEXPLORED", 0))
        self.assertEqual(sat["formally_optimal"], counts["formally_optimal_cases"])
        self.assertEqual(sat["verifier_limited"], counts["verifier_limited_cases"])
        self.assertEqual(snap["inventory_health"]["active_open"], sat["open_search_ready"])

    def test_validator_rejects_contradictory_headroom_and_stale_denominators(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "ledger.jsonl"
            lp.write_text(
                "\n".join(json.dumps(e) for e in _synthetic_competitive_ledger()) + "\n",
                encoding="utf-8",
            )
            snap = export_snapshot.build_production_snapshot(
                ledger_path=lp,
                generated_at="2027-01-01T12:00:00Z",
            )

        # Inject the exact historical P0 bugs and verify validator catches EVERY ONE of them
        bad = copy.deepcopy(snap)
        ml126 = next(r for r in bad["open_races"] if r["id"] == "ML126")
        ml126["case_incumbents"]["ML126-1"]["headroom_status"] = "HEADROOM_UNKNOWN"
        ml126["case_incumbents"]["ML126-1"]["headroom_note"] = (
            "Neither a universal Lean lower bound matching 126 nor a strictly better valid candidate has been established yet."
        )
        bad["saturation_summary"]["lower_bound_pending"] = 999
        bad["saturation_summary"]["formally_optimal"] = 2

        viols = export_snapshot.validate_snapshot_metadata_invariants(bad)
        joined = "\n".join(viols)
        self.assertIn("ML126-1", joined)
        self.assertIn("HEADROOM_UNKNOWN", joined)
        self.assertIn("headroom_note contradicts", joined)
        self.assertIn("lower_bound_pending", joined)
        self.assertIn("formally_optimal", joined)

    def test_newly_proved_optimal_races_are_retired_and_excluded_from_task_index(self) -> None:
        snap = export_snapshot.build_production_snapshot(generated_at="2027-01-01T12:00:00Z")
        self.assertEqual(export_snapshot.validate_snapshot_metadata_invariants(snap), [])
        task_cases = {t["case_id"] for t in snap["task_index"]["tasks"]}
        for cid in (
            "ML025-1", "ML025-2", "ML025-3",
            "ML026-1", "ML026-2", "ML026-3",
            "ML105-1", "ML105-2", "ML105-3",
            "ML013-1", "ML013-2", "ML013-3",
            "ML029-1", "ML029-2", "ML029-3",
            "ML063-1", "ML063-2", "ML063-3",
            "ML064-1", "ML064-2", "ML064-3",
            "ML098-1", "ML098-2", "ML098-3",
            "P04-1", "P04-2", "P04-3",
            "ML048-1",
        ):
            self.assertNotIn(cid, task_cases, f"Formally optimal case {cid} leaked into task_index")
        # ML048-2 and ML048-3 remain open and assignable
        self.assertIn("ML048-2", task_cases)
        self.assertIn("ML048-3", task_cases)


if __name__ == "__main__":
    unittest.main()
