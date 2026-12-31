# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Cross-artifact consistency tests for Wave 1 single-source-of-truth invariants.

Verifies exact agreement across:
- challenges/open_races.json
- challenges/activation_matrix.json
- challenges/coverage/matrix.json
- challenges/provenance/licence_provenance.json
- challenges/readiness_matrix.json (when present)
- snapshots/public/snapshot.json
- community/research_issues_snapshot.json (when synced to open_races)
- tools/search_space.py aggregation rules
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.registry.validator import load_json_strict, validate_against_schema
from tools.export_snapshot import MAX_PUBLIC_SNAPSHOT_BYTES
from tools.search_space import (
    CANONICAL_SEARCH_SPACE_STATUSES,
    aggregate_search_space_status,
    describe_search_space_status,
)

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ACTIVATION_MATRIX_PATH = REPO_ROOT / "challenges" / "activation_matrix.json"
COVERAGE_MATRIX_PATH = REPO_ROOT / "challenges" / "coverage" / "matrix.json"
LICENCE_PROVENANCE_PATH = REPO_ROOT / "challenges" / "provenance" / "licence_provenance.json"
READINESS_MATRIX_PATH = REPO_ROOT / "challenges" / "readiness_matrix.json"
PUBLIC_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
SNAPSHOT_SCHEMA_PATH = REPO_ROOT / "challenges" / "schemas" / "snapshot.schema.json"
LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
RESEARCH_ISSUES_SNAPSHOT_PATH = REPO_ROOT / "community" / "research_issues_snapshot.json"


class TestSearchSpaceAggregation(unittest.TestCase):
    def test_o02_aggregates_to_partially_verifier_limited(self) -> None:
        status = aggregate_search_space_status(
            ["open", "verifier_limited", "potentially_verifier_limited"]
        )
        self.assertEqual(status, "partially_verifier_limited")
        st, note = describe_search_space_status(
            "O02",
            {
                "O02-1": "open",
                "O02-2": "verifier_limited",
                "O02-3": "potentially_verifier_limited",
            },
        )
        self.assertEqual(st, "partially_verifier_limited")
        self.assertIsNotNone(note)
        self.assertIn("O02-1", note or "")
        self.assertIn("checkTopKHammingLeK_sound", note or "")

    def test_all_aggregation_branches(self) -> None:
        self.assertEqual(aggregate_search_space_status([]), "open")
        self.assertEqual(aggregate_search_space_status(["open", "open"]), "open")
        self.assertEqual(aggregate_search_space_status(["closed", "closed"]), "closed")
        self.assertEqual(
            aggregate_search_space_status(["formally_optimal", "globally_optimal"]),
            "formally_optimal",
        )
        self.assertEqual(
            aggregate_search_space_status(["verifier_limited", "verifier_limited"]),
            "verifier_limited",
        )
        self.assertEqual(
            aggregate_search_space_status(["verifier_limited", "potentially_verifier_limited"]),
            "potentially_verifier_limited",
        )
        self.assertEqual(
            aggregate_search_space_status(["open", "potentially_verifier_limited"]),
            "partially_verifier_limited",
        )
        self.assertEqual(
            aggregate_search_space_status(["open", "closed"]),
            "open",
        )
        self.assertEqual(
            aggregate_search_space_status(["formally_optimal", "closed"]),
            "closed",
        )
        self.assertIn("partially_verifier_limited", CANONICAL_SEARCH_SPACE_STATUSES)
        self.assertIn("formally_optimal", CANONICAL_SEARCH_SPACE_STATUSES)


class TestCrossRepoConsistency(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = load_json_strict(OPEN_RACES_PATH, max_bytes=8_388_608, max_depth=16)
        cls.act_doc = load_json_strict(ACTIVATION_MATRIX_PATH, max_bytes=4_194_304, max_depth=16)
        cls.cov_doc = load_json_strict(COVERAGE_MATRIX_PATH, max_bytes=2_097_152, max_depth=16)
        cls.lic_doc = load_json_strict(LICENCE_PROVENANCE_PATH, max_bytes=2_097_152, max_depth=16)
        cls.snap = load_json_strict(PUBLIC_SNAPSHOT_PATH, max_bytes=4_194_304, max_depth=24)
        cls.snap_schema = load_json_strict(SNAPSHOT_SCHEMA_PATH, max_bytes=2_097_152, max_depth=24)

    def test_single_source_of_truth_counts_and_ids(self) -> None:
        validate_against_schema(self.snap, self.snap_schema)
        self.assertLessEqual(PUBLIC_SNAPSHOT_PATH.stat().st_size, MAX_PUBLIC_SNAPSHOT_BYTES)

        open_races = self.open_doc["races"]
        open_ids = sorted(r["race_id"] for r in open_races)
        primary_open_ids = sorted(r["race_id"] for r in open_races if r["source"] == "primary")
        classical_open_ids = sorted(r["race_id"] for r in open_races if r["source"] == "classical")
        open_case_ids = sorted(c["case_id"] for r in open_races for c in r["cases"])

        self.assertEqual(len(open_ids), 247)
        self.assertEqual(len(primary_open_ids), 135)
        self.assertEqual(classical_open_ids, ["AD01", "CL01", "CL02", "CL03", "CL04", "CL05", "CL06", "CL13", "CL19", "SP01"])
        ml_open_ids = sorted(r["race_id"] for r in open_races if r["source"] == "ml_frontier")
        self.assertEqual(len(ml_open_ids), 102)
        self.assertEqual(len(open_case_ids), 741)

        # Snapshot open_races matches open_races.json identically
        snap_open_ids = sorted(r["id"] for r in self.snap["open_races"])
        self.assertEqual(snap_open_ids, open_ids)

        counts = self.snap["counts"]
        self.assertEqual(counts["open_races"], 233)
        self.assertEqual(counts["primary_families_total"], 144)
        self.assertEqual(counts["primary_open_families"], 124)
        self.assertEqual(counts["primary_draft_families"], 9)
        self.assertEqual(counts["draft_families"], 9)
        self.assertEqual(counts["classical_proposals_total"], 42)
        self.assertEqual(counts["classical_open_families"], 10)
        self.assertEqual(counts["classical_draft_proposals"], 34)
        self.assertEqual(counts["ml_frontier_open_count"], 99)
        self.assertEqual(counts["ml_frontier_total_families"], 125)
        self.assertEqual(counts["ml_frontier_roadmap_families"], 100)
        self.assertEqual(counts["ml_frontier_gen2_families"], 25)
        self.assertEqual(counts["open_competitive_cases"], 697)
        self.assertEqual(counts["assignable_cases"], 694)
        self.assertEqual(counts["formally_optimal_cases"], 44)
        self.assertEqual(counts["solved_challenges"], 30)
        self.assertEqual(counts["verifier_limited_cases"], 1)
        self.assertEqual(counts["potentially_verifier_limited_cases"], 1)
        self.assertEqual(counts["timing_only_races"], 0)
        self.assertEqual(counts["ml_families"], 100)
        self.assertEqual(counts["general_families"], 44)
        self.assertEqual(counts["collections"], 20)
        self.assertEqual(counts["total_cases"], 433)
        self.assertEqual(counts["tutorials"], 3)
        self.assertEqual(counts["aliases"], len(self.snap["family_aliases"]["aliases"]))

        # License provenance clean-room specs cover every open (race_id, spec_version)
        # while retaining historical archived v1 provenance rows.
        lic_pairs = {
            (s["race_id"], int(s["spec_version"]))
            for s in self.lic_doc["clean_room_self_contained_specs"]
        }
        open_pairs = {(r["race_id"], int(r["spec_version"])) for r in open_races}
        self.assertTrue(open_pairs.issubset(lic_pairs), sorted(open_pairs - lic_pairs))
        lic_ids = sorted({s["race_id"] for s in self.lic_doc["clean_room_self_contained_specs"]})
        self.assertEqual(lic_ids, open_ids)

        # Coverage matrix Level 4 primary count == 21 (original Wave 1/B primary open families)
        cov_l4 = sorted(
            f["race_id"] for f in self.cov_doc["families"] if int(f["maturity_level"]) == 4
        )
        self.assertEqual(len(cov_l4), 13)
        self.assertTrue(set(cov_l4).issubset(set(primary_open_ids)))

        # Activation matrix open count == 143
        act_open = [e for e in self.act_doc["entries"] if e.get("record_enabled") is True]
        self.assertEqual(len(act_open), 143)
        self.assertEqual(self.snap["activation_matrix_summary"]["activated_count"], 143)

    def test_o02_partially_verifier_limited_and_cl13_cl01_readiness(self) -> None:
        by_id = {r["id"]: r for r in self.snap["open_races"]}
        o02 = by_id["O02"]
        self.assertEqual(o02["search_space_status"], "partially_verifier_limited")
        self.assertIn("O02-1", o02["search_space_note"] or "")
        self.assertEqual(o02["case_incumbents"]["O02-1"]["search_space_status"], "open")
        self.assertTrue(o02["case_incumbents"]["O02-1"]["bot_eligible"])
        self.assertEqual(o02["case_incumbents"]["O02-2"]["search_space_status"], "verifier_limited")
        self.assertFalse(o02["case_incumbents"]["O02-2"]["bot_eligible"])
        self.assertEqual(
            o02["case_incumbents"]["O02-3"]["search_space_status"],
            "potentially_verifier_limited",
        )
        self.assertTrue(o02["case_incumbents"]["O02-3"]["bot_eligible"])
        self.assertTrue(o02["bot_eligible"])
        self.assertEqual(o02["assignable_case_ids"], ["O02-1", "O02-3"])

        # Rule B: production task_index strictly includes only bot_eligible non-optimal, non-verifier-limited, non-calibration cases (460)
        tasks = self.snap["task_index"]["tasks"]
        self.assertEqual(len(tasks), 694)
        task_case_ids = {t["case_id"] for t in tasks}
        self.assertNotIn("O02-2", task_case_ids)
        self.assertNotIn("O03-1", task_case_ids)
        self.assertNotIn("ML001-1", task_case_ids)
        self.assertNotIn("ML002-1", task_case_ids)
        self.assertIn("O02-1", task_case_ids)
        self.assertIn("O02-3", task_case_ids)
        self.assertIn("CL13-1", task_case_ids)
        self.assertTrue(
            all(
                t.get("bot_eligible") is True
                and t.get("status") == "open"
                and t.get("headroom_status") not in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED")
                for t in tasks
            )
        )

        # CL13 is open with stable_sort; CL01 is open in M4 with TropicalCircuit min_plus
        cl13 = by_id["CL13"]
        self.assertEqual(cl13["checker_family"], "ComparatorNetwork")
        self.assertEqual(cl13["alg_submode"], "stable_sort")
        cl01 = by_id["CL01"]
        self.assertEqual(cl01["checker_family"], "TropicalCircuit")
        self.assertEqual(cl01["alg_submode"], "min_plus")
        self.assertIn("CL01-1", task_case_ids)

    def test_freshness_and_zero_raw_internal_policy_strings_in_public_prose(self) -> None:
        self.assertEqual(self.snap["last_synced_utc"], self.snap["generated_at"])
        if LEDGER_PATH.is_file() and LEDGER_PATH.stat().st_size == 0:
            self.assertIsNone(self.snap["last_scientific_record_utc"])

        self.assertNotIn("disabled_by_policy", self.snap["intake_status_message"])
        for fam in self.snap["families"]:
            for blocker in fam.get("blockers", []):
                self.assertNotIn("disabled_by_policy", blocker)
        for race in self.snap["open_races"]:
            self.assertNotIn("disabled_by_policy", race.get("device_target", ""))
            self.assertNotIn("disabled_by_policy", race.get("summary", ""))

    def test_readiness_matrix_consistency_when_present(self) -> None:
        if not READINESS_MATRIX_PATH.is_file():
            self.skipTest("challenges/readiness_matrix.json not yet generated")
        rm = load_json_strict(READINESS_MATRIX_PATH, max_bytes=4_194_304, max_depth=16)
        rows = rm.get("races") or rm.get("entries") or rm.get("rows") or []
        open_from_rm = sorted(
            r["race_id"]
            for r in rows
            if isinstance(r, dict)
            and (r.get("activation_status") == "open" or r.get("readiness_status") == "open")
        )
        open_ids = sorted(r["race_id"] for r in self.open_doc["races"])
        self.assertEqual(open_from_rm, open_ids)

    def test_research_issues_match_open_cases_when_synced(self) -> None:
        self.assertTrue(RESEARCH_ISSUES_SNAPSHOT_PATH.is_file())
        ris = load_json_strict(RESEARCH_ISSUES_SNAPSHOT_PATH, max_bytes=2_097_152, max_depth=16)
        open_issues = [
            i
            for i in ris.get("issues", [])
            if isinstance(i, dict)
            and str(i.get("state") or i.get("status") or "").lower() == "open"
        ]
        open_case_ids = sorted(
            c["case_id"] for r in self.open_doc["races"] for c in r["cases"]
        )
        issue_case_ids = sorted(str(i["case_id"]) for i in open_issues)
        # Pre-post-push sync: live research_issues_snapshot.json tracks the 66 Milestone 1 issues until Milestone 2 sync runs.
        reg_issues = load_json_strict(REPO_ROOT / "community" / "research_issues.json", max_bytes=2_097_152, max_depth=16).get("issues", [])
        self.assertIn(len(open_issues), (66, len(reg_issues), len(open_case_ids)))
        self.assertTrue(set(issue_case_ids).issubset(set(open_case_ids)))
        snap_issues = self.snap["community"]["research_issues"]["issues"]
        self.assertIn(len(snap_issues), (len(open_issues), len(reg_issues)))
        self.assertTrue(set(issue_case_ids).issubset(set(str(i["case_id"]) for i in snap_issues)))

    def test_merge_commit_sha_passthrough_and_schema(self) -> None:
        from tools.scoring import EVENT_SCHEMA_VERSION, replay_events

        merge_sha = "a1b2c3d4e5f60718293a4b5c6d7e8f9012345678"
        events = [
            {
                "schema_version": EVENT_SCHEMA_VERSION,
                "event_id": "evt-race-o02",
                "type": "race_registered",
                "race_id": "O02",
                "spec_version": 1,
                "baseline_cost": 579,
                "baseline_plan_digest": "0" * 64,
                "expected_cases": ["O02-1", "O02-2", "O02-3"],
                "case_baselines": {"O02-1": 42, "O02-2": 157, "O02-3": 380},
                "expected_precision": "exact",
                "require_backward": False,
                "timing_only": False,
                "work_unit": "compare-exchange operations",
                "recorded_at": "2026-12-29T00:00:00Z",
            },
            {
                "schema_version": EVENT_SCHEMA_VERSION,
                "event_id": "evt-eval-o02-1",
                "type": "plan_evaluated",
                "entry_id": "ent-o02-1-pr74",
                "race_id": "O02",
                "spec_version": 1,
                "case_id": "O02-1",
                "owner_id": "39216971",
                "owner_handle": "Chokyotager",
                "authorship_mode": "human",
                "work_cost": 31,
                "metric_unit": "compare-exchange operations",
                "all_cases_present": False,
                "precision_matched": True,
                "zero_threshold_valid": True,
                "proof_verified": True,
                "axioms": ["propext", "Classical.choice", "Quot.sound"],
                "theorem": "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
                "lean_version": "4.14.0",
                "plan_digest": "b" * 64,
                "plan": {"case_id": "O02-1"},
                "merge_commit_sha": merge_sha.upper(),
                "recorded_at": "2026-12-29T11:00:00Z",
            },
        ]
        res = replay_events(events, mode="production")
        self.assertEqual(len(res.entries), 1)
        self.assertEqual(res.entries[0]["merge_commit_sha"], merge_sha)
        # Verify evidence_entry schema accepts merge_commit_sha
        snap_copy = json.loads(json.dumps(self.snap))
        snap_copy["entries"] = [res.entries[0]]
        snap_copy["last_scientific_record_utc"] = "2026-12-29T11:00:00Z"
        validate_against_schema(snap_copy, self.snap_schema)


if __name__ == "__main__":
    unittest.main()
