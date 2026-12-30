# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Schema, disk-recomputed counts, license-hold, and honesty tests for activation_matrix.json."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.registry.validator import load_json_strict, validate_against_schema

MATRIX_PATH = REPO_ROOT / "challenges" / "activation_matrix.json"
SCHEMA_PATH = REPO_ROOT / "challenges" / "schemas" / "activation-matrix.schema.json"
PROBLEMS_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
CLASSICAL_PATH = REPO_ROOT / "challenges" / "classical" / "backlog.json"
EXPANSION_PATH = REPO_ROOT / "challenges" / "expansion" / "proposal_map.json"
PROVENANCE_PATH = REPO_ROOT / "challenges" / "provenance" / "licence_provenance.json"

REQUIRED_ENTRY_FIELDS = frozenset({
    "race_id",
    "version",
    "exact_objective",
    "supported_cases",
    "mathematical_contract",
    "numerical_and_approx_policy",
    "frozen_baseline",
    "reference_implementation",
    "candidate_representation",
    "formal_correctness_checker",
    "exact_cost_checker",
    "negative_tests",
    "licence_status",
    "activation_prerequisites",
    "current_blockers",
    "operational_status",
})


class TestActivationMatrix(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schema = load_json_strict(SCHEMA_PATH, max_bytes=2_097_152, max_depth=16)
        cls.matrix = load_json_strict(MATRIX_PATH, max_bytes=4_194_304, max_depth=16)
        cls.problems = load_json_strict(PROBLEMS_PATH, max_bytes=2_097_152, max_depth=16)
        cls.classical = load_json_strict(CLASSICAL_PATH, max_bytes=2_097_152, max_depth=16)
        cls.expansion = load_json_strict(EXPANSION_PATH, max_bytes=2_097_152, max_depth=16)
        cls.provenance = load_json_strict(PROVENANCE_PATH, max_bytes=2_097_152, max_depth=16)

    def test_validates_strictly_against_schema(self) -> None:
        validate_against_schema(self.matrix, self.schema)
        self.assertEqual(self.matrix["schema_version"], "rtz-activation-matrix-v1")
        self.assertTrue(self.matrix["generated_from_disk"])

    def test_exact_counts_recomputed_from_disk(self) -> None:
        fams = self.problems["families"]
        ml = [f for f in fams if f["domain"] == "Machine learning"]
        gen = [f for f in fams if f["domain"] == "General computing"]
        cc = self.matrix["catalogue_counts"]

        self.assertEqual(cc["primary_families"], len(fams))
        self.assertEqual(cc["primary_families"], 144)
        self.assertEqual(cc["primary_cases"], sum(len(f["cases"]) for f in fams))
        self.assertEqual(cc["primary_cases"], 433)
        self.assertEqual(cc["primary_ml_families"], len(ml))
        self.assertEqual(cc["primary_ml_families"], 100)
        self.assertEqual(cc["primary_ml_cases"], sum(len(f["cases"]) for f in ml))
        self.assertEqual(cc["primary_ml_cases"], 301)
        self.assertEqual(cc["primary_general_families"], len(gen))
        self.assertEqual(cc["primary_general_families"], 44)
        self.assertEqual(cc["primary_general_cases"], sum(len(f["cases"]) for f in gen))
        self.assertEqual(cc["primary_general_cases"], 132)
        self.assertEqual(cc["classical_proposals"], len(self.classical["proposals"]))
        self.assertEqual(cc["classical_proposals"], 42)
        self.assertEqual(cc["expansion_raw_proposal_ids"], self.expansion["total_proposal_ids"])
        self.assertEqual(cc["expansion_unique_canonical_proposals"], self.expansion["unique_canonical_count"])
        self.assertEqual(cc["training_backward_contracts"], 36)
        self.assertEqual(cc["timing_only_families"], 2)
        self.assertEqual(cc["total_matrix_entries"], len(self.matrix["entries"]))

    def test_every_entry_fields_stage0_closed_and_timing_only(self) -> None:
        by_key = {(e["race_id"], e["version"]): e for e in self.matrix["entries"]}
        self.assertEqual(len(by_key), len(self.matrix["entries"]))

        open_doc = load_json_strict(REPO_ROOT / "challenges" / "open_races.json", max_bytes=8_388_608, max_depth=16)
        expected_open_keys: set[tuple[str, str]] = set()
        tiling_open_ids: set[str] = set()
        for r in open_doc["races"]:
            if r.get("source") == "ml_frontier":
                continue
            rid = r["race_id"]
            if r["source"] == "classical":
                if not rid.startswith("CL"):
                    continue
                key_id = f"{rid[:2]}-{rid[2:]}"
                expected_open_keys.add((key_id, "proposal"))
            else:
                expected_open_keys.add((rid, r["version"]))
            if r["checker_family"] == "ExactTilingSchedule":
                tiling_open_ids.add(rid)
        self.assertEqual(len(expected_open_keys), 143)
        self.assertIn(("CL-13", "proposal"), expected_open_keys)
        self.assertEqual(tiling_open_ids, {"A03", "A04", "A06", "P05", "S04", "V07", "V08"})

        for e in self.matrix["entries"]:
            self.assertTrue(REQUIRED_ENTRY_FIELDS.issubset(e.keys()))
            if (e["race_id"], e["version"]) in expected_open_keys:
                self.assertTrue(e["record_enabled"], f"{e['race_id']} {e['version']} must be open")
                self.assertEqual(e["operational_status"], "open")
            else:
                self.assertFalse(e["record_enabled"], f"{e['race_id']} {e['version']} must stay closed")

        # E08 and M01 strictly remain timing_only and record_enabled=false
        for tid in ("E08", "M01"):
            entry = by_key[(tid, "v1")]
            self.assertEqual(entry["operational_status"], "timing_only")
            self.assertFalse(entry["record_enabled"])

        # N03 v2 & O02 v1 are open; M03 v1 stays draft pending gm legal review
        for key in (("N03", "v2"), ("O02", "v1")):
            self.assertEqual(by_key[key]["operational_status"], "open", key)
        self.assertEqual(
            by_key[("M03", "v1")]["operational_status"],
            "draft_formally_verified_pending_founder_review",
        )

        # Draft tile-plan-only family (M04) & open ExactTilingSchedule races (incl. A01, A02) never advertised as FP kernel correctness
        for fid in ("M04",):
            entry = by_key[(fid, "v1")]
            self.assertEqual(entry["operational_status"], "draft_tile_plan_only_pending_fp_proof")
            self.assertIn("TILE-PLAN ONLY", entry["formal_correctness_checker"])
        for fid in ("A01", "A02"):
            entry = by_key[(fid, "v1")]
            self.assertEqual(entry["operational_status"], "open")
            self.assertIn("TILE-PLAN ONLY", entry["formal_correctness_checker"])
        for fid in sorted(tiling_open_ids):
            entry = by_key[(fid, "v1")]
            self.assertEqual(entry["operational_status"], "open")
            self.assertIn("TILE-PLAN ONLY", entry["formal_correctness_checker"])

    def test_licence_holds_respected_honestly(self) -> None:
        by_key = {(e["race_id"], e["version"]): e for e in self.matrix["entries"]}
        gm_fams = set(self.provenance["coverage_summary"]["families_citing_gm"])
        for fid in gm_fams:
            entry = by_key[(fid, "v1")]
            ls = entry["licence_status"]
            self.assertTrue(ls["gm_reciprocity_hold"], fid)
            self.assertIn("gm", ls["upstream_references"])
            self.assertEqual(ls["upstream_references"]["gm"], "excluded_pending_legal_review")
            self.assertNotEqual(ls["classification"], "cleared")

        # N03 v2 and O02 v1 carry explicit cleared_clean_room_apache2 entries while citing pending upstream refs
        n03v2 = by_key[("N03", "v2")]["licence_status"]
        self.assertTrue(n03v2["clean_room_self_contained"])
        self.assertEqual(n03v2["classification"], "cleared_clean_room_apache2")
        self.assertEqual(n03v2["upstream_references"], {"ra": "pending_upstream_review", "sc": "pending_upstream_review"})

        o02v1 = by_key[("O02", "v1")]["licence_status"]
        self.assertTrue(o02v1["clean_room_self_contained"])
        self.assertEqual(o02v1["classification"], "cleared_clean_room_apache2")
        self.assertEqual(o02v1["upstream_references"], {"pb": "pending_upstream_review", "cc": "pending_upstream_review"})


if __name__ == "__main__":
    unittest.main()
