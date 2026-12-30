# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for the 42-proposal classical draft backlog, aliases, and snapshot embedding."""

from __future__ import annotations

import copy
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.classical import (
    DEFAULT_ALIASES_PATH,
    DEFAULT_BACKLOG_PATH,
    EXPECTED_AREA_COUNT,
    EXPECTED_PILOT_IDS,
    EXPECTED_PROPOSAL_COUNT,
    EXPECTED_RESEARCH_QUEUE_IDS,
    load_aliases,
    load_backlog,
    search_catalogue,
    validate_aliases,
    validate_backlog,
)
from challenges.registry import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    load_registry,
    validate_against_schema,
)

HANDOFF_PROBLEMS_PATH = Path("/data/RaceToZero/Race-to-Zero-Problems.json")
MAX_SNAPSHOT_BYTES = 4_194_304


class TestClassicalBacklogAndAliases(unittest.TestCase):
    @unittest.skipUnless(
        HANDOFF_PROBLEMS_PATH.is_file(),
        "External handoff file not present in clean checkout",
    )
    def test_upstream_problems_json_unchanged_byte_for_byte(self) -> None:
        self.assertEqual(
            DEFAULT_PROBLEMS_PATH.read_bytes(),
            HANDOFF_PROBLEMS_PATH.read_bytes(),
        )

    def test_backlog_counts_invariants_and_special_entries(self) -> None:
        bl = load_backlog()
        summary = validate_backlog(bl)
        self.assertEqual(summary["proposal_count"], EXPECTED_PROPOSAL_COUNT)
        self.assertEqual(summary["area_count"], EXPECTED_AREA_COUNT)
        self.assertEqual(set(summary["pilot_ids"]), EXPECTED_PILOT_IDS)
        self.assertEqual(set(summary["research_queue_ids"]), EXPECTED_RESEARCH_QUEUE_IDS)

        for prop in bl["proposals"]:
            self.assertEqual(prop["publication"], "draft")
            self.assertIsNone(prop["official_race_id"])
            self.assertIs(prop["record_enabled"], False)
            self.assertIs(prop["dispatch_enabled"], False)

        by_id = {p["id"]: p for p in bl["proposals"]}
        # Check E-Means (CL-10) provisional interpretation & separate quality tracking
        cl10 = by_id["CL-10"]
        self.assertTrue(cl10["research_queue"])
        self.assertEqual(cl10["status"], "pending_objective_agreement")
        self.assertEqual(cl10["evaluation_track"], "quality_at_fixed_budget")
        self.assertIsNone(cl10["proposed_work_unit"])
        self.assertIn("Lu, Tong and Traore", cl10["notes"])
        self.assertIn("separately from work", cl10["notes"])

        # Check all 4 pilots
        for pid in ("CL-01", "CL-07", "CL-13", "CL-19"):
            self.assertTrue(by_id[pid]["pilot"])
            self.assertEqual(by_id[pid]["pilot_package_path"], f"challenges/classical/pilots/{pid}")
            self.assertEqual(by_id[pid]["status"], "pilot_draft")

    def test_backlog_rejects_activation_or_official_race_id(self) -> None:
        bl = load_backlog()
        bad_pub = copy.deepcopy(bl)
        bad_pub["proposals"][0]["publication"] = "open"
        with self.assertRaises(ValidationError):
            validate_backlog(bad_pub)

        bad_rec = copy.deepcopy(bl)
        bad_rec["proposals"][0]["record_enabled"] = True
        with self.assertRaises(ValidationError):
            validate_backlog(bad_rec)

        bad_oid = copy.deepcopy(bl)
        bad_oid["proposals"][0]["official_race_id"] = "C99"
        with self.assertRaises(ValidationError):
            validate_backlog(bad_oid)

    def test_aliases_coverage_and_partial_labels(self) -> None:
        ali = load_aliases()
        summary = validate_aliases(ali)
        self.assertGreaterEqual(summary["alias_count"], 13)
        entries = ali["aliases"]
        for partial_id in ("G01", "G02", "K03", "K05", "N05", "H04", "K04"):
            self.assertEqual(entries[partial_id]["scope_label"], "partial", partial_id)
            self.assertTrue(entries[partial_id]["partial_note"], partial_id)
        for full_id in ("G08", "A01", "M01", "M02", "M03", "N03"):
            self.assertIn(full_id, entries)

    def test_search_catalogue_distinguishes_existing_and_classical(self) -> None:
        res_astar = search_catalogue("A*")
        self.assertIn("CL-01", [p["id"] for p in res_astar["classical_proposals"]])

        res_dijkstra = search_catalogue("Dijkstra")
        self.assertIn("G02", [f["id"] for f in res_dijkstra["existing_families"]])
        self.assertIn("CL-01", [p["id"] for p in res_dijkstra["classical_proposals"]])

        res_kmeans = search_catalogue("k-means")
        self.assertIn("K03", [f["id"] for f in res_kmeans["existing_families"]])
        self.assertIn("CL-07", [p["id"] for p in res_kmeans["classical_proposals"]])

        res_fft = search_catalogue("FFT")
        self.assertIn("N05", [f["id"] for f in res_fft["existing_families"]])
        self.assertIn("CL-31", [p["id"] for p in res_fft["classical_proposals"]])

        res_fa = search_catalogue("FlashAttention")
        self.assertIn("A01", [f["id"] for f in res_fa["existing_families"]])

        res_emeans = search_catalogue("E-Means")
        self.assertIn("CL-10", [p["id"] for p in res_emeans["classical_proposals"]])

        self.assertEqual(search_catalogue(""), {"existing_families": [], "classical_proposals": []})

    def test_cli_validator_exits_zero(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.classical.validator"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("CLASSICAL VALIDATION: PASS", proc.stdout)

    def test_exported_snapshots_embed_aliases_and_backlog_under_1mib(self) -> None:
        snap_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "snapshot.schema.json")
        for rel, mode in (
            ("snapshots/public/snapshot.json", "production"),
            ("snapshots/dev-fixtures/snapshot.json", "development_only"),
        ):
            p = REPO_ROOT / rel
            size = p.stat().st_size
            self.assertLess(size, MAX_SNAPSHOT_BYTES, f"{rel} size {size} >= 4 MiB")
            snap = load_json_strict(p, max_bytes=MAX_SNAPSHOT_BYTES)
            validate_against_schema(snap, snap_schema)
            self.assertEqual(snap["fixture_mode"], mode)
            self.assertEqual(snap["classical_backlog"]["proposal_count"], 42)
            self.assertEqual(snap["classical_backlog"]["area_count"], 7)
            self.assertIn("G02", snap["family_aliases"]["aliases"])
            if mode == "production":
                open_doc = load_json_strict(REPO_ROOT / "challenges" / "open_races.json", max_bytes=8_388_608, max_depth=16)
                expected_ids = sorted(r["race_id"] for r in open_doc["races"])
                self.assertEqual(len(expected_ids), 235)
                self.assertEqual(sorted(r["id"] for r in snap["open_races"]), expected_ids)
                self.assertFalse(snap["intake_paused"])


if __name__ == "__main__":
    unittest.main()
