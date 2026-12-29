#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for XLR8 Phase 1 80-item deduplication registry and namespace isolation."""

from __future__ import annotations

import json
from pathlib import Path
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
DEDUP_PATH = REPO_ROOT / "challenges" / "xlr8" / "deduplication_registry.json"
AUDIT_DOC_PATH = REPO_ROOT / "docs" / "XLR8_BACKLOG_AUDIT.md"
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
PROBLEMS_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"

EXPECTED_INTERNAL_IDS = (
    [f"AT{i:02d}" for i in range(1, 21)]
    + [f"LG{i:02d}" for i in range(1, 17)]
    + [f"DV{i:02d}" for i in range(1, 13)]
    + [f"SY{i:02d}" for i in range(1, 17)]
    + [f"ML{i:02d}" for i in range(1, 17)]
)


class TestXlr8Backlog(unittest.TestCase):
    def test_80_unique_candidates_and_required_fields(self) -> None:
        self.assertTrue(DEDUP_PATH.is_file(), f"Missing {DEDUP_PATH}")
        self.assertTrue(AUDIT_DOC_PATH.is_file(), f"Missing {AUDIT_DOC_PATH}")
        doc = json.loads(DEDUP_PATH.read_text(encoding="utf-8"))
        self.assertEqual(doc["schema_version"], "rtz-xlr8-dedup-registry-v1")
        self.assertTrue(doc["internal_only"])
        self.assertEqual(doc["activation_status"], "research_backlog_draft")
        self.assertEqual(doc["total_candidates"], 80)

        candidates = doc["candidates"]
        self.assertEqual(len(candidates), 80)
        internal_ids = [c["internal_id"] for c in candidates]
        xlr8_ids = [c["xlr8_id"] for c in candidates]
        self.assertEqual(internal_ids, EXPECTED_INTERNAL_IDS)
        self.assertEqual(len(set(internal_ids)), 80)
        self.assertEqual(xlr8_ids, [f"XLR8-{iid}" for iid in EXPECTED_INTERNAL_IDS])

        required = {
            "xlr8_id",
            "internal_id",
            "section",
            "route",
            "track",
            "title",
            "disposition",
            "compared_existing_ids",
            "semantic_diff_note",
            "checker_status",
            "internal_only",
            "activation_status",
        }
        valid_dispositions = {
            "new_family",
            "contract_extension",
            "skip_duplicate",
            "research_only_non_competitive",
        }
        valid_checker_statuses = {
            "pilot_verified_lean",
            "reusable_existing",
            "needs_new_lean_primitive",
            "outside_competitive_records",
        }

        for c in candidates:
            self.assertTrue(required.issubset(c.keys()), f"{c.get('xlr8_id')} missing fields")
            self.assertIn(c["route"], {"N", "E"})
            self.assertIn(c["track"], {"D", "S", "B", "R"})
            self.assertIn(c["disposition"], valid_dispositions)
            self.assertIn(c["checker_status"], valid_checker_statuses)
            self.assertTrue(c["internal_only"])
            self.assertEqual(c["activation_status"], "research_backlog_draft")
            self.assertTrue(isinstance(c["semantic_diff_note"], str) and len(c["semantic_diff_note"]) >= 20)
            if c["checker_status"] == "needs_new_lean_primitive":
                self.assertTrue(
                    isinstance(c.get("smallest_sound_lean_extension"), str)
                    and len(c["smallest_sound_lean_extension"]) >= 15,
                    f"{c['xlr8_id']} missing smallest_sound_lean_extension",
                )

    def test_track_r_strictly_research_only_non_competitive(self) -> None:
        doc = json.loads(DEDUP_PATH.read_text(encoding="utf-8"))
        track_r = [c for c in doc["candidates"] if c["track"] == "R"]
        self.assertEqual([c["internal_id"] for c in track_r], ["DV10", "DV12"])
        for c in track_r:
            self.assertEqual(c["disposition"], "research_only_non_competitive")
            self.assertEqual(c["checker_status"], "outside_competitive_records")

    def test_zero_namespace_collision_and_all_compared_ids_resolve(self) -> None:
        doc = json.loads(DEDUP_PATH.read_text(encoding="utf-8"))
        open_races = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))["races"]
        problems = json.loads(PROBLEMS_PATH.read_text(encoding="utf-8"))["families"]
        roadmap = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))["families"]

        open_ids = {r["race_id"] for r in open_races}
        problem_ids = {f["id"] for f in problems}
        roadmap_ids = {e["ml_id"] for e in roadmap}
        valid_existing = open_ids | problem_ids | roadmap_ids

        # Zero XLR8 proposals activated or colliding in open_races.json or ML001-ML100
        xlr8_ids = {c["xlr8_id"] for c in doc["candidates"]}
        internal_ids = {c["internal_id"] for c in doc["candidates"]}
        self.assertEqual(xlr8_ids & open_ids, set())
        self.assertEqual(internal_ids & open_ids, set())
        self.assertEqual(xlr8_ids & roadmap_ids, set())
        self.assertEqual(internal_ids & roadmap_ids, set())
        self.assertFalse(any(r["race_id"].startswith(("XLR8-", "AT", "LG", "DV", "SY")) for r in open_races))

        # Every compared_existing_ids entry must resolve to a real existing ID
        for c in doc["candidates"]:
            self.assertTrue(len(c["compared_existing_ids"]) >= 1, f"{c['xlr8_id']} has no compared_existing_ids")
            for ref in c["compared_existing_ids"]:
                self.assertIn(ref, valid_existing, f"{c['xlr8_id']} references unresolved ID {ref!r}")

        # Liger b8acbbe coverage ledger check
        liger = doc["liger_b8acbbe_coverage_ledger"]
        self.assertEqual(liger["pinned_commit"], "b8acbbef029e0ee1de00a2b04c4c858d924387cf")
        self.assertEqual(len(liger["entries"]), 17)
        for row in liger["entries"]:
            for ref in row["existing_ids"]:
                self.assertIn(ref, valid_existing, f"Liger row references unresolved ID {ref!r}")

    def test_audit_doc_covers_pilots_and_amdahl_protocol(self) -> None:
        text = AUDIT_DOC_PATH.read_text(encoding="utf-8")
        for needle in (
            "XLR8-AT04",
            "XLR8-AT06",
            "XLR8-DV01",
            "XLR8-SY01",
            "XLR8-AT01",
            "XLR8-LG01",
            "b8acbbef029e0ee1de00a2b04c4c858d924387cf",
            "1 / (1 - f + f/s)" if "1 / (1 - f + f/s)" in text else "(1 - f) + f / s",
            "disabled_by_policy",
            "ReLU",
        ):
            self.assertIn(needle, text, f"Missing expected section/term {needle!r} in docs/XLR8_BACKLOG_AUDIT.md")


if __name__ == "__main__":
    unittest.main()
