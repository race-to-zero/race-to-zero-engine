# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Integrity tests for strictly staged Wave E manifest (never auto-activates)."""

from __future__ import annotations

import json
from pathlib import Path
import unittest

from tools.stage_wave_e import MANIFEST_PATH, build_wave_e_manifest

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestWaveEStaged(unittest.TestCase):
    def test_wave_e_manifest_matches_generator_and_stays_staged(self) -> None:
        self.assertTrue(MANIFEST_PATH.is_file(), f"Missing {MANIFEST_PATH}")
        on_disk = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        built = build_wave_e_manifest(REPO_ROOT)
        self.assertEqual(on_disk, built)
        self.assertIn(on_disk["status"], ("staged_not_activated", "partially_activated_batch_1"))
        self.assertFalse(on_disk["auto_activated"])
        total_v2 = len(on_disk["staged_v2_successors"]) + len(on_disk.get("activated_batch_1") or [])
        self.assertGreaterEqual(total_v2, 15)
        self.assertGreaterEqual(len(on_disk["parametric_generalisation_tracks"]), 5)
        self.assertGreaterEqual(len(on_disk["declarative_sbean_extensions"]), 5)
        for ext in on_disk["declarative_sbean_extensions"]:
            self.assertFalse(ext["executable_contributor_code"])
            self.assertTrue(ext["lean_proof_required"])

        open_doc = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
        open_keys = {(str(r["race_id"]), int(r["spec_version"])) for r in open_doc["races"]}
        for prop in on_disk["staged_v2_successors"]:
            self.assertNotIn((prop["race_id"], prop["spec_version"]), open_keys)
        for prop in on_disk.get("activated_batch_1") or []:
            self.assertIn((prop["race_id"], prop["spec_version"]), open_keys)


if __name__ == "__main__":
    unittest.main()
