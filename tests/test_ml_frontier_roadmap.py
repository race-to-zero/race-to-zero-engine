#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for Milestone 5 ML Frontier 100-family roadmap, generator, and 12 Wave A packages."""

from __future__ import annotations

import json
from pathlib import Path
import unittest

from challenges.packages import validate_challenge_package
from checkers.bean import sbean
from tools.ml_frontier_generator import (
    WAVE_A_BUILDERS,
    generate_all,
    write_ml_frontier_package,
)
from tools.ml_frontier_roadmap_data import (
    ROADMAP_SCHEMA_VERSION,
    WAVE_A_OPEN_IDS,
    build_roadmap_document,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"
PROBLEMS_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"


class TestMLFrontierRoadmap(unittest.TestCase):
    def test_roadmap_has_all_100_families_and_exact_schema(self) -> None:
        self.assertTrue(ROADMAP_PATH.is_file(), f"Missing {ROADMAP_PATH}")
        doc = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))
        self.assertEqual(doc["schema_version"], ROADMAP_SCHEMA_VERSION)
        self.assertEqual(doc["total_families"], 100)
        self.assertEqual(len(doc["families"]), 100)
        self.assertEqual([e["ml_id"] for e in doc["families"]], [f"ML{i:03d}" for i in range(1, 101)])
        self.assertEqual([e["number"] for e in doc["families"]], list(range(1, 101)))

        # Priority A (1..68) and Priority B (69..100)
        self.assertEqual(doc["counts_by_priority"], {"A": 68, "B": 32})
        self.assertEqual(doc["counts_by_status"]["open"], 84)
        self.assertEqual(doc["wave_a_open_count"], 12)
        self.assertEqual(doc["wave_b_open_count"], 20)
        self.assertEqual(doc["wave_c_open_count"], 36)
        self.assertEqual(doc["wave_d_open_count"], 16)
        self.assertEqual(doc["ml_frontier_open_count"], 84)
        self.assertEqual(tuple(doc["wave_a_open_ids"]), WAVE_A_OPEN_IDS)
        self.assertEqual(len(doc["impact_areas"]), 6)
        self.assertEqual(len(doc["domains"]), 8)

        required_fields = {
            "ml_id",
            "number",
            "priority",
            "wave",
            "domain_key",
            "impact_area",
            "title",
            "why_it_matters",
            "status",
            "verifier_family",
            "needed_verifier_semantics",
            "existing_related_races",
            "difficulty_tiers",
            "discovery_levels",
            "contract_classification",
            "baseline_methods",
            "multi_objective_metrics",
        }
        open_races_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        valid_related = {r["race_id"] for r in open_races_doc["races"]} | {f"ML{i:03d}" for i in range(1, 101)}

        for entry in doc["families"]:
            self.assertTrue(required_fields.issubset(entry.keys()), f"{entry['ml_id']} missing fields")
            self.assertIn(entry["status"], {"open", "needs_new_verifier", "research_draft"})
            if entry["status"] == "open":
                self.assertIn(entry["wave"], {"A", "B", "C", "D"})
                if entry["wave"] in {"A", "B"}:
                    self.assertIsNone(entry["needed_verifier_semantics"])
            else:
                self.assertIsInstance(entry["needed_verifier_semantics"], str)
                self.assertTrue(entry["needed_verifier_semantics"].strip())
            for rel in entry["existing_related_races"]:
                self.assertIn(rel, valid_related, f"{entry['ml_id']} references unknown related race {rel}")

        # Regenerated roadmap matches file on disk deterministically
        self.assertEqual(doc, build_roadmap_document())

    def test_primary_problems_registry_preserved_at_144(self) -> None:
        problems = json.loads(PROBLEMS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(len(problems["families"]), 144)

    def test_maintainer_only_activation_guard(self) -> None:
        roadmap = build_roadmap_document()
        entry = next(e for e in roadmap["families"] if e["ml_id"] == "ML001")
        built = WAVE_A_BUILDERS["ML001"]()
        with self.assertRaises(PermissionError):
            write_ml_frontier_package(built, entry, allow_maintainer_write=False)
        dry = generate_all(write=False, only={"ML001"})
        self.assertFalse(dry["auto_activated"])
        self.assertEqual(dry["generated_packages"], 1)

    def test_all_12_wave_a_packages_exist_and_validate(self) -> None:
        self.assertEqual(len(WAVE_A_OPEN_IDS), 12)
        for rid in WAVE_A_OPEN_IDS:
            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            self.assertTrue(pkg_dir.is_dir(), f"Missing package dir {pkg_dir}")
            cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
            self.assertEqual(cases_doc["race_id"], rid)
            self.assertEqual(len(cases_doc["cases"]), 3)
            self.assertIn("ml_frontier", cases_doc)
            self.assertFalse(cases_doc["ml_frontier"]["auto_activated"])
            self.assertEqual(len(cases_doc["ml_frontier"]["generator_digest"]), 64)
            for c in cases_doc["cases"]:
                self.assertLess(c["reference_cost"], c["baseline_cost"], f"{c['case_id']}: ref must beat baseline")
                base_path = pkg_dir / "baselines" / f"baseline_{c['case_id']}.sbean"
                ref_path = pkg_dir / "examples" / f"reference_{c['case_id']}.sbean"
                self.assertTrue(base_path.is_file(), f"Missing {base_path}")
                self.assertTrue(ref_path.is_file(), f"Missing {ref_path}")
                res_b = sbean.validate_sbean(base_path.read_bytes())
                res_r = sbean.validate_sbean(ref_path.read_bytes())
                self.assertTrue(res_b.valid, f"{base_path} failed sbean check: {res_b.reason}")
                self.assertTrue(res_r.valid, f"{ref_path} failed sbean check: {res_r.reason}")
            # Full standardized package schema & manifest check
            validate_challenge_package(pkg_dir)


if __name__ == "__main__":
    unittest.main()
