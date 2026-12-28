# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Integrity tests for docs/FEATURE_INVENTORY.json."""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
SITE_ROOT = REPO_ROOT.parent / "race-to-zero.github.io"
INVENTORY_PATH = REPO_ROOT / "docs" / "FEATURE_INVENTORY.json"

ALLOWED_STATUSES = frozenset(
    {"implemented", "independently_tested", "simulated", "blocked", "unimplemented"}
)
ALLOWED_REVIEW_TYPES = frozenset({"ai_only", "human_verified", "none"})
ALLOWED_REPOS = frozenset({"open-algorithm-agents", "race-to-zero.github.io", "both"})
ALLOWED_NOVELTY = frozenset(
    {"supplied_example", "novel_discovery_capable", "infrastructure", "n/a"}
)
REQUIRED_ITEM_KEYS = frozenset(
    {
        "id",
        "name",
        "repo",
        "category",
        "status",
        "independent_review_type",
        "files",
        "automated_test",
        "supplied_example_vs_novel",
        "notes",
    }
)


class TestFeatureInventory(unittest.TestCase):
    def setUp(self) -> None:
        self.doc = json.loads(INVENTORY_PATH.read_text(encoding="utf-8"))

    def test_schema_unique_ids_and_valid_enums(self) -> None:
        self.assertEqual(self.doc["schema_version"], "rtz-feature-inventory-v1")
        self.assertEqual(set(self.doc["allowed_statuses"]), ALLOWED_STATUSES)
        self.assertEqual(set(self.doc["allowed_review_types"]), ALLOWED_REVIEW_TYPES)

        features = self.doc["features"]
        self.assertGreaterEqual(len(features), 30)
        seen_ids: set[str] = set()
        for item in features:
            self.assertEqual(set(item.keys()), REQUIRED_ITEM_KEYS, item.get("id"))
            fid = item["id"]
            self.assertNotIn(fid, seen_ids, f"Duplicate feature id: {fid}")
            seen_ids.add(fid)
            self.assertIn(item["status"], ALLOWED_STATUSES, fid)
            self.assertIn(item["independent_review_type"], ALLOWED_REVIEW_TYPES, fid)
            self.assertIn(item["repo"], ALLOWED_REPOS, fid)
            self.assertIn(item["supplied_example_vs_novel"], ALLOWED_NOVELTY, fid)
            self.assertIsInstance(item["files"], list)
            self.assertGreater(len(item["files"]), 0, fid)
            self.assertIsInstance(item["notes"], str)
            self.assertGreater(len(item["notes"].strip()), 0, fid)

    def test_zero_fabricated_human_verified_entries(self) -> None:
        human_verified = [
            f["id"]
            for f in self.doc["features"]
            if f["independent_review_type"] == "human_verified"
        ]
        self.assertEqual(human_verified, [])
        self.assertEqual(self.doc["summary"]["by_review_type"]["human_verified"], 0)

    def test_summary_counts_match_entries_exactly(self) -> None:
        features = self.doc["features"]
        summary = self.doc["summary"]
        self.assertEqual(summary["total_features"], len(features))
        self.assertEqual(
            dict(summary["by_status"]),
            {k: Counter(f["status"] for f in features).get(k, 0) for k in summary["by_status"]},
        )
        self.assertEqual(sum(summary["by_status"].values()), len(features))
        self.assertEqual(
            dict(summary["by_review_type"]),
            {
                k: Counter(f["independent_review_type"] for f in features).get(k, 0)
                for k in summary["by_review_type"]
            },
        )
        self.assertEqual(
            dict(summary["by_repo"]),
            dict(Counter(f["repo"] for f in features)),
        )
        self.assertEqual(
            dict(summary["by_category"]),
            dict(Counter(f["category"] for f in features)),
        )
        self.assertEqual(
            dict(summary["by_supplied_example_vs_novel"]),
            dict(Counter(f["supplied_example_vs_novel"] for f in features)),
        )

    def test_all_referenced_files_exist_on_disk(self) -> None:
        for item in self.doc["features"]:
            repo = item["repo"]
            if repo == "open-algorithm-agents":
                for rel in item["files"]:
                    target = REPO_ROOT / rel
                    self.assertTrue(target.exists(), f"{item['id']}: missing {target}")
            elif repo == "race-to-zero.github.io" and SITE_ROOT.is_dir():
                for rel in item["files"]:
                    target = SITE_ROOT / rel
                    self.assertTrue(target.exists(), f"{item['id']}: missing {target}")
            elif repo == "both":
                if SITE_ROOT.is_dir():
                    for rel in item["files"]:
                        in_eng = (REPO_ROOT / rel).exists()
                        in_site = (SITE_ROOT / rel).exists()
                        self.assertTrue(in_eng or in_site, f"{item['id']}: missing {rel} in both repos")
                else:
                    # Standalone CI checks out only open-algorithm-agents; site-only paths cannot exist here.
                    self.assertTrue(
                        any((REPO_ROOT / rel).exists() for rel in item["files"]),
                        f"{item['id']}: no referenced file exists in {REPO_ROOT}",
                    )

    def test_key_honesty_classifications(self) -> None:
        by_id = {f["id"]: f for f in self.doc["features"]}
        self.assertEqual(by_id["challenge-m03-package"]["supplied_example_vs_novel"], "supplied_example")
        self.assertEqual(by_id["challenge-n03-tutorial"]["supplied_example_vs_novel"], "supplied_example")
        self.assertEqual(by_id["verify-cbean-strict-blocked"]["status"], "blocked")
        self.assertEqual(by_id["optimiser-pt-emc-probe"]["status"], "blocked")
        self.assertEqual(by_id["bench-federation-simulation"]["status"], "simulated")
        self.assertEqual(by_id["bench-9-integrity-scenarios"]["status"], "simulated")
        self.assertEqual(by_id["bench-live-isolated-gpu"]["status"], "blocked")
        self.assertEqual(by_id["verify-cgroups-sandbox"]["status"], "unimplemented")
        self.assertEqual(by_id["launch-github-pages-deploy"]["status"], "blocked")
        self.assertEqual(by_id["launch-intake-and-competitive-races"]["status"], "blocked")
        self.assertEqual(by_id["challenges-137-level0-drafts"]["status"], "unimplemented")


if __name__ == "__main__":
    unittest.main()
