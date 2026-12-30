# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for cross-repo activation parity, fail-closed verifier-pin drift,
community snapshot freshness overlay, governance disclosure, and lifecycle counts."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from tools.audit_activation_parity import audit_activation_parity
from tools.audit_cross_repo_parity import audit_parity
from tools.export_snapshot import _build_community_block, _build_governance_disclosure, build_production_snapshot

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestActivationParityAndFreshness(unittest.TestCase):
    def test_live_repo_activation_parity_passes_against_local_repos(self) -> None:
        flagship_root = REPO_ROOT.parent / "open-algorithm-agents"
        if not flagship_root.is_dir():
            self.skipTest("Sibling open-algorithm-agents checkout unavailable")
        res = audit_activation_parity(
            engine_root=REPO_ROOT,
            flagship_root=flagship_root,
            snapshot_path=REPO_ROOT / "snapshots" / "public" / "snapshot.json",
            fetch_refs=False,
        )
        self.assertTrue(res["ok"], f"Activation parity failed: {res}")
        self.assertEqual(res["pin_missing_races"], [])
        self.assertEqual(res["screener_missing_races"], [])
        self.assertEqual(res["schema_missing_races"], [])
        self.assertEqual(res["research_issues_missing_cases"], [])
        self.assertEqual(res["snapshot_missing_races"], [])

    def test_simulated_verifier_pin_drift_fails_closed_only_on_missing_races(self) -> None:
        open_doc = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
        # Simulate an older approved verifier missing only ML013 and AD01.
        older = {
            **open_doc,
            "races": [r for r in open_doc["races"] if r["race_id"] not in ("ML013", "AD01")],
        }
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "older_open_races.json"
            p.write_text(json.dumps(older), encoding="utf-8")
            parity = audit_activation_parity(
                engine_root=REPO_ROOT,
                flagship_root=None,
                approved_verifier_races_path=p,
                snapshot_path=REPO_ROOT / "snapshots" / "public" / "snapshot.json",
            )
            self.assertFalse(parity["ok"])
            self.assertEqual(parity["pin_missing_races"], ["AD01 v1", "ML013 v1"])

            snap = build_production_snapshot(
                generated_at="2026-12-30T11:00:00Z",
                approved_verifier_races_path=p,
            )
            by_id = {r["id"]: r for r in snap["open_races"]}
            self.assertFalse(by_id["ML013"]["bot_eligible"])
            self.assertEqual(by_id["ML013"]["assignable_case_ids"], [])
            self.assertIn("verifier_pin_pending", by_id["ML013"]["search_space_note"])
            self.assertFalse(by_id["AD01"]["bot_eligible"])
            self.assertEqual(by_id["AD01"]["assignable_case_ids"], [])
            # Unrelated open race MUST remain assignable.
            self.assertTrue(by_id["ML029"]["bot_eligible"])
            self.assertEqual(len(by_id["ML029"]["assignable_case_ids"]), 3)
            ti_ids = {t["race_id"] for t in snap["task_index"]["tasks"]}
            self.assertNotIn("ML013", ti_ids)
            self.assertNotIn("AD01", ti_ids)
            self.assertIn("ML029", ti_ids)

    def test_community_overlay_and_fail_closed_stale_moderation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            t = Path(td)
            ds = t / "disc.json"
            ri = t / "ri.json"
            la = t / "la.json"
            q = t / "q.json"
            c_fresh = t / "c_fresh.json"
            c_stale = t / "c_stale.json"
            ds.write_text(json.dumps({"last_synced_utc": "2026-12-30T10:45:00Z", "recent_activity": []}), encoding="utf-8")
            ri.write_text(json.dumps({"last_synced_utc": "2026-12-30T10:45:00Z", "issues": [], "recent_activity": []}), encoding="utf-8")
            la.write_text(json.dumps({"synced_utc": "2026-12-30T10:45:00Z"}), encoding="utf-8")
            q.write_text(json.dumps({"schema_version": "rtz-automod-quarantine-v1", "entries": {}}), encoding="utf-8")
            c_fresh.write_text(json.dumps({
                "schema_version": "rtz-automod-clearance-v1",
                "last_scan_utc": "2026-12-30T10:44:00Z",
                "coverage_complete": True,
                "warn_after_seconds": 900,
                "stale_after_seconds": 1800,
            }), encoding="utf-8")
            c_stale.write_text(json.dumps({
                "schema_version": "rtz-automod-clearance-v1",
                "last_scan_utc": "2026-12-30T08:00:00Z",
                "coverage_complete": True,
                "warn_after_seconds": 900,
                "stale_after_seconds": 1800,
            }), encoding="utf-8")

            fresh_blk = _build_community_block(
                discussions_snapshot_path=ds,
                research_issues_snapshot_path=ri,
                live_activity_snapshot_path=la,
                quarantine_index_path=q,
                clearance_index_path=c_fresh,
                generated_at="2026-12-30T10:45:00Z",
            )
            self.assertEqual(fresh_blk["moderation_state"], "fresh")
            self.assertFalse(fresh_blk["safety_state_unavailable"])
            self.assertEqual(fresh_blk["research_issues"]["last_synced_utc"], "2026-12-30T10:45:00Z")
            self.assertEqual(fresh_blk["live_activity_synced_utc"], "2026-12-30T10:45:00Z")

            stale_blk = _build_community_block(
                discussions_snapshot_path=ds,
                research_issues_snapshot_path=ri,
                live_activity_snapshot_path=la,
                quarantine_index_path=q,
                clearance_index_path=c_stale,
                generated_at="2026-12-30T10:45:00Z",
            )
            self.assertEqual(stale_blk["moderation_state"], "stale")
            self.assertTrue(stale_blk["safety_state_unavailable"])

    def test_domains_lifecycle_counts_and_governance_disclosure(self) -> None:
        snap = build_production_snapshot(generated_at="2026-12-30T11:00:00Z")
        by_id = {r["id"]: r for r in snap["open_races"]}
        self.assertEqual(by_id["ML013"]["domain"], "Machine learning")
        self.assertEqual(by_id["AD01"]["domain"], "General computing")
        self.assertEqual(by_id["SP01"]["domain"], "General computing")
        ml_tasks = [t for t in snap["task_index"]["tasks"] if t["race_id"] == "ML013"]
        self.assertTrue(ml_tasks and all(t["domain"] == "Machine learning" for t in ml_tasks))
        counts = snap["counts"]
        self.assertEqual(counts["raw_catalogue_entries"], len(snap["open_races"]))
        self.assertEqual(counts["archived_optimal_races"], len(snap["solved_archive"]))
        self.assertIsNone(counts["open_cases_pending_only"])
        self.assertIsNone(counts["open_cases_unattempted"])
        gd = _build_governance_disclosure()
        self.assertEqual(gd["active_independent_security_reviewers"], 0)
        self.assertEqual(gd["pending_appointments"][0]["github_login"], "riatzukiza")
        self.assertFalse(gd["pending_appointments"][0]["agent_inherits_review_authority"])

    def test_outdated_verifier_pin_missing_wave_e_v2_fails_closed(self) -> None:
        open_doc = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
        # Simulate an older approved verifier pin missing Wave E ML024 v2.
        older = {
            **open_doc,
            "races": [
                r
                for r in open_doc["races"]
                if not (r.get("race_id") == "ML024" and int(r.get("spec_version", 1)) == 2)
            ],
        }
        has_ml024_v2 = any(
            r.get("race_id") == "ML024" and int(r.get("spec_version", 1)) == 2
            for r in open_doc["races"]
        )
        if not has_ml024_v2:
            self.skipTest("ML024 v2 not present in open_races.json")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "stale_pin_open_races.json"
            p.write_text(json.dumps(older), encoding="utf-8")
            parity = audit_activation_parity(
                engine_root=REPO_ROOT,
                flagship_root=None,
                approved_verifier_races_path=p,
                snapshot_path=REPO_ROOT / "snapshots" / "public" / "snapshot.json",
            )
            self.assertFalse(parity["ok"])
            self.assertIn("ML024 v2", parity["pin_missing_races"])
            self.assertTrue(any(e.startswith("races_missing_from_approved_verifier:") for e in parity["errors"]))


if __name__ == "__main__":
    unittest.main()
