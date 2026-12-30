# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Admission-gate verification tests for Wave D + P1 GraphElimination (18 families / 54 cases)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import replay
from checkers.bean import sbean
from tools.wave_d_frontier_generator import WAVE_D_IDS

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
MANIFEST_PATH = REPO_ROOT / "challenges" / "wave_d" / "manifest.json"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ALLOWED_CLASSIFICATIONS = frozenset({
    "complete_problem",
    "mathematical_subproblem",
    "scheduling_abstraction",
    "microbenchmark",
    "tutorial",
})


class TestWaveDOpenRaces(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.by_id = {r["race_id"]: r for r in cls.open_doc["races"]}
        cls.manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))

    def test_all_18_families_activated_with_54_cases(self) -> None:
        self.assertEqual(self.manifest["status"], "activated")
        self.assertEqual(self.manifest["wave_d_family_count"], 18)
        self.assertEqual(self.manifest["wave_d_case_count"], 54)
        self.assertEqual(len(WAVE_D_IDS), 18)
        for rid in WAVE_D_IDS:
            self.assertIn(rid, self.by_id, f"{rid} missing from open_races.json")
            entry = self.by_id[rid]
            self.assertEqual(entry["activation_status"], "open")
            self.assertEqual(entry["production_clearance"], "cleared_clean_room_apache2")
            self.assertEqual(entry["licence"], "Apache-2.0")
            self.assertIn(entry["contract_classification"], ALLOWED_CLASSIFICATIONS)
            self.assertTrue(entry["executable_scope_note"])
            self.assertEqual(len(entry["cases"]), 3)
            # Zero collision with Wave C ML094 (remains PermutationCache).
        self.assertEqual(self.by_id["ML094"]["checker_family"], "PermutationCache")
        self.assertEqual(self.by_id["ML095"]["checker_family"], "ComparatorNetwork")
        self.assertEqual(self.by_id["AD01"]["checker_family"], "GraphElimination")
        self.assertEqual(self.by_id["SP01"]["checker_family"], "GraphElimination")

    def test_all_54_cases_pass_package_sbean_replay_and_headroom_gates(self) -> None:
        fam_by_id = {f["race_id"]: f for f in self.manifest["families"]}
        for rid in WAVE_D_IDS:
            entry = self.by_id[rid]
            pkg_dir = REPO_ROOT / entry["package_path"]
            validate_challenge_package(pkg_dir)
            m_cases = {c["case_id"]: c for c in fam_by_id[rid]["cases"]}
            for c in entry["cases"]:
                cid = c["case_id"]
                lb = int(m_cases[cid]["trivial_lower_bound"])
                self.assertGreater(int(c["baseline_cost"]), int(c["reference_cost"]), cid)
                self.assertGreater(int(c["reference_cost"]), lb, cid)
                for label, sf in (
                    ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
                    ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
                ):
                    raw = sf.read_text(encoding="utf-8")
                    self.assertLess(len(raw.encode("utf-8")), 64 * 1024, str(sf))
                    self.assertLess(len(raw.splitlines()), 1200, str(sf))
                    self.assertTrue(all(ord(ch) < 128 for ch in raw), str(sf))
                    v = sbean.validate_sbean(raw, open_races_path=OPEN_RACES_PATH)
                    self.assertTrue(v.valid, f"{sf}: {v.reason}")
                    low = sbean.lower_sbean_to_race_ir(raw, open_races_path=OPEN_RACES_PATH)
                    ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                    self.assertTrue(ok, f"{sf}: {err}")
                    self.assertEqual(cost, int(c[f"{label}_cost"]), str(sf))

    def test_negative_fixtures_rejected(self) -> None:
        for rid in WAVE_D_IDS:
            entry = self.by_id[rid]
            inv_raw = (REPO_ROOT / entry["package_path"] / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
            rejected = False
            try:
                v = sbean.validate_sbean(inv_raw, open_races_path=OPEN_RACES_PATH)
                if not v.valid:
                    rejected = True
                else:
                    low = sbean.lower_sbean_to_race_ir(inv_raw, open_races_path=OPEN_RACES_PATH)
                    ok, _, _, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                    rejected = not ok
            except (sbean.SBeanError, replay.ValidationError, ValueError):
                rejected = True
            self.assertTrue(rejected, f"{rid}: invalid_case1.sbean was not rejected")

    def test_recorded_representative_lean_replays_are_clean(self) -> None:
        replays = self.manifest.get("representative_lean_replays", [])
        cids = {r["case_id"] for r in replays}
        for req in (
            "ML013-1", "ML029-1", "ML063-1", "ML064-1",
            "ML083-1", "ML084-1", "ML038-1", "ML095-1",
            "AD01-1", "SP01-1",
        ):
            self.assertIn(req, cids)
        for r in replays:
            self.assertEqual(set(r["axioms"]) - ALLOWED_AXIOMS, set(), r["case_id"])


if __name__ == "__main__":
    unittest.main()
