#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for Milestone 5 ML Frontier Wave B (20 families / 60 cases + FusionRematDAG Lean 4.14.0)."""

from __future__ import annotations

import json
from pathlib import Path
import time
import unittest

from challenges.packages import validate_challenge_package
from checkers.bean import sbean
from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    FusionRematDAGChecker,
)
from checkers.replay import _build_open_race_snippet, replay_open_race
from tools.ml_frontier_roadmap_data import (
    ALL_ML_FRONTIER_OPEN_IDS,
    WAVE_A_OPEN_IDS,
    WAVE_B_OPEN_IDS,
    build_roadmap_document,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class TestMLFrontierWaveB(unittest.TestCase):
    def test_fusion_remat_dag_checker_rejects_invalid_schedules(self) -> None:
        nodes = (
            FusionNodeSpec(0, (), 2, 0, True, False),
            FusionNodeSpec(1, (), 3, 0, True, False),
            FusionNodeSpec(2, (0, 1), 3, 2, False, False),
            FusionNodeSpec(3, (2,), 2, 1, False, True),
        )
        case = FusionRematDAGCase("T", "T-1", 4, 8, False, 32, 2, 2, nodes)
        chk = FusionRematDAGChecker()

        # Valid schedule (peak = 2+3+3 = 8 bytes, output 3 stored after evicting 0 & 1)
        ok_plan = {
            "capacity": 8,
            "allow_recompute": False,
            "instrs": [
                ["load", 0], ["load", 1], ["compute", 2],
                ["evict", 0], ["evict", 1], ["compute", 3], ["store", 3],
            ],
        }
        res_ok = chk.verify_case(case, ok_plan, claimed_cost=14)
        self.assertTrue(res_ok.valid, res_ok.error)
        self.assertEqual(res_ok.cost, 14)

        # Tampered claimed cost rejected
        res_cost = chk.verify_case(case, ok_plan, claimed_cost=13)
        self.assertFalse(res_cost.valid)

        # Weighted SRAM capacity overflow (capacity 7 < 2+3+3=8)
        tight_case = FusionRematDAGCase("T", "T-1", 4, 7, False, 32, 2, 2, nodes)
        res_cap = chk.verify_case(tight_case, {"capacity": 7, "allow_recompute": False, "instrs": ok_plan["instrs"]})
        self.assertFalse(res_cap.valid)

        # Missing dependency rejected
        res_dep = chk.verify_case(case, {"capacity": 8, "allow_recompute": False, "instrs": [["load", 0], ["compute", 2]]})
        self.assertFalse(res_dep.valid)

        # Duplicate compute rejected when allow_recompute=False
        res_rec = chk.verify_case(
            case,
            {
                "capacity": 8,
                "allow_recompute": False,
                "instrs": [["load", 0], ["load", 1], ["compute", 2], ["evict", 2], ["compute", 2], ["compute", 3], ["store", 3]],
            },
        )
        self.assertFalse(res_rec.valid)

        # Duplicate compute allowed and charged node.recompute_cost (=2) when allow_recompute=True
        rec_case = FusionRematDAGCase("T", "T-1", 4, 8, True, 32, 2, 2, nodes)
        res_rec_ok = chk.verify_case(
            rec_case,
            {
                "capacity": 8,
                "allow_recompute": True,
                "instrs": [
                    ["load", 0], ["load", 1], ["compute", 2],
                    ["evict", 2], ["compute", 2],
                    ["evict", 0], ["evict", 1], ["compute", 3], ["store", 3],
                ],
            },
        )
        self.assertTrue(res_rec_ok.valid, res_rec_ok.error)
        self.assertEqual(res_rec_ok.cost, 16)

    def test_roadmap_and_all_20_wave_b_packages_validate(self) -> None:
        rm = json.loads((REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json").read_text(encoding="utf-8"))
        self.assertEqual(rm["wave_a_open_count"], 12)
        self.assertEqual(rm["wave_b_open_count"], 20)
        self.assertEqual(rm["ml_frontier_open_count"], 84)
        self.assertEqual(tuple(rm["wave_a_open_ids"]), WAVE_A_OPEN_IDS)
        self.assertEqual(tuple(rm["wave_b_open_ids"]), WAVE_B_OPEN_IDS)
        self.assertTrue(set(ALL_ML_FRONTIER_OPEN_IDS).issubset(set(rm["ml_frontier_open_ids"])))
        self.assertEqual(rm, build_roadmap_document())

        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        by_id = {r["race_id"]: r for r in open_doc["races"]}
        self.assertGreaterEqual(open_doc["open_race_count"], 247)
        self.assertEqual(open_doc["open_race_count"], len(open_doc["races"]))
        self.assertGreaterEqual(open_doc["ml_frontier_open_count"], 102)
        self.assertGreaterEqual(open_doc["total_open_case_count"], 741)

        for rid in WAVE_B_OPEN_IDS:
            with self.subTest(race=rid):
                self.assertIn(rid, by_id)
                entry = by_id[rid]
                live_ver = int(entry.get("spec_version", 1))
                # Always validate preserved historical v1 package structure.
                pkg_dir_v1 = REPO_ROOT / "challenges" / rid / "v1"
                validate_challenge_package(pkg_dir_v1)
                # Validate active version (v1 or promoted v2 successor) against open_races.json.
                pkg_dir = REPO_ROOT / "challenges" / rid / f"v{live_ver}"
                validate_challenge_package(pkg_dir)
                cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
                if live_ver == 1:
                    self.assertTrue(cases_doc.get("equivalence_audit_note"))
                self.assertEqual(len(cases_doc["cases"]), 3)
                for c in cases_doc["cases"]:
                    cid = c["case_id"]
                    self.assertLess(c["reference_cost"], c["baseline_cost"])
                    for label, sf in (
                        ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
                        ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
                    ):
                        if not sf.exists() and label == "baseline":
                            sf = pkg_dir / "baseline.sbean"
                        if not sf.exists():
                            continue
                        raw = sf.read_text(encoding="utf-8")
                        v = sbean.validate_sbean(raw, open_races_path=OPEN_RACES_PATH)
                        self.assertTrue(v.valid, f"{sf}: {v.reason}")
                        low = sbean.lower_sbean_to_race_ir(raw, open_races_path=OPEN_RACES_PATH)
                        ok, cost, err, _, _, _ = _build_open_race_snippet(entry, low.ir_dict["plan"])
                        self.assertTrue(ok, f"{sf}: {err}")
                        self.assertEqual(cost, c[f"{label}_cost"], str(sf))
                # Negative fixture rejected (when packaged)
                inv_path = pkg_dir / "tests" / "invalid_case1.sbean"
                if inv_path.exists():
                    inv_raw = inv_path.read_text(encoding="utf-8")
                    try:
                        vi = sbean.validate_sbean(inv_raw, open_races_path=OPEN_RACES_PATH)
                        if vi.valid:
                            low_i = sbean.lower_sbean_to_race_ir(inv_raw, open_races_path=OPEN_RACES_PATH)
                            ok_i, _, _, _, _, _ = _build_open_race_snippet(entry, low_i.ir_dict["plan"])
                            self.assertFalse(ok_i, f"{rid} negative fixture unexpectedly accepted")
                    except sbean.SBeanError:
                        pass

    def test_lean_4_14_0_replay_across_all_wave_b_checker_families(self) -> None:
        # One real Lean 4.14.0 kernel replay per checker family (incl. multiple FusionRematDAG cases).
        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        by_id = {r["race_id"]: r for r in open_doc["races"]}
        samples = [
            ("ML004", "ML004-1", 14),
            ("ML015", "ML015-1", 14),
            ("ML010", "ML010-1", 84),
            ("ML041", "ML041-1", 110),
            ("ML042", "ML042-1", 38),
            ("ML025", "ML025-1", 195),
            ("ML026", "ML026-1", 114),
            ("ML048", "ML048-1", 84),
            ("ML028", "ML028-1", 26),
            ("ML017", "ML017-1", 297),
            ("ML018", "ML018-1", 164),
            ("ML019", "ML019-1", 72),
            ("ML051", "ML051-1", 64),
            ("ML058", "ML058-1", 32),
            ("ML059", "ML059-1", 60),
        ]
        for rid, cid, exp_cost in samples:
            with self.subTest(case=cid):
                entry = by_id[rid]
                live_ver = int(entry.get("spec_version", 1))
                if live_ver > 1:
                    c0 = entry["cases"][0]
                    cid_live = c0["case_id"]
                    exp_live = c0["reference_cost"]
                    sf = REPO_ROOT / "challenges" / rid / f"v{live_ver}" / "examples" / f"reference_{cid_live}.sbean"
                else:
                    cid_live = cid
                    exp_live = exp_cost
                    sf = REPO_ROOT / "challenges" / rid / "v1" / "examples" / f"reference_{cid}.sbean"
                raw = sf.read_text(encoding="utf-8")
                low = sbean.lower_sbean_to_race_ir(raw, open_races_path=OPEN_RACES_PATH)
                t0 = time.monotonic()
                rec = replay_open_race(low, open_races_path=OPEN_RACES_PATH)
                dt = time.monotonic() - t0
                self.assertTrue(rec["accepted"], f"{cid_live} rejected in {dt:.2f}s: {rec}")
                self.assertEqual(rec["cost"], exp_live, f"{cid_live} cost mismatch")
                self.assertTrue(set(rec.get("axioms") or []).issubset(ALLOWED_AXIOMS), rec.get("axioms"))
                self.assertLess(dt, 15.0, f"{cid_live} Lean replay took {dt:.2f}s")


if __name__ == "__main__":
    unittest.main()
