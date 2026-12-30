# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for Lean 4.14.0 replay elaboration scalability (PR #1446 / ML021-3)."""

from __future__ import annotations

import json
from pathlib import Path
import unittest

from checkers import replay
from checkers.bean import sbean

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestFusionRematScalability(unittest.TestCase):
    def test_ml021_3_76node_replay_snippet_places_max_heartbeats_before_defs(self) -> None:
        cases_doc = json.loads((REPO_ROOT / "challenges" / "ML021" / "v1" / "cases.json").read_text(encoding="utf-8"))
        c3 = next(c for c in cases_doc["cases"] if c["case_id"] == "ML021-3")
        num_nodes = int(c3["spec_data"]["num_nodes"])
        self.assertEqual(num_nodes, 76)

        ref_raw = (REPO_ROOT / "challenges" / "ML021" / "v1" / "examples" / "reference_ML021-3.sbean").read_text(encoding="utf-8")
        low = sbean.lower_sbean_to_race_ir(ref_raw)
        entry = replay._load_open_race_registry()[low.header_race]
        ok, cost, err, snippet, req_thms, master_thm = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
        self.assertTrue(ok, err)
        self.assertEqual(cost, int(c3["reference_cost"]))
        self.assertIn("replay_check", req_thms)
        self.assertEqual(master_thm, "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound")

        # File-level heartbeat/recdepth options MUST precede def replaySpec and def replayInstrs
        # so Lean 4.14.0 does not hit the 200,000-heartbeat default during list elaboration.
        hb_idx = snippet.index("set_option maxHeartbeats ")
        rd_idx = snippet.index("set_option maxRecDepth ")
        spec_idx = snippet.index("def replaySpec ")
        instr_idx = snippet.index("def replayInstrs ")
        self.assertLess(hb_idx, spec_idx)
        self.assertLess(rd_idx, spec_idx)
        self.assertLess(hb_idx, instr_idx)
        self.assertNotIn("set_option maxHeartbeats 16000000 in", snippet)

    def test_representative_replay_builders_place_max_heartbeats_before_defs(self) -> None:
        reg = replay._load_open_race_registry()
        for rid, rel in (
            ("ML083", "challenges/ML083/v1/reference.sbean"),
            ("ML084", "challenges/ML084/v1/reference.sbean"),
            ("AD01", "challenges/AD01/v1/reference.sbean"),
            ("SP01", "challenges/SP01/v1/reference.sbean"),
            ("ML038", "challenges/ML038/v1/reference.sbean"),
            ("ML095", "challenges/ML095/v1/reference.sbean"),
        ):
            raw = (REPO_ROOT / rel).read_text(encoding="utf-8")
            low = sbean.lower_sbean_to_race_ir(raw)
            ok, _cost, err, snippet, _req, _thm = replay._build_open_race_snippet(reg[rid], low.ir_dict["plan"])
            self.assertTrue(ok, f"{rid}: {err}")
            hb_idx = snippet.index("set_option maxHeartbeats ")
            first_def_idx = snippet.index("def replay")
            self.assertLess(hb_idx, first_def_idx, f"{rid}: maxHeartbeats must precede def replay*")

    def test_lean_replay_accepts_ml021_3_reference_when_toolchain_present(self) -> None:
        try:
            replay._CHECK_AXIOMS.find_lake_binary()
        except FileNotFoundError:
            self.skipTest("Lean 4.14.0 toolchain not available in this environment.")
        ref_raw = (REPO_ROOT / "challenges" / "ML021" / "v1" / "examples" / "reference_ML021-3.sbean").read_text(encoding="utf-8")
        low = sbean.lower_sbean_to_race_ir(ref_raw)
        rec = replay.replay_open_race(low, timeout_seconds=120, require_hard_isolation=False, require_cgroup_limits=False)
        self.assertTrue(rec.get("accepted"), rec.get("error"))
        self.assertEqual(rec.get("cost"), 140)
        self.assertLessEqual(set(rec.get("axioms") or []), {"Classical.choice", "Quot.sound", "propext"})


if __name__ == "__main__":
    unittest.main()
