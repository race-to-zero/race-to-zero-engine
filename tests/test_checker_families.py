# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for all 5 reusable Python + Lean 4.14.0 checker families and P1/P2 packages."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers.families import (
    CHECKER_FAMILIES,
    ArithmeticCircuitChecker,
    CheckerValidationError,
    ComparatorCase,
    ComparatorNetworkChecker,
    EditDistanceCase,
    ExactTilingScheduleChecker,
    GraphDPChecker,
    GroupedPackingCase,
    LinearDAGCase,
    MaskTileCase,
    PermutationCacheCase,
    PermutationCacheChecker,
    PolyEvalCase,
    ShortestPathCase,
    parse_strict_json_bytes,
)

CHALLENGES = REPO_ROOT / "challenges"


class TestCheckerFamilies(unittest.TestCase):
    def test_five_reusable_families_registered(self) -> None:
        self.assertEqual(
            set(CHECKER_FAMILIES.keys()),
            {
                "PermutationCacheChecker",
                "ComparatorNetworkChecker",
                "ArithmeticCircuitChecker",
                "GraphDPChecker",
                "ExactTilingScheduleChecker",
            },
        )

    def test_strict_json_parser_rejects_adversarial_inputs(self) -> None:
        with self.assertRaises(CheckerValidationError):
            parse_strict_json_bytes(b'{"a": 1, "a": 2}')
        with self.assertRaises(CheckerValidationError):
            parse_strict_json_bytes(b'{"a": NaN}')
        with self.assertRaises(CheckerValidationError):
            parse_strict_json_bytes(b'{"a": Infinity}')
        with self.assertRaises(CheckerValidationError):
            parse_strict_json_bytes(b"[" * 20 + b"1" + b"]" * 20, max_depth=8)
        with self.assertRaises(CheckerValidationError):
            parse_strict_json_bytes(b" " * 200, max_bytes=100)

    def _verify_open_sbean_pkg(self, race_id: str, *, expect_strict_gain: bool = True) -> None:
        from checkers import replay
        from checkers.bean import sbean

        d = CHALLENGES / race_id / "v1"
        self.assertTrue(validate_challenge_package(d)["valid"], race_id)
        open_doc = json.loads((CHALLENGES / "open_races.json").read_text(encoding="utf-8"))
        entry = next((r for r in open_doc["races"] if r["race_id"] == race_id), None)
        if entry is None:
            cases_doc = json.loads((d / "cases.json").read_text(encoding="utf-8"))
            entry = {
                "race_id": race_id,
                "version": cases_doc.get("version", "v1"),
                "checker_family": cases_doc["checker_family"],
                "lean_module": cases_doc["lean_module"],
                "lean_theorem": cases_doc["lean_theorem"],
                "alg_block": cases_doc["alg_block"],
                "alg_submode": cases_doc.get("alg_submode"),
                "scope_disclaimer": cases_doc.get("scope_disclaimer"),
                "cases": cases_doc["cases"],
            }
        base_raw = (d / "baseline.sbean").read_text(encoding="utf-8")
        ref_raw = (d / "reference.sbean").read_text(encoding="utf-8")
        inv_raw = (d / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
        base_low = sbean.lower_sbean_to_race_ir(base_raw)
        ref_low = sbean.lower_sbean_to_race_ir(ref_raw)
        ok_b, cost_b, err_b, _, _, _ = replay._build_open_race_snippet(entry, base_low.ir_dict["plan"])
        ok_r, cost_r, err_r, _, _, _ = replay._build_open_race_snippet(entry, ref_low.ir_dict["plan"])
        self.assertTrue(ok_b, f"{race_id} base: {err_b}")
        self.assertTrue(ok_r, f"{race_id} ref: {err_r}")
        if expect_strict_gain:
            self.assertLess(cost_r, cost_b, race_id)
        else:
            self.assertLessEqual(cost_r, cost_b, race_id)
        try:
            inv_low = sbean.lower_sbean_to_race_ir(inv_raw)
            ok_i, _, _, _, _, _ = replay._build_open_race_snippet(entry, inv_low.ir_dict["plan"])
            self.assertFalse(ok_i, f"{race_id} invalid_case1 must fail")
        except sbean.SBeanError:
            pass

    def test_family_1_permutation_cache_n01(self) -> None:
        from checkers.bean import sbean

        # N01 is now open under MemorySchedule (memsched); verify lowerer accepts it,
        # a still-demoted draft (G01: semantic_proxy_excluded) is rejected, and PermutationCacheChecker works.
        d_open = CHALLENGES / "N01" / "v1"
        self.assertTrue(validate_challenge_package(d_open)["valid"], "N01")
        low_n01 = sbean.lower_sbean_to_race_ir((d_open / "baseline.sbean").read_text(encoding="utf-8"))
        self.assertEqual(low_n01.header_race, "N01")
        d_draft = CHALLENGES / "G01" / "v1"
        self.assertTrue(validate_challenge_package(d_draft)["valid"], "G01")
        with self.assertRaises(sbean.SBeanError):
            sbean.lower_sbean_to_race_ir((d_draft / "baseline.sbean").read_text(encoding="utf-8"))
        chk = PermutationCacheChecker()
        pcase = PermutationCacheCase("N01", "N01-mini", 4, 2, 1, 2, ((0, 1), (2, 3), (0, 2), (1, 3)))
        self.assertTrue(chk.verify_case(pcase, [0, 1, 2, 3]).valid)
        self.assertFalse(chk.verify_case(pcase, [True, 1, 2, 3]).valid)
        self.assertFalse(chk.verify_case(pcase, [0, 0, 2, 3]).valid)

    def test_family_2_comparator_network_o01_and_o03(self) -> None:
        self._verify_open_sbean_pkg("O01", expect_strict_gain=True)
        self._verify_open_sbean_pkg("O03", expect_strict_gain=True)
        chk = ComparatorNetworkChecker()
        c_bad = ComparatorCase("O01", "O01-mini", width=3, top_k=2, max_comparators=8, mode="median")
        self.assertFalse(chk.verify_case(c_bad, {"wires": [[0, 1]]}).valid)

    def test_family_3_arithmetic_circuit_linear_and_n02_poly(self) -> None:
        chk = ArithmeticCircuitChecker()
        # Linear DAG + L1 overflow bound
        lcase = LinearDAGCase("M03", "M03-mini", num_inputs=4, max_ops=8, max_l1=4, weights=((1, 1, 1, 0), (1, 1, 0, -1)))
        good_dag = {
            "ops": [
                {"op": "add", "lhs": 0, "rhs": 1},
                {"op": "add", "lhs": 4, "rhs": 2},
                {"op": "sub", "lhs": 4, "rhs": 3},
            ],
            "out": [5, 6],
        }
        r = chk.verify_linear_dag(lcase, good_dag, claimed_cost=3)
        self.assertTrue(r.valid, r.error)
        self.assertEqual(r.details["max_register_l1"], 3)
        # Forward reference rejected
        bad_dag = {"ops": [{"op": "add", "lhs": 0, "rhs": 4}], "out": [4, 4]}
        self.assertFalse(chk.verify_linear_dag(lcase, bad_dag).valid)

        # N02 upgraded Wave B .sbean v2 package
        self._verify_open_sbean_pkg("N02", expect_strict_gain=True)

    def test_family_4_graph_dp_g02_and_edit_script(self) -> None:
        from checkers.bean import sbean

        chk = GraphDPChecker()
        # G02 is now open under TropicalCircuit (tropdag); verify lowerer accepts it,
        # a still-demoted draft (CL01: output_witness_only) is rejected, and GraphDPChecker remains intact.
        d_open = CHALLENGES / "G02" / "v1"
        self.assertTrue(validate_challenge_package(d_open)["valid"], "G02")
        low_g02 = sbean.lower_sbean_to_race_ir((d_open / "baseline.sbean").read_text(encoding="utf-8"))
        self.assertEqual(low_g02.header_race, "G02")
        d_draft = CHALLENGES / "CL01" / "v1"
        self.assertTrue(validate_challenge_package(d_draft)["valid"], "CL01")
        with self.assertRaises(sbean.SBeanError):
            sbean.lower_sbean_to_race_ir((d_draft / "baseline.sbean").read_text(encoding="utf-8"))

        # CL19 edit script check
        ecase = EditDistanceCase("CL19", "CL19-mini", src=(1, 2, 3), tgt=(1, 4, 3, 5), optimal_distance=2)
        er = chk.verify_edit_script(
            ecase,
            {"ops": [{"op": "match"}, {"op": "sub", "char": 4}, {"op": "match"}, {"op": "ins", "char": 5}]},
            claimed_cost=2,
        )
        self.assertTrue(er.valid, er.error)
        self.assertFalse(chk.verify_edit_script(ecase, {"ops": [{"op": "match"}]}).valid)

    def test_family_5_exact_tiling_schedule_explicit_tile_plan_scope(self) -> None:
        chk = ExactTilingScheduleChecker()
        for fid, counts, heights, cost_mult, bad_file in (
            ("M04", (50, 0, 18, 60), (16, 32, 64), 256 * 256, "bad_underpacked_expert.json"),
            ("A02", (4, 4), (1, 2, 4), 512 * 64 * 2, "bad_dropped_query_head.json"),
        ):
            d = CHALLENGES / fid / "v1"
            self.assertTrue(validate_challenge_package(d)["valid"], fid)
            gcase = GroupedPackingCase(fid, f"{fid}-1", heights, counts, cost_mult, "modelled_work")
            b = json.loads((d / "baseline.json").read_text(encoding="utf-8"))
            i = json.loads((d / "examples" / f"improved_{fid.lower()}_1.json").read_text(encoding="utf-8"))
            x = json.loads((d / "tests" / bad_file).read_text(encoding="utf-8"))
            rb = chk.verify_grouped_packing(gcase, b, claimed_cost=b["cost"])
            ri = chk.verify_grouped_packing(gcase, i, claimed_cost=i["cost"])
            rx = chk.verify_grouped_packing(gcase, x)
            self.assertTrue(rb.valid and ri.valid, fid)
            self.assertLess(ri.cost, rb.cost, fid)
            self.assertFalse(rx.valid, fid)
            # CRITICAL HONESTY INVARIANT: never advertise tile-plan proof as FP kernel correctness!
            self.assertEqual(ri.scope, "tile_plan_only")
            self.assertFalse(ri.proves_fp_kernel_correctness)
            self.assertGreater(len(ri.unproved_obligations), 0)

        # V07 is an open ExactTilingSchedule race (explicit scope_disclaimer enforced); K03 draft rejected by lowerer.
        from checkers.bean import sbean

        k03_dir = CHALLENGES / "K03" / "v1"
        self.assertTrue(validate_challenge_package(k03_dir)["valid"], "K03")
        with self.assertRaises(sbean.SBeanError):
            sbean.lower_sbean_to_race_ir((k03_dir / "baseline.sbean").read_text(encoding="utf-8"))
        self._verify_open_sbean_pkg("V07", expect_strict_gain=True)
        open_doc = json.loads((CHALLENGES / "open_races.json").read_text(encoding="utf-8"))
        v07_entry = next(r for r in open_doc["races"] if r["race_id"] == "V07")
        self.assertTrue(v07_entry.get("scope_disclaimer"))

        # 2D causal mask cover check
        mcase = MaskTileCase("A01", "A01-mini", rows=4, cols=4, max_tiles=8, mask_fn=lambda r, c: c <= r, cost_unit="slots")
        good_tiles = {"tiles": [
            {"row_start": 0, "row_end": 2, "col_start": 0, "col_end": 2},
            {"row_start": 2, "row_end": 4, "col_start": 0, "col_end": 4},
        ]}
        mr = chk.verify_mask_cover(mcase, good_tiles, claimed_cost=12)
        self.assertTrue(mr.valid)
        self.assertEqual(mr.scope, "tile_plan_only")
        self.assertFalse(mr.proves_fp_kernel_correctness)
        # Missing diagonal slot rejected
        bad_tiles = {"tiles": [{"row_start": 2, "row_end": 4, "col_start": 0, "col_end": 4}]}
        self.assertFalse(chk.verify_mask_cover(mcase, bad_tiles).valid)

    def test_lean_axiom_audit_all_107_theorems_clean(self) -> None:
        import re

        proc = subprocess.run(
            [sys.executable, str(REPO_ROOT / "checkers" / "lean" / "check_axioms.py")],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=f"{proc.stdout}\n{proc.stderr}")
        m = re.search(r"AXIOM CHECK PASSED: (\d+) theorems verified", proc.stdout)
        self.assertIsNotNone(m, msg=proc.stdout)
        assert m is not None
        self.assertGreaterEqual(int(m.group(1)), 107)


if __name__ == "__main__":
    unittest.main()
