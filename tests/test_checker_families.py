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

    def test_family_1_permutation_cache_n01(self) -> None:
        d = CHALLENGES / "N01" / "v1"
        self.assertTrue(validate_challenge_package(d)["valid"])
        cases = json.loads((d / "cases.json").read_text(encoding="utf-8"))
        c0 = cases["cases"][0]
        pcase = PermutationCacheCase("N01", "N01-1", 16, c0["cache_capacity"], 1, 4, tuple(tuple(r) for r in c0["rows"]))
        base = json.loads((d / "baseline.json").read_text(encoding="utf-8"))
        imp = json.loads((d / "examples" / "improved_n01_1.json").read_text(encoding="utf-8"))
        bad = json.loads((d / "tests" / "bad_dup_row.json").read_text(encoding="utf-8"))

        chk = PermutationCacheChecker()
        rb = chk.verify_case(pcase, base["order"], claimed_cost=base["cost"])
        ri = chk.verify_case(pcase, imp["order"], claimed_cost=imp["cost"])
        rx = chk.verify_case(pcase, bad["order"])
        self.assertTrue(rb.valid and ri.valid)
        self.assertLess(ri.cost, rb.cost)
        self.assertFalse(rx.valid)
        # Bool-as-int rejected
        self.assertFalse(chk.verify_case(pcase, [True] + list(range(1, 16))).valid)

    def test_family_2_comparator_network_o01_and_o03(self) -> None:
        chk = ComparatorNetworkChecker()
        # O01 median
        d1 = CHALLENGES / "O01" / "v1"
        self.assertTrue(validate_challenge_package(d1)["valid"])
        c1 = ComparatorCase("O01", "O01-1", width=9, top_k=5, max_comparators=64, mode="median")
        b1 = json.loads((d1 / "baseline.json").read_text(encoding="utf-8"))
        i1 = json.loads((d1 / "examples" / "improved_o01_1.json").read_text(encoding="utf-8"))
        x1 = json.loads((d1 / "tests" / "bad_missing_wire.json").read_text(encoding="utf-8"))
        self.assertTrue(chk.verify_case(c1, b1, claimed_cost=b1["cost"]).valid)
        self.assertTrue(chk.verify_case(c1, i1, claimed_cost=i1["cost"]).valid)
        self.assertLess(i1["cost"], b1["cost"])
        self.assertFalse(chk.verify_case(c1, x1).valid)

        # O03 merge two sorted runs across all 3 cases
        d3 = CHALLENGES / "O03" / "v1"
        self.assertTrue(validate_challenge_package(d3)["valid"])
        b3 = json.loads((d3 / "baseline.json").read_text(encoding="utf-8"))
        i3 = json.loads((d3 / "examples" / "improved_batcher_merge.json").read_text(encoding="utf-8"))
        for cid, a, b in (("O03-1", 8, 8), ("O03-2", 16, 12), ("O03-3", 32, 24)):
            cc = ComparatorCase("O03", cid, width=a + b, top_k=a + b, max_comparators=4096, mode="merge", left_len=a, right_len=b)
            rb = chk.verify_case(cc, b3["cases"][cid], claimed_cost=b3["cases"][cid]["cost"])
            ri = chk.verify_case(cc, i3["cases"][cid], claimed_cost=i3["cases"][cid]["cost"])
            self.assertTrue(rb.valid and ri.valid)
            self.assertLess(ri.cost, rb.cost)
        x3 = json.loads((d3 / "tests" / "bad_truncated_merge.json").read_text(encoding="utf-8"))
        self.assertFalse(chk.verify_case(ComparatorCase("O03", "O03-1", 16, 16, 256, mode="merge", left_len=8, right_len=8), x3).valid)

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

        # N02 batched polynomial evaluation
        d = CHALLENGES / "N02" / "v1"
        self.assertTrue(validate_challenge_package(d)["valid"])
        c0 = json.loads((d / "cases.json").read_text(encoding="utf-8"))["cases"][0]
        pcase = PolyEvalCase("N02", "N02-1", degree=7, max_muls=32, max_adds=c0["max_adds"], polynomials=tuple(tuple(p) for p in c0["polynomials"]))
        b = json.loads((d / "baseline.json").read_text(encoding="utf-8"))
        i = json.loads((d / "examples" / "improved_n02_1.json").read_text(encoding="utf-8"))
        x = json.loads((d / "tests" / "bad_wrong_coeff.json").read_text(encoding="utf-8"))
        rb = chk.verify_poly_dag(pcase, b, claimed_cost=b["cost"])
        ri = chk.verify_poly_dag(pcase, i, claimed_cost=i["cost"])
        self.assertTrue(rb.valid and ri.valid)
        self.assertLess(ri.cost, rb.cost)
        self.assertFalse(chk.verify_poly_dag(pcase, x).valid)

    def test_family_4_graph_dp_g02_and_edit_script(self) -> None:
        chk = GraphDPChecker()
        d = CHALLENGES / "G02" / "v1"
        self.assertTrue(validate_challenge_package(d)["valid"])
        c0 = json.loads((d / "cases.json").read_text(encoding="utf-8"))["cases"][0]
        scase = ShortestPathCase(
            "G02", "G02-1", num_vertices=c0["pilot_graph_vertices"], source=c0["source"],
            edges=tuple(tuple(e) for e in c0["edges"]),
            cache_capacity=c0["cache_capacity"], block_size=c0["block_size"],
        )
        b = json.loads((d / "baseline.json").read_text(encoding="utf-8"))
        i = json.loads((d / "examples" / "improved_g02_1.json").read_text(encoding="utf-8"))
        x = json.loads((d / "tests" / "bad_incomplete_relax.json").read_text(encoding="utf-8"))
        rb = chk.verify_shortest_path_schedule(scase, b, claimed_cost=b["cost"])
        ri = chk.verify_shortest_path_schedule(scase, i, claimed_cost=i["cost"])
        self.assertTrue(rb.valid and ri.valid)
        self.assertLess(ri.cost, rb.cost)
        self.assertFalse(chk.verify_shortest_path_schedule(scase, x).valid)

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
            ("K03", (96, 0, 80, 80), (16, 32, 64), 4, "bad_empty_cluster_dropped.json"),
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
