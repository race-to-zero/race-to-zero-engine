# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools.difficulty_audit (pure Python stdlib)."""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.dynamic_mask_cover import (
    DynamicMaskCoverCase,
    MaskTileSpec,
    active_cells,
    check_dynamic_mask_cover,
)
from checkers.families.quantized_linear import simulate_quant_linear_dag
from tools import difficulty_audit as da

REQUIRED_CASE_KEYS = {
    "race_id",
    "case_id",
    "checker_family",
    "baseline_cost",
    "reference_cost",
    "effective_search_space_estimate",
    "symmetry_notes",
    "methods_run",
    "known_lower_bound",
    "optimality_gap",
    "time_to_first_improvement_evals",
    "improvement_curve",
    "saturation_classification",
    "methodology_note",
}

REQUIRED_METHOD_KEYS = {
    "method",
    "best_cost",
    "evals",
    "wall_seconds",
    "improved_over_reference",
    "exact_certificate_note",
}


class TestDifficultyAuditSchema(unittest.TestCase):
    def _assert_valid_report(self, report: dict) -> None:
        self.assertEqual(report["schema_version"], da.SCHEMA_VERSION)
        self.assertIn("optional_solvers_available", report)
        self.assertIn("cases", report)
        self.assertGreater(len(report["cases"]), 0)
        for case in report["cases"]:
            self.assertTrue(REQUIRED_CASE_KEYS.issubset(case.keys()))
            self.assertIn(case["known_lower_bound"]["kind"], da.LOWER_BOUND_KINDS)
            self.assertIn(case["saturation_classification"], da.SATURATION_CLASSIFICATIONS)
            self.assertIn("Lean", case["methodology_note"])
            self.assertIn("computational evidence", case["methodology_note"].lower())
            self.assertGreaterEqual(len(case["methods_run"]), 3)
            for m in case["methods_run"]:
                self.assertTrue(REQUIRED_METHOD_KEYS.issubset(m.keys()))
                self.assertIsInstance(m["evals"], int)
                self.assertIsInstance(m["improved_over_reference"], bool)
                if m["best_cost"] is not None:
                    self.assertEqual(
                        m["improved_over_reference"],
                        m["best_cost"] < case["reference_cost"],
                    )
            curve = case["improvement_curve"]
            if curve:
                for i in range(1, len(curve)):
                    self.assertGreaterEqual(curve[i][0], curve[i - 1][0])
                    self.assertLessEqual(curve[i][1], curve[i - 1][1])
            gap = case["optimality_gap"]
            lb = case["known_lower_bound"]
            if lb["value"] is not None and lb["kind"] != "unknown":
                self.assertIsNotNone(gap)
                self.assertEqual(gap["reference_minus_bound"], case["reference_cost"] - lb["value"])
                eff_best = case["best_cost_found"] if case["best_cost_found"] is not None else case["reference_cost"]
                self.assertEqual(gap["best_minus_bound"], eff_best - lb["value"])
                self.assertGreaterEqual(gap["best_minus_bound"], 0)
            else:
                self.assertIsNone(gap)

    def test_ml111_exact_dp_saturation(self) -> None:
        report = da.audit_race("ML111", seeds=2, budget=100)
        self._assert_valid_report(report)
        self.assertEqual(report["checker_family"], "GraphElimination")
        self.assertEqual(len(report["cases"]), 3)
        for c in report["cases"]:
            self.assertEqual(c["known_lower_bound"]["kind"], "exact_dp_computational")
            self.assertEqual(c["known_lower_bound"]["value"], c["reference_cost"])
            self.assertEqual(c["optimality_gap"]["reference_minus_bound"], 0)
            self.assertEqual(c["saturation_classification"], "saturated_exact_dp")

    def test_ml105_dynamic_mask_cover(self) -> None:
        report = da.audit_race("ML105", seeds=3, budget=500)
        self._assert_valid_report(report)
        self.assertEqual(report["checker_family"], "DynamicMaskCover")
        self.assertEqual(len(report["cases"]), 3)
        self.assertLess(report["wall_seconds"], 10.0)
        for c in report["cases"]:
            self.assertIsNotNone(c["best_cost_found"])
            self.assertLess(c["best_cost_found"], c["reference_cost"])
            self.assertTrue(c["best_solution_summary"]["verified_by_checker"])
            self.assertEqual(c["known_lower_bound"]["kind"], "structural_floor")
            self.assertLessEqual(c["known_lower_bound"]["value"], c["best_cost_found"])

    def test_ml108_quantized_linear(self) -> None:
        report = da.audit_race("ML108", seeds=3, budget=500)
        self._assert_valid_report(report)
        self.assertEqual(report["checker_family"], "QuantizedLinear")
        self.assertEqual(len(report["cases"]), 3)
        self.assertLess(report["wall_seconds"], 10.0)
        for c in report["cases"]:
            self.assertIsNotNone(c["best_cost_found"])
            self.assertLess(c["best_cost_found"], c["reference_cost"])
            self.assertEqual(c["known_lower_bound"]["kind"], "structural_floor")
            self.assertLessEqual(c["known_lower_bound"]["value"], c["best_cost_found"])


class TestGraphEliminationExactness(unittest.TestCase):
    def test_zero_cancellation_preserves_edge(self) -> None:
        # 0 -> 1 (+1), 0 -> 2 (+1), 1 -> 3 (+1), 2 -> 3 (-1), 3 -> 4 (+1)
        # Eliminating 1 and 2 creates (0, 3) with weight 1 + (-1) = 0, still retained!
        edges = [(0, 1, 1), (0, 2, 1), (1, 3, 1), (2, 3, -1), (3, 4, 1)]
        # Order [1, 2, 3]: 1*1 + 1*1 + 1*1 = 3 (would be 2 if zero edge were dropped).
        self.assertEqual(da.eval_jacobian_elim_exact(edges, [1, 2, 3]), 3)
        dp = da._jacobian_subset_dp(5, edges, [1, 2, 3])
        self.assertIsNotNone(dp)
        bf_min = min(da.eval_jacobian_elim_exact(edges, p) for p in itertools.permutations([1, 2, 3]))
        self.assertEqual(dp[0], bf_min)
        self.assertEqual(dp[0], 3)

    def test_ml111_1_dp_matches_bruteforce_all_720(self) -> None:
        doc, _ = da.load_race_package("ML111")
        spec = doc["cases"][0]["spec_data"]
        edges = [(int(e[0]), int(e[1]), int(e[2])) for e in spec["edges"]]
        inters = [int(v) for v in spec["intermediates"]]
        bf_min = min(da.eval_jacobian_elim_exact(edges, p) for p in itertools.permutations(inters))
        dp = da._jacobian_subset_dp(int(spec["num_nodes"]), edges, inters)
        self.assertIsNotNone(dp)
        self.assertEqual(dp[0], bf_min)
        self.assertEqual(da.eval_jacobian_elim_exact(edges, dp[1]), bf_min)

    def test_fill_in_dp_matches_bruteforce(self) -> None:
        # 5-vertex graph (C4 + chord tail)
        edges = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4)]
        bf_min = min(da.eval_fill_in_exact(5, edges, p) for p in itertools.permutations(range(5)))
        dp = da._fill_in_subset_dp(5, edges)
        self.assertIsNotNone(dp)
        self.assertEqual(dp[0], bf_min)
        self.assertEqual(da.eval_fill_in_exact(5, edges, dp[1]), bf_min)

    def test_sp01_fill_in_audit_runs(self) -> None:
        report = da.audit_race("SP01", seeds=2, budget=60)
        self.assertEqual(report["checker_family"], "GraphElimination")
        self.assertEqual(report["cases"][0]["mode"], "fill_in")
        self.assertEqual(report["cases"][0]["known_lower_bound"]["kind"], "exact_dp_computational")


class TestDynamicMaskCoverHelpers(unittest.TestCase):
    def test_cross_doc_partial_tile_floor_soundness(self) -> None:
        # Two tiny docs right next to each other: (0,0) in doc 0, (1,1) in doc 1.
        # A single 2x2 partial tile covers both: area 4 + bm 3 + partial 1 = 8.
        # Two 1x1 full tiles also cost (1+3)+(1+3)=8.
        case = DynamicMaskCoverCase(
            race_id="SYNTH",
            case_id="SYNTH-1",
            num_q=2,
            num_k=2,
            doc_ids_q=(0, 1),
            doc_ids_k=(0, 1),
            causal=True,
            window_radius=0,
            global_k=(),
            allowed_tiles=((1, 1), (2, 2)),
            build_cost_per_tile=2,
            meta_read_cost=1,
            partial_pred_overhead=1,
            max_tiles=16,
            max_cost=100,
        )
        act = active_cells(case)
        _, can_bridge = da._dmc_build_prefix_and_docs(case, act)
        self.assertTrue(can_bridge)
        floor, _ = da._dmc_structural_floor(case, act)
        # Verify legal cross-doc partial tile costs 8 >= floor.
        cross_tile = [MaskTileSpec(r0=0, c0=0, h=2, w=2, is_partial=True, residual=((0, 0), (1, 1)))]
        ok, cost, err, _ = check_dynamic_mask_cover(case, cross_tile)
        self.assertTrue(ok, msg=str(err))
        self.assertLessEqual(floor, cost)

    def test_cross_doc_partial_strictly_cheaper_than_floor_bug_guard(self) -> None:
        # Make build_cost huge so bridging 2 docs with ONE 2x2 partial (cost 4+10+1=15)
        # strictly beats two 1x1 full tiles (cost 11+11=22). Floor must stay <= 15.
        case = DynamicMaskCoverCase(
            race_id="SYNTH",
            case_id="SYNTH-2",
            num_q=2,
            num_k=2,
            doc_ids_q=(0, 1),
            doc_ids_k=(0, 1),
            causal=True,
            window_radius=0,
            global_k=(),
            allowed_tiles=((1, 1), (2, 2)),
            build_cost_per_tile=10,
            meta_read_cost=0,
            partial_pred_overhead=1,
            max_tiles=16,
            max_cost=100,
        )
        act = active_cells(case)
        floor, _ = da._dmc_structural_floor(case, act)
        self.assertLessEqual(floor, 15)


class TestQuantizedLinearHelpers(unittest.TestCase):
    def test_naf_exact_reconstruction(self) -> None:
        for max_shift in (4, 6):
            for val in range(-64, 65):
                terms = da._ql_naf_terms(val, max_shift)
                recon = sum(s * (1 << sh) for s, sh in terms)
                self.assertEqual(recon, val, f"NAF mismatch for val={val}, max_shift={max_shift}")
                for _, sh in terms:
                    self.assertTrue(0 <= sh <= max_shift)

    def test_ml108_synthesized_dags_verify(self) -> None:
        doc, _ = da.load_race_package("ML108")
        for cdata in doc["cases"]:
            case = da._ql_case_from_dict("ML108", cdata)
            res = da._ql_synthesize_dag(case, use_naf=True, use_row_diff=True, use_cse=True)
            self.assertIsNotNone(res)
            ops, out_refs = res
            ok, cost, _depth, err, _nodes, _det = simulate_quant_linear_dag(case, ops, out_refs)
            self.assertTrue(ok, msg=f"{case.case_id}: {err}")
            self.assertLess(cost, int(cdata["reference_cost"]))


class TestGenericAndCLI(unittest.TestCase):
    def test_lean_certified_lb_preserved(self) -> None:
        fake_case = {
            "case_id": "FAKE-1",
            "baseline_cost": 10,
            "reference_cost": 5,
            "lower_bound": 5,
            "lower_bound_status": "proven_optimal",
            "lower_bound_theorem": "RaceToZero.Fake.lb_5",
        }
        report = da.audit_case(
            "FAKE",
            "UnknownFamily",
            fake_case,
            {"contract_classification": "mathematical_subproblem"},
        )
        self.assertEqual(report["known_lower_bound"]["kind"], "lean_certified")
        self.assertEqual(report["known_lower_bound"]["value"], 5)
        self.assertEqual(report["optimality_gap"]["reference_minus_bound"], 0)
        self.assertEqual(report["saturation_classification"], "unknown")

    def test_tutorial_classified_trivial_educational(self) -> None:
        fake_case = {"case_id": "TUT-1", "baseline_cost": 10, "reference_cost": 5}
        report = da.audit_case(
            "TUT",
            "UnknownFamily",
            fake_case,
            {"contract_classification": "tutorial"},
        )
        self.assertEqual(report["saturation_classification"], "trivial_educational")

    def test_cli_writes_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "ml111.json"
            rc = da.main(["--race", "ML111", "--seeds", "2", "--budget", "60", "--out", str(out_path)])
            self.assertEqual(rc, 0)
            data = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(data["race_id"], "ML111")
            self.assertEqual(data["summary"]["total_cases"], 3)


if __name__ == "__main__":
    unittest.main()
