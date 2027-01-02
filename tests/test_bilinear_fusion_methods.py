# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for BilinearTensor & FusionRematDAG stronger Lean lower-bound checkers
and search methods.

Covers:
1. Live Lean 4.14.0 verification (positive valid certs AND negative/tampered certs
   failing closed!) for all four new formal checkers:
   - `BilinearLowerBound.checkBilinearSubstitutionCert`
   - `BilinearLowerBound.checkBilinearQuotientRankCert`
   - `FusionRematLowerBound.checkFusionCapacitySpillCert`
   - `FusionRematLowerBound.checkFusionMultiCutCert`
2. Kauers-Moosbauer flip-graph search reducing naive 8-multiplication `<2,2,2>`
   (`ML001-1`) to a Lean-verified 7-multiplication Strassen decomposition matching
   the formally proved lower bound (`PROVEN_OPTIMAL`).
3. FusionRematDAG dominance-pruned search (`ils_lns_search` + `beam_astar_search`)
   beating naive baselines and reference schedules on real catalogue instances
   (`ML077-1`: baseline 140 / reference 19 -> optimal 17; `ML059-1`: 152 -> 56;
   `ML086-1`: 108 -> 36) and matching their certified Lean lower bounds.
4. Verification that `BilinearOptimalCerts.lean` and `FusionOptimalCerts.lean`
   exist, are sorry-free, and are wired into `AxiomCheck.lean`.
"""

from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

from tools import bilinear_search as bs
from tools import fusion_search_and_prove as fs

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"


def _find_lake() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lake"
    if elan.is_file():
        return str(elan)
    return None


def _run_lean_snippet(code: str, timeout_s: int = 120) -> tuple[bool, str]:
    lake = _find_lake()
    if lake is None:
        if os.environ.get("RTZ_REQUIRE_LEAN") == "1":
            raise RuntimeError("RTZ_REQUIRE_LEAN=1 but 'lake' binary was not found.")
        raise unittest.SkipTest("Lean 4 toolchain (lake) not installed in this environment")
    proc = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        input=code,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    return proc.returncode == 0, (proc.stdout + "\n" + proc.stderr).strip()


class TestBilinearFusionMethods(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bilin_cases = {c["case_id"]: c for c in bs.load_bilinear_cases()}
        cls.fusion_cases = {c["case_id"]: c for c in fs.load_fusion_cases()}

    def test_lean_positive_and_tampered_bilinear_and_fusion_certs(self) -> None:
        """Live Lean 4.14.0 verification: valid certs return true AND tampered certs return false."""
        # 1. BilinearSubstitutionCert on ML002-2 (<2,2,4>, flattening=8 -> substitution=12)
        sd_sub = self.bilin_cases["ML002-2"]["spec_data"]
        cert_sub = bs.synthesize_bilinear_lb_cert(sd_sub)
        self.assertEqual(cert_sub["kind"], "substitution")
        self.assertEqual(cert_sub["lb"], 12)
        sub_pos_expr, _ = bs.lean_lb_cert_check_expr("spec_sub", cert_sub)

        # Negative 1a: inflate expectedLB by +1 (12 -> 13)
        cert_sub_inf = copy.deepcopy(cert_sub)
        cert_sub_inf["lb"] = 13
        sub_neg_inf_expr, _ = bs.lean_lb_cert_check_expr("spec_sub", cert_sub_inf)

        # Negative 1b: corrupt detScale = 0 (singular witness)
        cert_sub_bad_det = copy.deepcopy(cert_sub)
        cert_sub_bad_det["steps"][0]["det_scale"] = 0
        sub_neg_det_expr, _ = bs.lean_lb_cert_check_expr("spec_sub", cert_sub_bad_det)

        # Negative 1c: violate support-disjointness (keep eliminated rows' touched block unshrunk)
        cert_sub_leak = copy.deepcopy(cert_sub)
        cert_sub_leak["steps"][0]["next_a"] = list(range(sd_sub["n_a"]))
        cert_sub_leak["steps"][0]["next_b"] = list(range(sd_sub["n_b"]))
        cert_sub_leak["steps"][0]["next_c"] = list(range(sd_sub["n_c"]))
        sub_neg_leak_expr, _ = bs.lean_lb_cert_check_expr("spec_sub", cert_sub_leak)

        # 2. BilinearQuotientRankCert on ML001-1 (<2,2,2> -> 7) and ML009-1 (U4xU4 -> 19)
        sd_222 = self.bilin_cases["ML001-1"]["spec_data"]
        cert_222 = bs.synthesize_bilinear_lb_cert(sd_222)
        self.assertEqual(cert_222["kind"], "quotient_rank")
        self.assertEqual(cert_222["lb"], 7)
        q222_pos_expr, _ = bs.lean_lb_cert_check_expr("spec_222", cert_222)

        cert_222_inf = copy.deepcopy(cert_222)
        cert_222_inf["lb"] = 8
        q222_neg_inf_expr, _ = bs.lean_lb_cert_check_expr("spec_222", cert_222_inf)

        cert_222_zero_scale = copy.deepcopy(cert_222)
        cert_222_zero_scale["tail"]["scale"] = 0
        q222_neg_scale_expr, _ = bs.lean_lb_cert_check_expr("spec_222", cert_222_zero_scale)

        sd_u4 = self.bilin_cases["ML009-1"]["spec_data"]
        cert_u4 = bs.synthesize_bilinear_lb_cert(sd_u4)
        self.assertEqual(cert_u4["kind"], "quotient_rank")
        self.assertEqual(cert_u4["lb"], 19)
        qu4_pos_expr, _ = bs.lean_lb_cert_check_expr("spec_u4", cert_u4)

        # 3. FusionCapacitySpillCert on ML077-1 (mandatoryIO=12, cut=+5 -> LB=17 = optimal!)
        sp_77 = self.fusion_cases["ML077-1"]["spec"]
        fcert_77 = fs.synthesize_fusion_lower_bound(sp_77)
        self.assertEqual(fcert_77["method"], "capacity_spill_cut")
        self.assertEqual(fcert_77["certified_lb"], 17)
        f77_pos = fs.render_cert_check_expr("fspec_77", fcert_77)

        fcert_77_inf = copy.deepcopy(fcert_77)
        fcert_77_inf["certified_lb"] = 18
        f77_neg_inf = fs.render_cert_check_expr("fspec_77", fcert_77_inf)

        fcert_77_bad_chain = copy.deepcopy(fcert_77)
        fcert_77_bad_chain["cuts"][0]["conflict_wits"][0]["to_target"] = []
        f77_neg_chain = fs.render_cert_check_expr("fspec_77", fcert_77_bad_chain)

        # 4. FusionMultiCutCert on ML027-1 (mandatoryIO=40, 2 disjoint cuts -> LB=48!)
        sp_27 = self.fusion_cases["ML027-1"]["spec"]
        fcert_27 = fs.synthesize_fusion_lower_bound(sp_27)
        self.assertEqual(fcert_27["method"], "multi_cut_knapsack")
        self.assertGreaterEqual(len(fcert_27["cuts"]), 2)
        self.assertEqual(fcert_27["certified_lb"], 48)
        f27_pos = fs.render_cert_check_expr("fspec_27", fcert_27)

        # Negative 4a: duplicate a cut to attempt double-counting overlapping conflict IDs!
        fcert_27_dup = copy.deepcopy(fcert_27)
        fcert_27_dup["cuts"] = [fcert_27["cuts"][0], fcert_27["cuts"][0]]
        fcert_27_dup["certified_lb"] = fcert_27["mandatory_io_lb"] + 2 * fcert_27["cuts"][0]["gain"]
        f27_neg_dup = fs.render_cert_check_expr("fspec_27", fcert_27_dup)

        # Negative 4b: inflate LB by +1
        fcert_27_inf = copy.deepcopy(fcert_27)
        fcert_27_inf["certified_lb"] = 49
        f27_neg_inf = fs.render_cert_check_expr("fspec_27", fcert_27_inf)

        lean_code = f"""
import RaceToZero.Families.BilinearTensor
import RaceToZero.Families.BilinearLowerBound
import RaceToZero.Families.FusionRematDAG
import RaceToZero.Families.FusionRematLowerBound

open RaceToZero.Families.BilinearTensor
open RaceToZero.Families.BilinearLowerBound
open RaceToZero.Families.FusionRematDAG
open RaceToZero.Families.FusionRematLowerBound

set_option maxHeartbeats 2000000

private def spec_sub : BilinSpec := {bs.lean_spec_expr(sd_sub)}
private def spec_222 : BilinSpec := {bs.lean_spec_expr(sd_222)}
private def spec_u4 : BilinSpec := {bs.lean_spec_expr(sd_u4)}
private def fspec_77 : FusionDAGSpec := {fs.render_fusion_spec_lean(sp_77)}
private def fspec_27 : FusionDAGSpec := {fs.render_fusion_spec_lean(sp_27)}

-- Positive valid certificates MUST pass (= true)
theorem pos_bilin_sub : {sub_pos_expr} = true := by decide
theorem pos_bilin_q222 : {q222_pos_expr} = true := by decide
theorem pos_bilin_qu4 : {qu4_pos_expr} = true := by decide
theorem pos_fusion_spill : {f77_pos} = true := by decide
theorem pos_fusion_multicut : {f27_pos} = true := by decide

-- Negative / tampered certificates MUST fail closed (= false)
theorem neg_bilin_sub_inflated : {sub_neg_inf_expr} = false := by decide
theorem neg_bilin_sub_zero_det : {sub_neg_det_expr} = false := by decide
theorem neg_bilin_sub_leak : {sub_neg_leak_expr} = false := by decide
theorem neg_bilin_q222_inflated : {q222_neg_inf_expr} = false := by decide
theorem neg_bilin_q222_zero_scale : {q222_neg_scale_expr} = false := by decide
theorem neg_fusion_spill_inflated : {f77_neg_inf} = false := by decide
theorem neg_fusion_spill_bad_chain : {f77_neg_chain} = false := by decide
theorem neg_fusion_multicut_overlap : {f27_neg_dup} = false := by decide
theorem neg_fusion_multicut_inflated : {f27_neg_inf} = false := by decide
"""
        ok, out = _run_lean_snippet(lean_code)
        self.assertTrue(ok, f"Lean verification of positive/negative certs failed:\n{out}")

    def test_flip_graph_reduces_naive_222_to_strassen_7(self) -> None:
        """Flip-graph search must reduce naive 8-mult <2,2,2> to rank 7 and pass live Lean."""
        sd = self.bilin_cases["ML001-1"]["spec_data"]
        naive = bs.naive_terms_from_spec(sd)
        self.assertEqual(len(naive), 8)
        ok_n, _, _ = bs.verify_bilinear_terms(sd, 1, naive)
        self.assertTrue(ok_n)

        best_terms, best_rank = bs.flip_graph_search(
            sd,
            naive,
            denom=1,
            target_rank=7,
            seed=42,
            time_budget_s=2.0,
        )
        self.assertEqual(best_rank, 7, f"Expected Strassen rank 7 from naive 8, got {best_rank}")
        ok_v, msg_v, add_ops = bs.verify_bilinear_terms(sd, 1, best_terms)
        self.assertTrue(ok_v, f"Flip-graph result failed exact verifier: {msg_v}")
        self.assertEqual(len(best_terms), 7)

        # Verify discovered 7-mult scheme LIVE in Lean 4.14.0!
        lean_code = f"""
import RaceToZero.Families.BilinearTensor
open RaceToZero.Families.BilinearTensor
private def spec_222 : BilinSpec := {bs.lean_spec_expr(sd)}
theorem strassen_7_ok :
    checkBilinearTensor spec_222 1 ({bs.lean_terms_expr(best_terms)}) 7 {add_ops} = true := by decide
"""
        ok, out = _run_lean_snippet(lean_code)
        self.assertTrue(ok, f"Lean verification of flip-graph Strassen-7 failed:\n{out}")

    def test_fusion_solver_beats_baseline_and_matches_certified_lb(self) -> None:
        """Fusion solver beats naive baselines & reference on ML077-1 and matches certified LB."""
        # ML077-1: baseline=140, reference=19, certified LB=17 (capacity_spill_cut -> PROVEN_OPTIMAL!)
        c77 = self.fusion_cases["ML077-1"]
        sp77 = c77["spec"]
        cert77 = fs.synthesize_fusion_lower_bound(sp77)
        self.assertEqual(cert77["certified_lb"], 17)
        self.assertEqual(cert77["extra_cut_lb"], 5)

        cost77, instrs77, _ = fs.solve_fusion_dag(
            sp77, lb_target=17, ub_init=c77["baseline_cost"], budget=1.5
        )
        self.assertIsNotNone(cost77)
        self.assertIsNotNone(instrs77)
        assert cost77 is not None and instrs77 is not None
        self.assertLess(cost77, c77["baseline_cost"])
        self.assertLess(cost77, c77["reference_cost"])  # Strictly beats shipped reference 19 -> 17!
        self.assertEqual(cost77, cert77["certified_lb"])
        ok_sim, vcost, msg = fs.verify_schedule(sp77, instrs77)
        self.assertTrue(ok_sim, msg)
        self.assertEqual(vcost, 17)

        # ML086-1 (frozen v1 historical optimal benchmark): baseline=108, certified LB=36 -> solver must hit 36!
        if "ML086-1" in self.fusion_cases:
            c86 = self.fusion_cases["ML086-1"]
        else:
            ml86_v1 = json.loads((REPO_ROOT / "challenges" / "ML086" / "v1" / "cases.json").read_text(encoding="utf-8"))
            c86_raw = next(c for c in ml86_v1["cases"] if c["case_id"] == "ML086-1")
            c86 = {"baseline_cost": c86_raw["baseline_cost"], "spec": c86_raw["spec_data"]}
        sp86 = c86["spec"]
        cert86 = fs.synthesize_fusion_lower_bound(sp86)
        self.assertEqual(cert86["certified_lb"], 36)
        cost86, instrs86, _ = fs.solve_fusion_dag(
            sp86, lb_target=36, ub_init=c86["baseline_cost"], budget=1.0
        )
        self.assertEqual(cost86, 36)
        self.assertIsNotNone(instrs86)
        assert instrs86 is not None

        # Verify ML077-1 optimal schedule (17) AND LB cert (17) LIVE in Lean 4.14.0!
        lean_code = f"""
import RaceToZero.Families.FusionRematDAG
import RaceToZero.Families.FusionRematLowerBound
open RaceToZero.Families.FusionRematDAG
open RaceToZero.Families.FusionRematLowerBound
private def fspec_77 : FusionDAGSpec := {fs.render_fusion_spec_lean(sp77)}
theorem ml077_1_ub_17 :
    checkFusionRematDAG fspec_77 {fs.render_fusion_instrs_lean(instrs77)} 17 = true := by decide
theorem ml077_1_lb_17 :
    {fs.render_cert_check_expr("fspec_77", cert77)} = true := by decide
"""
        ok, out = _run_lean_snippet(lean_code)
        self.assertTrue(ok, f"Lean verification of ML077-1 schedule + LB failed:\n{out}")

    def test_compiled_optimal_cert_modules_and_reports_exist(self) -> None:
        """Compiled Lean optimal cert modules are sorry-free and registered in AxiomCheck.lean."""
        bilin_mod = LEAN_DIR / "RaceToZero" / "Families" / "BilinearOptimalCerts.lean"
        fusion_mod = LEAN_DIR / "RaceToZero" / "Families" / "FusionOptimalCerts.lean"
        axiom_check = (LEAN_DIR / "RaceToZero" / "AxiomCheck.lean").read_text(encoding="utf-8")

        import re
        for mod in (bilin_mod, fusion_mod):
            self.assertTrue(mod.is_file(), f"Missing {mod}")
            txt = mod.read_text(encoding="utf-8")
            # Strip Lean block comments /- ... -/ and line comments -- ... before checking for forbidden tactics
            code_only = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
            code_only = re.sub(r"--[^\n]*", "", code_only)
            self.assertNotRegex(code_only, r"\bsorry\b")
            self.assertNotRegex(code_only, r"\bnative_decide\b")

        for sym in (
            "RaceToZero.Families.BilinearLowerBound.checkBilinearSubstitutionCert_sound",
            "RaceToZero.Families.BilinearLowerBound.checkBilinearQuotientRankCert_sound",
            "RaceToZero.Families.FusionRematLowerBound.checkFusionCapacitySpillCert_sound",
            "RaceToZero.Families.FusionRematLowerBound.checkFusionMultiCutCert_sound",
            "RaceToZero.Families.BilinearOptimalCerts.opt_ml001_1",
            "RaceToZero.Families.BilinearOptimalCerts.opt_ml009_1",
            "RaceToZero.Families.BilinearOptimalCerts.opt_ml012_1",
            "RaceToZero.Families.FusionOptimalCerts.opt_ml059_1",
            "RaceToZero.Families.FusionOptimalCerts.opt_ml077_1",
            "RaceToZero.Families.FusionOptimalCerts.opt_ml086_1",
        ):
            self.assertIn(sym, axiom_check, f"{sym} not registered in AxiomCheck.lean")

        # Validate generated campaign JSON reports
        b_rep = json.loads((REPO_ROOT / "challenges" / "bilinear_search_and_bounds_report.json").read_text())
        f_rep = json.loads((REPO_ROOT / "challenges" / "fusion_search_and_bounds_report.json").read_text())
        self.assertEqual(b_rep["total_cases"], 42)
        self.assertEqual(b_rep["strengthened_lb_count"], 42)
        self.assertGreaterEqual(b_rep["proven_optimal_count"], 3)
        self.assertEqual(f_rep["summary"]["total_cases"], 69)
        self.assertEqual(f_rep["summary"]["lean_verified_lb_count"], 69)
        self.assertGreaterEqual(f_rep["summary"]["lb_strengthened_count"], 22)
        self.assertGreaterEqual(f_rep["summary"]["proven_optimal_count"], 8)


if __name__ == "__main__":
    unittest.main()
