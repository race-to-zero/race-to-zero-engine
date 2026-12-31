# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for Generation IV Wave 1 Workstream B: Exact FP4 E2M1 Low-Precision Arithmetic."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import re
import unittest

from checkers.exact_lowprec import (
    FP4_CARDINALITY,
    FP4_SCALED2,
    LowPrecDecomp,
    build_int4_x_int4_baseline,
    build_int4_x_int4_reference,
    build_int4_x_int8_baseline,
    build_int4_x_int8_reference,
    build_int8_x_int8_baseline,
    build_int8_x_int8_reference,
    build_ternary_x_int8_reference,
    check_ternary_int8_2prod_impossible,
    pigeonhole_min_products,
    verify_gemm_lift,
    verify_lowprec_decomp,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "checkers" / "lean" / "RaceToZero" / "Families" / "ExactLowPrecArith.lean"


class TestExactLowPrecFamilies(unittest.TestCase):
    def test_fp4_scaled2_cardinality_and_symmetry(self) -> None:
        self.assertEqual(FP4_CARDINALITY, 15)
        self.assertEqual(len(set(FP4_SCALED2)), 15)
        self.assertIn(0, FP4_SCALED2)
        for v in FP4_SCALED2:
            self.assertIn(-v, FP4_SCALED2)
        # Non-FP4 integers like 5, 7, 9, 10, 11 must be excluded
        for bad in (5, -5, 7, -7, 9, -9, 10, -10, 11, -11, 14, -14):
            self.assertNotIn(bad, FP4_SCALED2)

    def test_int4_x_int4_baseline_and_3prod_reference(self) -> None:
        base = build_int4_x_int4_baseline()
        ref = build_int4_x_int4_reference()
        r_base = verify_lowprec_decomp(base, required_dom_a=(-8, 7), required_dom_b=(-8, 7))
        r_ref = verify_lowprec_decomp(ref, required_dom_a=(-8, 7), required_dom_b=(-8, 7))
        self.assertTrue(r_base.valid, r_base.errors)
        self.assertTrue(r_ref.valid, r_ref.errors)
        self.assertEqual(r_base.fp4_product_count, 4)
        self.assertEqual(r_ref.fp4_product_count, 3)
        self.assertEqual(r_ref.pairs_checked, 16 * 16)
        self.assertTrue(r_ref.asymmetric_endpoints_verified["dom_a_lo"])
        self.assertTrue(r_ref.asymmetric_endpoints_verified["dom_b_lo"])
        self.assertLess(r_ref.total_charged_ops, r_base.total_charged_ops)
        # Rank-enhanced lower bound confirms 3 is optimal over pure FP4 E2M1
        lb = pigeonhole_min_products((-8, 7), (-8, 7))
        self.assertEqual(lb["rank_enhanced_lb"], 3)

    def test_int4_x_int8_baseline_and_5prod_reference(self) -> None:
        base = build_int4_x_int8_baseline()
        ref = build_int4_x_int8_reference()
        r_base = verify_lowprec_decomp(base, required_dom_a=(-8, 7), required_dom_b=(-128, 127))
        r_ref = verify_lowprec_decomp(ref, required_dom_a=(-8, 7), required_dom_b=(-128, 127))
        self.assertTrue(r_base.valid, r_base.errors)
        self.assertTrue(r_ref.valid, r_ref.errors)
        self.assertEqual(r_base.fp4_product_count, 6)
        self.assertEqual(r_ref.fp4_product_count, 5)
        self.assertEqual(r_ref.pairs_checked, 16 * 256)
        self.assertTrue(r_ref.asymmetric_endpoints_verified["dom_a_lo"])
        self.assertTrue(r_ref.asymmetric_endpoints_verified["dom_b_lo"])
        # Explicitly verify cost breakdown reports overhead honestly
        self.assertEqual(r_ref.cost_breakdown["fp4_products"], 5)
        self.assertGreater(r_ref.total_charged_ops, r_ref.fp4_product_count)
        self.assertEqual(r_ref.cost_breakdown["slice_storage_bits_per_pair"], 40)

    def test_int8_x_int8_baseline_and_6prod_references(self) -> None:
        base = build_int8_x_int8_baseline(symmetric=False)
        ref_asym = build_int8_x_int8_reference(symmetric=False, radix=(1, 29, 37))
        ref_sym = build_int8_x_int8_reference(symmetric=True, radix=(1, 29, 37))
        ref_alt = build_int8_x_int8_reference(symmetric=False, radix=(1, 7, 56))

        r_base = verify_lowprec_decomp(base, required_dom_a=(-128, 127), required_dom_b=(-128, 127))
        r_asym = verify_lowprec_decomp(ref_asym, required_dom_a=(-128, 127), required_dom_b=(-128, 127))
        r_sym = verify_lowprec_decomp(ref_sym, required_dom_a=(-127, 127), required_dom_b=(-127, 127))
        r_alt = verify_lowprec_decomp(ref_alt, required_dom_a=(-128, 127), required_dom_b=(-128, 127))

        for res in (r_base, r_asym, r_sym, r_alt):
            self.assertTrue(res.valid, res.errors)

        self.assertEqual(r_base.fp4_product_count, 9)
        self.assertEqual(r_asym.fp4_product_count, 6)
        self.assertEqual(r_sym.fp4_product_count, 6)
        self.assertEqual(r_alt.fp4_product_count, 6)
        self.assertEqual(r_asym.pairs_checked, 256 * 256)
        self.assertEqual(r_sym.pairs_checked, 255 * 255)
        self.assertEqual(r_alt.pairs_checked, 256 * 256)
        # Asymmetric -128 * -128 * 4 = 65536 requires 18-bit signed acc vs 17-bit for symmetric
        self.assertEqual(r_sym.min_signed_acc_bits_needed, 17)
        self.assertEqual(r_asym.min_signed_acc_bits_needed, 18)
        self.assertTrue(r_asym.asymmetric_endpoints_verified["dom_a_lo"])
        self.assertTrue(r_asym.asymmetric_endpoints_verified["dom_b_lo"])
        # Recon shift-add overhead is honestly charged on non-power-of-2 Karatsuba weights
        self.assertGreater(r_asym.total_charged_ops, r_base.total_charged_ops)

    def test_ternary_x_int8_3prod_and_2prod_impossibility(self) -> None:
        imp_asym = check_ternary_int8_2prod_impossible(symmetric=False)
        imp_sym = check_ternary_int8_2prod_impossible(symmetric=True)
        self.assertTrue(imp_asym["impossible_in_2_products"])
        self.assertTrue(imp_sym["impossible_in_2_products"])
        self.assertEqual(imp_asym["max_2slice_pairs"], 225)
        self.assertEqual(imp_asym["domain_b_size"], 256)
        self.assertEqual(imp_sym["domain_b_size"], 255)

        ref_asym = build_ternary_x_int8_reference(symmetric=False)
        ref_sym = build_ternary_x_int8_reference(symmetric=True)
        r_asym = verify_lowprec_decomp(ref_asym, required_dom_a=(-1, 1), required_dom_b=(-128, 127))
        r_sym = verify_lowprec_decomp(ref_sym, required_dom_a=(-1, 1), required_dom_b=(-127, 127))
        self.assertTrue(r_asym.valid, r_asym.errors)
        self.assertTrue(r_sym.valid, r_sym.errors)
        self.assertEqual(r_asym.fp4_product_count, 3)
        self.assertEqual(r_sym.fp4_product_count, 3)
        self.assertEqual(r_asym.pairs_checked, 3 * 256)
        self.assertEqual(r_sym.pairs_checked, 3 * 255)
        self.assertEqual(r_asym.min_signed_acc_bits_needed, 11)
        self.assertEqual(r_sym.min_signed_acc_bits_needed, 10)


class TestExactLowPrecNegativeRejections(unittest.TestCase):
    def test_reject_accumulator_overflow(self) -> None:
        ref = build_int4_x_int4_reference()
        tight = replace(ref, acc_bits=9)  # max signed 9-bit = 255 < 256 at (-8, -8)
        res = verify_lowprec_decomp(tight)
        self.assertFalse(res.valid)
        self.assertTrue(any("overflow" in e for e in res.errors), res.errors)

        ref8 = build_int8_x_int8_reference(symmetric=False)
        tight8 = replace(ref8, acc_bits=17)  # max signed 17-bit = 65535 < 65536 at (-128, -128)
        res8 = verify_lowprec_decomp(tight8)
        self.assertFalse(res8.valid)
        self.assertTrue(any("overflow" in e for e in res8.errors), res8.errors)

    def test_reject_non_fp4_mantissa(self) -> None:
        # 5, 10, 14 are NOT in FP4_SCALED2
        bad = LowPrecDecomp(
            name="bad_non_fp4_mantissa",
            dom_a=(-1, 1),
            dom_b=(-1, 1),
            num_products=1,
            enc_a={-1: (-10,), 0: (0,), 1: (10,)},  # 10 = 5.0 * 2, not in FP4 E2M1
            enc_b={-1: (-2,), 0: (0,), 1: (2,)},
            scales=(1,),
            recon_den=20,
            acc_bits=8,
        )
        res = verify_lowprec_decomp(bad)
        self.assertFalse(res.valid)
        self.assertTrue(any("not in FP4_SCALED2" in e for e in res.errors), res.errors)

    def test_reject_partial_domain_cheating(self) -> None:
        ref = build_int4_x_int4_reference()
        # Case 1: shrink declared domain to exclude -8
        shrunk = replace(ref, dom_a=(-7, 7))
        res_shrunk = verify_lowprec_decomp(shrunk, required_dom_a=(-8, 7), required_dom_b=(-8, 7))
        self.assertFalse(res_shrunk.valid)
        self.assertTrue(any("partial-domain" in e for e in res_shrunk.errors), res_shrunk.errors)

        # Case 2: drop -8 from encoding map while still declaring [-8, 7]
        missing_enc = {k: v for k, v in ref.enc_a.items() if k != -8}
        dropped = replace(ref, enc_a=missing_enc)
        res_dropped = verify_lowprec_decomp(dropped)
        self.assertFalse(res_dropped.valid)
        self.assertTrue(any("missing enc_a entry for a=-8" in e for e in res_dropped.errors), res_dropped.errors)

    def test_reject_reconstruction_mismatch(self) -> None:
        ref = build_int4_x_int4_reference()
        bad_scales = (2, -1, 1)  # corrupted last weight
        res = verify_lowprec_decomp(replace(ref, scales=bad_scales))
        self.assertFalse(res.valid)
        self.assertTrue(any("reconstruction mismatch" in e for e in res.errors), res.errors)

    def test_reject_boolean_slice_value(self) -> None:
        ref = build_int4_x_int4_reference()
        bad_enc = dict(ref.enc_a)
        bad_enc[0] = (False, False, False)  # type: ignore[assignment]
        res = verify_lowprec_decomp(replace(ref, enc_a=bad_enc))
        self.assertFalse(res.valid)
        self.assertTrue(any("not in FP4_SCALED2" in e for e in res.errors), res.errors)


class TestExactLowPrecGemmLiftAndLeanParity(unittest.TestCase):
    def test_gemm_lift_all_four_families(self) -> None:
        cases = [
            (
                build_int4_x_int4_reference(),
                [[-8, -5, 7, 0], [3, -7, 5, 6]],
                [[-8, 7], [5, -6], [-1, 4], [0, -8]],
            ),
            (
                build_int4_x_int8_reference(),
                [[-8, 7, -5, 3], [0, -7, 6, 1]],
                [[-128, 127], [117, -117], [0, -1], [63, -64]],
            ),
            (
                build_int8_x_int8_reference(symmetric=False),
                [[-128, -117, 127], [117, 0, -1]],
                [[-128, 127], [65, -65], [-101, 101]],
            ),
            (
                build_ternary_x_int8_reference(symmetric=False),
                [[-1, 0, 1, -1], [1, 1, -1, 0]],
                [[-128, 127], [117, -117], [-65, 64], [0, -1]],
            ),
        ]
        for decomp, mat_a, mat_b in cases:
            out = verify_gemm_lift(decomp, mat_a, mat_b)
            self.assertTrue(out["exact_match"], decomp.name)
            self.assertEqual(out["num_slice_gemms"], decomp.num_products)

    def test_lean_file_purity_and_fp4_constant_parity(self) -> None:
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        text = LEAN_FILE.read_text(encoding="utf-8")
        # Pure core Lean: no external imports, no sorry, no native_decide, no custom axiom
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        for line in code_only.splitlines():
            stripped = line.strip()
            if stripped.startswith("--"):
                continue
            self.assertFalse(re.match(r"^import\s+", stripped), f"Unexpected import: {stripped}")
            self.assertFalse(re.search(r"\bsorry\b", stripped), f"Found sorry: {stripped}")
            self.assertFalse(re.search(r"\bnative_decide\b", stripped), f"Found native_decide: {stripped}")
            self.assertFalse(re.match(r"^axiom\s+", stripped), f"Found custom axiom: {stripped}")
        self.assertIn("theorem checkExactLowPrec_sound", text)
        self.assertIn("theorem lift_scalar_to_gemm", text)
        self.assertIn("theorem int4xInt4_3prod_verified", text)
        m = re.search(r"def fp4Scaled2 : List Int :=\s*\[([^\]]+)\]", text)
        self.assertIsNotNone(m)
        lean_vals = tuple(int(tok.strip()) for tok in m.group(1).split(","))
        self.assertEqual(lean_vals, FP4_SCALED2)


if __name__ == "__main__":
    unittest.main()
