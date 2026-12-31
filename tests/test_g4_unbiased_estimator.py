# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib tests for exact rational unbiased gradient estimators (G4-02)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import tomllib
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.unbiased_estimator import (  # noqa: E402
    EstimatorError,
    EstimatorSpec,
    SampleOutcome,
    build_control_variate_outcomes,
    build_ht_linear_dw_outcomes,
    build_ht_linear_dx_outcomes,
    build_stratified_wor_scalar_sum_outcomes,
    build_uniform_wor_scalar_sum_outcomes,
    linear_layer_exact_dw,
    linear_layer_exact_dx,
    parse_exact_fraction,
    render_lean_estimator_defs,
    verify_unbiased_estimator,
)


class TestExactRationalParser(unittest.TestCase):
    def test_valid_exact_rationals(self) -> None:
        self.assertEqual(parse_exact_fraction(3), Fraction(3, 1))
        self.assertEqual(parse_exact_fraction("5/6"), Fraction(5, 6))
        self.assertEqual(parse_exact_fraction("-7 / 4"), Fraction(-7, 4))
        self.assertEqual(parse_exact_fraction({"num": 3, "den": 8}), Fraction(3, 8))
        self.assertEqual(parse_exact_fraction(Fraction(2, 5)), Fraction(2, 5))

    def test_rejects_floats_bools_nonfinite_zero_den(self) -> None:
        for bad in (0.5, True, False, "NaN", "inf", "1e-3", "1/0", "1/-2", {"num": 1, "den": 0}, ""):
            with self.assertRaises(EstimatorError, msg=f"Should reject {bad!r}"):
                parse_exact_fraction(bad)


class TestHorvitzThompsonLinearLayer(unittest.TestCase):
    def test_linear_layer_dw_exact_unbiased_and_variance(self) -> None:
        # B=4, D_in=2, D_out=2
        x = [
            [Fraction(2), Fraction(1)],
            [Fraction(3), Fraction(0)],
            [Fraction(1), Fraction(4)],
            [Fraction(0), Fraction(2)],
        ]
        dy = [
            [Fraction(1), Fraction(-1)],
            [Fraction(2), Fraction(1)],
            [Fraction(1), Fraction(2)],
            [Fraction(-1), Fraction(3)],
        ]
        exact_dw = linear_layer_exact_dw(x, dy)
        # Verify hand-computed dW = X^T @ dY:
        # (0,0)=2*1+3*2+1*1+0*(-1)=9, (0,1)=2*(-1)+3*1+1*2+0*3=3
        # (1,0)=1*1+0*2+4*1+2*(-1)=3, (1,1)=1*(-1)+0*1+4*2+2*3=13
        self.assertEqual(exact_dw, (Fraction(9), Fraction(3), Fraction(3), Fraction(13)))

        # Sample pairs (0,1), (1,2), (2,3), (3,0) each with probability 1/4 -> pi_b = 1/2
        subset_probs = [
            ((0, 1), Fraction(1, 4)),
            ((1, 2), Fraction(1, 4)),
            ((2, 3), Fraction(1, 4)),
            ((3, 0), Fraction(1, 4)),
        ]
        target, outcomes = build_ht_linear_dw_outcomes(
            x, dy, subset_probs,
            sel_cost_per_sample=Fraction(1),
            read_cost_per_batch_row=Fraction(4),
        )
        self.assertEqual(target, exact_dw)
        spec = EstimatorSpec(
            num_coords=4,
            target_grad=target,
            prob_overhead=Fraction(2),
            eps_sq=Fraction(1000),
            max_expected_work=Fraction(12),
            min_read_per_active=Fraction(2),
            min_sel_cost=Fraction(2),
        )
        res = verify_unbiased_estimator(spec, outcomes)
        self.assertTrue(res.valid, msg=res.error)
        self.assertEqual(res.prob_sum, Fraction(1))
        self.assertEqual(res.expected_grad, exact_dw)
        self.assertEqual(res.expected_work, Fraction(12))  # 2 overhead + 2 sel + 8 read
        # Exact total variance must be strictly > 0 and exact Fraction
        self.assertIsInstance(res.total_variance, Fraction)
        self.assertGreater(res.total_variance, Fraction(0))
        self.assertLessEqual(res.total_variance, spec.eps_sq)

    def test_linear_layer_dx_exact_unbiased(self) -> None:
        # B=2, D_out=3, D_in=2
        dy = [
            [Fraction(1), Fraction(2), Fraction(3)],
            [Fraction(4), Fraction(0), Fraction(-1)],
        ]
        w = [
            [Fraction(2), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(-1), Fraction(2)],
        ]
        exact_dx = linear_layer_exact_dx(dy, w)
        # (0,0)=2+2+0=4, (0,1)=1-2+6=5, (1,0)=8+0+0=8, (1,1)=4+0-2=2
        self.assertEqual(exact_dx, (Fraction(4), Fraction(5), Fraction(8), Fraction(2)))

        # Non-uniform importance probabilities over single output channels (sum = 1)
        subset_probs = [
            ((0,), Fraction(1, 2)),
            ((1,), Fraction(1, 4)),
            ((2,), Fraction(1, 4)),
        ]
        target, outcomes = build_ht_linear_dx_outcomes(
            dy, w, subset_probs,
            sel_cost_per_sample=Fraction(1),
            read_cost_per_channel=Fraction(4),
        )
        spec = EstimatorSpec(
            num_coords=4,
            target_grad=target,
            prob_overhead=Fraction(1),
            eps_sq=Fraction(1000),
            max_expected_work=Fraction(6),
            min_read_per_active=Fraction(1),
            min_sel_cost=Fraction(1),
        )
        res = verify_unbiased_estimator(spec, outcomes)
        self.assertTrue(res.valid, msg=res.error)
        self.assertEqual(res.expected_grad, exact_dx)
        self.assertEqual(res.expected_work, Fraction(6))  # 1 overhead + 1 sel + 4 read

    def test_coordinate_ht_strict_check(self) -> None:
        # Exact match for the Lean smoke example exSpec2 / exHTValid
        spec = EstimatorSpec(
            num_coords=2,
            target_grad=(Fraction(2), Fraction(2)),
            prob_overhead=Fraction(1),
            eps_sq=Fraction(8),
            max_expected_work=Fraction(10),
            min_read_per_active=Fraction(1),
            min_sel_cost=Fraction(1),
        )
        outcomes = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(4), Fraction(0)), Fraction(1), Fraction(1)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(0), Fraction(4)), Fraction(1), Fraction(1)),
        ]
        res = verify_unbiased_estimator(spec, outcomes, enforce_horvitz_thompson=True)
        self.assertTrue(res.valid, msg=res.error)
        self.assertEqual(res.total_variance, Fraction(8))
        self.assertEqual(res.expected_work, Fraction(3))
        self.assertEqual(res.inclusion_probs, (Fraction(1, 2), Fraction(1, 2)))


class TestStratifiedVsUniformWOR(unittest.TestCase):
    def test_stratified_strictly_lower_variance_equal_expected_work(self) -> None:
        values = [Fraction(10), Fraction(12), Fraction(1), Fraction(2)]
        total_u, uniform_outs = build_uniform_wor_scalar_sum_outcomes(
            values, k=2, sel_cost=Fraction(2), read_cost_per_unit=Fraction(10),
        )
        total_s, strat_outs = build_stratified_wor_scalar_sum_outcomes(
            values, strata=[[0, 1], [2, 3]], per_stratum_k=[1, 1],
            sel_cost=Fraction(2), read_cost_per_unit=Fraction(10),
        )
        self.assertEqual(total_u, Fraction(25))
        self.assertEqual(total_s, Fraction(25))

        # Tight variance bound eps_sq = 6: stratified PASSES (Var = 5), uniform FAILS (Var = 371/3)
        spec = EstimatorSpec(
            num_coords=1,
            target_grad=(Fraction(25),),
            prob_overhead=Fraction(2),
            eps_sq=Fraction(6),
            max_expected_work=Fraction(24),
            min_read_per_active=Fraction(1),
            min_sel_cost=Fraction(2),
        )
        res_s = verify_unbiased_estimator(spec, strat_outs)
        res_u = verify_unbiased_estimator(spec, uniform_outs)

        self.assertTrue(res_s.valid, msg=res_s.error)
        self.assertEqual(res_s.expected_grad, (Fraction(25),))
        self.assertEqual(res_s.total_variance, Fraction(5))
        self.assertEqual(res_s.expected_work, Fraction(24))

        self.assertFalse(res_u.valid)
        self.assertEqual(res_u.rejection_code, "variance_bound_violation")
        self.assertEqual(res_u.expected_grad, (Fraction(25),))
        self.assertEqual(res_u.total_variance, Fraction(371, 3))
        self.assertEqual(res_u.expected_work, res_s.expected_work)
        self.assertLess(res_s.total_variance, res_u.total_variance)

    def test_three_strata_six_unit_case(self) -> None:
        # Three strata with strong between-stratum spread: {10, 12}, {4, 6}, {1, 3} -> sum = 36
        values = [Fraction(10), Fraction(12), Fraction(4), Fraction(6), Fraction(1), Fraction(3)]
        total_u, uniform_outs = build_uniform_wor_scalar_sum_outcomes(
            values, k=3, sel_cost=Fraction(3), read_cost_per_unit=Fraction(10),
        )
        total_s, strat_outs = build_stratified_wor_scalar_sum_outcomes(
            values, strata=[[0, 1], [2, 3], [4, 5]], per_stratum_k=[1, 1, 1],
            sel_cost=Fraction(3), read_cost_per_unit=Fraction(10),
        )
        self.assertEqual(total_u, Fraction(36))
        self.assertEqual(total_s, Fraction(36))

        spec = EstimatorSpec(
            num_coords=1,
            target_grad=(Fraction(36),),
            prob_overhead=Fraction(4),
            eps_sq=Fraction(12),
            max_expected_work=Fraction(37),
            min_read_per_active=Fraction(1),
            min_sel_cost=Fraction(3),
        )
        res_s = verify_unbiased_estimator(spec, strat_outs)
        res_u = verify_unbiased_estimator(spec, uniform_outs)
        # Each stratum contributes Var = 4 -> total stratified variance = 12 exact!
        self.assertTrue(res_s.valid, msg=res_s.error)
        self.assertEqual(res_s.total_variance, Fraction(12))
        self.assertEqual(res_s.expected_work, Fraction(37))
        self.assertFalse(res_u.valid)
        self.assertEqual(res_u.rejection_code, "variance_bound_violation")
        self.assertEqual(res_u.expected_work, res_s.expected_work)
        self.assertLess(res_s.total_variance, res_u.total_variance)


class TestControlVariateEstimator(unittest.TestCase):
    def test_control_variate_unbiased_and_reduces_variance(self) -> None:
        g = (Fraction(10), Fraction(12), Fraction(1), Fraction(2))
        # Cheap anchor captures bulk magnitude; residual is [1, 1, 0, 0]
        c = (Fraction(9), Fraction(11), Fraction(1), Fraction(2))

        # Sample either coord 0 or coord 1 with prob 1/2 each (pi_0 = pi_1 = 1/2)
        cv_outs = build_control_variate_outcomes(
            g, c,
            active_subset_probs=[((0,), Fraction(1, 2)), ((1,), Fraction(1, 2))],
            sel_cost_per_outcome=Fraction(2),
            read_cost_per_active=Fraction(10),
        )
        spec_cv = EstimatorSpec(
            num_coords=4,
            target_grad=g,
            prob_overhead=Fraction(4),
            eps_sq=Fraction(2),
            max_expected_work=Fraction(16),
            min_read_per_active=Fraction(10),
            min_sel_cost=Fraction(2),
            min_control_per_coord=Fraction(1),
        )
        res_cv = verify_unbiased_estimator(spec_cv, cv_outs, control=c)
        self.assertTrue(res_cv.valid, msg=res_cv.error)
        self.assertEqual(res_cv.expected_grad, g)
        # Var = (1^2)*(1/(1/2)-1) + (1^2)*(1/(1/2)-1) = 1 + 1 = 2 exact!
        self.assertEqual(res_cv.total_variance, Fraction(2))
        self.assertEqual(res_cv.expected_work, Fraction(16))
        self.assertEqual(res_cv.control_overhead_required, Fraction(4))

        # Compare against pure HT (no control variate) on the same 2-active-sample schedule
        ht_outs = build_control_variate_outcomes(
            g, (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
            active_subset_probs=[
                ((0, 1), Fraction(1, 2)),
                ((2, 3), Fraction(1, 2)),
            ],
            sel_cost_per_outcome=Fraction(2),
            read_cost_per_active=Fraction(10),
        )
        spec_ht = EstimatorSpec(
            num_coords=4,
            target_grad=g,
            prob_overhead=Fraction(0),
            eps_sq=Fraction(1000),
            max_expected_work=Fraction(30),
            min_read_per_active=Fraction(10),
            min_sel_cost=Fraction(2),
        )
        res_ht = verify_unbiased_estimator(spec_ht, ht_outs)
        self.assertTrue(res_ht.valid, msg=res_ht.error)
        # HT Var = 10^2 + 12^2 + 1^2 + 2^2 = 249 vs CV Var = 2
        self.assertEqual(res_ht.total_variance, Fraction(249))
        self.assertLess(res_cv.total_variance, res_ht.total_variance)


class TestAdversarialRejections(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = EstimatorSpec(
            num_coords=2,
            target_grad=(Fraction(2), Fraction(4)),
            prob_overhead=Fraction(1),
            eps_sq=Fraction(20),
            max_expected_work=Fraction(10),
            min_read_per_active=Fraction(2),
            min_sel_cost=Fraction(1),
            min_control_per_coord=Fraction(1),
        )

    def test_1_biased_estimator_rejected(self) -> None:
        outcomes = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(3), Fraction(0)), Fraction(1), Fraction(2)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(0), Fraction(8)), Fraction(1), Fraction(2)),
        ]
        res = verify_unbiased_estimator(self.spec, outcomes)
        self.assertFalse(res.valid)
        self.assertEqual(res.rejection_code, "biased_estimator")

    def test_2_variance_bound_violation_rejected(self) -> None:
        # Exact unbiased HT on [2, 4] has Var = 2^2 + 4^2 = 20; tighten eps_sq to 19
        tight = EstimatorSpec(
            num_coords=2,
            target_grad=(Fraction(2), Fraction(4)),
            prob_overhead=Fraction(1),
            eps_sq=Fraction(19),
            max_expected_work=Fraction(10),
            min_read_per_active=Fraction(2),
            min_sel_cost=Fraction(1),
        )
        outcomes = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(4), Fraction(0)), Fraction(1), Fraction(2)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(0), Fraction(8)), Fraction(1), Fraction(2)),
        ]
        res = verify_unbiased_estimator(tight, outcomes)
        self.assertFalse(res.valid)
        self.assertEqual(res.rejection_code, "variance_bound_violation")
        self.assertEqual(res.total_variance, Fraction(20))

    def test_3_unnormalized_probabilities_rejected(self) -> None:
        bad_sum = [
            SampleOutcome(Fraction(1, 3), (True, False), (Fraction(6), Fraction(0)), Fraction(1), Fraction(2)),
            SampleOutcome(Fraction(1, 3), (False, True), (Fraction(0), Fraction(12)), Fraction(1), Fraction(2)),
        ]
        res = verify_unbiased_estimator(self.spec, bad_sum)
        self.assertFalse(res.valid)
        self.assertEqual(res.rejection_code, "unnormalized_probabilities")

        neg_prob = [
            SampleOutcome(Fraction(-1, 2), (True, False), (Fraction(4), Fraction(0)), Fraction(1), Fraction(2)),
            SampleOutcome(Fraction(3, 2), (False, True), (Fraction(0), Fraction(8)), Fraction(1), Fraction(2)),
        ]
        res_neg = verify_unbiased_estimator(self.spec, neg_prob)
        self.assertFalse(res_neg.valid)
        self.assertEqual(res_neg.rejection_code, "unnormalized_probabilities")

        zero_prob = [
            SampleOutcome(Fraction(0), (True, False), (Fraction(4), Fraction(0)), Fraction(1), Fraction(2)),
            SampleOutcome(Fraction(1), (False, True), (Fraction(0), Fraction(4)), Fraction(1), Fraction(2)),
        ]
        res_zero = verify_unbiased_estimator(self.spec, zero_prob)
        self.assertFalse(res_zero.valid)
        self.assertEqual(res_zero.rejection_code, "unnormalized_probabilities")

    def test_4_zero_probability_nonzero_coordinate_rejected(self) -> None:
        outcomes = [
            SampleOutcome(Fraction(1), (True, False), (Fraction(2), Fraction(0)), Fraction(1), Fraction(2)),
        ]
        res = verify_unbiased_estimator(self.spec, outcomes)
        self.assertFalse(res.valid)
        self.assertEqual(res.rejection_code, "zero_probability_nonzero_coordinate")

    def test_5_uncharged_oracle_rejected_all_vectors(self) -> None:
        # 5a: hidden read on inactive coordinate
        hidden_read = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(4), Fraction(4)), Fraction(1), Fraction(2)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(2), Fraction(4)), Fraction(1), Fraction(2)),
        ]
        res_a = verify_unbiased_estimator(self.spec, hidden_read)
        self.assertFalse(res_a.valid)
        self.assertEqual(res_a.rejection_code, "uncharged_oracle")

        # 5b: undercharged readCost
        under_read = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(4), Fraction(0)), Fraction(1), Fraction(0)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(0), Fraction(8)), Fraction(1), Fraction(0)),
        ]
        res_b = verify_unbiased_estimator(self.spec, under_read)
        self.assertFalse(res_b.valid)
        self.assertEqual(res_b.rejection_code, "uncharged_oracle")

        # 5c: undercharged selCost
        under_sel = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(4), Fraction(0)), Fraction(0), Fraction(2)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(0), Fraction(8)), Fraction(0), Fraction(2)),
        ]
        res_c = verify_unbiased_estimator(self.spec, under_sel)
        self.assertFalse(res_c.valid)
        self.assertEqual(res_c.rejection_code, "uncharged_oracle")

        # 5d: uncharged nonzero control vector (control = g with zero active reads!)
        cheat_outcomes = [
            SampleOutcome(Fraction(1), (False, False), (Fraction(2), Fraction(4)), Fraction(1), Fraction(0)),
        ]
        res_d = verify_unbiased_estimator(self.spec, cheat_outcomes, control=(Fraction(2), Fraction(4)))
        self.assertFalse(res_d.valid)
        self.assertEqual(res_d.rejection_code, "uncharged_oracle")


class TestLeanSerializationAndG402Package(unittest.TestCase):
    def test_render_lean_defs(self) -> None:
        spec = EstimatorSpec(
            num_coords=2,
            target_grad=(Fraction(2), Fraction(2)),
            prob_overhead=Fraction(1),
            eps_sq=Fraction(8),
            max_expected_work=Fraction(10),
            min_read_per_active=Fraction(1),
            min_sel_cost=Fraction(1),
        )
        outs = [
            SampleOutcome(Fraction(1, 2), (True, False), (Fraction(4), Fraction(0)), Fraction(1), Fraction(1)),
            SampleOutcome(Fraction(1, 2), (False, True), (Fraction(0), Fraction(4)), Fraction(1), Fraction(1)),
        ]
        rendered = render_lean_estimator_defs("testHt", spec, outs)
        self.assertIn("def testHtSpec : EstimatorSpec :=", rendered)
        self.assertIn("den := 2, den_pos := by decide", rendered)
        self.assertIn("def testHtOutcomes : List SampleOutcome :=", rendered)

    def test_g402_package_staged_honestly(self) -> None:
        pkg = REPO_ROOT / "challenges" / "G4-02" / "v1"
        required = [
            "challenge.toml",
            "cases.json",
            "README.md",
            "agent.txt",
            "baseline.sbean",
            "reference.sbean",
            "tests/manifest.json",
            "tests/invalid_case1.sbean",
        ]
        for rel in required:
            self.assertTrue((pkg / rel).is_file(), f"Missing {rel}")

        toml_data = tomllib.loads((pkg / "challenge.toml").read_text(encoding="utf-8"))
        self.assertEqual(toml_data["race_id"], "G4-02")
        self.assertEqual(toml_data["activation_status"], "review")
        self.assertEqual(toml_data["lifecycle_state"], "draft")
        self.assertIn("convergence", toml_data["spec"]["executable_scope_note"].lower())

        cases_data = json.loads((pkg / "cases.json").read_text(encoding="utf-8"))
        self.assertEqual(cases_data["race_id"], "G4-02")
        self.assertEqual(cases_data["activation_status"], "review")
        self.assertEqual(cases_data["lifecycle_state"], "draft")
        self.assertEqual(len(cases_data["cases"]), 3)
        for case in cases_data["cases"]:
            self.assertLess(case["reference_cost"], case["baseline_cost"])
            self.assertEqual(case["lifecycle_state"], "draft")

        manifest = json.loads((pkg / "tests" / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest["race_id"], "G4-02")
        self.assertIn("tests/invalid_case1.sbean", manifest["negative"])


if __name__ == "__main__":
    unittest.main()
