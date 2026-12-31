# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib unittest suite for ``checkers/g4_replay.py`` (G4-01 & G4-02)."""

from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from checkers import exact_lowprec as elp
from checkers import g4_replay as g4r

_CHALLENGES = _REPO_ROOT / "challenges"


def _json_bytes(obj: object) -> bytes:
    return json.dumps(obj, separators=(",", ":")).encode("utf-8")


def _decomp_to_json_plan(d: elp.LowPrecDecomp, **overrides: object) -> dict[str, object]:
    plan: dict[str, object] = {
        "dom_a": [d.dom_a[0], d.dom_a[1]],
        "dom_b": [d.dom_b[0], d.dom_b[1]],
        "scales": list(d.scales),
        "recon_den": d.recon_den,
        "acc_bits": d.acc_bits,
        "enc_a": {str(k): list(v) for k, v in d.enc_a.items()},
        "enc_b": {str(k): list(v) for k, v in d.enc_b.items()},
        "encode_ops_a": d.encode_ops_a,
        "encode_ops_b": d.encode_ops_b,
    }
    plan.update(overrides)
    return plan


def _assert_receipt_schema(tc: unittest.TestCase, rec: dict[str, object]) -> None:
    required = {
        "accepted",
        "cost",
        "secondary_metrics",
        "rejection_category",
        "lean_verified",
        "theorem",
        "axioms",
        "receipt_sha256",
        "receipt_version",
    }
    tc.assertTrue(required.issubset(rec.keys()), f"Missing keys: {required - set(rec.keys())}")
    tc.assertIsInstance(rec["accepted"], bool)
    tc.assertIsInstance(rec["secondary_metrics"], dict)
    tc.assertIsInstance(rec["lean_verified"], bool)
    tc.assertIsInstance(rec["axioms"], list)
    tc.assertEqual(len(str(rec["receipt_sha256"])), 64)


class TestG401Replay(unittest.TestCase):
    """End-to-end replay checks for G4-01 (ExactLowPrecArith)."""

    def test_metadata_cross_check(self) -> None:
        cases_data = json.loads((_CHALLENGES / "G4-01" / "v1" / "cases.json").read_text(encoding="utf-8"))
        self.assertEqual(cases_data["race_id"], "G4-01")
        self.assertEqual(cases_data["checker_family"], "ExactLowPrecArith")
        self.assertEqual(cases_data["contract_classification"], "mathematical_subproblem")
        self.assertEqual(cases_data["lean_module"], "RaceToZero.Families.ExactLowPrecArith")
        self.assertEqual(
            cases_data["lean_theorem"],
            "RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound",
        )
        by_id = {c["case_id"]: c for c in cases_data["cases"]}
        self.assertEqual(set(by_id.keys()), {"G4-01-1", "G4-01-2", "G4-01-3", "G4-01-4"})

        # Verify every case's baseline and reference costs match replay receipts.
        pairs = [
            ("G4-01-1", "int4_outer_2x2_hi_lo", "int4_karatsuba_3prod_hi_lo_sum"),
            ("G4-01-2", "int4_int8_baseline_6prod", "int4_int8_hybrid_karatsuba_5prod"),
            ("G4-01-3", "int8_baseline_9prod", "int8_karatsuba_6prod"),
            ("G4-01-4", "ternary_int8_3prod", "ternary_int8_3prod"),
        ]
        for case_id, base_scheme, ref_scheme in pairs:
            meta = by_id[case_id]
            r_base = g4r.verify_g4_json_bytes(_json_bytes({
                "race_id": "G4-01",
                "case_id": case_id,
                "spec_version": 1,
                "plan": {"scheme": base_scheme},
            }))
            _assert_receipt_schema(self, r_base)
            self.assertTrue(r_base["accepted"], r_base["error"])
            self.assertEqual(r_base["cost"], meta["baseline_cost"])
            self.assertEqual(
                r_base["secondary_metrics"]["total_charged_ops"],
                meta["baseline_total_charged_ops"],
            )

            r_ref = g4r.verify_g4_json_bytes(_json_bytes({
                "race_id": "G4-01",
                "case_id": case_id,
                "spec_version": 1,
                "plan": {"scheme": ref_scheme},
            }))
            _assert_receipt_schema(self, r_ref)
            self.assertTrue(r_ref["accepted"], r_ref["error"])
            self.assertEqual(r_ref["cost"], meta["reference_cost"])
            self.assertEqual(
                r_ref["secondary_metrics"]["total_charged_ops"],
                meta["reference_total_charged_ops"],
            )
            self.assertEqual(r_ref["secondary_metrics"]["acc_bits"], meta["reference_acc_bits"])
            self.assertEqual(r_ref["secondary_metrics"]["scales"], meta["reference_scales"])
            self.assertEqual(r_ref["secondary_metrics"]["pairs_checked"], meta["pairs_verified"])
            self.assertEqual(
                r_ref["secondary_metrics"]["asymmetric_endpoints_verified"],
                {"dom_a_lo": True, "dom_b_lo": True},
            )

    def test_explicit_witness_int4xint4_and_gemm_lift(self) -> None:
        d = elp.build_int4_x_int4_reference()
        plan = _decomp_to_json_plan(
            d,
            gemm_check={
                "mat_a": [[-8, 3, 7], [0, -5, 2]],
                "mat_b": [[-8, 1], [4, -7], [7, -1]],
            },
        )
        rec = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": plan,
        }))
        _assert_receipt_schema(self, rec)
        self.assertTrue(rec["accepted"], rec["error"])
        self.assertEqual(rec["cost"], 3)
        self.assertTrue(rec["secondary_metrics"]["gemm_lift_verified"])
        self.assertEqual(rec["secondary_metrics"]["gemm_lift_shape"], [2, 3, 2])
        self.assertIsNone(rec["rejection_category"])

        # Determinism check
        rec2 = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": plan,
        }))
        self.assertEqual(rec["receipt_sha256"], rec2["receipt_sha256"])

    def test_explicit_witness_int4xint8_int8xint8_ternary(self) -> None:
        for case_id, builder, expected_cost in [
            ("G4-01-2", elp.build_int4_x_int8_reference, 5),
            ("G4-01-3", lambda: elp.build_int8_x_int8_reference(symmetric=False), 6),
            ("G4-01-4", lambda: elp.build_ternary_x_int8_reference(symmetric=False), 3),
        ]:
            d = builder()
            rec = g4r.verify_g4_json_bytes(_json_bytes({
                "race_id": "G4-01",
                "case_id": case_id,
                "spec_version": 1,
                "plan": _decomp_to_json_plan(d),
            }))
            _assert_receipt_schema(self, rec)
            self.assertTrue(rec["accepted"], f"{case_id}: {rec['error']}")
            self.assertEqual(rec["cost"], expected_cost)

    def test_reject_non_fp4_slice(self) -> None:
        d = elp.build_int4_x_int4_reference()
        enc_a = {str(k): list(v) for k, v in d.enc_a.items()}
        # 10 is NOT in FP4_SCALED2 (0, +-1, +-2, +-3, +-4, +-6, +-8, +-12)
        enc_a["5"] = [10, 0, 0]
        rec = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": _decomp_to_json_plan(d, enc_a=enc_a),
        }))
        _assert_receipt_schema(self, rec)
        self.assertFalse(rec["accepted"])
        self.assertIsNone(rec["cost"])
        self.assertEqual(rec["rejection_category"], "non_fp4_value")

    def test_reject_accumulator_overflow(self) -> None:
        d = elp.build_int4_x_int4_reference()
        # Requires 10-bit signed accumulator; 9-bit signed must fail!
        rec = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": _decomp_to_json_plan(d, acc_bits=9),
        }))
        _assert_receipt_schema(self, rec)
        self.assertFalse(rec["accepted"])
        self.assertEqual(rec["rejection_category"], "accumulator_overflow")

        # INT8xINT8 asym requires 18-bit signed acc; 17-bit must fail!
        rec8 = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-3",
            "spec_version": 1,
            "plan": {"scheme": "int8_karatsuba_6prod", "acc_bits": 17},
        }))
        self.assertFalse(rec8["accepted"])
        self.assertEqual(rec8["rejection_category"], "accumulator_overflow")

    def test_reject_partial_domain_and_bad_scales(self) -> None:
        d = elp.build_int4_x_int4_reference()
        rec_dom = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": _decomp_to_json_plan(d, dom_a=[-7, 7]),
        }))
        self.assertFalse(rec_dom["accepted"])
        self.assertEqual(rec_dom["rejection_category"], "partial_domain")

        rec_scale = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": _decomp_to_json_plan(d, scales=[2, -1, 1]),
        }))
        self.assertFalse(rec_scale["accepted"])
        self.assertEqual(rec_scale["rejection_category"], "reconstruction_mismatch")

        rec_den = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-01",
            "case_id": "G4-01-1",
            "spec_version": 1,
            "plan": _decomp_to_json_plan(d, recon_den=2),
        }))
        self.assertFalse(rec_den["accepted"])
        self.assertEqual(rec_den["rejection_category"], "reconstruction_mismatch")

    def test_sbean_v2_shipped_files(self) -> None:
        base_rec = g4r.verify_g4_sbean_bytes((_CHALLENGES / "G4-01" / "v1" / "baseline.sbean").read_bytes())
        _assert_receipt_schema(self, base_rec)
        self.assertTrue(base_rec["accepted"], base_rec["error"])
        self.assertEqual(base_rec["cost"], 4)
        self.assertEqual(base_rec["source_kind"], "sbean")

        ref_rec = g4r.verify_g4_sbean_bytes((_CHALLENGES / "G4-01" / "v1" / "reference.sbean").read_bytes())
        _assert_receipt_schema(self, ref_rec)
        self.assertTrue(ref_rec["accepted"], ref_rec["error"])
        self.assertEqual(ref_rec["cost"], 3)

        bad_rec = g4r.verify_g4_sbean_bytes(
            (_CHALLENGES / "G4-01" / "v1" / "tests" / "invalid_case1.sbean").read_bytes()
        )
        _assert_receipt_schema(self, bad_rec)
        self.assertFalse(bad_rec["accepted"])
        self.assertEqual(bad_rec["rejection_category"], "non_fp4_value")

    def test_lean_replay_g4_01_1(self) -> None:
        rec = g4r.verify_g4_sbean_bytes(
            (_CHALLENGES / "G4-01" / "v1" / "reference.sbean").read_bytes(),
            verify_lean=True,
        )
        _assert_receipt_schema(self, rec)
        self.assertTrue(rec["accepted"], rec["error"])
        self.assertTrue(rec["lean_verified"])
        self.assertEqual(
            rec["theorem"],
            "RaceToZero.Families.ExactLowPrecArith.int4xInt4_3prod_verified",
        )
        for ax in rec["axioms"]:
            self.assertIn(ax, {"propext", "Classical.choice", "Quot.sound"})


class TestG402Replay(unittest.TestCase):
    """End-to-end replay checks for G4-02 (UnbiasedEstimator)."""

    def test_metadata_cross_check_and_positive_cases(self) -> None:
        cases_data = json.loads((_CHALLENGES / "G4-02" / "v1" / "cases.json").read_text(encoding="utf-8"))
        self.assertEqual(cases_data["race_id"], "G4-02")
        self.assertEqual(cases_data["checker_family"], "UnbiasedEstimator")
        self.assertEqual(cases_data["contract_classification"], "mathematical_subproblem")
        self.assertEqual(cases_data["lean_module"], "RaceToZero.Families.UnbiasedEstimator")
        self.assertEqual(
            cases_data["lean_theorem"],
            "RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound",
        )
        by_id = {c["case_id"]: c for c in cases_data["cases"]}
        self.assertEqual(set(by_id.keys()), {"G4-02-1", "G4-02-2", "G4-02-3"})

        # G4-02-1: stratified WOR (cost=24, variance=5 <= eps_sq=6)
        r1 = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-1",
            "spec_version": 1,
            "plan": {
                "strategy": "stratified_wor",
                "strata": by_id["G4-02-1"]["spec_data"]["reference_strata"],
                "per_stratum_k": by_id["G4-02-1"]["spec_data"]["reference_per_stratum_k"],
                "prob_overhead": "2",
                "sel_cost": "2",
            },
        }))
        _assert_receipt_schema(self, r1)
        self.assertTrue(r1["accepted"], r1["error"])
        self.assertEqual(r1["cost"], by_id["G4-02-1"]["reference_cost"])
        self.assertEqual(r1["secondary_metrics"]["total_variance"], by_id["G4-02-1"]["spec_data"]["reference_variance"])
        self.assertEqual(r1["secondary_metrics"]["expected_grad"], ["25"])

        # G4-02-2: control-variate residual (cost=16, variance=2 <= eps_sq=2)
        r2 = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-2",
            "spec_version": 1,
            "plan": {
                "strategy": "control_variate",
                "control": ["9", "11", "1", "2"],
                "active_subset_probs": [
                    {"active": [0], "prob": "1/2"},
                    {"active": [1], "prob": "1/2"},
                ],
                "prob_overhead": "4",
                "sel_cost": "2",
                "read_cost_per_active": "10",
            },
        }))
        _assert_receipt_schema(self, r2)
        self.assertTrue(r2["accepted"], r2["error"])
        self.assertEqual(r2["cost"], by_id["G4-02-2"]["reference_cost"])
        self.assertEqual(r2["secondary_metrics"]["total_variance"], by_id["G4-02-2"]["spec_data"]["reference_variance"])
        self.assertEqual(r2["secondary_metrics"]["expected_grad"], ["10", "12", "1", "2"])

        # G4-02-3: 3-stratum WOR (cost=37, variance=12 <= eps_sq=12)
        r3 = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-3",
            "spec_version": 1,
            "plan": {
                "strategy": "stratified_wor",
                "strata": by_id["G4-02-3"]["spec_data"]["reference_strata"],
                "per_stratum_k": by_id["G4-02-3"]["spec_data"]["reference_per_stratum_k"],
                "prob_overhead": "4",
                "sel_cost": "3",
            },
        }))
        _assert_receipt_schema(self, r3)
        self.assertTrue(r3["accepted"], r3["error"])
        self.assertEqual(r3["cost"], by_id["G4-02-3"]["reference_cost"])
        self.assertEqual(r3["secondary_metrics"]["total_variance"], by_id["G4-02-3"]["spec_data"]["reference_variance"])

    def test_reject_biased_variance_uncharged_unnormalized(self) -> None:
        # 1. Biased estimator
        r_bias = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-1",
            "spec_version": 1,
            "plan": {
                "prob_overhead": "2",
                "outcomes": [
                    {"prob": "1/2", "active_mask": [True], "weights": ["24"], "sel_cost": "2", "read_cost": "20"},
                    {"prob": "1/2", "active_mask": [True], "weights": ["25"], "sel_cost": "2", "read_cost": "20"},
                ],
            },
        }))
        self.assertFalse(r_bias["accepted"])
        self.assertEqual(r_bias["rejection_category"], "biased_estimator")

        # 2. Variance bound violation (naive uniform k=2 has variance 371/3 > 6)
        r_var = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-1",
            "spec_version": 1,
            "plan": {"strategy": "uniform_wor", "k": 2, "prob_overhead": "2", "sel_cost": "2"},
        }))
        self.assertFalse(r_var["accepted"])
        self.assertEqual(r_var["rejection_category"], "variance_bound_violation")
        self.assertEqual(r_var["secondary_metrics"]["total_variance"], "371/3")

        # 3. Uncharged oracle: read_cost=0 on active coord
        r_read = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-1",
            "spec_version": 1,
            "plan": {
                "prob_overhead": "2",
                "outcomes": [
                    {"prob": "1", "active_mask": [True], "weights": ["25"], "sel_cost": "2", "read_cost": "0"},
                ],
            },
        }))
        self.assertFalse(r_read["accepted"])
        self.assertEqual(r_read["rejection_category"], "uncharged_oracle")

        # 4. Uncharged oracle: prob_overhead below frozen spec control charge on G4-02-2
        r_ctrl = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-2",
            "spec_version": 1,
            "plan": {
                "strategy": "control_variate",
                "control": ["9", "11", "1", "2"],
                "active_subset_probs": [
                    {"active": [0], "prob": "1/2"},
                    {"active": [1], "prob": "1/2"},
                ],
                "prob_overhead": "1",
                "sel_cost": "2",
                "read_cost_per_active": "10",
            },
        }))
        self.assertFalse(r_ctrl["accepted"])
        self.assertEqual(r_ctrl["rejection_category"], "uncharged_oracle")

        # 5. Uncharged oracle: inactive coordinate emitting non-control value
        r_inact = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-2",
            "spec_version": 1,
            "plan": {
                "prob_overhead": "4",
                "control": ["9", "11", "1", "2"],
                "outcomes": [
                    {
                        "prob": "1",
                        "active_mask": [False, False, False, False],
                        "weights": ["10", "12", "1", "2"],
                        "sel_cost": "2",
                        "read_cost": "0",
                    }
                ],
            },
        }))
        self.assertFalse(r_inact["accepted"])
        self.assertEqual(r_inact["rejection_category"], "uncharged_oracle")

        # 6. Unnormalized probabilities
        r_unnorm = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-1",
            "spec_version": 1,
            "plan": {
                "prob_overhead": "2",
                "outcomes": [
                    {"prob": "1/3", "active_mask": [True], "weights": ["25"], "sel_cost": "2", "read_cost": "20"},
                    {"prob": "1/3", "active_mask": [True], "weights": ["25"], "sel_cost": "2", "read_cost": "20"},
                ],
            },
        }))
        self.assertFalse(r_unnorm["accepted"])
        self.assertEqual(r_unnorm["rejection_category"], "unnormalized_probabilities")

        # 7. Zero-probability nonzero coordinate
        r_zero_inc = g4r.verify_g4_json_bytes(_json_bytes({
            "race_id": "G4-02",
            "case_id": "G4-02-1",
            "spec_version": 1,
            "plan": {
                "prob_overhead": "2",
                "outcomes": [
                    {"prob": "1", "active_mask": [False], "weights": ["0"], "sel_cost": "2", "read_cost": "0"},
                ],
            },
        }))
        self.assertFalse(r_zero_inc["accepted"])
        self.assertEqual(r_zero_inc["rejection_category"], "zero_probability_nonzero_coordinate")

    def test_sbean_v2_shipped_files(self) -> None:
        base_rec = g4r.verify_g4_sbean_bytes((_CHALLENGES / "G4-02" / "v1" / "baseline.sbean").read_bytes())
        _assert_receipt_schema(self, base_rec)
        self.assertTrue(base_rec["accepted"], base_rec["error"])
        self.assertEqual(base_rec["cost"], 40)

        ref_rec = g4r.verify_g4_sbean_bytes((_CHALLENGES / "G4-02" / "v1" / "reference.sbean").read_bytes())
        _assert_receipt_schema(self, ref_rec)
        self.assertTrue(ref_rec["accepted"], ref_rec["error"])
        self.assertEqual(ref_rec["cost"], 24)
        self.assertEqual(ref_rec["secondary_metrics"]["total_variance"], "5")

        bad_rec = g4r.verify_g4_sbean_bytes(
            (_CHALLENGES / "G4-02" / "v1" / "tests" / "invalid_case1.sbean").read_bytes()
        )
        _assert_receipt_schema(self, bad_rec)
        self.assertFalse(bad_rec["accepted"])
        # invalid_case1.sbean has prob_overhead=0 (< required 2), sel_cost=0, read_cost=0,
        # and unnormalized probabilities (1/3 + 1/3); fail-closed catches uncharged_oracle first.
        self.assertEqual(bad_rec["rejection_category"], "uncharged_oracle")

    def test_lean_replay_g4_02_1(self) -> None:
        rec = g4r.verify_g4_sbean_bytes(
            (_CHALLENGES / "G4-02" / "v1" / "reference.sbean").read_bytes(),
            verify_lean=True,
        )
        _assert_receipt_schema(self, rec)
        self.assertTrue(rec["accepted"], rec["error"])
        self.assertTrue(rec["lean_verified"])
        self.assertEqual(
            rec["theorem"],
            "RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound",
        )
        for ax in rec["axioms"]:
            self.assertIn(ax, {"propext", "Classical.choice", "Quot.sound"})


class TestG4BoundsAndHeaders(unittest.TestCase):
    """Strict security bounds, duplicate-key, float, depth, and .sbean v2 header checks."""

    def test_json_bounds_rejections(self) -> None:
        # Duplicate key
        r_dup = g4r.verify_g4_json_bytes(b'{"race_id":"G4-01","race_id":"G4-01","case_id":"G4-01-1","spec_version":1,"plan":{}}')
        self.assertFalse(r_dup["accepted"])
        self.assertEqual(r_dup["rejection_category"], "duplicate_key")

        # Float rejected
        r_flt = g4r.verify_g4_json_bytes(b'{"race_id":"G4-02","case_id":"G4-02-1","spec_version":1,"plan":{"prob_overhead":2.0}}')
        self.assertFalse(r_flt["accepted"])
        self.assertEqual(r_flt["rejection_category"], "forbidden_float")

        # NaN rejected
        r_nan = g4r.verify_g4_json_bytes(b'{"race_id":"G4-02","case_id":"G4-02-1","spec_version":1,"plan":{"prob_overhead":NaN}}')
        self.assertFalse(r_nan["accepted"])
        self.assertEqual(r_nan["rejection_category"], "non_finite_constant")

        # Excessive nesting depth
        deep = b"{" * 12 + b"}" * 12
        r_deep = g4r.verify_g4_json_bytes(deep)
        self.assertFalse(r_deep["accepted"])
        self.assertEqual(r_deep["rejection_category"], "depth_exceeded")

        # Oversized payload
        big = b" " * (g4r.MAX_PAYLOAD_BYTES + 1) + b"{}"
        r_big = g4r.verify_g4_json_bytes(big)
        self.assertFalse(r_big["accepted"])
        self.assertEqual(r_big["rejection_category"], "budget_exceeded")

    def test_sbean_header_rejections(self) -> None:
        # Raw JSON disguised as .sbean
        r_raw = g4r.verify_g4_sbean_bytes(b'{"race_id":"G4-01"}')
        self.assertFalse(r_raw["accepted"])
        self.assertEqual(r_raw["rejection_category"], "invalid_syntax")

        # Duplicate header directive
        r_dup = g4r.verify_g4_sbean_bytes(
            b"#@sbean version=2\n#@kind alg\n#@race G4-01\n#@race G4-01\n#@spec_version 1\n#@case G4-01-1\n"
        )
        self.assertFalse(r_dup["accepted"])
        self.assertEqual(r_dup["rejection_category"], "duplicate_key")

        # Unsupported race
        r_race = g4r.verify_g4_sbean_bytes(
            b"#@sbean version=2\n#@kind alg\n#@race N03\n#@spec_version 1\n#@case N03-1\n"
        )
        self.assertFalse(r_race["accepted"])
        self.assertEqual(r_race["rejection_category"], "unsupported_race")


if __name__ == "__main__":
    unittest.main()
