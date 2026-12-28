# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for ML integration pilots: ML01, ML02, ML28, and ML39."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.expansion.pilots import (
    ML01_CASES,
    ML02_CASES,
    ML28_CASES,
    ML39_CASES,
    run_ml01_pilot,
    run_ml02_pilot,
    run_ml28_forward_backward,
    run_ml28_pilot,
    run_ml39_forward_backward,
    run_ml39_pilot,
    solve_ml01_linear_svm,
    solve_ml02_smo,
    verify_ml01_result,
    verify_ml02_result,
    verify_ml28_result,
    verify_ml39_result,
)


def _assert_receipt(tc: unittest.TestCase, rec: dict, pilot_id: str) -> None:
    tc.assertEqual(rec["pilot_id"], pilot_id)
    tc.assertEqual(rec["status"], "draft_pilot")
    tc.assertIsNone(rec["official_race_id"])
    tc.assertEqual(rec["spec_version"], 1)
    tc.assertTrue(rec["reference_match"], f"{pilot_id} {rec['case_id']}: {rec['errors']}")
    tc.assertEqual(rec["errors"], [])
    tc.assertEqual(len(rec["sha256"]), 64)
    tc.assertTrue(rec["larger_draft_specs"])


class TestML01LinearSVM(unittest.TestCase):
    def test_all_cases_tight_duality_gap(self) -> None:
        for cid in ML01_CASES:
            rec = run_ml01_pilot(cid)
            _assert_receipt(self, rec, "ML01")
            self.assertLess(rec["metrics"]["duality_gap"], 1e-6)

    def test_negative_cases_rejected(self) -> None:
        inst = ML01_CASES["non_separable"]
        good = solve_ml01_linear_svm(inst)
        # Violated dual equality sum(y_i * alpha_i) != 0.
        bad_eq = dict(good)
        bad_eq["alpha"] = list(good["alpha"])
        bad_eq["alpha"][0] += 0.5
        self.assertFalse(verify_ml01_result(inst, bad_eq)[0])
        # Negative alpha_i.
        bad_neg = dict(good)
        bad_neg["alpha"] = list(good["alpha"])
        bad_neg["alpha"][0] = -0.1
        self.assertFalse(verify_ml01_result(inst, bad_neg)[0])
        # Duality gap above tolerance.
        bad_gap = dict(good)
        bad_gap["w"] = [v + 2.0 for v in good["w"]]
        self.assertFalse(verify_ml01_result(inst, bad_gap)[0])
        # Wrong intercept policy.
        bad_int = dict(good)
        bad_int["include_intercept"] = False
        self.assertFalse(verify_ml01_result(inst, bad_int)[0])


class TestML02KernelSVMSMO(unittest.TestCase):
    def test_all_cases_kkt_and_duality_gap(self) -> None:
        for cid in ML02_CASES:
            rec = run_ml02_pilot(cid)
            _assert_receipt(self, rec, "ML02")
            self.assertLess(rec["metrics"]["duality_gap"], 1e-5)
            self.assertLess(rec["metrics"]["kkt_violation"], 1e-5)

    def test_negative_cases_rejected(self) -> None:
        inst = ML02_CASES["xor_rbf"]
        good = solve_ml02_smo(inst)
        # Box constraint alpha_i > C.
        bad_hi = dict(good)
        bad_hi["alpha"] = list(good["alpha"])
        bad_hi["alpha"][0] = inst["C"] + 0.5
        self.assertFalse(verify_ml02_result(inst, bad_hi)[0])
        # Box constraint alpha_i < 0.
        bad_lo = dict(good)
        bad_lo["alpha"] = list(good["alpha"])
        bad_lo["alpha"][0] = -0.2
        self.assertFalse(verify_ml02_result(inst, bad_lo)[0])
        # Violated equality constraint.
        bad_eq = dict(good)
        bad_eq["alpha"] = list(good["alpha"])
        bad_eq["alpha"][0] = max(0.0, bad_eq["alpha"][0] - 0.5)
        self.assertFalse(verify_ml02_result(inst, bad_eq)[0])
        # Loose KKT gap.
        bad_kkt = dict(good)
        bad_kkt["b"] = good["b"] + 5.0
        self.assertFalse(verify_ml02_result(inst, bad_kkt)[0])


class TestML28DecoderBlock(unittest.TestCase):
    def test_full_forward_backward_fd_and_memory_budget(self) -> None:
        rec = run_ml28_pilot("decoder_tiny_t4_d8")
        _assert_receipt(self, rec, "ML28")
        self.assertLess(rec["metrics"]["max_fd_rel_err"], 1e-5)
        self.assertLess(
            rec["metrics"]["fused_saved_state_bytes"],
            rec["metrics"]["unfused_saved_state_bytes"],
        )

    def test_negative_cases_rejected(self) -> None:
        case = ML28_CASES["decoder_tiny_t4_d8"]
        # Causal mask leak.
        leak = run_ml28_forward_backward(case, allow_future_leak=True)
        self.assertFalse(verify_ml28_result(case, leak)[0])
        # Missing gradient branch.
        miss_g = run_ml28_forward_backward(case, drop_grad_key="dW_gate")
        self.assertFalse(verify_ml28_result(case, miss_g)[0])
        # Wrong residual connection.
        no_res = run_ml28_forward_backward(case, omit_residual=True)
        self.assertFalse(verify_ml28_result(case, no_res)[0])
        # Saved-state memory exceeding budget.
        unfused = run_ml28_forward_backward(case, fused_checkpoint=False)
        self.assertFalse(verify_ml28_result(case, unfused)[0])


class TestML39MoETraining(unittest.TestCase):
    def test_dropped_tokens_empty_experts_and_fd_grads(self) -> None:
        rec = run_ml39_pilot("moe_dropped_and_empty")
        _assert_receipt(self, rec, "ML39")
        self.assertGreater(rec["metrics"]["dropped_token_count"], 0)
        self.assertGreater(rec["metrics"]["empty_expert_count"], 0)
        self.assertLess(rec["metrics"]["max_fd_rel_err"], 1e-5)

    def test_negative_cases_rejected(self) -> None:
        case = ML39_CASES["moe_dropped_and_empty"]
        # Dropped-token gradient leak.
        leak = run_ml39_forward_backward(case, leak_dropped_grad=True)
        self.assertFalse(verify_ml39_result(case, leak)[0])
        # Wrong auxiliary loss.
        bad_aux = run_ml39_forward_backward(case, corrupt_aux_loss=True)
        self.assertFalse(verify_ml39_result(case, bad_aux)[0])
        # Missing router gradient.
        no_r = run_ml39_forward_backward(case, omit_router_grad=True)
        self.assertFalse(verify_ml39_result(case, no_r)[0])
        # Capacity overflow.
        ovf = run_ml39_forward_backward(case, allow_capacity_overflow=True)
        self.assertFalse(verify_ml39_result(case, ovf)[0])
        # Empty expert NaN injected.
        nan_exp = run_ml39_forward_backward(case)
        nan_exp["grads"]["dW1"][nan_exp["empty_experts"][0]][0][0] = float("nan")
        self.assertFalse(verify_ml39_result(case, nan_exp)[0])


if __name__ == "__main__":
    unittest.main()
