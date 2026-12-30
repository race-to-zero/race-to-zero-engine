# SPDX-License-Identifier: Apache-2.0
"""Unit tests for the minimal declarative parametric discovery prototype (pure stdlib unittest)."""

from __future__ import annotations

import json
import shutil
import unittest

from checkers.bean.parametric import (
    CLASS_A_INSTANCE,
    CLASS_B_FINITE_DOMAIN,
    CLASS_C_UNIVERSAL_THEOREM,
    PILOT_LEAN_NS,
    build_parametric_sbean,
    evaluate_parametric_sbean,
    parse_and_eval_expr,
    sample_attention_tiled_payload,
    sample_circuit_payload,
    sample_matmul_strassen_payload,
    verify_lean_axioms_text,
)
from checkers.bean.sbean import SBeanError


def _clean_axioms(theorem_name: str, axioms: str = "propext, Quot.sound") -> str:
    return f"'{theorem_name}' depends on axioms: [{axioms}]\n"


class TestPilotTemplates(unittest.TestCase):
    def test_matmul_strassen_class_b(self) -> None:
        doc = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_B_FINITE_DOMAIN,
            payload=sample_matmul_strassen_payload(
                evidence_class=CLASS_B_FINITE_DOMAIN, k_max=2
            ),
        )
        rep = evaluate_parametric_sbean(doc)
        self.assertTrue(rep.all_instances_verified)
        self.assertEqual(rep.domain_cardinality, 6)  # k in {0,1,2} x base_size in {1,2}
        self.assertEqual(rep.evidence_class, CLASS_B_FINITE_DOMAIN)
        self.assertEqual(rep.proof_scope, "empirical_sampled_generalisation")
        self.assertFalse(rep.universal_claim_allowed)
        # k=2, base_size=2 -> 7^2 * 8 = 392 vs naive 8^2 * 8 = 512
        last = rep.instance_results[-1]
        self.assertEqual(last.instance_work_cost, 392)
        self.assertEqual(last.reference_work_cost, 512)
        self.assertEqual(last.certified_error_bound, "0")

    def test_matmul_strassen_class_a_single_instance(self) -> None:
        payload = sample_matmul_strassen_payload(evidence_class=CLASS_A_INSTANCE)
        payload["domain"] = {"params": {"k": {"values": [2]}, "base_size": {"values": [2]}}}
        doc = build_parametric_sbean(
            race="GEN01", evidence_class=CLASS_A_INSTANCE, payload=payload
        )
        rep = evaluate_parametric_sbean(doc)
        self.assertEqual(rep.domain_cardinality, 1)
        self.assertEqual(rep.proof_scope, "exact_single_instance")
        self.assertFalse(rep.universal_claim_allowed)

    def test_attention_tiled_streaming_class_b(self) -> None:
        doc = build_parametric_sbean(
            race="GEN02",
            evidence_class=CLASS_B_FINITE_DOMAIN,
            payload=sample_attention_tiled_payload(evidence_class=CLASS_B_FINITE_DOMAIN),
        )
        rep = evaluate_parametric_sbean(doc)
        self.assertTrue(rep.all_instances_verified)
        self.assertEqual(rep.domain_cardinality, 12)
        self.assertLessEqual(rep.max_memory_bytes_peak, 4096)
        self.assertFalse(rep.universal_claim_allowed)

    def test_arithmetic_circuit_variants_class_b(self) -> None:
        for variant in ("horner", "karatsuba", "winograd_f23"):
            with self.subTest(variant=variant):
                doc = build_parametric_sbean(
                    race="GEN03",
                    evidence_class=CLASS_B_FINITE_DOMAIN,
                    payload=sample_circuit_payload(
                        variant=variant, evidence_class=CLASS_B_FINITE_DOMAIN
                    ),
                )
                rep = evaluate_parametric_sbean(doc)
                self.assertTrue(rep.all_instances_verified)
                self.assertEqual(rep.variant, variant)
                self.assertFalse(rep.universal_claim_allowed)
                self.assertEqual(rep.proof_scope, "empirical_sampled_generalisation")


class TestClassCEvidenceAndLean(unittest.TestCase):
    def test_class_c_accepts_valid_theorem_and_clean_axioms(self) -> None:
        thm = f"{PILOT_LEAN_NS}.strassenMuls_le_naiveMuls"
        doc = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_C_UNIVERSAL_THEOREM,
            payload=sample_matmul_strassen_payload(
                evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                lean_proof={"theorem_name": thm, "axioms_output": _clean_axioms(thm, "propext")},
            ),
        )
        rep = evaluate_parametric_sbean(doc)
        self.assertEqual(rep.proof_scope, "universal_lean_theorem")
        self.assertTrue(rep.universal_claim_allowed)
        self.assertEqual(rep.lean_theorem_name, thm)
        self.assertEqual(rep.lean_axioms, ("propext",))

    @unittest.skipIf(shutil.which("lake") is None, "lake unavailable")
    def test_live_lean_class_c_verification(self) -> None:
        cases = (
            (
                lambda t: sample_matmul_strassen_payload(
                    evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                    lean_proof={"theorem_name": t},
                ),
                f"{PILOT_LEAN_NS}.strassenMuls_lt_naiveMuls",
            ),
            (
                lambda t: sample_attention_tiled_payload(
                    evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                    lean_proof={"theorem_name": t},
                ),
                f"{PILOT_LEAN_NS}.tiled_io_upper_bound",
            ),
            (
                lambda t: sample_circuit_payload(
                    variant="horner",
                    evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                    lean_proof={"theorem_name": t},
                ),
                f"{PILOT_LEAN_NS}.hornerEval_eq_polyEvalDirect",
            ),
            (
                lambda t: sample_circuit_payload(
                    variant="karatsuba",
                    evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                    lean_proof={"theorem_name": t},
                ),
                f"{PILOT_LEAN_NS}.karatsuba_two_term_identity",
            ),
        )
        for builder, thm in cases:
            with self.subTest(theorem=thm):
                doc = build_parametric_sbean(
                    race="GEN-L3",
                    evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                    payload=builder(thm),
                )
                rep = evaluate_parametric_sbean(doc, verify_with_lean=True)
                self.assertTrue(rep.all_instances_verified)
                self.assertTrue(rep.universal_claim_allowed)
                self.assertTrue(
                    set(rep.lean_axioms).issubset({"propext", "Classical.choice", "Quot.sound"})
                )


class TestFailClosedRejections(unittest.TestCase):
    def test_reject_class_b_claiming_class_c_without_proof(self) -> None:
        doc = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_C_UNIVERSAL_THEOREM,
            payload=sample_matmul_strassen_payload(
                evidence_class=CLASS_C_UNIVERSAL_THEOREM, lean_proof=None
            ),
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "evidence_escalation")

    def test_reject_header_payload_evidence_mismatch(self) -> None:
        payload = sample_matmul_strassen_payload(evidence_class=CLASS_C_UNIVERSAL_THEOREM)
        doc = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_B_FINITE_DOMAIN,
            payload=payload,
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "evidence_escalation")

    def test_reject_class_c_proof_scope_spoofing(self) -> None:
        payload = sample_matmul_strassen_payload(evidence_class=CLASS_B_FINITE_DOMAIN)
        payload["proof_scope"] = "universal_lean_theorem"
        doc = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_B_FINITE_DOMAIN,
            payload=payload,
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "evidence_escalation")

    def test_reject_winograd_class_c_without_registered_theorem(self) -> None:
        thm = f"{PILOT_LEAN_NS}.karatsuba_two_term_identity"
        doc = build_parametric_sbean(
            race="GEN03",
            evidence_class=CLASS_C_UNIVERSAL_THEOREM,
            payload=sample_circuit_payload(
                variant="winograd_f23",
                evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                lean_proof={"theorem_name": thm, "axioms_output": _clean_axioms(thm)},
            ),
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "unregistered_theorem")

    def test_reject_forbidden_axioms(self) -> None:
        thm = f"{PILOT_LEAN_NS}.hornerEval_eq_polyEvalDirect"
        for bad_axioms in (
            "propext, sorryAx",
            "propext, Lean.ofReduceBool",
            "propext, Lean.trustCompiler",
            "propext, CustomUnsafeAxiom",
        ):
            with self.subTest(bad_axioms=bad_axioms):
                res = verify_lean_axioms_text(thm, _clean_axioms(thm, bad_axioms))
                self.assertFalse(res.ok)
                doc = build_parametric_sbean(
                    race="GEN03",
                    evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                    payload=sample_circuit_payload(
                        variant="horner",
                        evidence_class=CLASS_C_UNIVERSAL_THEOREM,
                        lean_proof={
                            "theorem_name": thm,
                            "axioms_output": _clean_axioms(thm, bad_axioms),
                        },
                    ),
                )
                with self.assertRaises(SBeanError) as ctx:
                    evaluate_parametric_sbean(doc)
                self.assertEqual(ctx.exception.rejection_category, "forbidden_axiom")

    def test_reject_unbounded_recursion_kind(self) -> None:
        payload = sample_matmul_strassen_payload()
        payload["recursion"]["recursion_kind"] = "unbounded"
        doc = build_parametric_sbean(
            race="GEN01", evidence_class=CLASS_B_FINITE_DOMAIN, payload=payload
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "unbounded_recursion")

    def test_reject_zero_step_decrease(self) -> None:
        payload = sample_matmul_strassen_payload()
        payload["recursion"]["step_decrease"] = 0
        doc = build_parametric_sbean(
            race="GEN01", evidence_class=CLASS_B_FINITE_DOMAIN, payload=payload
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "unbounded_recursion")

    def test_reject_missing_constraints(self) -> None:
        payload = sample_attention_tiled_payload()
        payload["constraints"] = []
        doc = build_parametric_sbean(
            race="GEN02", evidence_class=CLASS_B_FINITE_DOMAIN, payload=payload
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "missing_constraints")

    def test_reject_violated_sram_constraint(self) -> None:
        payload = sample_attention_tiled_payload()
        payload["domain"]["params"]["sram_cap"] = {"values": [512]}
        doc = build_parametric_sbean(
            race="GEN02", evidence_class=CLASS_B_FINITE_DOMAIN, payload=payload
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "constraint_violated")

    def test_reject_class_a_with_multiple_instances(self) -> None:
        doc = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_A_INSTANCE,
            payload=sample_matmul_strassen_payload(
                evidence_class=CLASS_A_INSTANCE, k_max=2
            ),
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "evidence_class_violation")

    def test_reject_memorisation_key(self) -> None:
        payload = sample_matmul_strassen_payload()
        payload["metadata"] = {"lookup": {"0": 1}}
        doc = build_parametric_sbean(
            race="GEN01", evidence_class=CLASS_B_FINITE_DOMAIN, payload=payload
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(doc)
        self.assertEqual(ctx.exception.rejection_category, "memorisation_key")

    def test_reject_duplicate_json_key(self) -> None:
        raw = (
            "#@sbean version=2\n"
            "#@kind alg_param\n"
            "#@profile rtz-alg-param-v1\n"
            "#@race GEN01\n"
            "#@spec_version 1\n"
            "#@parent none\n"
            f"#@evidence_class {CLASS_B_FINITE_DOMAIN}\n"
            '{"schema_version": "rtz-alg-param-v1", "schema_version": "rtz-alg-param-v1"}\n'
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(raw)
        self.assertEqual(ctx.exception.rejection_category, "duplicate_key")

    def test_reject_unsafe_expr_call_and_float(self) -> None:
        with self.assertRaises(SBeanError):
            parse_and_eval_expr("__import__('os').system('id')", {"n": 4})
        with self.assertRaises(SBeanError):
            parse_and_eval_expr("n ** 100", {"n": 2})
        raw = build_parametric_sbean(
            race="GEN01",
            evidence_class=CLASS_B_FINITE_DOMAIN,
            payload=json.loads(
                json.dumps(sample_matmul_strassen_payload()).replace('"max": 2', '"max": 2.5')
            ),
        )
        with self.assertRaises(SBeanError) as ctx:
            evaluate_parametric_sbean(raw)
        self.assertEqual(ctx.exception.rejection_category, "forbidden_float")


if __name__ == "__main__":
    unittest.main()
