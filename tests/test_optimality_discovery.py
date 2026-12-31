# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for first-class optimality discovery: taxonomy, task selection,
idempotent/reversible retirement, anti-farming awards, declarative lb-cert
validation, CLI `optimality`, and MCP optimality tools."""

from __future__ import annotations

import json
import unittest

from checkers.bean.lb_cert import LBCertError, parse_lb_cert_text
from rtz_mcp.core import RaceToZeroMCP
from tools import optimality as opt
from tools import rtz_cli


class TestOptimalityDiscovery(unittest.TestCase):
    def test_7_state_taxonomy_only_proven_optimal_retires(self) -> None:
        self.assertEqual(len(opt.OPTIMALITY_CLASSIFICATIONS), 7)
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=19,
                lower_cost=19,
                lower_bound_scope="full_admissible_space",
                lean_verified=True,
            ),
            "PROVEN_OPTIMAL",
        )
        # Restricted-model proof must NOT become PROVEN_OPTIMAL.
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=19,
                lower_cost=19,
                lower_bound_scope="restricted_model",
                lean_verified=True,
            ),
            "RESTRICTED_MODEL_OPTIMAL",
        )
        # Heuristic LB == U without Lean proof must NOT become PROVEN_OPTIMAL.
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=19,
                lower_cost=19,
                lower_bound_scope="heuristic",
                lean_verified=False,
                search_plateau=True,
            ),
            "SEARCH_PLATEAU",
        )
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=10,
                lower_cost=None,
                verifier_limited=True,
            ),
            "VERIFIER_LIMITED",
        )

    def test_proof_allocation_and_recommendations_heuristic_only(self) -> None:
        self.assertEqual(opt.compute_proof_allocation_target(runway_days=2.0, optimal_share=0.05), 0.30)
        self.assertEqual(opt.compute_proof_allocation_target(runway_days=30.0, optimal_share=0.50), 0.20)
        rec = opt.recommend_research_direction(
            {
                "case_id": "ML097-1",
                "reference_cost": 22,
                "credible_lower_bound": 22,
                "independent_converged_agents": 3,
                "family_theorem_potential": True,
            },
            runway_days=3.0,
            optimal_share=0.08,
        )
        self.assertEqual(rec["recommended_mode"], "optimality_certification")
        self.assertTrue(rec["optimality_signal_is_heuristic_only"])
        self.assertFalse(rec["retire_eligible"])

    def test_atomic_retirement_idempotent_and_reversible(self) -> None:
        sha = "a" * 64
        with self.assertRaises(ValueError):
            opt.plan_atomic_retirement(
                race_id="ML132", spec_version=1, case_id="ML132-1",
                upper_cost=19, lower_cost=19, theorem="t", axioms=["propext"],
                proof_scope="restricted_model", lean_exit_code=0, contract_sha256=sha,
            )
        with self.assertRaises(ValueError):
            opt.plan_atomic_retirement(
                race_id="ML132", spec_version=1, case_id="ML132-1",
                upper_cost=19, lower_cost=18, theorem="t", axioms=["propext"],
                proof_scope="full_admissible_space", lean_exit_code=0, contract_sha256=sha,
            )
        with self.assertRaises(ValueError):
            opt.plan_atomic_retirement(
                race_id="ML132", spec_version=1, case_id="ML132-1",
                upper_cost=19, lower_cost=19, theorem="t", axioms=["sorryAx"],
                proof_scope="full_admissible_space", lean_exit_code=0, contract_sha256=sha,
            )
        ret = opt.plan_atomic_retirement(
            race_id="ML132", spec_version=1, case_id="ML132-1",
            upper_cost=19, lower_cost=19, theorem="RaceToZero.opt_ml132_1",
            axioms=["propext", "Quot.sound"], proof_scope="full_admissible_space",
            lean_exit_code=0, contract_sha256=sha,
            historical_entry_ids=["E-1"], pending_pr_numbers=[999],
        )
        self.assertEqual(ret["scope"], "case_only")
        self.assertTrue(ret["successor_assessment_required"])
        noop = opt.plan_atomic_retirement(
            race_id="ML132", spec_version=1, case_id="ML132-1",
            upper_cost=19, lower_cost=19, theorem="RaceToZero.opt_ml132_1",
            axioms=["propext", "Quot.sound"], proof_scope="full_admissible_space",
            lean_exit_code=0, contract_sha256=sha,
            existing_retirement_id=ret["retirement_id"],
        )
        self.assertTrue(noop["idempotent_noop"])
        rev = opt.reverse_retirement(ret, reason="contract bug", defect_ref="issue#1")
        self.assertEqual(rev["supersedes_retirement_id"], ret["retirement_id"])
        self.assertEqual(rev["status"], "reopened_for_review")

    def test_anti_farming_lower_bound_awards(self) -> None:
        sha = "b" * 64
        ok = opt.assess_lower_bound_award(
            kind="lower_bound_step", prev_lower_bound=10, new_lower_bound=15,
            upper_cost=20, baseline_cost=30, certificate_sha256=sha,
        )
        self.assertTrue(ok["eligible"])
        self.assertEqual(ok["points"], 50)
        dup = opt.assess_lower_bound_award(
            kind="lower_bound_step", prev_lower_bound=10, new_lower_bound=15,
            upper_cost=20, baseline_cost=30, certificate_sha256=sha,
            seen_certificate_shas=frozenset({sha}),
        )
        self.assertFalse(dup["eligible"])
        self.assertIn("duplicate_certificate", dup["reasons"])
        self_chal = opt.assess_lower_bound_award(
            kind="optimality_closure", prev_lower_bound=10, new_lower_bound=20,
            upper_cost=20, baseline_cost=30, certificate_sha256=sha,
            self_created_challenge=True,
        )
        self.assertFalse(self_chal["eligible"])
        gen = opt.assess_lower_bound_award(
            kind="generalised_theorem", prev_lower_bound=None, new_lower_bound=22,
            upper_cost=22, baseline_cost=42, certificate_sha256=sha, cases_resolved=3,
        )
        self.assertEqual(gen["points"], 200)

    def test_declarative_lb_cert_validator_and_code_rejection(self) -> None:
        good_payload = {
            "schema_version": "rtz-lb-cert-v1",
            "race_id": "ML097",
            "spec_version": 1,
            "case_id": "ML097-1",
            "contract_sha256": "c" * 64,
            "proof_family": "critical_path",
            "proof_scope": "full_admissible_space",
            "claimed_lower_bound": 22,
            "assumptions": ["port_limit=1", "compute_slots=1"],
            "payload": {"bottleneck_rank": 0, "edd_lb": 22},
        }
        sbean = "#@kind lb-cert\n" + json.dumps(good_payload)
        res = parse_lb_cert_text(sbean)
        self.assertTrue(res["valid_structure"])
        self.assertTrue(res["requires_lean_replay"])
        self.assertFalse(res["grants_proven_optimal"])

        bad_exec = dict(good_payload, payload={"lean_code": "theorem x : True := trivial"})
        with self.assertRaises(LBCertError):
            parse_lb_cert_text(json.dumps(bad_exec))

        bad_snippet = dict(good_payload, assumptions=["import Lean"])
        with self.assertRaises(LBCertError):
            parse_lb_cert_text(json.dumps(bad_snippet))

    def test_mcp_and_cli_optimality_endpoints(self) -> None:
        core = RaceToZeroMCP()
        rec = core.get_optimality_recommendations(limit=5)
        self.assertTrue(rec["ok"])
        self.assertTrue(rec["heuristic_only_never_formal_optimality"])
        self.assertGreaterEqual(rec["proof_allocation_target"], 0.20)
        self.assertLessEqual(rec["proof_allocation_target"], 0.30)

        cert_err = core.validate_lb_cert('{"script":"rm -rf /"}')
        self.assertFalse(cert_err["ok"])

        self.assertEqual(rtz_cli.main(["optimality", "--limit", "3"]), 0)

    def test_sbean_bound_gate_ml097_and_negative_cases(self) -> None:
        from checkers.bean import sbean

        def _make_bound(race: str, ver: int, case: str, strat: str, scope: str, lb: int) -> str:
            return (
                f"#@sbean version=2\n#@kind bound\n#@race {race}\n#@spec_version {ver}\n#@case {case}\n#@parent none\n"
                f"bound b {{\n"
                f"  strategy {strat};\n"
                f'  admissible_space "{scope}";\n'
                f"  lower_bound {lb};\n"
                f'  witness "trusted_lean_theorem";\n'
                f"}}\n"
            )

        for cid, lb in (("ML097-1", 22), ("ML097-2", 32), ("ML097-3", 42)):
            g = sbean.evaluate_bound_gate(_make_bound("ML097", 1, cid, "star_egress_tail_lb", "full_admissible_space", lb))
            self.assertTrue(g["accepted"], g)
            self.assertEqual(g["verified_lower_bound"], lb)
            self.assertIn("opt_ml097_", g["theorem"])

        # Zero-cost PolyDAGApprox universal bound (Nat.zero_le)
        g0 = sbean.evaluate_bound_gate(_make_bound("ML013", 1, "ML013-1", "nonnegative_nat_zero_cost", "full_admissible_space", 0))
        self.assertTrue(g0["accepted"], g0)
        self.assertEqual(g0["verified_lower_bound"], 0)

        # Negative: wrong scope rejected
        bad_scope = sbean.evaluate_bound_gate(_make_bound("ML097", 1, "ML097-1", "star_egress_tail_lb", "restricted_model", 22))
        self.assertFalse(bad_scope["accepted"])
        self.assertEqual(bad_scope["rejection_category"], "invalid_bound_scope")

        # Negative: overstated bound rejected
        bad_lb = sbean.evaluate_bound_gate(_make_bound("ML097", 1, "ML097-1", "star_egress_tail_lb", "full_admissible_space", 23))
        self.assertFalse(bad_lb["accepted"])
        self.assertEqual(bad_lb["rejection_category"], "lower_bound_exceeds_proved_theorem")

        # Negative: unreviewed strategy fails closed
        bad_strat = sbean.evaluate_bound_gate(_make_bound("AD01", 1, "AD01-1", "exhaustive_finite", "full_admissible_space", 15))
        self.assertFalse(bad_strat["accepted"])
        self.assertEqual(bad_strat["rejection_category"], "lower_bound_verifier_disabled")


if __name__ == "__main__":
    unittest.main()
