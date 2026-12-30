# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the 11-state saturation audit, challenge health report, and Wave D adapters."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import unittest

from search.wave_d_adapters import (
    CommCompSpec,
    CommCompTask,
    HierOp,
    HierScheduleSpec,
    PolyDAGNode,
    PolyDAGSpec,
    benchmark_wave_d_nontriviality,
    evaluate_comm_comp_schedule,
    evaluate_hier_schedule,
    evaluate_poly_dag,
    greedy_comm_comp_search,
    greedy_hier_schedule_search,
    greedy_poly_dag_search,
    lns_comm_comp_search,
    lns_hier_schedule_search,
    map_elites_comm_comp_search,
    map_elites_hier_schedule_search,
    sa_comm_comp_search,
    sa_hier_schedule_search,
    sa_poly_dag_search,
)
from tools.saturation_audit import (
    NAMED_WAVE_C_FAMILIES,
    OPERATIONAL_STATUSES,
    SCIENTIFIC_STATES_11,
    build_challenge_health_report,
    classify_scientific_state_11,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
HEALTH_REPORT_PATH = REPO_ROOT / "challenges" / "challenge_health_report.json"


class TestSaturationAudit11State(unittest.TestCase):
    def test_11_state_taxonomy_and_strict_proven_vs_suspected_invariant(self) -> None:
        self.assertEqual(len(SCIENTIFIC_STATES_11), 11)
        # Analytical bound matching incumbent WITHOUT Lean theorem -> SUSPECTED_OPTIMAL, never PROVEN_OPTIMAL.
        s = classify_scientific_state_11(
            headroom_status="HEADROOM_UNKNOWN",
            lean_lower_bound=None,
            lean_lower_bound_theorem=None,
            analytical_lb={"value": 48, "method": "commsched_port_and_min_edge_cut", "lean_certified": False},
            incumbent_cost=48,
            baseline_cost=120,
            reference_cost=48,
            verified_event_count=0,
            distinct_owner_count=0,
            pending_verification_count=None,
            awaiting_publication_count=None,
            representation_limited_reason=None,
            has_witness_beat_ref=False,
            days_since_improvement=None,
        )
        self.assertEqual(s, "SUSPECTED_OPTIMAL")

        # Matching Lean theorem + bound -> PROVEN_OPTIMAL.
        p = classify_scientific_state_11(
            headroom_status="PROVEN_OPTIMAL",
            lean_lower_bound=5,
            lean_lower_bound_theorem="RaceToZero.Families.PolyApproxLowerBound.ml061_1_lower_bound_5",
            analytical_lb=None,
            incumbent_cost=5,
            baseline_cost=16,
            reference_cost=8,
            verified_event_count=2,
            distinct_owner_count=1,
            pending_verification_count=0,
            awaiting_publication_count=0,
            representation_limited_reason=None,
            has_witness_beat_ref=False,
            days_since_improvement=0.5,
        )
        self.assertEqual(p, "PROVEN_OPTIMAL")

        # Pending verification and publication stay distinct from optimal/plateau.
        self.assertEqual(
            classify_scientific_state_11(
                headroom_status="HEADROOM_DEMONSTRATED",
                lean_lower_bound=None,
                lean_lower_bound_theorem=None,
                analytical_lb=None,
                incumbent_cost=40,
                baseline_cost=80,
                reference_cost=50,
                verified_event_count=0,
                distinct_owner_count=0,
                pending_verification_count=2,
                awaiting_publication_count=0,
                representation_limited_reason=None,
                has_witness_beat_ref=True,
                days_since_improvement=None,
            ),
            "AWAITING_VERIFICATION",
        )
        self.assertEqual(
            classify_scientific_state_11(
                headroom_status="HEADROOM_DEMONSTRATED",
                lean_lower_bound=None,
                lean_lower_bound_theorem=None,
                analytical_lb=None,
                incumbent_cost=40,
                baseline_cost=80,
                reference_cost=50,
                verified_event_count=0,
                distinct_owner_count=0,
                pending_verification_count=0,
                awaiting_publication_count=1,
                representation_limited_reason=None,
                has_witness_beat_ref=True,
                days_since_improvement=None,
            ),
            "AWAITING_PUBLICATION",
        )
        self.assertEqual(
            classify_scientific_state_11(
                headroom_status="VERIFIER_LIMITED",
                lean_lower_bound=None,
                lean_lower_bound_theorem=None,
                analytical_lb=None,
                incumbent_cost=102,
                baseline_cost=145,
                reference_cost=102,
                verified_event_count=1,
                distinct_owner_count=1,
                pending_verification_count=0,
                awaiting_publication_count=0,
                representation_limited_reason=None,
                has_witness_beat_ref=False,
                days_since_improvement=0.1,
            ),
            "VERIFIER_LIMITED",
        )
        self.assertEqual(
            classify_scientific_state_11(
                headroom_status="POTENTIALLY_VERIFIER_LIMITED",
                lean_lower_bound=None,
                lean_lower_bound_theorem=None,
                analytical_lb=None,
                incumbent_cost=292,
                baseline_cost=476,
                reference_cost=292,
                verified_event_count=1,
                distinct_owner_count=1,
                pending_verification_count=0,
                awaiting_publication_count=0,
                representation_limited_reason=None,
                has_witness_beat_ref=False,
                days_since_improvement=0.1,
            ),
            "REPRESENTATION_LIMITED",
        )
        # 3+ events from 2+ contributors without lower bound -> SEARCH_PLATEAU (never PROVEN_OPTIMAL).
        self.assertEqual(
            classify_scientific_state_11(
                headroom_status="HEADROOM_DEMONSTRATED",
                lean_lower_bound=None,
                lean_lower_bound_theorem=None,
                analytical_lb=None,
                incumbent_cost=20,
                baseline_cost=50,
                reference_cost=30,
                verified_event_count=4,
                distinct_owner_count=2,
                pending_verification_count=0,
                awaiting_publication_count=0,
                representation_limited_reason=None,
                has_witness_beat_ref=True,
                days_since_improvement=0.1,
            ),
            "SEARCH_PLATEAU",
        )

    def test_synthetic_ledger_metrics_first_vs_subsequent_and_contributors(self) -> None:
        open_doc = {
            "races": [
                {
                    "race_id": "ML057",
                    "spec_version": 1,
                    "checker_family": "FusionRematDAG",
                    "alg_block": "fusion_remat_dag",
                    "lifecycle_state": "open",
                    "cases": [
                        {
                            "case_id": "ML057-1",
                            "baseline_cost": 100,
                            "reference_cost": 40,
                            "headroom_status": "HEADROOM_UNKNOWN",
                            "spec_data": {
                                "load_unit_cost": 2,
                                "store_unit_cost": 2,
                                "nodes": [
                                    {"id": 0, "size": 9, "is_input": True, "is_output": False},
                                    {"id": 1, "size": 6, "is_input": False, "is_output": True},
                                ],
                            },
                        }
                    ],
                }
            ]
        }
        events = [
            {
                "type": "plan_evaluated",
                "event_id": "e1",
                "case_costs": {"ML057-1": 36},
                "owner_id": 101,
                "agent_id": "a1",
                "authorship_mode": "agent",
                "recorded_at": "2026-12-29T10:00:00Z",
            },
            {
                "type": "plan_evaluated",
                "event_id": "e2",
                "case_costs": {"ML057-1": 32},
                "owner_id": 202,
                "agent_id": "a2",
                "authorship_mode": "ai_assisted",
                "recorded_at": "2026-12-29T11:00:00Z",
            },
        ]
        rep = build_challenge_health_report(
            open_races_doc=open_doc,
            ledger_events=events,
            generated_at_utc="2026-12-29T12:00:00Z",
        )
        ps = rep["portfolio_summary"]
        self.assertEqual(ps["first_discoveries_total"], 1)
        self.assertEqual(ps["subsequent_discoveries_total"], 1)
        self.assertEqual(ps["distinct_contributors_count"], 2)
        self.assertEqual(ps["aggregate_improvement_vs_ref_abs"], 8)
        self.assertEqual(ps["aggregate_improvement_vs_ref_pct"], 20.0)
        d = rep["wave_c_12_family_diagnosis"]["ML057"]
        self.assertEqual(d["analytical_lbs"], [30])
        self.assertEqual(d["gaps_to_analytical_lb"], [2])
        self.assertEqual(d["scientific_state_counts"], {"ACTIVE_SEARCH": 1})
        self.assertIn("open", OPERATIONAL_STATUSES)

    def test_generated_challenge_health_report_exists_and_covers_wave_c(self) -> None:
        self.assertTrue(HEALTH_REPORT_PATH.is_file(), "challenges/challenge_health_report.json must exist")
        rep = json.loads(HEALTH_REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(rep["schema_version"], "rtz-challenge-health-report-v1")
        self.assertEqual(rep["taxonomy"]["scientific_states_11"], list(SCIENTIFIC_STATES_11))
        self.assertEqual(sum(rep["counts_by_scientific_state"].values()), rep["portfolio_summary"]["total_cases"])
        self.assertEqual(rep["portfolio_summary"]["total_races"], 229)
        self.assertEqual(rep["portfolio_summary"]["total_cases"], 687)
        self.assertTrue(rep["saturation_gate_check"]["ok"])
        # All 12 named Wave C families must be explicitly diagnosed.
        for rid in NAMED_WAVE_C_FAMILIES:
            self.assertIn(rid, rep["wave_c_12_family_diagnosis"])
        # Verify key exact findings stay honest.
        diag = rep["wave_c_12_family_diagnosis"]
        self.assertEqual(diag["ML024"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML081"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML031"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML053"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML065"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML066"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML085"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML057"]["gaps_to_analytical_lb"], [6, 12, 18])
        # ML032 edge-cost-2 finding must be transparently recorded (NEVER misclassified PROVEN_OPTIMAL).
        self.assertEqual(diag["ML032"]["gaps_to_analytical_lb"], [0, 0, 0])
        self.assertEqual(diag["ML032"]["unit_edge_naive_gaps"], [12, 30, 56])
        self.assertEqual(diag["ML032"]["diagnosis"], "PROVEN_OPTIMAL")
        self.assertEqual(diag["ML032"]["verified_lean_lbs"], [48, 110, 196])
        self.assertIn("spec_discrepancy_note", diag["ML032"])
        # No unproved suspected optimal case may leak into proven_optimal_case_ids.
        self.assertTrue(set(rep["proven_optimal_case_ids"]).isdisjoint(set(rep["suspected_optimal_case_ids"])))
        # Thresholds object present and complete.
        for key in ("stage_wave_d", "review_wave_d", "release_wave_d", "observed", "recommended_action"):
            self.assertIn(key, rep["wave_release_thresholds"])


class TestWaveDAdapters(unittest.TestCase):
    def test_poly_dag_rejects_even_output_and_sa_beats_greedy_on_rectangular_case(self) -> None:
        spec = PolyDAGSpec(
            m=4,
            n=1,
            spectral_intervals=((Fraction(1, 2), Fraction(1)),),
            eps_max=Fraction(3, 5),
            deriv_max=Fraction(10),
            norm_max=Fraction(6),
            max_live_mem=64,
        )
        # Reject even (gram_r) output.
        bad = evaluate_poly_dag(
            spec,
            [PolyDAGNode("rect", "input"), PolyDAGNode("gram_r", "gram_right", args=(0,))],
            out_idx=1,
        )
        self.assertFalse(bad["valid"])

        bench = benchmark_wave_d_nontriviality("poly_dag_approx", spec, budget=50, seed=7)
        # Naive fixed-left greedy pays m^2*n = 16 per gram/mul_gr (= 32+), while right-side pays m*n^2 + n^3 + m*n^2 = 9!
        self.assertIsNotNone(bench["greedy_cost"])
        self.assertIsNotNone(bench["best_advanced_cost"])
        self.assertLess(bench["best_advanced_cost"], bench["greedy_cost"])
        self.assertFalse(bench["greedy_trivialized"])
        # Determinism check.
        r1 = sa_poly_dag_search(spec, budget=30, seed=11)
        r2 = sa_poly_dag_search(spec, budget=30, seed=11)
        self.assertEqual(r1["best_cost"], r2["best_cost"])

    def test_hier_schedule_rejects_bad_order_and_meta_beats_naive_greedy(self) -> None:
        ops = (
            HierOp(0, size=3, deps=(), is_input=True),
            HierOp(1, size=3, deps=(), is_input=True),
            HierOp(2, size=3, deps=(), is_input=True),
            HierOp(3, size=3, deps=(0,), recompute_cost=1),
            HierOp(4, size=3, deps=(1,), recompute_cost=1),
            HierOp(5, size=3, deps=(2,), recompute_cost=1),
            HierOp(6, size=3, deps=(3, 4), recompute_cost=1),
            HierOp(7, size=3, deps=(5, 3), recompute_cost=1),
            HierOp(8, size=3, deps=(6, 7), is_output=True),
        )
        spec = HierScheduleSpec(
            ops=ops,
            reg_cap=9,
            sram_cap=9,
            reg_sram_cost=1,
            sram_hbm_cost=6,
            allow_recompute=True,
        )
        # Non-topological order must fail.
        self.assertFalse(evaluate_hier_schedule(spec, [8, 0, 1, 2, 3, 4, 5, 6, 7])["valid"])
        bench = benchmark_wave_d_nontriviality("hier_schedule", spec, budget=80, seed=3)
        g = greedy_hier_schedule_search(spec)
        sa = sa_hier_schedule_search(spec, budget=80, seed=3)
        me = map_elites_hier_schedule_search(spec, budget=80, seed=3)
        lns = lns_hier_schedule_search(spec, budget=80, seed=3)
        self.assertTrue(g["feasible"])
        self.assertTrue(sa["feasible"] and me["feasible"] and lns["feasible"])
        self.assertLessEqual(bench["best_advanced_cost"], bench["greedy_cost"])
        # Re-check determinism.
        self.assertEqual(sa["best_cost"], sa_hier_schedule_search(spec, budget=80, seed=3)["best_cost"])

    def test_comm_comp_schedule_rejects_bad_order_and_overlap_beats_serialized_greedy(self) -> None:
        tasks = (
            CommCompTask("c0", "compute", rank=0, src_rank=0, duration=10),
            CommCompTask("c1", "compute", rank=1, src_rank=1, duration=10),
            CommCompTask("t01", "transfer", rank=1, src_rank=0, duration=6, deps=("c0",), chunk=0),
            CommCompTask("t10", "transfer", rank=0, src_rank=1, duration=6, deps=("c1",), chunk=1),
            CommCompTask("d0", "compute", rank=0, src_rank=0, duration=8, deps=("t10",)),
            CommCompTask("d1", "compute", rank=1, src_rank=1, duration=8, deps=("t01",)),
        )
        spec = CommCompSpec(num_ranks=2, port_limit=1, alpha=2, tasks=tasks)
        # Missing dependency order rejected.
        self.assertFalse(evaluate_comm_comp_schedule(spec, ["t01", "c0", "c1", "t10", "d0", "d1"])["valid"])

        bench = benchmark_wave_d_nontriviality("comm_comp_schedule", spec, budget=50, seed=5)
        self.assertFalse(bench["greedy_trivialized"])
        self.assertLess(bench["best_advanced_cost"], bench["greedy_cost"])
        # Confirm greedy, SA, MAP-Elites, LNS all produce valid schedules.
        self.assertTrue(greedy_comm_comp_search(spec)["feasible"])
        self.assertTrue(sa_comm_comp_search(spec, budget=40, seed=5)["feasible"])
        self.assertTrue(map_elites_comm_comp_search(spec, budget=40, seed=5)["feasible"])
        self.assertTrue(lns_comm_comp_search(spec, budget=40, seed=5)["feasible"])


if __name__ == "__main__":
    unittest.main()
