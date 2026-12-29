# SPDX-License-Identifier: Apache-2.0
"""CI tests for the 5-domain Safe Bean expressiveness benchmark."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

from checkers.bean.sbean import (
    ALLOWED_BEAN_AST_NODES,
    EXPLICITLY_REJECTED_BEAN_AST_NODES,
)
from search.expressiveness_bench import (
    format_five_domain_markdown,
    run_five_domain_expressiveness_bench,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestFiveDomainExpressivenessBench(unittest.TestCase):
    def test_five_domain_report_metrics_and_invariants(self) -> None:
        report = run_five_domain_expressiveness_bench(seed=42, budget=40, repo_root=REPO_ROOT)
        self.assertEqual(report["schema_version"], "rtz-expressiveness-bench-v2")
        self.assertEqual(report["execution_device"], "cpu_only")
        self.assertFalse(report["gpu_time_claimed"])
        self.assertEqual(len(report["domains"]), 5)

        req_metrics = set(report["required_metrics"])
        self.assertEqual(len(req_metrics), 7)
        by_domain = {d["domain"]: d for d in report["domains"]}
        self.assertEqual(
            set(by_domain.keys()),
            {
                "numerical_linear_algebra",
                "sparse_scheduling_permutations",
                "combinatorial_sorting_topk",
                "ml_training_adaptive_control_flow",
                "graph_classical_dags_and_cubeans",
            },
        )
        for name, d in by_domain.items():
            with self.subTest(domain=name):
                self.assertTrue(req_metrics.issubset(d.keys()))

        # Primitive coverage floor: >= 30/35 concrete bean_ast nodes allowed.
        self.assertGreaterEqual(len(ALLOWED_BEAN_AST_NODES), 30)
        self.assertEqual(len(EXPLICITLY_REJECTED_BEAN_AST_NODES), 5)
        self.assertIn("WhileTileStmt", ALLOWED_BEAN_AST_NODES)
        self.assertIn("SortExpr", ALLOWED_BEAN_AST_NODES)

        # Domain 1: M03 Tier C strictly beats Tier A (80 ops).
        d1 = by_domain["numerical_linear_algebra"]
        obj1 = d1["best_objective_under_equal_budget"]
        self.assertEqual(obj1["tier_a_restricted_template_best"], 80)
        self.assertLess(obj1["tier_b_cse_straightline_best"], obj1["tier_a_restricted_template_best"])
        self.assertLessEqual(obj1["tier_c_expressive_factoring_best"], obj1["tier_b_cse_straightline_best"])
        self.assertEqual(d1["representation_round_trip_success"]["round_trip_rate"], 1.0)
        self.assertIsNotNone(d1["candidate_rejection_reasons"]["m03_compute_bomb"])
        self.assertIsNotNone(d1["candidate_rejection_reasons"]["unsafe_oracle"])

        # Domain 2: N03 v2 all 3 cases round-trip via Safe Bean v2 #@kind alg.
        d2 = by_domain["sparse_scheduling_permutations"]
        self.assertEqual(d2["representation_round_trip_success"]["cases_checked"], 3)
        self.assertEqual(d2["representation_round_trip_success"]["cases_round_tripped"], 3)
        self.assertEqual(d2["representation_round_trip_success"]["round_trip_rate"], 1.0)
        self.assertEqual(d2["best_objective_under_equal_budget"]["baseline_total_cost"], 524)
        self.assertEqual(d2["best_objective_under_equal_budget"]["verified_reference_total_cost"], 208)
        self.assertIsNotNone(d2["candidate_rejection_reasons"]["non_identity_restore"])

        # Domain 3: O02 v1 split_merge, partition_merge, and unsupported_proof_strategy distinction.
        d3 = by_domain["combinatorial_sorting_topk"]
        self.assertTrue(d3["representation_round_trip_success"]["split_merge_sample_ok"])
        self.assertTrue(d3["representation_round_trip_success"]["partition_merge_strided_ok"])
        self.assertTrue(d3["representation_round_trip_success"]["uncertified_valid_syntax_parsed"])
        self.assertEqual(
            d3["candidate_rejection_reasons"]["uncertified_valid_network"],
            "unsupported_proof_strategy",
        )
        self.assertNotEqual(
            d3["candidate_rejection_reasons"]["uncertified_valid_network"],
            "mathematically_incorrect",
        )
        self.assertEqual(
            d3["candidate_rejection_reasons"]["mismatched_cert"],
            "certificate_mismatch",
        )
        self.assertEqual(d3["candidate_rejection_reasons"]["json_disguised_as_sbean"], "invalid_syntax")

        # Domain 4: Bounded WhileTileStmt / SortExpr allowed; unbounded / invalid rejected.
        d4 = by_domain["ml_training_adaptive_control_flow"]
        cov4 = d4["upstream_bean_primitive_coverage"]
        self.assertGreaterEqual(cov4["allowed_ast_nodes"], 30)
        self.assertTrue(cov4["while_tile_bounded_allowed"])
        self.assertTrue(cov4["sort_expr_bounded_allowed"])
        self.assertTrue(cov4["scan_fold_allowed"])
        self.assertIsNotNone(d4["candidate_rejection_reasons"]["unbounded_while_tile"])
        self.assertEqual(d4["candidate_rejection_reasons"]["over_cap_while_tile"], "resource_limit_exceeded")
        self.assertIsNotNone(d4["candidate_rejection_reasons"]["invalid_sort_op"])
        self.assertIsNotNone(d4["candidate_rejection_reasons"]["training_missing_bwd_dag"])

        # Domain 5: Generic #@kind alg DAG + pinned CuBeans 99bbba88.
        d5 = by_domain["graph_classical_dags_and_cubeans"]
        self.assertTrue(d5["representation_round_trip_success"]["dag_parsed_ok"])
        self.assertEqual(
            d5["upstream_bean_primitive_coverage"]["cubeans_pinned_commit"],
            "99bbba880dfc271e740c230f0dfe268a6eadc125",
        )
        self.assertIsNotNone(d5["candidate_rejection_reasons"]["self_referential_dag_cycle"])
        rtx = d5["best_objective_under_equal_budget"]["rtx5070_private_dev_evidence"]
        if rtx is not None:
            self.assertEqual(rtx["classification"], "private_development_evidence_non_competitive")

        md = format_five_domain_markdown(report)
        self.assertIn("numerical_linear_algebra", md)
        self.assertIn("unsupported_proof_strategy", md)

    def test_five_domain_cli(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "search.expressiveness_bench", "--five-domain", "--json"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["schema_version"], "rtz-expressiveness-bench-v2")
        self.assertEqual(len(payload["domains"]), 5)


if __name__ == "__main__":
    unittest.main()
