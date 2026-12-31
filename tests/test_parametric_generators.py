# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools.parametric_generators."""

from __future__ import annotations

import unittest

from tools import parametric_generators as pg


class TestParametricGenerators(unittest.TestCase):
    def test_contention_coupled_joint_comm_avoids_gap_zero(self) -> None:
        inst = pg.generate_contention_coupled_joint_comm(seed=101, num_ranks=4, tasks_per_rank=3)
        self.assertTrue(inst["contention_coupled"])
        self.assertGreater(inst["gap_above_lb_est"], 0)
        self.assertTrue(inst["quality_ok"])
        # Reproducible for identical seed
        inst2 = pg.generate_contention_coupled_joint_comm(seed=101, num_ranks=4, tasks_per_rank=3)
        self.assertEqual(inst["fingerprint"], inst2["fingerprint"])

    def test_group_quant_and_sparse24_portfolio_reference(self) -> None:
        gq = pg.generate_group_quant_linear_portfolio(seed=202, n_in=24, n_out=16)
        self.assertTrue(gq["quality_ok"])
        self.assertLessEqual(gq["reference_ops"], min(gq["direct_ops"], gq["tellegen_ops"]))
        self.assertEqual(
            gq["equivalence"]["structural_method"],
            "heuristic_only_not_complete_semantic_equivalence",
        )
        # Transpose shares exact canonical-or-transpose fingerprint!
        t_mat = [list(c) for c in zip(*gq["matrix"])]
        eq_t = pg.matrix_equivalence_fingerprint(t_mat)
        self.assertEqual(
            gq["equivalence"]["exact_canonical_or_transpose_sha256"],
            eq_t["exact_canonical_or_transpose_sha256"],
        )

        sp = pg.generate_sparse_24_linear_circuit(seed=303, n_in=24, n_out=16)
        self.assertTrue(sp["quality_ok"])

    def test_bitwise_controlled_shift_algebraic_reference(self) -> None:
        bw = pg.generate_bitwise_controlled_shift(width=8, shift_amount=1)
        self.assertEqual(bw["baseline_cost"], 25)
        self.assertEqual(bw["reference_cost"], 23)
        self.assertTrue(bw["quality_ok"])

    def test_all_13_registered_parametric_generators(self) -> None:
        self.assertEqual(len(pg.PARAMETRIC_GENERATOR_REGISTRY), 13)
        samples = [
            pg.generate_fusion_remat_dag(seed=401, num_stages=8),
            pg.generate_dynamic_mask_cover(seed=402, grid_size=8),
            pg.generate_graph_elimination_ad(seed=403, num_intermediates=6),
            pg.generate_hierarchical_merge_dag(seed=404, num_shards=8),
            pg.generate_branching_state_recovery(seed=405, depth=5),
            pg.generate_bitwise_codec_instance(seed=406, length=64),
            pg.generate_exact_tiling_packed(seed=407, num_experts=4),
            pg.generate_exact_lowprec_decomp(a_bits=4, b_bits=4),
            pg.generate_unbiased_estimator_spec(seed=409, n_items=8, k_samples=2),
        ]
        for s in samples:
            self.assertTrue(s["quality_ok"], f"Failed quality_ok for {s['family']}: {s}")
            self.assertTrue(len(s["fingerprint"]) == 64)


if __name__ == "__main__":
    unittest.main()
