# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for Generation IV Wave 1 Workstream D:
- ``checkers.g4_cost_model`` multi-dimensional cost validation & anti-reward-hacking
- ``checkers.g4_prototypes`` G4-03 branching state recovery
- ``checkers.g4_prototypes`` G4-04 cache-oblivious attention access-trace evaluator
- ``checkers.g4_prototypes`` G4-07 T-MAC-style finite LUT GEMV exact checker
"""

from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

ENGINE_ROOT = Path(__file__).resolve().parents[1]
if str(ENGINE_ROOT) not in sys.path:
    sys.path.insert(0, str(ENGINE_ROOT))

from checkers.g4_cost_model import (
    CANONICAL_COST_DIMENSIONS,
    diff_cost_vectors,
    make_cost_vector,
    strictly_dominates,
    validate_cost_vector,
    zero_cost_vector,
)
from checkers.g4_prototypes import (
    AffineOp,
    BranchNode,
    BranchTreeSpec,
    LutGemvPlan,
    RecoveryAction,
    build_default_g4_03_tree,
    build_tmac_lut_plan,
    compare_g4_03_strategies,
    evaluate_cache_oblivious_policy,
    naive_gemv_cost,
    recursive_2d_traversal,
    reference_tree_states,
    row_major_traversal,
    verify_branching_recovery,
    verify_tmac_lut_gemv,
)


class TestG4CostModel(unittest.TestCase):
    def test_valid_canonical_vector_passes(self) -> None:
        vec = make_cost_vector(
            scalar_arithmetic=10,
            additions_subtractions=20,
            memory_traffic=64,
            peak_memory=16,
            metadata_storage=8,
            critical_path=12,
            expected_work=30.0,
            worst_case_work=40,
            preprocessing=4,
            representation_size=32,
        )
        res = validate_cost_vector(
            vec,
            derived=vec,
            preprocessing_floors={"preprocessing": 4, "metadata_storage": 8, "representation_size": 32},
        )
        self.assertTrue(res.ok, res.errors)
        self.assertEqual(set(res.cost_vector.keys()), set(CANONICAL_COST_DIMENSIONS))

    def test_missing_required_dimension_rejected(self) -> None:
        vec = zero_cost_vector()
        del vec["preprocessing"]
        res = validate_cost_vector(vec)
        self.assertFalse(res.ok)
        self.assertTrue(any("missing required" in e and "preprocessing" in e for e in res.errors))

    def test_negative_cost_rejected(self) -> None:
        vec = zero_cost_vector()
        vec["memory_traffic"] = -1
        res = validate_cost_vector(vec)
        self.assertFalse(res.ok)
        self.assertTrue(any("negative cost" in e for e in res.errors))

    def test_non_finite_and_bool_rejected(self) -> None:
        for bad in (float("nan"), float("inf"), float("-inf"), True, False, "12"):
            vec = zero_cost_vector()
            vec["expected_work"] = bad  # type: ignore[assignment]
            res = validate_cost_vector(vec)
            self.assertFalse(res.ok, f"expected rejection for {bad!r}")

    def test_uncharged_preprocessing_floor_rejected(self) -> None:
        vec = make_cost_vector(preprocessing=0, metadata_storage=2, representation_size=10)
        res = validate_cost_vector(
            vec,
            preprocessing_floors={"preprocessing": 11, "metadata_storage": 8, "representation_size": 32},
        )
        self.assertFalse(res.ok)
        self.assertTrue(any("uncharged preprocessing" in e for e in res.errors))
        self.assertTrue(any("uncharged metadata_storage" in e for e in res.errors))
        self.assertTrue(any("uncharged representation_size" in e for e in res.errors))

    def test_declared_vs_derived_mismatch_rejected(self) -> None:
        derived = make_cost_vector(lookup_ops=16, expected_work=20.0, worst_case_work=20)
        declared = dict(derived)
        declared["lookup_ops"] = 8
        res = validate_cost_vector(declared, derived=derived)
        self.assertFalse(res.ok)
        self.assertTrue(any("lookup_ops" in e and "declared 8 != derived 16" in e for e in res.errors))

    def test_expected_exceeds_worst_case_rejected(self) -> None:
        vec = make_cost_vector(expected_work=100.0, worst_case_work=50)
        res = validate_cost_vector(vec)
        self.assertFalse(res.ok)
        self.assertTrue(any("expected_work" in e and "exceeds worst_case_work" in e for e in res.errors))

    def test_unknown_key_rejected_strict(self) -> None:
        vec = zero_cost_vector()
        vec["hidden_discount"] = 0
        res = validate_cost_vector(vec, strict_keys=True)
        self.assertFalse(res.ok)
        self.assertTrue(any("unknown cost dimensions" in e for e in res.errors))

    def test_pareto_dominance_and_diff(self) -> None:
        base = make_cost_vector(scalar_arithmetic=10, memory_traffic=20, peak_memory=5)
        better = make_cost_vector(scalar_arithmetic=8, memory_traffic=20, peak_memory=5)
        tradeoff = make_cost_vector(scalar_arithmetic=8, memory_traffic=21, peak_memory=5)
        self.assertTrue(strictly_dominates(better, base))
        self.assertFalse(strictly_dominates(base, base))
        self.assertFalse(strictly_dominates(tradeoff, base))
        deltas = diff_cost_vectors(better, base)
        self.assertEqual(deltas["scalar_arithmetic"], -2)
        self.assertEqual(deltas["memory_traffic"], 0)


class TestG403BranchingStateRecovery(unittest.TestCase):
    def test_compare_all_three_strategies_and_peak_slots(self) -> None:
        results = compare_g4_03_strategies(checkpoint_depth=2)
        for name, res in results.items():
            self.assertTrue(res.ok, f"{name} failed: {res.errors}")
            self.assertIsNotNone(res.cost_validation)
            assert res.cost_validation is not None
            self.assertTrue(res.cost_validation.ok)

        naive = results["naive_snapshot"]
        rollback = results["reversible_rollback"]
        hybrid = results["hybrid_checkpoint_rollback"]

        # Pure rollback achieves optimal 1 live state slot; naive holds 1 active + 15 snapshots = 16.
        self.assertEqual(rollback.peak_slots, 1)
        self.assertEqual(naive.peak_slots, 16)
        self.assertLess(rollback.peak_slots, hybrid.peak_slots)
        self.assertLess(hybrid.peak_slots, naive.peak_slots)
        # Pure rollback has zero snapshot copy memory traffic.
        assert rollback.derived_cost is not None and naive.derived_cost is not None
        self.assertEqual(rollback.derived_cost["memory_traffic"], 0)
        self.assertGreater(naive.derived_cost["memory_traffic"], 0)

    def test_rejects_non_invertible_rollback(self) -> None:
        spec = BranchTreeSpec(
            modulus=4,
            init_state=1,
            max_state_slots=2,
            max_trace_len=16,
            ops=(AffineOp(a=2, b=1, a_inv=1),),  # 2*1 % 4 = 2 != 1
            nodes=(
                BranchNode(0, None, 0),
                BranchNode(1, 0, 0),
                BranchNode(2, 0, 0),
            ),
            accepted_path=(0, 2),
            commit_node=2,
        )
        ref = reference_tree_states(spec)
        bad_trace = [
            RecoveryAction("apply", 1),
            RecoveryAction("rollback", 1),
            RecoveryAction("apply", 2),
        ]
        res = verify_branching_recovery(spec, bad_trace, ref, ref[2])
        self.assertFalse(res.ok)
        self.assertTrue(any("non-invertible rollback" in e for e in res.errors))

    def test_allows_non_invertible_via_checkpoint_replay(self) -> None:
        spec = BranchTreeSpec(
            modulus=4,
            init_state=1,
            max_state_slots=2,
            max_trace_len=16,
            ops=(AffineOp(a=2, b=1, a_inv=1),),
            nodes=(
                BranchNode(0, None, 0),
                BranchNode(1, 0, 0),
                BranchNode(2, 0, 0),
            ),
            accepted_path=(0, 2),
            commit_node=2,
        )
        ref = reference_tree_states(spec)
        good_trace = [
            RecoveryAction("checkpoint", 0),
            RecoveryAction("apply", 1),
            RecoveryAction("restore", 0),
            RecoveryAction("apply", 2),
        ]
        res = verify_branching_recovery(spec, good_trace, ref, ref[2])
        self.assertTrue(res.ok, res.errors)
        self.assertEqual(res.peak_slots, 2)
        self.assertEqual(res.rollback_count, 0)

    def test_rejects_forged_inverse_for_invertible_a(self) -> None:
        spec = BranchTreeSpec(
            modulus=97,
            init_state=5,
            max_state_slots=1,
            max_trace_len=16,
            ops=(AffineOp(a=3, b=7, a_inv=64),),  # true inverse is 65, not 64
            nodes=(
                BranchNode(0, None, 0),
                BranchNode(1, 0, 0),
                BranchNode(2, 0, 0),
            ),
            accepted_path=(0, 2),
            commit_node=2,
        )
        ref = reference_tree_states(spec)
        trace = [
            RecoveryAction("apply", 1),
            RecoveryAction("rollback", 1),
            RecoveryAction("apply", 2),
        ]
        res = verify_branching_recovery(spec, trace, ref, ref[2])
        self.assertFalse(res.ok)
        self.assertTrue(any("non-invertible rollback" in e for e in res.errors))

    def test_rejects_cross_branch_leakage(self) -> None:
        spec = build_default_g4_03_tree()
        ref = reference_tree_states(spec)
        leaky = dict(ref)
        leaky[1] = ref[2]  # claim branch A node carries branch B's state
        results = compare_g4_03_strategies(spec)
        self.assertTrue(results["reversible_rollback"].ok)
        from checkers.g4_prototypes import build_reversible_rollback_trace

        trace = build_reversible_rollback_trace(spec)
        res = verify_branching_recovery(spec, trace, leaky, ref[spec.commit_node])
        self.assertFalse(res.ok)
        self.assertTrue(any("cross-branch leakage" in e for e in res.errors))

    def test_rejects_slot_overflow_and_wrong_commit_and_uncharged_cost(self) -> None:
        spec = BranchTreeSpec(
            modulus=97,
            init_state=13,
            max_state_slots=1,
            max_trace_len=16,
            ops=(
                AffineOp(a=3, b=7, a_inv=65),
                AffineOp(a=5, b=11, a_inv=39),
            ),
            nodes=(
                BranchNode(0, None, 0),
                BranchNode(1, 0, 0),
                BranchNode(2, 0, 1),
            ),
            accepted_path=(0, 2),
            commit_node=2,
        )
        ref = reference_tree_states(spec)
        self.assertNotEqual(ref[1], ref[2])
        cp_trace = [
            RecoveryAction("checkpoint", 0),
            RecoveryAction("apply", 1),
            RecoveryAction("restore", 0),
            RecoveryAction("apply", 2),
        ]
        self.assertFalse(verify_branching_recovery(spec, cp_trace, ref, ref[2]).ok)

        rb_trace = [
            RecoveryAction("apply", 1),
            RecoveryAction("rollback", 1),
            RecoveryAction("apply", 2),
        ]
        # Wrong committed final state rejected.
        self.assertFalse(verify_branching_recovery(spec, rb_trace, ref, ref[1]).ok)
        # Uncharged rollback preprocessing rejected.
        ok_res = verify_branching_recovery(spec, rb_trace, ref, ref[2])
        assert ok_res.derived_cost is not None
        bad_cost = dict(ok_res.derived_cost)
        bad_cost["preprocessing"] = 0
        bad_res = verify_branching_recovery(spec, rb_trace, ref, ref[2], declared_cost=bad_cost)
        self.assertFalse(bad_res.ok)
        self.assertTrue(any("uncharged preprocessing" in e for e in bad_res.errors))


class TestG404CacheObliviousAttention(unittest.TestCase):
    def test_single_recursive_policy_beats_row_major_across_hidden_configs(self) -> None:
        # Use 256x256 so every hidden config has cache smaller than full row of K.
        hidden = ((16, 2), (32, 4), (64, 4), (128, 8))
        naive = evaluate_cache_oblivious_policy(
            row_major_traversal, rows=256, cols=256, hidden_configs=hidden
        )
        obliv = evaluate_cache_oblivious_policy(
            recursive_2d_traversal, rows=256, cols=256, hidden_configs=hidden
        )
        self.assertTrue(naive.ok, naive.errors)
        self.assertTrue(obliv.ok, obliv.errors)

        for n_cfg, o_cfg in zip(naive.configs, obliv.configs):
            # Invariant: Belady MIN <= LRU <= total_accesses
            self.assertLessEqual(n_cfg.belady_min_misses, n_cfg.lru_misses)
            self.assertLessEqual(n_cfg.lru_misses, n_cfg.total_accesses)
            self.assertLessEqual(o_cfg.belady_min_misses, o_cfg.lru_misses)
            self.assertLessEqual(o_cfg.lru_misses, o_cfg.total_accesses)
            # Recursive cache-oblivious traversal strictly beats row-major scan!
            self.assertLess(
                o_cfg.lru_misses,
                n_cfg.lru_misses,
                f"expected recursive_2d < row_major at M={o_cfg.cache_capacity_elems}, B={o_cfg.line_size_elems}",
            )

    def test_rejects_policy_taking_cache_params(self) -> None:
        def cheating_policy(rows: int, cols: int, M: int = 32, B: int = 4) -> list[tuple[int, int]]:
            return row_major_traversal(rows, cols)

        res = evaluate_cache_oblivious_policy(cheating_policy, rows=8, cols=8)
        self.assertFalse(res.ok)
        self.assertTrue(any("leaks cache parameter" in e for e in res.errors))

    def test_rejects_incomplete_duplicate_and_oob_traces(self) -> None:
        def short_policy(rows: int, cols: int) -> list[tuple[int, int]]:
            return [(0, 0)]

        def dup_policy(rows: int, cols: int) -> list[tuple[int, int]]:
            return [(0, 0)] * (rows * cols)

        def oob_policy(rows: int, cols: int) -> list[tuple[int, int]]:
            coords = row_major_traversal(rows, cols)
            coords[0] = (rows, 0)
            return coords

        self.assertFalse(evaluate_cache_oblivious_policy(short_policy, rows=4, cols=4).ok)
        self.assertFalse(evaluate_cache_oblivious_policy(dup_policy, rows=4, cols=4).ok)
        self.assertFalse(evaluate_cache_oblivious_policy(oob_policy, rows=4, cols=4).ok)


class TestG407TmacLutGemv(unittest.TestCase):
    def setUp(self) -> None:
        self.ternary_w = [
            [1, 0, -1, 1, 0, -1, -1, 1, 1, 1, 0, -1, 0, 0, 1, -1],
            [-1, -1, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 1, -1, 0, 1],
            [0, 1, 1, 0, -1, 1, 0, 1, 0, -1, 1, -1, -1, 1, 1, 0],
            [1, -1, 1, -1, 1, 1, -1, 0, 0, 0, 1, 1, -1, -1, 0, 0],
        ]
        self.int2_w = [
            [-2, -1, 0, 1, -2, 1, 0, -1, 1, -2, -1, 0, 0, 1, -2, -1],
            [1, 0, -2, -1, -1, 1, -2, 0, -2, 0, 1, -1, -1, -2, 1, 0],
        ]

    def test_bitplane_ternary_passes_and_zero_muls(self) -> None:
        plan = build_tmac_lut_plan(self.ternary_w, scheme="bitplane_ternary")
        base_res = verify_tmac_lut_gemv(self.ternary_w, plan)
        self.assertTrue(base_res.ok, base_res.errors)
        assert base_res.derived_cost is not None
        verified = verify_tmac_lut_gemv(
            self.ternary_w, plan, declared_cost=base_res.derived_cost
        )
        self.assertTrue(verified.ok, verified.errors)
        self.assertEqual(verified.derived_cost["scalar_arithmetic"], 0)
        naive = naive_gemv_cost(len(self.ternary_w), len(self.ternary_w[0]))
        self.assertGreater(naive["scalar_arithmetic"], 0)

    def test_full_ternary_and_full_int2_pass(self) -> None:
        t_plan = build_tmac_lut_plan(self.ternary_w, scheme="full_ternary")
        t_res = verify_tmac_lut_gemv(self.ternary_w, t_plan)
        self.assertTrue(t_res.ok, t_res.errors)
        assert t_res.derived_cost is not None
        self.assertTrue(
            verify_tmac_lut_gemv(self.ternary_w, t_plan, declared_cost=t_res.derived_cost).ok
        )

        i_plan = build_tmac_lut_plan(self.int2_w, scheme="full_int2")
        i_res = verify_tmac_lut_gemv(self.int2_w, i_plan)
        self.assertTrue(i_res.ok, i_res.errors)
        assert i_res.derived_cost is not None
        self.assertTrue(
            verify_tmac_lut_gemv(self.int2_w, i_plan, declared_cost=i_res.derived_cost).ok
        )

    def test_rejects_uncharged_table_build_and_metadata(self) -> None:
        plan = build_tmac_lut_plan(self.ternary_w, scheme="bitplane_ternary")
        res = verify_tmac_lut_gemv(self.ternary_w, plan)
        assert res.derived_cost is not None
        bad = dict(res.derived_cost)
        bad["preprocessing"] = 0
        bad["metadata_storage"] = 0
        bad["representation_size"] = 0
        rejected = verify_tmac_lut_gemv(self.ternary_w, plan, declared_cost=bad)
        self.assertFalse(rejected.ok)
        self.assertTrue(any("uncharged preprocessing" in e for e in rejected.errors))
        self.assertTrue(any("uncharged metadata_storage" in e for e in rejected.errors))
        self.assertTrue(any("uncharged representation_size" in e for e in rejected.errors))

    def test_rejects_oversized_precomputed_answer_table(self) -> None:
        plan = build_tmac_lut_plan(self.ternary_w, scheme="full_int2")
        oversized = LutGemvPlan(
            scheme="full_int2",
            group_size=4,
            lut_recipes=plan.lut_recipes + ((0, 0, 0, 0),),  # 257 > 256
            row_indices=plan.row_indices,
            max_lut_entries_per_group=256,
        )
        res = verify_tmac_lut_gemv(self.int2_w, oversized)
        self.assertFalse(res.ok)
        self.assertTrue(any("precomputed answer table rejected" in e for e in res.errors))

    def test_rejects_tampered_index_and_bad_cols_and_lookup_mismatch(self) -> None:
        plan = build_tmac_lut_plan(self.ternary_w, scheme="bitplane_ternary")
        bad_rows = list(plan.row_indices)
        bad_rows[0] = (bad_rows[0][0] ^ 1,) + bad_rows[0][1:]
        tampered = LutGemvPlan(
            scheme=plan.scheme,
            group_size=plan.group_size,
            lut_recipes=plan.lut_recipes,
            row_indices=tuple(bad_rows),
            row_neg_indices=plan.row_neg_indices,
        )
        self.assertFalse(verify_tmac_lut_gemv(self.ternary_w, tampered).ok)

        # Non-divisible cols rejected
        self.assertFalse(verify_tmac_lut_gemv([[1, 0, -1]], plan).ok)

        # Declared-vs-derived lookup mismatch rejected
        ok_res = verify_tmac_lut_gemv(self.ternary_w, plan)
        assert ok_res.derived_cost is not None
        bad_cost = dict(ok_res.derived_cost)
        bad_cost["lookup_ops"] = 0
        self.assertFalse(
            verify_tmac_lut_gemv(self.ternary_w, plan, declared_cost=bad_cost).ok
        )


if __name__ == "__main__":
    unittest.main()
