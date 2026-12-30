# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive unit tests for Workstream E: Generalisable Algorithm Discovery Track."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.generalisation import (  # noqa: E402
    AUTONOMOUS_PROMOTION_POLICY,
    BudgetExceededError,
    GeneralisationError,
    MAX_GEN_ALGO_BYTES,
    MAX_LIST_LEN,
    PROOF_SCOPE_EMPIRICAL,
    SUPPORTED_TRACK_IDS,
    check_complexity_against_instances,
    execute_generator,
    format_gen_algo_obean,
    parse_gen_algo,
)
from tools.generalisation_eval import (  # noqa: E402
    CommitRevealError,
    DEFAULT_FROZEN_VAL_SEED,
    DEFAULT_PUBLIC_DEV_SEED,
    GENERATOR_VERSION,
    VerificationError,
    create_precommitment,
    create_seed_commitment,
    evaluate_partition,
    generate_instances,
    load_program_from_path,
    load_tracks_manifest,
    verify_gen01_solution,
    verify_gen02_solution,
    verify_gen03_solution,
    verify_gen04_solution,
    verify_gen05_solution,
    verify_instance_solution,
)


def _make_prog(
    track_id: str,
    alg_id: str,
    strategy: dict,
    *,
    envelope_format: str = "obean",
    parent: str | None = None,
) -> object:
    text = format_gen_algo_obean(
        track_id=track_id,
        name=alg_id,
        parent=parent,
        envelope_format=envelope_format,
        spec={
            "schema_version": "rtz-gen-algo-v1",
            "track_id": track_id,
            "algorithm_id": alg_id,
            "description": f"Test strategy for {track_id}.",
            "strategy": strategy,
        },
    )
    return parse_gen_algo(text, expected_track=track_id)


class TestTracksManifestAndStarters(unittest.TestCase):
    def test_manifest_staging_and_policy_flags(self) -> None:
        manifest = load_tracks_manifest()
        self.assertEqual(manifest["schema_version"], "rtz-gen-tracks-v1")
        self.assertEqual(manifest["status"], "staged_preview")
        self.assertIs(manifest["counts_toward_open_instance_races"], False)
        self.assertEqual(manifest["proof_scope"], PROOF_SCOPE_EMPIRICAL)
        self.assertEqual(manifest["autonomous_production_optimiser_promotion"], "disabled_by_policy")
        ids = [t["track_id"] for t in manifest["tracks"]]
        self.assertEqual(ids, list(SUPPORTED_TRACK_IDS))
        for entry in manifest["tracks"]:
            self.assertEqual(entry["status"], "staged_preview")
            self.assertIs(entry["counts_toward_open_instance_races"], False)
            self.assertEqual(entry["proof_scope"], PROOF_SCOPE_EMPIRICAL)
            self.assertEqual(entry["autonomous_production_optimiser_promotion"], "disabled_by_policy")
            for key in ("baseline_descriptor", "reference_descriptor"):
                p = REPO_ROOT / entry[key]
                self.assertTrue(p.is_file(), f"Missing descriptor: {p}")
                prog = load_program_from_path(p, expected_track=entry["track_id"])
                self.assertEqual(prog.autonomous_production_optimiser_promotion, "disabled_by_policy")
                self.assertEqual(prog.proof_scope, PROOF_SCOPE_EMPIRICAL)

    def test_sbean_and_obean_envelopes_both_parse(self) -> None:
        p_obean = _make_prog("GEN01", "env_obean_test", {"kind": "left_to_right"}, envelope_format="obean")
        p_sbean = _make_prog("GEN01", "env_sbean_test", {"kind": "left_to_right"}, envelope_format="sbean")
        self.assertEqual(p_obean.header.envelope_format, "obean")
        self.assertEqual(p_sbean.header.envelope_format, "sbean")
        self.assertEqual(p_sbean.header.envelope_version, 2)


class TestAllTracksAllPartitions(unittest.TestCase):
    def test_starters_across_all_three_partitions_and_deterministic_replay(self) -> None:
        manifest = load_tracks_manifest()
        for entry in manifest["tracks"]:
            tid = entry["track_id"]
            base_prog = load_program_from_path(REPO_ROOT / entry["baseline_descriptor"], expected_track=tid)
            ref_prog = load_program_from_path(REPO_ROOT / entry["reference_descriptor"], expected_track=tid)

            for part in ("public_dev", "frozen_validation"):
                r_base = evaluate_partition(
                    track_id=tid, partition=part, candidate_program=base_prog, reference_program=ref_prog
                )
                r_ref1 = evaluate_partition(
                    track_id=tid, partition=part, candidate_program=ref_prog, reference_program=ref_prog
                )
                r_ref2 = evaluate_partition(
                    track_id=tid, partition=part, candidate_program=ref_prog, reference_program=ref_prog
                )
                self.assertEqual(r_ref1, r_ref2, f"Non-deterministic replay for {tid}/{part}")
                self.assertTrue(r_base["all_instances_valid"])
                self.assertTrue(r_ref1["all_instances_valid"])
                self.assertEqual(r_ref1["proof_scope"], PROOF_SCOPE_EMPIRICAL)
                self.assertEqual(
                    r_ref1["autonomous_production_optimiser_promotion"], AUTONOMOUS_PROMOTION_POLICY
                )
                self.assertEqual(r_ref1["metrics"]["ratio_vs_reference"], 1.0)
                # Reference should be strictly better than or equal to naive baseline.
                self.assertLessEqual(
                    r_ref1["metrics"]["total_eval_cost"],
                    r_base["metrics"]["total_eval_cost"],
                    f"Reference did not beat/match baseline on {tid}/{part}",
                )

            # Fresh confirmation with valid commit-reveal protocol.
            round_id = f"round-{tid.lower()}-001"
            revealed_seed = f"fresh-secret-seed-{tid}-2026-xyz"
            pre = create_precommitment(
                track_id=tid,
                generator_version=GENERATOR_VERSION,
                target_round_id=round_id,
                candidate_program=ref_prog,
                commitment_nonce="nonce-commit-00001234",
                committed_at_utc="2026-12-29T10:00:00Z",
            )
            seed_commit = create_seed_commitment(
                track_id=tid,
                generator_version=GENERATOR_VERSION,
                target_round_id=round_id,
                revealed_seed=revealed_seed,
            )
            r_fresh = evaluate_partition(
                track_id=tid,
                partition="fresh_confirmation",
                candidate_program=ref_prog,
                reference_program=ref_prog,
                seed=revealed_seed,
                precommitment=pre,
                target_round_id=round_id,
                seed_commitment_sha256=seed_commit["seed_commitment_sha256"],
                revealed_at_utc="2026-12-29T10:05:00Z",
            )
            self.assertTrue(r_fresh["all_instances_valid"])
            self.assertTrue(r_fresh["commit_reveal"]["verified"])
            self.assertTrue(r_fresh["commit_reveal"]["seed_commitment_verified"])
            self.assertEqual(r_fresh["proof_scope"], PROOF_SCOPE_EMPIRICAL)
            self.assertEqual(
                r_fresh["autonomous_production_optimiser_promotion"], "disabled_by_policy"
            )
            self.assertNotEqual(
                r_fresh["instance_set_sha256"],
                evaluate_partition(
                    track_id=tid, partition="frozen_validation", candidate_program=ref_prog, reference_program=ref_prog
                )["instance_set_sha256"],
            )

    def test_advanced_strategies_all_valid_and_competitive(self) -> None:
        advanced = [
            ("GEN01", "dp_full", {"kind": "memo_dp", "tie_break": "balanced", "band_width": None}),
            ("GEN01", "dp_band", {"kind": "memo_dp", "tie_break": "left", "band_width": 2}),
            ("GEN01", "rtl", {"kind": "right_to_left"}),
            ("GEN01", "greedy_dim_expr", {"kind": "greedy_min_dim", "score_expr": "-d1 * log(max(1, min_outer))"}),
            ("GEN01", "rec_split", {"kind": "recursive_split", "score_expr": "-d0 * d1 * d2 / max(1, span)", "lookahead": 1}),
            ("GEN02", "crit_belady", {"kind": "critical_path", "height_weight": 1.0, "free_weight": 1.5, "evict_policy": "belady_furthest", "allow_remat": False}),
            ("GEN02", "w_remat", {"kind": "weighted_priority", "weights": [0, 2, 1, -0.5, 5, -0.1, 0.5], "evict_policy": "remat_cheap", "allow_remat": True}),
            ("GEN02", "prio_expr", {"kind": "priority_lru", "evict_policy": "largest", "score_expr": "10 * ready_preds / max(1, in_deg) + rem_deg", "eager_store": True}),
            ("GEN03", "cse_neg", {"kind": "cse_greedy", "pair_policy": "balanced_freq", "max_rounds": 64, "allow_negation_sharing": True}),
            ("GEN03", "cse_expr", {"kind": "cse_greedy", "pair_policy": "weighted_expr", "score_expr": "freq * 10 + is_same_sign - 0.01 * row_span", "max_rounds": 32, "allow_negation_sharing": True}),
            ("GEN03", "cse_beam2", {"kind": "cse_beam", "beam_width": 2, "depth_limit": 2, "max_rounds": 32, "allow_negation_sharing": True}),
            ("GEN03", "cse_grp", {"kind": "cse_grouped", "row_order": "similarity", "max_rounds": 32, "allow_negation_sharing": True}),
            ("GEN04", "diag_split", {"kind": "diagonal_split", "diag_q_tile": 2, "diag_kv_tile": 2, "bulk_q_tile": 4, "bulk_kv_tile": 4, "clip_to_mask": True}),
            ("GEN04", "dp_q", {"kind": "dp_q_partition", "candidate_q_tiles": [1, 2, 4, 8], "clip_to_mask": True, "prefer_square": True}),
            ("GEN04", "adapt_expr", {"kind": "adaptive_max_tile", "candidate_tiles": [1, 2, 4, 8, 16], "clip_to_mask": True, "score_expr": "bq * bk - 0.5 * waste_est - overhead / max(1, bq)"}),
            ("GEN05", "oe_pruned", {"kind": "odd_even_merge", "prune_beyond_k": True}),
            ("GEN05", "oe_full", {"kind": "odd_even_merge", "prune_beyond_k": False}),
            ("GEN05", "bt_pruned", {"kind": "bitonic_topk", "prune_beyond_k": True}),
            ("GEN05", "bt_full", {"kind": "bitonic_topk", "prune_beyond_k": False}),
            ("GEN05", "pt_oe", {"kind": "pairwise_tournament", "leaf_size": 4, "merge_strategy": "odd_even"}),
            ("GEN05", "pt_bt", {"kind": "pairwise_tournament", "leaf_size": 3, "merge_strategy": "bitonic_cross"}),
            ("GEN05", "ins_k", {"kind": "insertion_topk"}),
        ]
        for tid, aid, strat in advanced:
            prog = _make_prog(tid, aid, strat)
            rep = evaluate_partition(track_id=tid, partition="frozen_validation", candidate_program=prog)
            self.assertTrue(rep["all_instances_valid"], f"{tid}/{aid} failed")
            if aid == "dp_full":
                self.assertLessEqual(rep["metrics"]["total_eval_cost"], rep["metrics"]["total_reference_cost"])
            if aid == "oe_pruned":
                self.assertLess(rep["metrics"]["total_eval_cost"], rep["metrics"]["total_reference_cost"])

    def test_gen05_all_networks_exhaustive_0_1_small_widths(self) -> None:
        # Exhaustively verify every GEN05 strategy across widths 2..9 and all top_k 1..width.
        strats = [
            {"kind": "bubble_full"},
            {"kind": "selection_topk"},
            {"kind": "insertion_topk"},
            {"kind": "odd_even_merge", "prune_beyond_k": True},
            {"kind": "odd_even_merge", "prune_beyond_k": False},
            {"kind": "bitonic_topk", "prune_beyond_k": True},
            {"kind": "bitonic_topk", "prune_beyond_k": False},
            {"kind": "pairwise_tournament", "leaf_size": 2, "merge_strategy": "odd_even"},
            {"kind": "pairwise_tournament", "leaf_size": 4, "merge_strategy": "odd_even"},
            {"kind": "pairwise_tournament", "leaf_size": 3, "merge_strategy": "bitonic_cross"},
            {"kind": "pairwise_tournament", "leaf_size": 4, "merge_strategy": "bitonic_cross"},
        ]
        for idx, strat in enumerate(strats):
            prog = _make_prog("GEN05", f"exh_{idx}", strat)
            for w in range(2, 10):
                for k in range(1, w + 1):
                    inst = {"track_id": "GEN05", "instance_id": f"exh-{w}-{k}", "width": w, "top_k": k}
                    gen = execute_generator(prog, inst)
                    res = verify_instance_solution("GEN05", inst, gen.solution)
                    self.assertEqual(res["exhaustive_inputs_checked"], 1 << w)


class TestCommitRevealTamperRejection(unittest.TestCase):
    def setUp(self) -> None:
        self.prog = _make_prog("GEN01", "cr_cand_v1", {"kind": "memo_dp", "tie_break": "left", "band_width": None})
        self.alt_prog = _make_prog("GEN01", "cr_cand_v2", {"kind": "greedy_min_cost"})
        self.round_id = "round-cr-test-01"
        self.seed = "super-secret-confirmation-seed-99"
        self.pre = create_precommitment(
            track_id="GEN01",
            generator_version=GENERATOR_VERSION,
            target_round_id=self.round_id,
            candidate_program=self.prog,
            commitment_nonce="nonce-abcdef012345",
            committed_at_utc="2026-12-29T12:00:00Z",
        )
        self.seed_commit = create_seed_commitment(
            track_id="GEN01",
            generator_version=GENERATOR_VERSION,
            target_round_id=self.round_id,
            revealed_seed=self.seed,
        )

    def test_wrong_revealed_seed_rejected(self) -> None:
        with self.assertRaises(CommitRevealError) as ctx:
            evaluate_partition(
                track_id="GEN01",
                partition="fresh_confirmation",
                candidate_program=self.prog,
                seed="wrong-revealed-seed-0000",
                precommitment=self.pre,
                target_round_id=self.round_id,
                seed_commitment_sha256=self.seed_commit["seed_commitment_sha256"],
                revealed_at_utc="2026-12-29T12:05:00Z",
            )
        self.assertEqual(ctx.exception.rejection_category, "seed_tampered")

    def test_post_reveal_candidate_modification_rejected(self) -> None:
        with self.assertRaises(CommitRevealError) as ctx:
            evaluate_partition(
                track_id="GEN01",
                partition="fresh_confirmation",
                candidate_program=self.alt_prog,
                seed=self.seed,
                precommitment=self.pre,
                target_round_id=self.round_id,
                seed_commitment_sha256=self.seed_commit["seed_commitment_sha256"],
                revealed_at_utc="2026-12-29T12:05:00Z",
            )
        self.assertEqual(ctx.exception.rejection_category, "candidate_tampered")

    def test_tampered_precommitment_digest_rejected(self) -> None:
        bad_pre = copy.deepcopy(self.pre)
        bad_pre["commitment_nonce"] = "nonce-tampered-9999"
        with self.assertRaises(CommitRevealError) as ctx:
            evaluate_partition(
                track_id="GEN01",
                partition="fresh_confirmation",
                candidate_program=self.prog,
                seed=self.seed,
                precommitment=bad_pre,
                target_round_id=self.round_id,
                seed_commitment_sha256=self.seed_commit["seed_commitment_sha256"],
                revealed_at_utc="2026-12-29T12:05:00Z",
            )
        self.assertEqual(ctx.exception.rejection_category, "precommitment_tampered")

    def test_commit_after_reveal_timestamp_rejected(self) -> None:
        with self.assertRaises(CommitRevealError) as ctx:
            evaluate_partition(
                track_id="GEN01",
                partition="fresh_confirmation",
                candidate_program=self.prog,
                seed=self.seed,
                precommitment=self.pre,
                target_round_id=self.round_id,
                seed_commitment_sha256=self.seed_commit["seed_commitment_sha256"],
                revealed_at_utc="2026-12-29T11:59:59Z",
            )
        self.assertEqual(ctx.exception.rejection_category, "commit_after_reveal")

    def test_cross_round_and_cross_track_replay_rejected(self) -> None:
        with self.assertRaises(CommitRevealError) as ctx:
            evaluate_partition(
                track_id="GEN01",
                partition="fresh_confirmation",
                candidate_program=self.prog,
                seed=self.seed,
                precommitment=self.pre,
                target_round_id="round-other-99",
                seed_commitment_sha256=self.seed_commit["seed_commitment_sha256"],
                revealed_at_utc="2026-12-29T12:05:00Z",
            )
        self.assertEqual(ctx.exception.rejection_category, "cross_round_replay")

        gen02_prog = _make_prog("GEN02", "other_track", {"kind": "topo_naive"})
        with self.assertRaises(CommitRevealError) as ctx2:
            evaluate_partition(
                track_id="GEN02",
                partition="fresh_confirmation",
                candidate_program=gen02_prog,
                seed=self.seed,
                precommitment=self.pre,
                target_round_id=self.round_id,
                revealed_at_utc="2026-12-29T12:05:00Z",
            )
        self.assertEqual(ctx2.exception.rejection_category, "cross_track_replay")

    def test_seed_collision_with_dev_or_val_rejected(self) -> None:
        for bad_seed in (DEFAULT_PUBLIC_DEV_SEED, DEFAULT_FROZEN_VAL_SEED):
            with self.assertRaises(CommitRevealError) as ctx:
                create_seed_commitment(
                    track_id="GEN01",
                    generator_version=GENERATOR_VERSION,
                    target_round_id=self.round_id,
                    revealed_seed=bad_seed,
                )
            self.assertEqual(ctx.exception.rejection_category, "seed_collision")


class TestAntiMemorisationAndSafety(unittest.TestCase):
    def _wrap_raw(self, track_id: str, raw_obj: dict) -> str:
        return format_gen_algo_obean(track_id=track_id, name="bad_test", spec=raw_obj)

    def test_lookup_table_keys_rejected(self) -> None:
        bad_payloads = [
            {"lookup": {"a": 1}},
            {"answers": [1, 2, 3]},
            {"0": "split_0"},
            {"deadbeef01234567": 42},
            {"GEN01-public_dev-00": [0, 1, 2]},
            {"seed": "rtz-gen-public-dev-v1"},
        ]
        for extra in bad_payloads:
            spec = {
                "schema_version": "rtz-gen-algo-v1",
                "track_id": "GEN01",
                "algorithm_id": "bad_lut",
                "strategy": {"kind": "left_to_right", **extra},
            }
            with self.assertRaises(GeneralisationError) as ctx:
                parse_gen_algo(self._wrap_raw("GEN01", spec))
            self.assertIn("memorisation", ctx.exception.rejection_category)

    def test_oversized_constant_list_rejected(self) -> None:
        spec = {
            "schema_version": "rtz-gen-algo-v1",
            "track_id": "GEN04",
            "algorithm_id": "bad_big_list",
            "strategy": {"kind": "adaptive_max_tile", "candidate_tiles": list(range(1, MAX_LIST_LEN + 5))},
        }
        with self.assertRaises(GeneralisationError) as ctx:
            parse_gen_algo(self._wrap_raw("GEN04", spec))
        self.assertEqual(ctx.exception.rejection_category, "memorisation_table_rejected")

    def test_complexity_exceeds_instance_set_rejected(self) -> None:
        prog = _make_prog(
            "GEN04",
            "verbose_strat",
            {
                "kind": "adaptive_max_tile",
                "candidate_tiles": [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
                "score_expr": "bq * bk - 0.1 * waste_est + 0.01 * seq_len - 0.02 * head_dim",
            },
        )
        tiny_instances = [{"track_id": "GEN04", "instance_id": "t0", "seq_len": 4}]
        with self.assertRaises(GeneralisationError) as ctx:
            check_complexity_against_instances(prog, tiny_instances)
        self.assertEqual(ctx.exception.rejection_category, "memorisation_complexity_exceeded")

    def test_forbidden_code_and_encoding_rejected(self) -> None:
        for bad_kw in ("eval", "exec", "import", "subprocess", "oracle", "assume", "extern", "http://x"):
            raw = (
                "#@obean version=1\n#@kind gen_algo\n#@schema rtz-gen-algo-v1\n"
                "#@track GEN01\n#@name x\n#@parent none\n#@capabilities generate_solution\n"
                f'{{"schema_version":"rtz-gen-algo-v1","track_id":"GEN01","algorithm_id":"a","description":"{bad_kw}","strategy":{{"kind":"left_to_right"}}}}\n'
            )
            with self.assertRaises(GeneralisationError):
                parse_gen_algo(raw)

        # Duplicate JSON key
        dup = (
            "#@obean version=1\n#@kind gen_algo\n#@schema rtz-gen-algo-v1\n"
            "#@track GEN01\n#@name x\n#@parent none\n#@capabilities generate_solution\n"
            '{"schema_version":"rtz-gen-algo-v1","track_id":"GEN01","algorithm_id":"a","strategy":{"kind":"left_to_right","kind":"right_to_left"}}\n'
        )
        with self.assertRaises(GeneralisationError) as ctx:
            parse_gen_algo(dup)
        self.assertEqual(ctx.exception.rejection_category, "duplicate_json_key")

        # NaN, BOM, NUL, oversized
        nan_raw = dup.replace('"kind":"left_to_right","kind":"right_to_left"', '"kind":"left_to_right","x":NaN')
        with self.assertRaises(GeneralisationError):
            parse_gen_algo(nan_raw)
        with self.assertRaises(GeneralisationError):
            parse_gen_algo(b"\xef\xbb\xbf" + dup.encode("utf-8"))
        with self.assertRaises(GeneralisationError):
            parse_gen_algo(b"\x00" + dup.encode("utf-8"))
        with self.assertRaises(GeneralisationError):
            parse_gen_algo(" " * (MAX_GEN_ALGO_BYTES + 1))

    def test_ast_expr_disallowed_nodes_and_arity_rejected(self) -> None:
        bad_exprs = [
            "min(d0)",  # arity too small
            "abs(d0, d1)",  # arity too large
            "unknown_var + d0",
            "(d0).__class__",
            "[d0][0]",
        ]
        for expr in bad_exprs:
            spec = {
                "schema_version": "rtz-gen-algo-v1",
                "track_id": "GEN01",
                "algorithm_id": "bad_expr",
                "strategy": {"kind": "greedy_min_dim", "score_expr": expr},
            }
            with self.assertRaises(GeneralisationError):
                parse_gen_algo(self._wrap_raw("GEN01", spec))

    def test_budget_ceilings_enforced(self) -> None:
        prog = _make_prog("GEN01", "dp_budget", {"kind": "memo_dp"})
        inst = {"track_id": "GEN01", "instance_id": "b0", "dims": [4, 8, 16, 32, 6, 12, 24, 3, 15]}
        with self.assertRaises(BudgetExceededError) as ctx1:
            execute_generator(prog, inst, max_steps=10)
        self.assertEqual(ctx1.exception.rejection_category, "step_budget_exceeded")

        with self.assertRaises(BudgetExceededError) as ctx2:
            execute_generator(prog, inst, max_memory_items=4)
        self.assertEqual(ctx2.exception.rejection_category, "memory_budget_exceeded")

        with self.assertRaises(BudgetExceededError) as ctx3:
            execute_generator(prog, inst, max_output_bytes=8)
        self.assertEqual(ctx3.exception.rejection_category, "output_budget_exceeded")


class TestInvalidGeneratedOutputsRejected(unittest.TestCase):
    def test_gen01_invalid_splits(self) -> None:
        inst = generate_instances("GEN01", "public_dev")[0]
        with self.assertRaises(VerificationError):
            verify_gen01_solution(inst, {"splits": []})
        n = len(inst["dims"]) - 1
        with self.assertRaises(VerificationError):
            verify_gen01_solution(inst, {"splits": [[0, 0, 1]] * (n - 1)})

    def test_gen02_invalid_schedules(self) -> None:
        inst = generate_instances("GEN02", "public_dev")[0]
        # Missing outputs
        with self.assertRaises(VerificationError):
            verify_gen02_solution(inst, {"instructions": []})
        # Compute without loading pred
        non_in = next(v for v in range(inst["num_nodes"]) if v not in inst["inputs"])
        with self.assertRaises(VerificationError):
            verify_gen02_solution(inst, {"instructions": [{"op": "compute", "node": non_in}]})
        # SRAM overflow
        tiny_inst = {**inst, "sram_capacity": 1}
        with self.assertRaises(VerificationError):
            verify_gen02_solution(tiny_inst, {"instructions": [{"op": "load", "node": inst["inputs"][0]}]})

    def test_gen03_invalid_circuits(self) -> None:
        inst = generate_instances("GEN03", "public_dev")[0]
        # Wrong output count
        with self.assertRaises(VerificationError):
            verify_gen03_solution(inst, {"nodes": [], "outputs": []})
        # Forward reference / cycle
        with self.assertRaises(VerificationError):
            verify_gen03_solution(
                inst,
                {"nodes": [{"id": "t0", "op": "add", "args": ["t0", "x0"]}], "outputs": ["t0"] * len(inst["rows"])},
            )
        # Wrong symbolic value
        with self.assertRaises(VerificationError):
            verify_gen03_solution(inst, {"nodes": [], "outputs": ["x0"] * len(inst["rows"])})

    def test_gen04_invalid_tilings(self) -> None:
        inst = generate_instances("GEN04", "public_dev")[0]
        # Missing active cells
        with self.assertRaises(VerificationError):
            verify_gen04_solution(inst, {"tiles": []})
        # Overlapping cell
        with self.assertRaises(VerificationError):
            verify_gen04_solution(
                inst,
                {
                    "tiles": [
                        {"q_start": 0, "q_end": 1, "kv_start": 0, "kv_end": 1},
                        {"q_start": 0, "q_end": 1, "kv_start": 0, "kv_end": 1},
                    ]
                },
            )
        # SRAM overflow
        tiny_inst = {**inst, "sram_budget_elems": 1}
        with self.assertRaises(VerificationError):
            verify_gen04_solution(tiny_inst, {"tiles": [{"q_start": 0, "q_end": 1, "kv_start": 0, "kv_end": 1}]})

    def test_gen05_invalid_networks(self) -> None:
        inst = {"track_id": "GEN05", "instance_id": "bad5", "width": 4, "top_k": 2}
        # Empty network fails Top-2 check
        with self.assertRaises(VerificationError):
            verify_gen05_solution(inst, {"comparators": []})
        # Reversed comparator [2, 1]
        with self.assertRaises(VerificationError):
            verify_gen05_solution(inst, {"comparators": [[2, 1]]})


class TestCLI(unittest.TestCase):
    def test_cli_list_and_evaluate_starters(self) -> None:
        r1 = subprocess.run(
            [sys.executable, "tools/generalisation_eval.py", "--list-tracks", "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        data = json.loads(r1.stdout)
        self.assertEqual(len(data["tracks"]), 5)
        self.assertEqual(data["autonomous_production_optimiser_promotion"], "disabled_by_policy")

        r2 = subprocess.run(
            [sys.executable, "tools/generalisation_eval.py", "--evaluate-all-starters", "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        reports = json.loads(r2.stdout)
        self.assertEqual(len(reports), 20)
        self.assertTrue(all(r["all_instances_valid"] for r in reports))
        self.assertTrue(all(r["proof_scope"] == PROOF_SCOPE_EMPIRICAL for r in reports))
        self.assertTrue(all(r["autonomous_production_optimiser_promotion"] == "disabled_by_policy" for r in reports))


if __name__ == "__main__":
    unittest.main()
