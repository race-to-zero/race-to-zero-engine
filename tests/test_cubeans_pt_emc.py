# SPDX-License-Identifier: Apache-2.0
"""Tests for search.spaces, search.cubeans_adapter, and (when available) CUDA discovery.

Passes in BOTH:
- stdlib-only /usr/bin/python3 (verifies honest cpu_local_fallback and all 9 spaces)
- cubeans conda Python (verifies real pinned CuBeans PTEMCSurrogateOptimizer,
  bean-lang 0.5.2 vs 0.5.3 split, upstream API divergence, and exact GPU/CPU parity).
"""

from __future__ import annotations

import json
from pathlib import Path
import random
import tempfile
import unittest
from unittest import mock

from search.cubeans_adapter import (
    CUBEANS_API_NOTES,
    PINNED_CUBEANS_COMMIT,
    load_cubeans_optimizer_symbols,
    probe_cubeans_runtime,
    run_cubeans_optimizer_batched,
)
from search.engines import CuBeansPTEMCAdapter, RandomSearch, make_n03_task
from search.n03_exhaustive import DEFAULT_REGISTRY_PATH
from search.spaces import (
    apply_stable_topk_reference,
    batcher_odd_even_mergesort_wires,
    evaluate_n03_with_reordering,
    evaluate_o02_network_cpu,
    make_arithmetic_dag_space,
    make_comparator_network_space,
    make_continuous_params_space,
    make_discrete_genome_space,
    make_expression_tree_space,
    make_integer_vector_space,
    make_n03_competitive_space,
    make_precision_approx_space,
    make_tiling_plan_space,
    work_to_fitness,
)


def _has_cuda_torch() -> bool:
    try:
        import torch

        return bool(torch.cuda.is_available())
    except Exception:
        return False


class TestSearchSpaces(unittest.TestCase):
    def test_work_to_fitness_guards(self) -> None:
        self.assertAlmostEqual(work_to_fitness(100, 50), 2.0)
        self.assertAlmostEqual(work_to_fitness(21, 12), 1.75)
        self.assertEqual(work_to_fitness(100, 50, valid=False), 0.0)
        self.assertEqual(work_to_fitness(100, 50, feasible=False), 0.0)
        self.assertEqual(work_to_fitness(100, 0, valid=False), 0.0)
        self.assertEqual(work_to_fitness(100, None), 0.0)
        with self.assertRaises(ValueError):
            work_to_fitness(100, 0, valid=True, feasible=True)
        with self.assertRaises(ValueError):
            work_to_fitness(100, -5, valid=True, feasible=True)
        with self.assertRaises(ValueError):
            work_to_fitness(0, 10)
        with self.assertRaises(ValueError):
            work_to_fitness(100, float("nan"))

    def test_all_nine_representation_families_stdlib(self) -> None:
        registry = json.loads(DEFAULT_REGISTRY_PATH.read_text(encoding="utf-8"))
        tern_demo = [t for t in registry["tutorials"] if t["id"] == "demo-ternary"][0]
        m03_baseline = {
            "num_inputs": 32,
            "ops": tern_demo["baseline"]["ops"],
            "out": tern_demo["baseline"]["out"],
        }

        s_disc = make_discrete_genome_space(
            "dev-disc",
            [[0, 1, 2], ["a", "b"], [10, 20]],
            lambda g: (True, float(10 + g[0] * 3 + (0 if g[1] == "a" else 5) + g[2]), 0.0, "ok"),
            baseline=[2, "b", 20],
        )
        s_int = make_integer_vector_space(
            "dev-int",
            [(0, 10), (1, 8), (0, 5)],
            lambda v: (True, float(1 + sum(abs(x - 2) for x in v)), 0.0, "ok"),
            baseline=[9, 8, 5],
        )
        s_n03_64, fix64 = make_n03_competitive_space(64, block_size=8, seed=20261228)
        s_n03_256, fix256 = make_n03_competitive_space(256, block_size=8, seed=20261228)
        s_o02 = make_comparator_network_space("O02-dev-16-3", n=16, k=3, max_wires=80)
        s_dag = make_arithmetic_dag_space("dev-m03", tern_demo["W"], m03_baseline)
        # (2*x + 2*y) + 0 -> can rewrite to cheaper expressions via factoring & 2*x -> x+x.
        expr_base = ["add", ["add", ["mul", ["const", 2], ["var", 0]], ["mul", ["const", 2], ["var", 1]]], ["const", 0]]
        s_expr = make_expression_tree_space("dev-expr", expr_base, n_vars=2)
        s_tile = make_tiling_plan_space("dev-a01-tile", seq_len=512, max_bands=12, allowed_heights=(16, 32, 64))
        s_prec = make_precision_approx_space(
            "dev-prec",
            [
                {"name": "fp32", "work_cost": 100, "error": 0.0, "cosine": 1.0, "family": "exact"},
                {"name": "bf16", "work_cost": 50, "error": 0.01, "cosine": 0.999, "family": "lowp"},
                {"name": "int2_bad", "work_cost": 12, "error": 0.40, "cosine": 0.60, "family": "too_lossy"},
            ],
            max_error=0.05,
        )
        s_cont = make_continuous_params_space(
            "dev-cont",
            [(-2.0, 2.0), (-2.0, 2.0), (-1.0, 3.0)],
            lambda x: (True, float(1.0 + sum(v * v for v in x)), 0.0, "ok"),
            baseline=[1.5, -1.5, 2.5],
        )

        spaces = [s_disc, s_int, s_n03_64, s_n03_256, s_o02, s_dag, s_expr, s_tile, s_prec, s_cont]
        expected_kinds = {
            "discrete_genome",
            "integer_vector",
            "permutation",
            "comparator_network",
            "arithmetic_dag",
            "expression_tree",
            "tiling_plan",
            "precision_approx",
            "continuous_params",
        }
        self.assertEqual({sp.kind for sp in spaces}, expected_kinds)

        rng = random.Random(7)
        for sp in spaces:
            with self.subTest(space=sp.space_id):
                ev_b = sp.evaluate(sp.baseline_candidate)
                self.assertTrue(ev_b.valid)
                self.assertTrue(ev_b.feasible)
                self.assertAlmostEqual(ev_b.fitness, 1.0)
                feats = sp.features(sp.baseline_candidate)
                self.assertTrue(len(feats) > 0)
                sub = sp.serialize_submission(sp.baseline_candidate, parent_id=None)
                self.assertEqual(sub["schema_version"], "rtz-declarative-candidate-v1")
                self.assertEqual(sub["canonical_fingerprint"], sp.fingerprint(sp.baseline_candidate))
                json.dumps(sub, allow_nan=False)
                mut = sp.mutate_fn(sp.baseline_candidate, rng)
                _ = sp.evaluate(mut)
                # Ensure SearchTask bridge works cleanly for stdlib engines.
                task = sp.to_search_task()
                res = RandomSearch().run(task, seed=0, max_proposals=8)
                self.assertEqual(res.proposals_attempted, 8)

        # Hard error ceiling on precision_approx must return ZERO fitness reward.
        ev_bad_prec = s_prec.evaluate("int2_bad")
        self.assertTrue(ev_bad_prec.valid)
        self.assertFalse(ev_bad_prec.feasible)
        self.assertEqual(ev_bad_prec.fitness, 0.0)
        self.assertEqual(ev_bad_prec.to_candidate_outcome()["fitness"], 0.0)

        # Genuine reordering headroom on N03 dev matrices.
        for fix, sp in ((fix64, s_n03_64), (fix256, s_n03_256)):
            id_res = evaluate_n03_with_reordering(
                list(range(fix["rows"])), fix["block_columns_by_row"],
                cache_cap=fix["cache_cap"], block_size=fix["block_size"],
            )
            self.assertEqual(id_res["moved_rows"], 0)
            self.assertEqual(id_res["reordering_cost"], 0)
            sig_sorted = sorted(range(fix["rows"]), key=lambda i: (fix["block_columns_by_row"][i], i))
            sr_res = evaluate_n03_with_reordering(
                sig_sorted, fix["block_columns_by_row"],
                cache_cap=fix["cache_cap"], block_size=fix["block_size"],
            )
            self.assertGreater(sr_res["reordering_cost"], 0)
            self.assertLess(sr_res["total_cost"], id_res["total_cost"])
            with self.assertRaises(ValueError):
                evaluate_n03_with_reordering([0] * fix["rows"], fix["block_columns_by_row"], cache_cap=fix["cache_cap"])
            bad_ev = sp.evaluate([0] * fix["rows"])
            self.assertFalse(bad_ev.valid)
            self.assertEqual(bad_ev.fitness, 0.0)
            self.assertTrue(bad_ev.to_candidate_outcome()["failed"])

    def test_o02_exact_01_and_duplicate_tiebreak(self) -> None:
        batcher = batcher_odd_even_mergesort_wires(16)
        self.assertEqual(len(batcher), 63)
        res = evaluate_o02_network_cpu([[i, j] for i, j in batcher], n=16, k=3)
        self.assertTrue(res["valid_top_k"])
        self.assertEqual(res["failing_01_patterns"], 0)
        self.assertEqual(res["total_01_patterns"], 65_536)

        # Verify exact match with duplicate keys & lower-original-index tie-breaking.
        rng = random.Random(12345)
        for _ in range(200):
            vals = [rng.randint(0, 3) for _ in range(16)]
            expected = [(v, -ni) for v, ni in sorted(((v, -idx) for idx, v in enumerate(vals)), reverse=True)[:3]]
            got = apply_stable_topk_reference(vals, 3, batcher)
            self.assertEqual(got, expected)

        # Broken network fails exact 0-1 and receives zero fitness reward.
        broken = [[i, j] for i, j in batcher[:10]]
        res_bad = evaluate_o02_network_cpu(broken, n=16, k=3)
        self.assertFalse(res_bad["valid_top_k"])
        self.assertGreater(res_bad["failing_01_patterns"], 0)

        sp = make_comparator_network_space("O02-dev-16-3", n=16, k=3)
        ev_broken = sp.evaluate(broken)
        self.assertTrue(ev_broken.valid)
        self.assertFalse(ev_broken.feasible)
        self.assertEqual(ev_broken.fitness, 0.0)

        # Invalid endpoints/syntax rejected cleanly.
        for bad_wires in ([[3, 3]], [[5, 2]], [[0, 16]], [[True, 1]], []):
            ev = sp.evaluate(bad_wires)
            self.assertFalse(ev.valid)
            self.assertEqual(ev.fitness, 0.0)
            self.assertTrue(ev.to_candidate_outcome()["failed"])


class TestCuBeansAdapterAndLivePtemc(unittest.TestCase):
    def test_api_notes_record_exact_divergence(self) -> None:
        self.assertEqual(CUBEANS_API_NOTES["pinned_commit"], PINNED_CUBEANS_COMMIT)
        self.assertIn("SurrogateMAPElites", CUBEANS_API_NOTES["make_schema_proposer_none_divergence"])
        self.assertIn("PTEMCSurrogateOptimizer", CUBEANS_API_NOTES["resolve_optimizer_none"])
        self.assertIn("-std=c++17", CUBEANS_API_NOTES["native_cpp_dispatch_flag"])

    def test_gpu_discovery_has_no_hardcoded_datab_path_and_forwards_cubeans_root(self) -> None:
        src = (Path(__file__).resolve().parent.parent / "search" / "gpu_discovery.py").read_text(encoding="utf-8")
        self.assertNotIn("/datab/", src)

        from search.gpu_discovery import run_experiment_b
        import subprocess as _sp

        with tempfile.TemporaryDirectory() as tmp:
            fake_root = Path(tmp)
            captured: dict[str, object] = {}

            def _fake_run(cmd: object, env: dict[str, str] | None = None, **_kw: object) -> _sp.CompletedProcess[str]:
                captured["env"] = dict(env or {})
                return _sp.CompletedProcess(
                    args=cmd,
                    returncode=0,
                    stdout='RTZ_EXP_B_JSON:{"evolve_bean_kernel_test":{"status":"unavailable"}}\n',
                    stderr="",
                )

            with mock.patch("search.gpu_discovery.subprocess.run", side_effect=_fake_run):
                res = run_experiment_b(cubeans_root=fake_root)
            self.assertEqual(captured["env"]["CUBEANS_ROOT"], str(fake_root.resolve()))  # type: ignore[index]
            self.assertEqual(res["result"]["evolve_bean_kernel_test"]["status"], "unavailable")

    def test_fail_closed_on_missing_or_mismatched_cubeans(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            probe = probe_cubeans_runtime(cubeans_root=Path(tmp))
            self.assertFalse(probe["pt_emc_available"])
            self.assertFalse(probe["pt_emc_algorithmic_available"])
            self.assertFalse(probe["bean_kernel_evo_available"])
            self.assertIn("mismatch", (probe["fallback_reason"] or "").lower())

            adapter = CuBeansPTEMCAdapter(cubeans_root=Path(tmp))
            self.assertFalse(adapter.pt_emc_available)
            self.assertEqual(adapter.actual_engine, "cpu_local_fallback")

        with mock.patch("search.cubeans_adapter.importlib.util.find_spec", return_value=None):
            absent = probe_cubeans_runtime()
            self.assertFalse(absent["pt_emc_available"])
            self.assertFalse(absent["bean_kernel_evo_available"])

    def test_live_probe_and_real_pt_emc_when_installed(self) -> None:
        probe = probe_cubeans_runtime()
        if not probe["pt_emc_available"]:
            # Stdlib-only Python CI path: must honestly stay unavailable.
            self.assertFalse(probe["pt_emc_algorithmic_available"])
            self.assertFalse(probe["bean_kernel_evo_available"])
            self.assertTrue(probe["fallback_reason"])
            return

        # Real pinned CuBeans conda path.
        self.assertTrue(probe["pt_emc_algorithmic_available"])
        self.assertTrue(probe["sklearn_available"])
        self.assertEqual(probe["observed_commit"], PINNED_CUBEANS_COMMIT)
        # On this host bean-lang==0.5.2 != 0.5.3 and lean==4.14.0 != 4.36.0,
        # so bean_kernel_evo_available and strict_v1_available must stay honest.
        if probe["observed_bean_version"] != probe["pinned_bean_version"] or (
            probe["observed_lean_version"] != probe["pinned_lean_version"]
        ):
            self.assertFalse(probe["bean_kernel_evo_available"])
            self.assertFalse(probe["strict_v1_available"])
            self.assertTrue(probe["kernel_evo_reason"])

        # Directly verify upstream divergence between resolve_optimizer(None)
        # and make_schema_proposer(..., optimizer=None).
        syms = load_cubeans_optimizer_symbols()
        self.assertEqual(type(syms["resolve_optimizer"](None)).__name__, "PTEMCSurrogateOptimizer")
        self.assertEqual(type(syms["resolve_optimizer"]("pt_emc")).__name__, "PTEMCSurrogateOptimizer")
        from cubeans.evolve.optimizers import make_schema_proposer

        class _DummyKnob:
            limit = 4
            values = [1, 2, 4, 8]

        class _DummySchema:
            knobs = [_DummyKnob(), _DummyKnob()]

            def default_vector(self) -> list[int]:
                return [0, 0]

        self.assertEqual(
            type(make_schema_proposer(_DummySchema(), optimizer=None)).__name__,
            "SurrogateMAPElites",
        )

        # Verify CuBeansPTEMCAdapter runs real PTEMCSurrogateOptimizer on N03.
        adapter = CuBeansPTEMCAdapter(pt_emc_kwargs={"warmup_evals": 8, "pool_size": 24, "n_replicas": 4})
        self.assertTrue(adapter.pt_emc_available)
        self.assertEqual(adapter.actual_engine, "cubeans_pt_emc")
        self.assertIsNone(adapter.fallback_reason)
        res = adapter.run(make_n03_task(DEFAULT_REGISTRY_PATH), seed=0, max_proposals=32)
        self.assertEqual(res.actual_engine, "cubeans_pt_emc")
        self.assertTrue(res.pt_emc_available)
        self.assertIsNotNone(res.optimizer_stats)
        assert res.optimizer_stats is not None
        self.assertEqual(res.optimizer_stats["optimizer"], "pt_emc")
        self.assertGreaterEqual(res.best_valid_cost, 12)  # type: ignore[arg-type]

        # Verify batched PT-EMC runs on continuous space and triggers CMA-ME updates.
        s_cont = make_continuous_params_space(
            "dev-cont-cma",
            [(-2.0, 2.0), (-2.0, 2.0), (-2.0, 2.0)],
            lambda x: (True, float(1.0 + sum(v * v for v in x)), 0.0, "ok"),
            baseline=[1.8, -1.8, 1.5],
        )
        cont_res = run_cubeans_optimizer_batched(
            s_cont,
            lambda cands: [s_cont.evaluate(c) for c in cands],
            seed=1,
            max_proposals=32,
            batch_size=4,
            optimizer_name="pt_emc",
            optimizer_kwargs={"n_replicas": 4, "pool_size": 24, "warmup_evals": 8, "cma_prob": 0.5},
        )
        self.assertEqual(cont_res["upstream_class"], "PTEMCSurrogateOptimizer")
        self.assertLess(cont_res["best_cost"], cont_res["baseline_cost"])
        self.assertGreater(cont_res["optimizer_stats"]["cma_updates"], 0)

    def test_cubeans_pt_emc_replica_exchange_sign_regression(self) -> None:
        probe = probe_cubeans_runtime()
        if not probe["pt_emc_available"]:
            self.skipTest("Pinned CuBeans unavailable in stdlib test interpreter")
        syms = load_cubeans_optimizer_symbols()
        ev_cls = syms["EvolutionSpace"]
        out_cls = syms["CandidateOutcome"]
        pt_cls = syms["PTEMCSurrogateOptimizer"]

        # Mirrors upstream PR #1 (4b9441b0 / 9dfd6bf2): inverse temperatures 2 and 1;
        # improving cold replica gives swap ratio 1/2 -> draw 0.25 swaps, draw 0.75 does not.
        for draw, expected_swaps in ((0.25, 1), (0.75, 0)):
            with self.subTest(draw=draw):
                space = ev_cls(seeds=[1.0], fingerprint_fn=str, mutate_fn=lambda x, rng: 2.0)
                opt = pt_cls(n_replicas=2, t_min=0.5, t_max=1.0).bind(space)
                seed_cand, _ = opt.ask()
                opt.tell(seed_cand, out_cls(str(seed_cand), fitness=seed_cand, error=0.0, trainable=True))
                cand, _ = opt.ask_batch(1)[0]
                with mock.patch.object(opt._rng, "random", return_value=draw):
                    opt.tell(cand, out_cls(str(cand), fitness=cand, error=0.0, trainable=True))
                self.assertEqual(opt.stats()["pt_swaps"], expected_swaps)

    def test_local_parallel_tempering_replica_exchange_sign(self) -> None:
        from optimisers.library import (
            EvaluationFeedback,
            EvaluationRequest,
            ParallelTemperingOptimiser,
            SearchSpace,
        )

        # Pure stdlib test covering optimisers/library.py ParallelTemperingOptimiser.
        # Exact log acceptance for minimization: (1/T_i - 1/T_{i+1}) * (oi - oj).
        sp = SearchSpace(space_type="continuous", dimension=1, bounds=((0.0, 10.0),))

        # Case 1: cold replica (idx=0, T=0.5, beta=2) holds worse cost 2.0;
        # hot replica (idx=1, T=1.0, beta=1) holds better cost 1.0 -> log_acc = +1.0 >= 0 (always swaps).
        opt_up = ParallelTemperingOptimiser(sp, seed=0, num_replicas=2, t_min=0.5, t_max=1.0, swap_every=2)
        opt_up._states = [[2.0], [1.0]]
        opt_up._objs = [2.0, 1.0]
        opt_up._step = 1
        with mock.patch.object(opt_up._rng, "random", return_value=0.9999):
            opt_up.tell([EvaluationRequest([2.0], tag="0")], [EvaluationFeedback(2.0, valid=True)])
        self.assertEqual(opt_up._objs, [1.0, 2.0])
        self.assertEqual(opt_up._states, [[1.0], [2.0]])

        # Case 2: cold replica holds better cost 1.0; hot holds worse cost 2.0 -> log_acc = -1.0 (p = e^-1 ~ 0.3679).
        for draw, should_swap in ((0.20, True), (0.60, False)):
            with self.subTest(draw=draw):
                opt_dn = ParallelTemperingOptimiser(sp, seed=0, num_replicas=2, t_min=0.5, t_max=1.0, swap_every=2)
                opt_dn._states = [[1.0], [2.0]]
                opt_dn._objs = [1.0, 2.0]
                opt_dn._step = 1
                with mock.patch.object(opt_dn._rng, "random", return_value=draw):
                    opt_dn.tell([EvaluationRequest([1.0], tag="0")], [EvaluationFeedback(1.0, valid=True)])
                expected_objs = [2.0, 1.0] if should_swap else [1.0, 2.0]
                self.assertEqual(opt_dn._objs, expected_objs)

    def test_cuda_evaluators_match_cpu_exactly(self) -> None:
        if not _has_cuda_torch():
            self.skipTest("CUDA PyTorch unavailable in stdlib test interpreter")
        from search.gpu_discovery import (
            _build_o02_cuda_tables,
            _prepare_n03_row_table_cuda,
            evaluate_n03_batch_cuda,
            evaluate_o02_batch_cuda,
        )

        # N03 64x64 exact LRU + reordering cost parity.
        _sp64, fix64 = make_n03_competitive_space(64, block_size=8, seed=20261228)
        rows = fix64["block_columns_by_row"]
        rng = random.Random(99)
        perms = [
            list(range(64)),
            sorted(range(64), key=lambda i: (rows[i], i)),
        ]
        for _ in range(6):
            p = list(range(64))
            rng.shuffle(p)
            perms.append(p)
        tbl, _ = _prepare_n03_row_table_cuda(rows, device="cuda")
        gpu_n03 = evaluate_n03_batch_cuda(perms, tbl, cache_cap=fix64["cache_cap"], block_size=8)
        for idx, p in enumerate(perms):
            cpu = evaluate_n03_with_reordering(p, rows, cache_cap=fix64["cache_cap"], block_size=8)
            self.assertEqual(gpu_n03["lru_misses"][idx], cpu["lru_misses"])
            self.assertEqual(gpu_n03["moved_rows"][idx], cpu["moved_rows"])
            self.assertEqual(gpu_n03["reordering_cost"][idx], cpu["reordering_cost"])
            self.assertEqual(gpu_n03["total_cost"][idx], cpu["total_cost"])

        # O02 N=16, k=3 exact 0-1 parity across valid & broken networks.
        batcher = [[i, j] for i, j in batcher_odd_even_mergesort_wires(16)]
        broken1 = batcher[:20]
        broken2 = batcher[5:]
        sel = [[p, j] for p in range(3) for j in range(15, p, -1)]
        nets = [batcher, sel, broken1, broken2]
        init_t, pop_t, lut_t = _build_o02_cuda_tables(16, device="cuda")
        gpu_o02 = evaluate_o02_batch_cuda(nets, init_t, pop_t, lut_t, n=16, k=3, max_wires=80)
        for idx, net in enumerate(nets):
            cpu = evaluate_o02_network_cpu(net, n=16, k=3, max_wires=80)
            self.assertEqual(gpu_o02[idx]["valid_top_k"], cpu["valid_top_k"])
            self.assertEqual(gpu_o02[idx]["failing_01_patterns"], cpu["failing_01_patterns"])
            self.assertEqual(gpu_o02[idx]["depth"], cpu["depth"])


if __name__ == "__main__":
    unittest.main()
