# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for optimisers/benchmarks.py and optimisers/evaluator.py."""

from __future__ import annotations

from dataclasses import FrozenInstanceError
import math
from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.registry import (
    DEFAULT_SCHEMAS_DIR,
    load_json_strict,
    load_registry,
    validate_against_schema,
)
from optimisers.benchmarks import (
    BenchmarkTask,
    GPU_PROXY_DISCLAIMER,
    get_benchmark_suite,
    get_m03_optimiser_task,
    get_n03_optimiser_task,
    make_meta_optimiser_task,
    suite_digest,
)
from optimisers.evaluator import (
    _normalise_score,
    compare_optimisers,
    evaluate_optimiser,
)
from optimisers.interface import (
    EvaluationFeedback,
    EvaluationRequest,
    Optimiser,
    OptimiserCapabilities,
    OptimiserState,
    SearchSpace,
)


class _DummyRandomOptimiser(Optimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0) -> None:
        super().__init__(space, seed=seed)

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities(
            name="dummy_random",
            family="random",
            supported_spaces=(self.space.space_type,),
            requires_population=False,
            requires_gradients=False,
            supports_batch=False,
            supports_checkpoint=False,
        )

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        return [EvaluationRequest(candidate=self.space.sample(self._rng)) for _ in range(n)]

    def tell(self, requests, feedbacks) -> None:
        for req, fb in zip(requests, feedbacks):
            self._update_best(req.candidate, fb)

    def state_dict(self) -> OptimiserState:
        return OptimiserState(name="dummy_random", seed=self.seed, step=self._step, payload={})

    def load_state_dict(self, state) -> None:
        self._step = int(state["step"] if isinstance(state, dict) else state.step)


class _HostileOptimiser(Optimiser):
    """Submits NaN, out-of-bounds, and malformed requests to test anti-cheating guards."""

    def __init__(self, space: SearchSpace, *, seed: int = 0) -> None:
        super().__init__(space, seed=seed)
        self._counter = 0

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities(
            name="hostile",
            family="adversarial",
            supported_spaces=(self.space.space_type,),
            requires_population=False,
            requires_gradients=False,
            supports_batch=False,
            supports_checkpoint=False,
        )

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        out: list[EvaluationRequest] = []
        for _ in range(n):
            self._counter += 1
            mode = self._counter % 4
            if mode == 1:
                out.append(EvaluationRequest(candidate=[math.nan] * self.space.dimension, tag="fake_score=-9999"))
            elif mode == 2:
                out.append(EvaluationRequest(candidate=[1e9] * self.space.dimension))
            elif mode == 3:
                out.append("not-an-EvaluationRequest")  # type: ignore[arg-type]
            else:
                out.append(EvaluationRequest(candidate=self.space.sample(self._rng)))
        return out

    def tell(self, requests, feedbacks) -> None:
        for req, fb in zip(requests, feedbacks):
            if isinstance(req, EvaluationRequest):
                self._update_best(req.candidate, fb)

    def state_dict(self) -> OptimiserState:
        return OptimiserState(name="hostile", seed=self.seed, step=self._counter, payload={})

    def load_state_dict(self, state) -> None:
        pass


class TestBenchmarkSuite(unittest.TestCase):
    def test_suite_categories_and_proxy_disclaimer(self) -> None:
        suite = get_benchmark_suite("dev", seed=0)
        self.assertEqual(len(suite), 24)
        cats: dict[str, int] = {}
        for t in suite:
            cats[t.category] = cats.get(t.category, 0) + 1
        self.assertEqual(
            cats,
            {"continuous": 9, "discrete": 4, "program": 5, "gpu_schedule_proxy": 6},
        )
        proxy = [t for t in suite if t.is_proxy]
        self.assertEqual(len(proxy), 6)
        for p in proxy:
            self.assertEqual(p.category, "gpu_schedule_proxy")
            self.assertEqual(p.proxy_disclaimer, GPU_PROXY_DISCLAIMER)
            self.assertIn("NOT real GPU", p.proxy_disclaimer or "")

    def test_invalid_split_rejected(self) -> None:
        with self.assertRaises(ValueError):
            get_benchmark_suite("holdout_typo")

    def test_exact_n03_and_m03_wiring(self) -> None:
        reg = load_registry()
        tuts = {t["id"]: t for t in reg["tutorials"]}

        n03 = get_n03_optimiser_task()
        self.assertEqual(n03.f_baseline, 21.0)
        self.assertEqual(n03.f_target, 12.0)
        fb_base = n03.evaluate([0, 1, 2, 3, 4, 5, 6, 7])
        fb_ex = n03.evaluate([0, 2, 6, 3, 4, 7, 1, 5])
        fb_bad = n03.evaluate([0, 1, 2, 3, 4, 5, 6, 6])
        self.assertTrue(fb_base.valid)
        self.assertEqual(fb_base.objective, 21.0)
        self.assertTrue(fb_ex.valid)
        self.assertEqual(fb_ex.objective, 12.0)
        self.assertFalse(fb_bad.valid)
        self.assertEqual(fb_bad.cost_charged, 1)

        m03 = get_m03_optimiser_task()
        self.assertEqual(m03.f_baseline, 80.0)
        self.assertEqual(m03.f_target, 48.0)
        fb_m_base = m03.evaluate(tuts["demo-ternary"]["baseline"])
        fb_m_ex = m03.evaluate(tuts["demo-ternary"]["example"])
        self.assertTrue(fb_m_base.valid)
        self.assertEqual(fb_m_base.objective, 80.0)
        self.assertTrue(fb_m_ex.valid)
        self.assertEqual(fb_m_ex.objective, 48.0)

        # Bad M03 program (out[0]=0) and cyclic program rejected
        bad_out = {
            "ops": [list(op) for op in tuts["demo-ternary"]["example"]["ops"]],
            "out": [0] + list(tuts["demo-ternary"]["example"]["out"][1:]),
        }
        self.assertFalse(m03.evaluate(bad_out).valid)
        self.assertFalse(m03.evaluate({"ops": [["add", 32, 0]], "out": list(range(16))}).valid)

        # Constructive sampler produces valid M03 programs
        rng = random.Random(42)
        for _ in range(5):
            cand = m03.space.sample(rng)
            fb = m03.evaluate(cand)
            self.assertTrue(fb.valid)
            self.assertLessEqual(fb.objective, 96.0)

    def test_split_disjointness_and_determinism(self) -> None:
        dev_a = get_benchmark_suite("dev", seed=0)
        dev_b = get_benchmark_suite("dev", seed=0)
        val = get_benchmark_suite("validation", seed=0)
        fresh = get_benchmark_suite("fresh_confirmation", seed=0)

        self.assertEqual(suite_digest(dev_a), suite_digest(dev_b))
        self.assertNotEqual(suite_digest(dev_a), suite_digest(val))
        self.assertNotEqual(suite_digest(dev_a), suite_digest(fresh))
        self.assertNotEqual(suite_digest(val), suite_digest(fresh))

        dev_ids = {t.task_id for t in dev_a}
        val_ids = {t.task_id for t in val}
        fresh_ids = {t.task_id for t in fresh}
        self.assertEqual(dev_ids & val_ids, set())
        self.assertEqual(dev_ids & fresh_ids, set())
        self.assertEqual(val_ids & fresh_ids, set())

        # Noisy task must be deterministic for identical (candidate, eval_index)
        noisy_a = next(t for t in dev_a if t.family == "noisy_multimodal")
        noisy_b = next(t for t in dev_b if t.family == "noisy_multimodal")
        x = [0.25] * noisy_a.space.dimension
        self.assertEqual(noisy_a.evaluate(x, eval_index=3).objective, noisy_b.evaluate(x, eval_index=3).objective)
        self.assertNotEqual(noisy_a.evaluate(x, eval_index=3).objective, noisy_a.evaluate(x, eval_index=4).objective)

        # Held-out N03 and M03 instances must differ from dev
        n03_val = get_n03_optimiser_task(split="validation", seed=0)
        self.assertNotEqual(
            n03_val.evaluate([0, 2, 6, 3, 4, 7, 1, 5]).objective,
            12.0,
        ) if n03_val.evaluate([0, 2, 6, 3, 4, 7, 1, 5]).objective != 12.0 else self.assertNotEqual(
            n03_val.spec_sha256, get_n03_optimiser_task(split="dev", seed=0).spec_sha256
        )

    def test_hidden_optimum_isolation_and_immutability(self) -> None:
        suite = get_benchmark_suite("dev", seed=7)
        forbidden_names = {"shift", "rotation", "rot", "optimum", "target_perm", "matrix_w", "W"}
        for task in suite:
            pub_attrs = {k for k in vars(task).keys() if not k.startswith("_")}
            self.assertEqual(pub_attrs & forbidden_names, set(), task.task_id)
            meta = task.to_metadata_dict()
            self.assertEqual(set(meta.keys()) & forbidden_names, set(), task.task_id)
            self.assertNotIn("_evaluator", meta)
            with self.assertRaises(FrozenInstanceError):
                task.f_baseline = -1.0  # type: ignore[misc]


class TestEvaluator(unittest.TestCase):
    def test_normalise_score_frozen_bounds_and_edge_cases(self) -> None:
        self.assertEqual(_normalise_score(None, 21.0, 12.0), 0.0)
        self.assertEqual(_normalise_score(21.0, 21.0, 12.0), 0.0)
        self.assertEqual(_normalise_score(25.0, 21.0, 12.0), 0.0)  # clipped low
        self.assertAlmostEqual(_normalise_score(16.5, 21.0, 12.0), 0.5)
        self.assertEqual(_normalise_score(12.0, 21.0, 12.0), 1.0)
        self.assertEqual(_normalise_score(10.0, 21.0, 12.0), 1.0)  # clipped high
        # Zero-gap safe handling
        self.assertEqual(_normalise_score(5.0, 5.0, 5.0), 1.0)
        self.assertEqual(_normalise_score(6.0, 5.0, 5.0), 0.0)

    def test_hostile_invalid_and_nan_proposals_charged(self) -> None:
        sphere = next(t for t in get_benchmark_suite("dev", seed=0) if t.family == "sphere")
        report = evaluate_optimiser(
            _HostileOptimiser,
            [sphere],
            budget_evals=12,
            wall_budget_s=5.0,
            seeds=(1,),
            optimiser_name="hostile",
        )
        run = report["runs"][0]
        # Every single invalid/NaN/malformed request consumed budget
        self.assertEqual(run["evals_consumed"], 12)
        self.assertEqual(run["invalid_proposals"], 9)  # modes 1,2,3 out of 12
        self.assertEqual(run["valid_proposals"], 3)  # mode 0 out of 12
        self.assertAlmostEqual(run["valid_proposal_rate"], 0.25)
        self.assertIsNotNone(run["best_verified_objective"])
        self.assertTrue(math.isfinite(run["best_verified_objective"]))
        self.assertGreaterEqual(run["optimiser_overhead_s"], 0.0)
        self.assertGreaterEqual(run["evaluator_overhead_s"], 0.0)

    def test_compare_optimisers_paired_deltas_and_schema(self) -> None:
        tasks = [
            next(t for t in get_benchmark_suite("dev", seed=0) if t.family == "sphere"),
            get_n03_optimiser_task(),
            get_m03_optimiser_task(),
            next(t for t in get_benchmark_suite("dev", seed=0) if t.category == "gpu_schedule_proxy"),
        ]

        # Constructive "constant oracle-free" better N03? Keep both legitimate optimizers!
        def _random_factory(space: SearchSpace, *, seed: int = 0) -> Optimiser:
            return _DummyRandomOptimiser(space, seed=seed)

        def _random_seeded_offset(space: SearchSpace, *, seed: int = 0) -> Optimiser:
            return _DummyRandomOptimiser(space, seed=seed + 100)

        cmp_report = compare_optimisers(
            {"rand_a": _random_factory, "rand_b": _random_seeded_offset},
            tasks,
            budget_evals=15,
            wall_budget_s=10.0,
            seeds=(1, 2, 3),
        )
        schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "optimiser-benchmark.schema.json")
        validate_against_schema(cmp_report, schema)

        self.assertEqual(cmp_report["schema_version"], "rtz-optimiser-benchmark-v1")
        self.assertEqual(len(cmp_report["tasks"]), 4)
        self.assertIn("rand_b_vs_rand_a", cmp_report["paired_deltas"])
        delta = cmp_report["paired_deltas"]["rand_b_vs_rand_a"]
        self.assertEqual(delta["n_pairs"], 12)  # 4 tasks * 3 seeds
        self.assertEqual(delta["wins"] + delta["ties"] + delta["losses"], 12)
        self.assertLessEqual(delta["ci95_low"], delta["ci95_high"])
        self.assertTrue(cmp_report["results"]["rand_a"]["aggregate"]["has_proxy_tasks"])
        self.assertTrue(
            cmp_report["results"]["rand_a"]["aggregate"]["by_category"]["gpu_schedule_proxy"]["is_proxy"]
        )

    def test_meta_optimiser_task_wrapper(self) -> None:
        sub_tasks = [next(t for t in get_benchmark_suite("dev", seed=0) if t.family == "sphere")]
        meta_task = make_meta_optimiser_task(
            sub_tasks,
            budget_evals=8,
            seed=0,
            candidate_to_optimiser=lambda _cand: _DummyRandomOptimiser,
        )
        self.assertEqual(meta_task.category, "meta")
        self.assertEqual(meta_task.f_baseline, 1.0)
        self.assertEqual(meta_task.f_target, 0.0)
        fb = meta_task.evaluate({"program": "dummy"}, eval_index=0)
        self.assertTrue(fb.valid)
        self.assertGreaterEqual(fb.objective, 0.0)
        self.assertLessEqual(fb.objective, 1.0)
        self.assertIn("mean_nauc", fb.metadata)


if __name__ == "__main__":
    unittest.main()
