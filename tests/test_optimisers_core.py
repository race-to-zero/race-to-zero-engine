# SPDX-License-Identifier: Apache-2.0
"""Unit tests for optimisers.interface, optimisers.library, and optimisers.obean."""

from __future__ import annotations

import json
from pathlib import Path
import random
import sys
import unittest
from unittest import mock

from optimisers import (
    BUILTIN_OBEAN_PROGRAMS,
    OPTIMISER_REGISTRY,
    BudgetTracker,
    EvaluationFeedback,
    ObeanError,
    ObeanOptimiser,
    OptimiserState,
    PTEMCProbeAdapter,
    SearchSpace,
    get_optimiser,
    list_optimisers,
    mutate_obean_program,
    parse_obean,
    validate_obean,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _sphere(x: list[float]) -> float:
    return sum((v - 0.25) ** 2 for v in x)


def _perm_dist(p: list[int], target: tuple[int, ...] = (3, 1, 4, 0, 2, 5)) -> float:
    return float(sum(1 for a, b in zip(p, target) if a != b))


def _discrete_obj(d: list[int]) -> float:
    return float(sum(abs(v - 2) for v in d))


class TestOptimiserInterfaceAndLibrary(unittest.TestCase):
    def test_search_space_sample_validate_repair(self) -> None:
        rng = random.Random(123)
        cont = SearchSpace("continuous", 3, bounds=((-1.0, 1.0), (-2.0, 2.0), (0.0, 4.0)))
        c = cont.sample(rng)
        self.assertTrue(cont.validate(c))
        self.assertFalse(cont.validate([10.0, 0.0, 0.0]))
        self.assertTrue(cont.validate(cont.clip_or_repair([10.0, float("nan"), -5.0], rng)))

        perm = SearchSpace("permutation", 6)
        p = perm.sample(rng)
        self.assertTrue(perm.validate(p))
        self.assertFalse(perm.validate([0, 0, 1, 2, 3, 4]))
        self.assertTrue(perm.validate(perm.clip_or_repair([0, 0, 99, 2], rng)))

        disc = SearchSpace("discrete", 3, choices=((0, 1, 2), (0, 1, 2), (0, 1, 2)))
        self.assertTrue(disc.validate(disc.sample(rng)))
        self.assertFalse(disc.validate([0, 9, 1]))
        self.assertTrue(disc.validate(disc.clip_or_repair([0, 9, 1], rng)))

        mixed = SearchSpace("mixed", 3, bounds=((-1.0, 1.0),), choices=((0, 1), ("a", "b")))
        self.assertTrue(mixed.validate(mixed.sample(rng)))

    def test_budget_tracker_hard_limits(self) -> None:
        t = {"now": 0.0}
        bt = BudgetTracker(
            max_evals=5,
            max_wall_seconds=10.0,
            max_invalid_proposals=2,
            clock=lambda: t["now"],
        )
        self.assertFalse(bt.over_budget())
        bt.charge(EvaluationFeedback(1.0, valid=True, cost_charged=1))
        bt.charge(EvaluationFeedback(1.0, valid=False, cost_charged=1))
        self.assertFalse(bt.over_budget())
        bt.charge(EvaluationFeedback(1.0, valid=False, cost_charged=1))
        self.assertTrue(bt.over_budget())  # hit max_invalid_proposals=2

        bt2 = BudgetTracker(max_evals=2, max_wall_seconds=5.0, clock=lambda: t["now"])
        bt2.charge(EvaluationFeedback(0.5, valid=True, cost_charged=2))
        self.assertTrue(bt2.over_budget())
        self.assertEqual(bt2.remaining_evals, 0)

        bt3 = BudgetTracker(max_evals=100, max_wall_seconds=1.0, clock=lambda: t["now"])
        t["now"] = 2.0
        self.assertTrue(bt3.over_budget())

    def test_all_reference_optimisers_deterministic_and_checkpointable(self) -> None:
        cont = SearchSpace("continuous", 4, bounds=((-2.0, 2.0),) * 4)
        perm = SearchSpace("permutation", 6)
        disc = SearchSpace("discrete", 4, choices=((0, 1, 2, 3),) * 4)
        caps = list_optimisers()
        self.assertEqual(len(caps), len(OPTIMISER_REGISTRY))

        for name in sorted(OPTIMISER_REGISTRY):
            if name == "pt_emc_probe":
                continue
            with self.subTest(optimiser=name):
                # Run continuous deterministically with checkpoint/resume at step 12.
                opt1 = get_optimiser(name, cont, seed=7)
                opt2 = get_optimiser(name, cont, seed=7)
                opt_r = get_optimiser(name, cont, seed=99)

                for step in range(24):
                    reqs1 = opt1.ask(1)
                    fbs1 = [EvaluationFeedback(_sphere(r.candidate), valid=cont.validate(r.candidate)) for r in reqs1]
                    opt1.tell(reqs1, fbs1)

                    if step == 12:
                        ckpt_json = json.dumps(opt2.state_dict().to_dict(), sort_keys=True)
                        restored = OptimiserState.from_dict(json.loads(ckpt_json))
                        opt_r.load_state_dict(restored)
                        opt2 = opt_r
                        # Tampered checkpoint must fail SHA-256 integrity check.
                        tampered = json.loads(ckpt_json)
                        tampered["step"] = 999
                        with self.assertRaises(ValueError):
                            OptimiserState.from_dict(tampered)

                    reqs2 = opt2.ask(1)
                    fbs2 = [EvaluationFeedback(_sphere(r.candidate), valid=cont.validate(r.candidate)) for r in reqs2]
                    opt2.tell(reqs2, fbs2)
                    self.assertEqual(reqs1[0].candidate, reqs2[0].candidate)

                b1, b2 = opt1.best(), opt2.best()
                self.assertIsNotNone(b1)
                self.assertEqual(b1, b2)

                # Space-aware optimisers must also run on permutation and discrete spaces.
                if "permutation" in opt1.capabilities.supported_spaces:
                    op_p = get_optimiser(name, perm, seed=11)
                    for _ in range(16):
                        reqs = op_p.ask(1)
                        fbs = [EvaluationFeedback(_perm_dist(r.candidate), valid=perm.validate(r.candidate)) for r in reqs]
                        op_p.tell(reqs, fbs)
                    self.assertIsNotNone(op_p.best())
                if "discrete" in opt1.capabilities.supported_spaces:
                    op_d = get_optimiser(name, disc, seed=11)
                    for _ in range(12):
                        reqs = op_d.ask(1)
                        fbs = [EvaluationFeedback(_discrete_obj(r.candidate), valid=disc.validate(r.candidate)) for r in reqs]
                        op_d.tell(reqs, fbs)
                    self.assertIsNotNone(op_d.best())

    def test_pt_emc_probe_adapter_honestly_unavailable(self) -> None:
        cont = SearchSpace("continuous", 2, bounds=((-1.0, 1.0), (-1.0, 1.0)))
        probe = PTEMCProbeAdapter(cont, seed=0)
        self.assertEqual(probe.capabilities.name, "pt_emc_probe")
        self.assertEqual(probe.capabilities.availability, "unavailable")
        self.assertFalse(probe.capabilities.is_fallback)
        with self.assertRaises(RuntimeError):
            probe.ask(1)


class TestObeanV1(unittest.TestCase):
    def test_builtins_validate_run_checkpoint_and_mutate(self) -> None:
        self.assertEqual(
            set(BUILTIN_OBEAN_PROGRAMS.keys()),
            {"obean_metropolis_v1", "obean_sa_adaptive_v1", "obean_es_momentum_v1"},
        )
        cont = SearchSpace("continuous", 4, bounds=((-2.0, 2.0),) * 4)
        perm = SearchSpace("permutation", 6)

        # Ensure schema JSON is valid JSON.
        schema = json.loads((REPO_ROOT / "challenges/schemas/obean-optimiser.schema.json").read_text(encoding="utf-8"))
        self.assertEqual(schema["properties"]["schema_version"]["const"], "rtz-obean-v1")

        # Must work identically even when bean-lang is absent.
        with mock.patch.dict(sys.modules, {"bean_ast": None, "bean_cbean": None}):
            for name, text in BUILTIN_OBEAN_PROGRAMS.items():
                with self.subTest(builtin=name):
                    vr = validate_obean(text)
                    self.assertTrue(vr.valid, vr.errors)
                    self.assertTrue(vr.ast_checked)
                    self.assertEqual(len(vr.sha256), 64)
                    prog = parse_obean(text)

                    # Continuous run + checkpoint/resume determinism.
                    o1 = ObeanOptimiser(text, cont, seed=5)
                    o2 = ObeanOptimiser(text, cont, seed=5)
                    for step in range(20):
                        r1 = o1.ask(1)
                        o1.tell(r1, [EvaluationFeedback(_sphere(x.candidate), True) for x in r1])
                        if step == 10:
                            saved = json.dumps(o2.state_dict().to_dict(), sort_keys=True)
                            o2_new = ObeanOptimiser(text, cont, seed=123)
                            o2_new.load_state_dict(json.loads(saved))
                            o2 = o2_new
                        r2 = o2.ask(1)
                        o2.tell(r2, [EvaluationFeedback(_sphere(x.candidate), True) for x in r2])
                        self.assertEqual(r1[0].candidate, r2[0].candidate)
                    self.assertEqual(o1.best(), o2.best())

                    # Permutation run.
                    op = ObeanOptimiser(text, perm, seed=3)
                    for _ in range(16):
                        rp = op.ask(1)
                        op.tell(rp, [EvaluationFeedback(_perm_dist(x.candidate), perm.validate(x.candidate)) for x in rp])
                    self.assertIsNotNone(op.best())

                    # Mutations yield valid canonical successors referencing parent SHA-256.
                    rng = random.Random(42)
                    for mkind in ("mutation_scale", "schedule", "acceptance", "population", "memory", "diversity", "recombination", "restart"):
                        child = mutate_obean_program(text, rng, mutation_kind=mkind)
                        cvr = validate_obean(child)
                        self.assertTrue(cvr.valid, f"{mkind}: {cvr.errors}")
                        cprog = parse_obean(child)
                        self.assertEqual(cprog.header.parent, prog.sha256[:16])

    def test_adversarial_obean_inputs_rejected(self) -> None:
        base = BUILTIN_OBEAN_PROGRAMS["obean_metropolis_v1"]

        def _mut_json(fn: object) -> str:
            head, body = base.split("\n{", 1)
            data = json.loads("{" + body)
            fn(data)  # type: ignore[operator]
            return head + "\n" + json.dumps(data, indent=2) + "\n"

        bad_cases = [
            b"\xef\xbb\xbf" + base.encode("utf-8"),  # BOM
            base.replace("#@capabilities eval_objective", "#@capabilities exec_shell"),
            base.replace("#@kind obean", "#@kind sbean"),
            base.replace('"description": "', '"description": "import os '),
            base.replace('"description": "', '"description": "callback '),
            base.replace('"description": "', '"description": "evaluator_source '),
            base.replace('"description": "', '"description": "hidden_optima '),
            base.replace('"description": "', '"description": "https://evil.test '),
            base.replace('"description": "', '"description": "../secret '),
            base.replace('"population_size": 1,', '"population_size": 1,\n  "population_size": 2,'),
            base.replace('"threshold": 0.0', '"threshold": NaN'),
            _mut_json(lambda d: d.update({"unknown_key": 1})),
            _mut_json(lambda d: d["state_budget"].update({"max_state_bytes": 999_999})),
            _mut_json(lambda d: d["acceptance"].update({"expr": "__import__('os').system('ls')"})),
            _mut_json(lambda d: d["acceptance"].update({"expr": "temp.bit_length()"})),
            _mut_json(lambda d: d["acceptance"].update({"expr": "unknown_var + 1"})),
            _mut_json(lambda d: d["acceptance"].update({"expr": "max(1, a=2)"})),
            _mut_json(lambda d: d["bean_expr_clauses"] if "bean_expr_clauses" in d else d.update({"bean_expr_clauses": {"bad": "lambda x: x"}})),
            _mut_json(lambda d: d.update({"population_size": 1, "elite_count": 4})),
        ]
        for idx, raw in enumerate(bad_cases):
            with self.subTest(case=idx):
                vr = validate_obean(raw)
                self.assertFalse(vr.valid, f"Case {idx} unexpectedly passed!")
                self.assertTrue(vr.errors)
                with self.assertRaises(ObeanError):
                    parse_obean(raw)


if __name__ == "__main__":
    unittest.main()
