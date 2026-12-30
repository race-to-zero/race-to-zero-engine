# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive RSI@home Alpha regression tests (profile isolation, expressiveness, recursion, ledger)."""

from __future__ import annotations

import json
import math
import random
import unittest

from checkers import pipeline, replay, semantic
from checkers.bean import sbean
from optimisers import benchmarks, evaluator, interface, meta_evolve, obean, verify
from tools import export_snapshot, scoring


class TestSbeanOptConsolidationAndIsolation(unittest.TestCase):
    def test_builtin_programs_parse_and_canonicalize_idempotently(self) -> None:
        self.assertGreaterEqual(len(obean.BUILTIN_SBEAN_OPT_PROGRAMS), 5)
        for name, text in obean.BUILTIN_SBEAN_OPT_PROGRAMS.items():
            self.assertTrue(text.startswith("#@sbean version=2\n#@kind opt\n"), name)
            doc = sbean.parse_sbean(text)
            val = sbean.validate_sbean(text)
            self.assertTrue(val.valid, name)
            self.assertFalse(val.proof_verified, name)
            self.assertFalse(val.compilation_is_proof, name)
            canon1, sha1 = sbean.canonicalize_sbean(doc)
            canon2, sha2 = sbean.canonicalize_sbean(canon1)
            self.assertEqual(sha1, sha2, name)
            # Comments & whitespace must not change canonical digest.
            commented = canon1.replace("opt ", "// hello\nopt ", 1)
            _, sha3 = sbean.canonicalize_sbean(commented)
            self.assertEqual(sha1, sha3, name)

    def test_legacy_obean_rejected_by_default_and_migratable_explicitly(self) -> None:
        legacy = (
            "#@obean version=1\n"
            "#@kind obean\n"
            "#@name legacy_demo\n"
            "#@parent none\n"
            "#@capabilities eval_objective\n"
            + json.dumps({
                "schema_version": "rtz-obean-v1",
                "strategy_id": "legacy_demo",
                "population_size": 4,
                "elite_count": 2,
                "num_islands": 1,
                "migration_interval": 16,
                "migration_rate": 0.0,
                "mutation": {
                    "scale": 0.1,
                    "rate": 0.5,
                    "swap_count": 1,
                    "adaptive_step": True,
                    "kind_weights": {"gaussian": 1.0, "swap": 1.0, "scramble": 0.2, "coordinate": 0.3},
                },
                "recombination": {"enabled": False, "rate": 0.0, "blend_alpha": 0.5, "mode": "none"},
                "acceptance": {"kind": "metropolis", "threshold": 0.0},
                "schedule": {"kind": "constant", "temp_start": 1.0, "temp_end": 1.0, "decay": 1.0},
                "memory": {
                    "momentum": 0.0,
                    "history_window": 16,
                    "covariance_adapt": False,
                    "step_adapt_rate": 0.05,
                    "target_accept_rate": 0.25,
                },
                "diversity": {"novelty_weight": 0.0, "archive_bins": 4},
                "surrogate": {"enabled": False, "blend_weight": 0.0, "min_samples": 8},
                "exploration_split": {"explore_fraction": 0.2, "exploit_fraction": 0.8, "dynamic_shift": 0.0},
                "restart": {"stale_steps": 32, "keep_best": True},
                "budget_split": {"warmup_fraction": 0.1, "search_fraction": 0.7, "refine_fraction": 0.2},
                "state_budget": {"max_state_bytes": 16384, "max_history_entries": 32},
                "bean_expr_clauses": {"step_mod": "max(0.01, scale * (1 - 0.5 * progress))"},
            })
            + "\n"
        )
        with self.assertRaises(obean.ObeanError):
            obean.parse_optimiser_source(legacy, allow_legacy_obean=False)
        res_strict = verify.verify_optimiser_submission(legacy, replay_lean=False)
        self.assertFalse(res_strict["structural_checks_passed"])
        migrated = obean.migrate_obean_to_sbean_opt(legacy, race="OPT-01")
        self.assertTrue(migrated.startswith("#@sbean version=2\n#@kind opt\n#@race OPT-01\n"))
        res_mig = verify.verify_optimiser_submission(migrated, replay_lean=False)
        self.assertTrue(res_mig["structural_checks_passed"])
        self.assertEqual(res_mig["profile"], "sbean_v2_opt")

    def test_cross_profile_isolation_blocks_all_algorithm_paths(self) -> None:
        opt_src = obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_pt_emc_archive_v1"]
        # 1. Wrong race ID on #@kind opt.
        bad_race = opt_src.replace("#@race OPT-02", "#@race O02")
        with self.assertRaises(sbean.SBeanError):
            sbean.parse_sbean(bad_race)
        # 2. Algorithm kind targeting OPT-01 rejected.
        alg_opt_race = (
            "#@sbean version=2\n#@kind alg\n#@race OPT-01\n#@spec_version 1\n#@parent none\n"
            "alg bad {\n  perm p[2] = [0, 1];\n}\n"
        )
        with self.assertRaises(sbean.SBeanError):
            sbean.parse_sbean(alg_opt_race)
        # 3. Trusted lowerer rejects #@kind opt.
        with self.assertRaises(sbean.SBeanError) as ctx:
            sbean.lower_sbean_to_race_ir(opt_src)
        self.assertEqual(ctx.exception.rejection_category, "wrong_profile_kind")
        # 4. verify_sbean_strict rejects #@kind opt.
        strict_res = sbean.verify_sbean_strict(opt_src)
        self.assertEqual(strict_res["status"], "failed")
        self.assertEqual(strict_res["rejection_category"], "wrong_profile_kind")
        # 5. replay.verify_sbean_bytes rejects #@kind opt.
        rep = replay.verify_sbean_bytes(opt_src.encode("utf-8"))
        self.assertFalse(rep["accepted"])
        self.assertEqual(rep["rejection_category"], "optimiser_profile_not_algorithm_record")
        # 6. semantic.verify_race_semantics rejects #@kind opt.
        sem = semantic.verify_race_semantics("O02", opt_src, replay_lean=False)
        self.assertEqual(sem.status, "failed")
        self.assertEqual(sem.rejection_category, "optimiser_profile_not_algorithm_record")
        # 7. pipeline.run_sbean_pipeline never marks #@kind opt eligible_for_record.
        pip = pipeline.run_sbean_pipeline(opt_src, replay_lean=False)
        self.assertFalse(pip["eligible_for_record"])
        # 8. Raw JSON disguised as .sbean opt rejected.
        fake_json = (
            "#@sbean version=2\n#@kind opt\n#@race OPT-01\n#@spec_version 1\n#@parent none\n"
            '{"population_size": 1}\n'
        )
        with self.assertRaises(sbean.SBeanError):
            sbean.validate_sbean(fake_json)


class TestExpressiveInterpreterAndFairEvaluator(unittest.TestCase):
    def test_expressive_capabilities_execute_and_roundtrip_state(self) -> None:
        cont_task = benchmarks.get_race_suite("OPT-01", "dev", seed=7)[0]
        src = obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_surrogate_qd_v1"]
        opt = obean.SbeanOptimiser(src, cont_task.space, seed=7, budget_evals=24, allow_legacy_obean=False)
        for step in range(16):
            reqs = opt.ask(1)
            fbs = [cont_task.evaluate(reqs[0].candidate, eval_index=step + 1)]
            opt.tell(reqs, fbs)
        self.assertGreater(len(opt._surrogate_hist), 6)
        self.assertGreater(len(opt._archive), 0)
        self.assertEqual(len(opt._islands), 2)
        st = opt.state_dict()
        self.assertLessEqual(len(interface.canonical_json_bytes(st.payload)), 32_768)
        reloaded = obean.SbeanOptimiser(src, cont_task.space, seed=99, budget_evals=24, allow_legacy_obean=False)
        reloaded.load_state_dict(st)
        self.assertEqual(reloaded.ask(1)[0].candidate, opt.ask(1)[0].candidate)

    def test_confirmation_salt_and_opt05_nested_eval_accounting(self) -> None:
        t_a = benchmarks.get_race_suite("OPT-01", "fresh_confirmation", seed=0, confirmation_salt="salt-A")[0]
        t_b = benchmarks.get_race_suite("OPT-01", "fresh_confirmation", seed=0, confirmation_salt="salt-B")[0]
        probe = [0.5] * t_a.space.dimension
        self.assertNotEqual(
            t_a.evaluate(probe, eval_index=1).objective,
            t_b.evaluate(probe, eval_index=1).objective,
        )
        # Invalid proposals are charged to BudgetTracker.
        meta_task = benchmarks.get_race_suite(
            "OPT-05", "dev", seed=1, inner_budget_evals=8, inner_seeds=(0, 1), max_nested_evals=200
        )[0]
        bad_fb = meta_task.evaluate("not-a-valid-sbean", eval_index=1)
        self.assertFalse(bad_fb.valid)
        self.assertEqual(bad_fb.cost_charged, 1)
        good_fb = meta_task.evaluate(obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], eval_index=2)
        self.assertTrue(good_fb.valid)
        self.assertGreater(good_fb.metadata["inner_evals_used"], 0)
        # Receipt carries empirical-only flags & salt hash.
        suite = benchmarks.get_race_suite("OPT-02", "fresh_confirmation", seed=3, confirmation_salt="nonce-123")[:1]
        rep = evaluator.evaluate_optimiser(
            lambda sp, *, seed=0, budget_evals=12: obean.SbeanOptimiser(
                obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_pt_emc_archive_v1"],
                sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
            ),
            suite,
            budget_evals=12,
            seeds=(0, 1),
            optimiser_name="opt_pt_emc_archive_v1",
        )
        rec = evaluator.build_optimiser_eval_receipt(
            rep, race_id="OPT-02", split="fresh_confirmation", sbean_sha256="a" * 64, confirmation_salt="nonce-123"
        )
        self.assertEqual(rec["dimension"], "optimiser_benchmark")
        self.assertFalse(rec["proof_verified"])
        self.assertFalse(rec["eligible_for_algorithm_record"])
        self.assertIsNotNone(rec["confirmation_salt_sha256"])

    def test_genuine_recursive_rsi_experiment_with_fixed_control(self) -> None:
        exp = meta_evolve.run_recursive_rsi_experiment(
            obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"],
            confirmation_salt="unit-test-salt-2026",
            outer_budget=3,
            inner_budget=8,
            inner_seeds=(0,),
            confirmation_seeds=(10,),
            rng_seed=123,
            wall_budget_s=60.0,
        )
        self.assertEqual(exp["schema_version"], "rtz-rsi-recursive-experiment-v1")
        self.assertEqual(exp["recursion_mechanism"], "gen_k_instantiated_as_outer_meta_optimiser_on_stateless_OPT-05")
        self.assertIn(exp["verdict"], {"positive", "inconclusive", "negative"})
        self.assertEqual(len(exp["generations"]), 3)
        self.assertEqual(exp["generations"][2]["discovered_by"], "gen1_searching_OPT-05")
        self.assertEqual(exp["fixed_search_control"]["discovered_by"], "fixed_gen0_searching_OPT-05_no_peeking")
        self.assertEqual(exp["random_search_control"]["discovered_by"], "uniform_random_mutations_OPT-05")
        self.assertGreater(exp["total_compute_expenditure"]["inner_evals"], 0)
        self.assertFalse(exp["auto_deployed_to_production"])
        self.assertFalse(exp["modified_evaluator"])
        self.assertFalse(exp["modified_limits"])

    def test_opt05_evaluation_order_invariance_and_repeated_evaluation(self) -> None:
        # Reuse ONE single OPT-05 task object across all 5 competitors in forward AND reverse order.
        shared_suite = benchmarks.get_race_suite(
            "OPT-05",
            "fresh_confirmation",
            seed=7,
            confirmation_salt="order-invariance-test",
            inner_budget_evals=8,
            inner_seeds=(0,),
            max_nested_evals=400,
        )
        names = sorted(obean.BUILTIN_SBEAN_OPT_PROGRAMS.keys())
        fwd: dict[str, tuple[float, float, float, int]] = {}
        for name in names:
            src = obean.BUILTIN_SBEAN_OPT_PROGRAMS[name]
            rep = evaluator.evaluate_optimiser(
                lambda sp, *, seed=0, budget_evals=4, _t=src: obean.SbeanOptimiser(
                    _t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
                ),
                shared_suite,
                budget_evals=4,
                seeds=(10, 11),
                optimiser_name=name,
            )
            fwd[name] = (
                rep["aggregate"]["mean_nauc"],
                rep["multi_seed_summary"]["ci95_low"],
                rep["multi_seed_summary"]["ci95_high"],
                rep["aggregate"]["total_inner_evals_used"],
            )
            self.assertGreater(fwd[name][3], 0, f"{name} starved of inner evals!")

        rev: dict[str, tuple[float, float, float, int]] = {}
        for name in reversed(names):
            src = obean.BUILTIN_SBEAN_OPT_PROGRAMS[name]
            rep = evaluator.evaluate_optimiser(
                lambda sp, *, seed=0, budget_evals=4, _t=src: obean.SbeanOptimiser(
                    _t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
                ),
                shared_suite,
                budget_evals=4,
                seeds=(10, 11),
                optimiser_name=name,
            )
            rev[name] = (
                rep["aggregate"]["mean_nauc"],
                rep["multi_seed_summary"]["ci95_low"],
                rep["multi_seed_summary"]["ci95_high"],
                rep["aggregate"]["total_inner_evals_used"],
            )
        self.assertEqual(fwd, rev)

        # Repeated evaluation of same competitor on same task object must match bit-for-bit.
        src0 = obean.BUILTIN_SBEAN_OPT_PROGRAMS[names[0]]
        rep_repeat = evaluator.evaluate_optimiser(
            lambda sp, *, seed=0, budget_evals=4, _t=src0: obean.SbeanOptimiser(
                _t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
            ),
            shared_suite,
            budget_evals=4,
            seeds=(10, 11),
            optimiser_name=names[0],
        )
        self.assertEqual(
            (
                rep_repeat["aggregate"]["mean_nauc"],
                rep_repeat["multi_seed_summary"]["ci95_low"],
                rep_repeat["multi_seed_summary"]["ci95_high"],
                rep_repeat["aggregate"]["total_inner_evals_used"],
            ),
            fwd[names[0]],
        )

    def test_opt05_per_competitor_exhaustion_and_failed_inner_charge(self) -> None:
        # Cap allows exactly 1 outer eval (5 tasks * 1 seed * 8 evals = 40 inner evals) per competitor.
        capped = benchmarks.get_race_suite(
            "OPT-05",
            "dev",
            seed=3,
            inner_budget_evals=8,
            inner_seeds=(0,),
            max_nested_evals=40,
        )
        src = obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"]
        for _ in range(2):
            rep = evaluator.evaluate_optimiser(
                lambda sp, *, seed=0, budget_evals=3, _t=src: obean.SbeanOptimiser(
                    _t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
                ),
                capped,
                budget_evals=3,
                seeds=(1,),
                optimiser_name="capped",
            )
            # First competitor exhausts its 40-eval cap; second competitor STILL gets its own 40!
            self.assertEqual(rep["aggregate"]["total_inner_evals_used"], 40)
            self.assertEqual(rep["aggregate"]["total_invalid_proposals"], 2)

        # Crashing inner factory must still charge est_cost inner evals (zero free compute).
        sub = [benchmarks.get_n03_optimiser_task(split="dev")]

        class _CrashOpt:
            def __init__(self, *_a, **_kw) -> None:
                pass

            def ask(self, _n: int = 1):
                raise RuntimeError("boom inside inner eval")

            def tell(self, _r, _f) -> None:
                pass

        crash_task = benchmarks.make_meta_optimiser_task(
            sub,
            budget_evals=8,
            inner_seeds=(0, 1),
            max_nested_evals=100,
            candidate_to_optimiser=lambda _c: _CrashOpt,
        )
        fb = crash_task.evaluate("x", eval_index=1, nested_budget_remaining=100)
        self.assertFalse(fb.valid)
        self.assertEqual(fb.cost_charged, 1)
        self.assertEqual(fb.metadata["inner_evals_used"], 16)

    def test_opt01_to_opt04_order_invariance_on_reused_suites(self) -> None:
        names = ["opt_metropolis_v1", "opt_es_momentum_v1"]
        for rid in ("OPT-01", "OPT-02", "OPT-03", "OPT-04"):
            suite = benchmarks.get_race_suite(rid, "fresh_confirmation", seed=0, confirmation_salt="inv-r2")
            a = {
                n: evaluator.evaluate_optimiser(
                    lambda sp, *, seed=0, budget_evals=10, _t=obean.BUILTIN_SBEAN_OPT_PROGRAMS[n]: obean.SbeanOptimiser(
                        _t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
                    ),
                    suite,
                    budget_evals=10,
                    seeds=(100,),
                    optimiser_name=n,
                )["aggregate"]["mean_nauc"]
                for n in names
            }
            b = {
                n: evaluator.evaluate_optimiser(
                    lambda sp, *, seed=0, budget_evals=10, _t=obean.BUILTIN_SBEAN_OPT_PROGRAMS[n]: obean.SbeanOptimiser(
                        _t, sp, seed=seed, budget_evals=budget_evals, allow_legacy_obean=False
                    ),
                    suite,
                    budget_evals=10,
                    seeds=(100,),
                    optimiser_name=n,
                )["aggregate"]["mean_nauc"]
                for n in reversed(names)
            }
            self.assertEqual(a, b, f"{rid} not order-invariant!")


class TestScoringAndSnapshotOptimiserWiring(unittest.TestCase):
    def test_optimiser_events_isolated_from_algorithm_points_and_reject_cycles(self) -> None:
        events = [
            {
                "event_id": "opt-reg-0",
                "type": "optimiser_registered",
                "optimiser_id": "opt-gen0",
                "parent_id": None,
                "owner_id": 39216971,
                "owner_handle": "Chokyotager",
                "agent_name": "KESTREL",
                "generation": 0,
                "sbean_sha256": "1" * 64,
                "recorded_at": "2026-12-30T10:00:00Z",
            },
            {
                "event_id": "opt-eval-0",
                "type": "optimiser_evaluated",
                "optimiser_id": "opt-gen0",
                "race_id": "OPT-01",
                "spec_version": 1,
                "split": "fresh_confirmation",
                "mean_nauc": 0.42,
                "nauc_per_second": 3.5,
                "convergence_curve": [[1, 10.0, 0.2], [2, 5.0, 0.5]],
                "recorded_at": "2026-12-30T10:05:00Z",
            },
            {
                "event_id": "opt-rsi-1",
                "type": "rsi_generation_recorded",
                "optimiser_id": "opt-gen2",
                "generation": 2,
                "parent_id": "opt-gen0",
                "discovered_by": "gen1_searching_OPT-05",
                "confirmation_nauc": 0.48,
                "control_confirmation_nauc": 0.44,
                "outer_evals_used": 6,
                "inner_evals_used": 288,
                "verdict": "inconclusive",
                "recorded_at": "2026-12-30T10:10:00Z",
            },
        ]
        res = scoring.replay_events(events, mode="development")
        self.assertEqual(res.contributors, [])
        self.assertEqual(res.awards, [])
        self.assertEqual(len(res.optimiser_events), 3)
        proj = export_snapshot._build_production_optimiser_discovery(res.optimiser_events, res.entries)
        self.assertEqual(len(proj["races"]), 5)
        self.assertEqual(len(proj["discoveries"]), 1)
        self.assertEqual(len(proj["efficiency_over_time"]), 1)
        self.assertEqual(len(proj["recursive_generations"]), 1)
        self.assertEqual(len(proj["lineage"]["nodes"]), 1)

        # Self-parent cycle must fail closed.
        cyc = [{
            "event_id": "cyc-1",
            "type": "optimiser_registered",
            "optimiser_id": "opt-x",
            "parent_id": "opt-x",
            "recorded_at": "2026-12-30T10:00:00Z",
        }]
        with self.assertRaises(scoring.ScoringError):
            scoring.replay_events(cyc, mode="development")

        # Self-reproduction must fail closed.
        self_rep = [
            events[0],
            {
                "event_id": "rep-self",
                "type": "optimiser_reproduced",
                "optimiser_id": "opt-gen0",
                "owner_id": 39216971,
                "recorded_at": "2026-12-30T10:06:00Z",
            },
        ]
        with self.assertRaises(scoring.ScoringError):
            scoring.replay_events(self_rep, mode="development")

        # Empty ledger emits honest empty production arrays.
        empty_proj = export_snapshot._build_production_optimiser_discovery([], [])
        self.assertEqual(empty_proj["discoveries"], [])
        self.assertEqual(empty_proj["convergence_curves"], [])
        self.assertEqual(empty_proj["efficiency_over_time"], [])
        self.assertEqual(empty_proj["recursive_generations"], [])
        self.assertEqual(empty_proj["verified_discoveries_enabled"], [])
        self.assertEqual(empty_proj["lineage"], {"nodes": [], "edges": []})
        self.assertEqual(len(empty_proj["races"]), 5)


if __name__ == "__main__":
    unittest.main()
