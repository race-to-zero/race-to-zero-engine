# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Focused unit tests for LOO surrogate calibration, behavioral features, dynamic mutation pruning, cap sync, and bounded `.sbean` opt extensions."""

from __future__ import annotations

import copy
import math
import random
import unittest

from checkers.bean import sbean as rtz_sbean
from optimisers import benchmarks, evaluator, interface, meta_evolve, obean, verify


def _make_opt_text(spec_overrides: dict | None = None, *, name: str = "ext_test") -> str:
    spec = copy.deepcopy(obean._base_spec())
    if spec_overrides:
        for k, v in spec_overrides.items():
            if isinstance(v, dict) and isinstance(spec.get(k), dict):
                spec[k] = {**spec[k], **v}
            else:
                spec[k] = v
    return obean._format_sbean_opt(name=name, parent=None, spec=spec, race="OPT-01")


class TestRSISurrogateAndMutations(unittest.TestCase):
    def test_loo_surrogate_spearman_near_zero_on_iid_noise_and_positive_on_signal(self) -> None:
        # Uniform [0,1]^D features matching sbean_opt_feature_vector domain.
        noise_corrs: list[float] = []
        for seed in range(40):
            rng = random.Random(seed)
            rows = [([rng.random() for _ in range(obean.SBEAN_OPT_FEATURE_DIM)], rng.gauss(0.0, 1.0)) for _ in range(20)]
            preds = [obean.nw_rbf_predict(rows, x, exclude_index=i)[0] for i, (x, _y) in enumerate(rows)]
            trues = [y for _x, y in rows]
            rho = evaluator._spearman_corr(preds, trues)
            if rho is not None:
                noise_corrs.append(rho)
        mean_noise = sum(noise_corrs) / len(noise_corrs)
        self.assertGreater(mean_noise, -0.25, f"LOO centering artifact detected: mean={mean_noise:.4f}")
        self.assertLess(mean_noise, 0.25, f"Unexpected positive noise correlation: mean={mean_noise:.4f}")

        # Smooth signal should yield strong positive rank correlation.
        rng = random.Random(123)
        sig_rows = []
        for _ in range(24):
            x = [rng.random() for _ in range(6)]
            y = sum(x) + rng.gauss(0.0, 0.05)
            sig_rows.append((x, y))
        sig_preds = [obean.nw_rbf_predict(sig_rows, x, exclude_index=i)[0] for i, (x, _y) in enumerate(sig_rows)]
        sig_trues = [y for _x, y in sig_rows]
        sig_rho = evaluator._spearman_corr(sig_preds, sig_trues)
        self.assertIsNotNone(sig_rho)
        self.assertGreater(float(sig_rho), 0.7)

        # SbeanOptimiser._surrogate_predict(exclude_index=...) matches shared fold-safe helper.
        space = interface.SearchSpace("continuous", 4, bounds=((-1.0, 1.0),) * 4)
        src = _make_opt_text({"surrogate": {"enabled": True, "blend_weight": 1.0, "min_samples": 4}})
        opt = obean.SbeanOptimiser(src, space, seed=0, budget_evals=20)
        rng = random.Random(7)
        opt._surrogate_hist = [([rng.random() for _ in range(4)], rng.gauss(0.0, 1.0)) for _ in range(12)]
        cand_vec = [opt._surrogate_hist[0][0][i] * 2.0 - 1.0 for i in range(4)]
        got = opt._surrogate_predict(cand_vec, exclude_index=0)
        expected_mean, _var, _md = obean.nw_rbf_predict(opt._surrogate_hist, opt._surrogate_hist[0][0], exclude_index=0)
        self.assertAlmostEqual(got, expected_mean, places=10)

        # Identical feature vectors must not divide by zero or produce negative artifact.
        dup_rows = [([0.5, 0.5], float(i)) for i in range(8)]
        dup_preds = [obean.nw_rbf_predict(dup_rows, x, exclude_index=i)[0] for i, (x, _y) in enumerate(dup_rows)]
        self.assertTrue(all(math.isfinite(p) and abs(p) < 1e-12 for p in dup_preds))

    def test_feature_vector_captures_omitted_behavioral_fields(self) -> None:
        base_text = _make_opt_text()
        base_fv = obean.sbean_opt_feature_vector(base_text)
        self.assertEqual(len(base_fv), obean.SBEAN_OPT_FEATURE_DIM)
        self.assertTrue(all(math.isfinite(v) and 0.0 <= v <= 1.0 for v in base_fv))

        cases = {
            "recombination": {"recombination": {"enabled": True, "rate": 0.75, "blend_alpha": 0.3, "mode": "arithmetic"}},
            "budget_split": {"budget_split": {"warmup_fraction": 0.2, "search_fraction": 0.4, "refine_fraction": 0.4}},
            "migration_rate": {"migration_rate": 0.65},
            "expr_clauses_slot": {"expr_clauses": {"temp_mod": "if_lt(stale, 8, 1.0, 1.5)"}},
            "expr_clauses_content": {"expr_clauses": {"temp_mod": "max(0.2, 1.0 - 0.5 * progress)"}},
        }
        vectors = {k: obean.sbean_opt_feature_vector(_make_opt_text(v, name=f"fv_{k}")) for k, v in cases.items()}
        for label, fv in vectors.items():
            with self.subTest(field=label):
                self.assertEqual(len(fv), obean.SBEAN_OPT_FEATURE_DIM)
                self.assertNotEqual(fv, base_fv, f"Feature vector ignored change in {label}")
        self.assertNotEqual(vectors["expr_clauses_slot"], vectors["expr_clauses_content"])

    def test_dynamic_neutral_mutation_suppression_and_no_deadlock(self) -> None:
        spec = obean._base_spec(restart={"stale_steps": 64, "keep_best": True})
        # Under budget=16, restart (stale_steps=64) is unreachable.
        elig = obean.eligible_sbean_opt_mutation_kinds(spec, active_budget=16)
        self.assertNotIn("restart", elig)
        # Under budget=2, islands are also unreachable (< 4).
        elig_tiny = obean.eligible_sbean_opt_mutation_kinds(spec, active_budget=2)
        self.assertNotIn("restart", elig_tiny)
        self.assertNotIn("islands", elig_tiny)

        # Repeatedly neutral kinds (>=90% neutral after >=3 trials) are skipped.
        nc = {"memory": (4, 4), "diversity": (9, 10), "schedule": (2, 2), "acceptance": (1, 4)}
        elig_nc = obean.eligible_sbean_opt_mutation_kinds(spec, active_budget=16, neutral_counts=nc)
        self.assertNotIn("memory", elig_nc)
        self.assertNotIn("diversity", elig_nc)
        self.assertIn("schedule", elig_nc)  # < 3 trials
        self.assertIn("acceptance", elig_nc)  # 25% neutral

        # Never deadlocks even if ALL kinds are marked neutral.
        all_neutral = {k: (5, 5) for k in obean._GUIDED_MUTATION_KINDS}
        elig_fallback = obean.eligible_sbean_opt_mutation_kinds(spec, active_budget=16, neutral_counts=all_neutral)
        self.assertTrue(len(elig_fallback) > 0)
        self.assertNotIn("restart", elig_fallback)

        # mutate_sbean_opt_guided respects active_budget & neutral_counts.
        src = _make_opt_text({"restart": {"stale_steps": 64, "keep_best": True}})
        rng = random.Random(99)
        for _ in range(30):
            chosen: list[str] = []
            child = obean.mutate_sbean_opt_guided(
                src,
                rng,
                op_kind="coordinate",
                active_budget=16,
                neutral_counts={"memory": (5, 5)},
                chosen_kinds_out=chosen,
            )
            self.assertNotIn("restart", chosen)
            self.assertNotIn("memory", chosen)
            self.assertTrue(obean.validate_obean(child, allow_legacy_obean=False).valid)

        # measure_rsi_diagnostics surfaces per-kind counts & suppressed list.
        probe = [benchmarks.get_n03_optimiser_task(seed=0, split="dev")]
        diag = meta_evolve.measure_rsi_diagnostics([src], probe, budget_evals=12, n_mutations_per_seed=3, rng_seed=11)
        self.assertIn("neutral_counts_by_kind", diag)
        self.assertIn("suppressed_kinds", diag)

    def test_resource_cap_constants_reconciled(self) -> None:
        self.assertEqual(verify._MAX_BYTES, rtz_sbean.MAX_SBEAN_OPT_BYTES)
        self.assertEqual(verify._MAX_LINES, rtz_sbean.MAX_SBEAN_OPT_LINES)
        self.assertEqual(verify._MAX_STATE_BYTES, rtz_sbean.MAX_SBEAN_OPT_STATE_BYTES)
        self.assertEqual(verify._MAX_HISTORY_ENTRIES, rtz_sbean.MAX_SBEAN_OPT_HISTORY_ENTRIES)
        self.assertEqual(verify._MAX_POP_SIZE, rtz_sbean.MAX_SBEAN_OPT_POP_SIZE)
        self.assertEqual(verify._MAX_ISLANDS, rtz_sbean.MAX_SBEAN_OPT_ISLANDS)

    def test_bounded_extensions_deterministic_and_verified(self) -> None:
        ext_src = _make_opt_text(
            {
                "mutation": {
                    "scale": 0.15,
                    "rate": 0.5,
                    "swap_count": 2,
                    "adaptive_step": True,
                    "coord_cursor": True,
                    "kind_weights": {
                        "gaussian": 0.0,
                        "swap": 0.0,
                        "scramble": 0.0,
                        "coordinate": 1.0,
                        "reverse_2opt": 1.0,
                    },
                },
                "budget_split": {"warmup_fraction": 0.1, "search_fraction": 0.5, "refine_fraction": 0.4},
                "expr_clauses": {
                    "step_mod": "if_lt(progress, 0.6, scale, scale * 0.5)",
                    "temp_mod": "if_lt(stale, 4, 1.0, 1.5)",
                    "accept_mod": "max(0.1, min(1.0, 1.0 - 0.5 * progress))",
                    "explore_mod": "if_lt(progress, 0.5, 0.4, 0.05)",
                },
            },
            name="bounded_ext_v1",
        )
        ver = verify.verify_optimiser_submission(ext_src, replay_lean=False)
        self.assertTrue(ver["structural_checks_passed"], ver["verified_properties"])

        # Deterministic budget_split.search_fraction boundary check.
        space_c = interface.SearchSpace("continuous", 4, bounds=((-2.0, 2.0),) * 4)
        opt_a = obean.SbeanOptimiser(ext_src, space_c, seed=7, budget_evals=20, allow_legacy_obean=False)
        self.assertEqual(opt_a._budget_boundaries(), (0.1, 0.6))
        opt_b = obean.SbeanOptimiser(ext_src, space_c, seed=7, budget_evals=20, allow_legacy_obean=False)
        for step in range(16):
            r1 = opt_a.ask(1)
            r2 = opt_b.ask(1)
            self.assertEqual(r1[0].candidate, r2[0].candidate)
            fb1 = [interface.EvaluationFeedback(sum(v * v for v in r.candidate), True) for r in r1]
            fb2 = [interface.EvaluationFeedback(sum(v * v for v in r.candidate), True) for r in r2]
            opt_a.tell(r1, fb1)
            opt_b.tell(r2, fb2)
            if step == 8:
                snap = opt_b.state_dict().to_dict()
                opt_r = obean.SbeanOptimiser(ext_src, space_c, seed=99, budget_evals=20, allow_legacy_obean=False)
                opt_r.load_state_dict(snap)
                opt_b = opt_r

        # Deterministic round-robin coord_cursor on continuous space.
        coord_src = _make_opt_text(
            {
                "mutation": {
                    "scale": 0.2,
                    "rate": 0.5,
                    "swap_count": 1,
                    "adaptive_step": False,
                    "coord_cursor": True,
                    "kind_weights": {"gaussian": 0.0, "swap": 0.0, "scramble": 0.0, "coordinate": 10.0},
                },
                "exploration_split": {"explore_fraction": 0.0, "exploit_fraction": 1.0, "dynamic_shift": 0.0},
                "budget_split": {"warmup_fraction": 0.0, "search_fraction": 1.0, "refine_fraction": 0.0},
                "acceptance": {"kind": "greedy", "threshold": 0.0},
            },
            name="coord_cursor_v1",
        )
        opt_cc = obean.SbeanOptimiser(coord_src, space_c, seed=3, budget_evals=20, allow_legacy_obean=False)
        req0 = opt_cc.ask(1)
        opt_cc.tell(req0, [interface.EvaluationFeedback(10.0, True)])
        prev_cur = list(opt_cc._island_cur[0])
        for expected_idx in (0, 1, 2, 3):
            req = opt_cc.ask(1)
            # Only coordinate `expected_idx` may move on continuous space with coord_cursor=True.
            changed = [i for i in range(4) if abs(req[0].candidate[i] - prev_cur[i]) > 1e-12]
            self.assertEqual(changed, [expected_idx])
            opt_cc.tell(req, [interface.EvaluationFeedback(99.0, True)])  # rejected so base stays prev_cur

        # reverse_2opt move on permutation preserves valid permutation; on discrete flips values.
        perm = interface.SearchSpace("permutation", 6)
        p_out = obean._mutate_by_kind(
            perm, [0, 1, 2, 3, 4, 5], random.Random(5), kind="reverse_2opt", scale=0.2, coord_scales=None, rate=0.5, swap_count=2
        )
        self.assertTrue(perm.validate(p_out))
        disc = interface.SearchSpace("discrete", 5, choices=((0, 1, 2),) * 5)
        d_out = obean._mutate_by_kind(
            disc, [0, 0, 0, 0, 0], random.Random(5), kind="reverse_2opt", scale=0.2, coord_scales=None, rate=0.5, swap_count=2
        )
        self.assertTrue(disc.validate(d_out))
        self.assertEqual(sum(1 for v in d_out if v != 0), 2)

        # Reject invalid if_lt arity.
        bad_if = ext_src.replace("if_lt(stale, 4, 1.0, 1.5)", "if_lt(stale, 4, 1.0)")
        self.assertNotEqual(bad_if, ext_src)
        self.assertFalse(obean.validate_obean(bad_if, allow_legacy_obean=False).valid)


if __name__ == "__main__":
    unittest.main()
