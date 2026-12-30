# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib reachability, endpoint, surrogate-selection, and alpha-r4 suite tests."""

from __future__ import annotations

import copy
import math
import random
import unittest

from optimisers import alpha_r4_suite, interface, obean


def _base_text(**overrides: object) -> str:
    spec = copy.deepcopy(obean._base_spec())
    for k, v in overrides.items():
        if isinstance(v, dict) and isinstance(spec.get(k), dict):
            spec[k] = {**spec[k], **v}
        else:
            spec[k] = v
    return obean._format_sbean_opt(name="reach_seed", parent=None, spec=spec, race="OPT-01")


class TestMutationReachability(unittest.TestCase):
    def test_mutation_rate_clamp_removed_and_full_domain_reachable(self) -> None:
        seed_text = obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"]
        for mut_name, fn in (
            ("mutate_obean_program", lambda t, r: obean.mutate_obean_program(t, r, mutation_kind="mutation_scale")),
            ("mutate_sbean_opt_guided", lambda t, r: obean.mutate_sbean_opt_guided(t, r, scale=0.3, rate=0.0, op_kind="coordinate")),
        ):
            with self.subTest(mutator=mut_name):
                rng = random.Random(20261230)
                cur = seed_text
                rates: list[float] = []
                scales: list[float] = []
                swaps: set[int] = set()
                adapt_vals: set[bool] = set()
                cursor_vals: set[bool] = set()
                for _ in range(400):
                    if mut_name == "mutate_obean_program":
                        nxt = fn(cur, rng)
                    else:
                        nxt = obean.mutate_sbean_opt_guided(cur, rng, scale=0.3, rate=0.0, op_kind="gaussian", swap_count=2)
                    val = obean.validate_obean(nxt, allow_legacy_obean=False)
                    self.assertTrue(val.valid, val.errors)
                    spec = obean.parse_optimiser_source(nxt, allow_legacy_obean=False).spec
                    rates.append(float(spec["mutation"]["rate"]))
                    scales.append(float(spec["mutation"]["scale"]))
                    swaps.add(int(spec["mutation"]["swap_count"]))
                    adapt_vals.add(bool(spec["mutation"]["adaptive_step"]))
                    if "coord_cursor" in spec["mutation"]:
                        cursor_vals.add(bool(spec["mutation"]["coord_cursor"]))
                    cur = nxt
                # Verify low mutation.rate (<= 0.02), exact 0.0, and exact 1.0 are reachable.
                self.assertTrue(any(r <= 0.02 for r in rates), f"{mut_name}: min rate={min(rates)}")
                self.assertTrue(any(r == 0.0 for r in rates), f"{mut_name}: exact 0.0 rate not reached")
                self.assertTrue(any(r == 1.0 for r in rates), f"{mut_name}: exact 1.0 rate not reached")
                # Verify mutation.scale covers < 0.01 and > 0.6 and hits 1.0.
                self.assertTrue(any(s < 0.01 for s in scales), f"{mut_name}: min scale={min(scales)}")
                self.assertTrue(any(s > 0.6 for s in scales), f"{mut_name}: max scale={max(scales)}")
                self.assertTrue(any(s == 1.0 for s in scales), f"{mut_name}: exact 1.0 scale not reached")
                # Verify swap_count covers full [1, 8] endpoints.
                self.assertIn(1, swaps)
                self.assertIn(8, swaps)
                self.assertEqual(adapt_vals, {True, False})
                self.assertEqual(cursor_vals, {True, False})

    def test_all_tunable_params_reachable_and_zero_weight_trap_eliminated(self) -> None:
        # Start with ALL kind_weights set to 0.0 to prove zero is never an absorbing trap.
        zero_kw = {k: 0.0 for k in obean._MUT_KINDS}
        cur = _base_text(
            mutation={
                "scale": 0.1,
                "rate": 0.5,
                "swap_count": 1,
                "adaptive_step": False,
                "kind_weights": zero_kw,
            }
        )
        rng = random.Random(77)
        obs: dict[str, set] = {
            "pop": set(), "elite": set(), "islands": set(), "mig_int": set(), "mig_rate": set(),
            "kw_max": set(), "kw_zero_escaped": set(), "rec_rate": set(), "rec_alpha": set(),
            "acc_thresh": set(), "temp_start": set(), "temp_end": set(), "decay": set(),
            "momentum": set(), "hist_win": set(), "step_adapt": set(), "target_acc": set(),
            "novelty": set(), "archive_bins": set(), "sur_blend": set(), "sur_min": set(),
            "exp_frac": set(), "dyn_shift": set(), "stale_steps": set(),
            "b_warm": set(), "b_search": set(), "b_refine": set(),
        }
        changed_by_kind: dict[str, list[bool]] = {k: [] for k in obean._GUIDED_MUTATION_KINDS}

        for _ in range(1800):
            kind = rng.choice(obean._GUIDED_MUTATION_KINDS)
            before_spec = obean.parse_optimiser_source(cur, allow_legacy_obean=False).spec
            nxt = obean.mutate_obean_program(cur, rng, mutation_kind=kind)
            self.assertTrue(obean.validate_obean(nxt, allow_legacy_obean=False).valid)
            s = obean.parse_optimiser_source(nxt, allow_legacy_obean=False).spec
            changed_by_kind[kind].append(s != before_spec)
            cur = nxt

            obs["pop"].add(int(s["population_size"]))
            obs["elite"].add(int(s["elite_count"]))
            obs["islands"].add(int(s["num_islands"]))
            obs["mig_int"].add(int(s["migration_interval"]))
            obs["mig_rate"].add(float(s["migration_rate"]))
            for k in obean._MUT_KINDS:
                w = float(s["mutation"]["kind_weights"].get(k, 0.0))
                if w > 0.0:
                    obs["kw_zero_escaped"].add(k)
                obs["kw_max"].add(w)
            obs["rec_rate"].add(float(s["recombination"]["rate"]))
            obs["rec_alpha"].add(float(s["recombination"]["blend_alpha"]))
            if s["acceptance"]["kind"] == "threshold":
                obs["acc_thresh"].add(float(s["acceptance"]["threshold"]))
            obs["temp_start"].add(float(s["schedule"]["temp_start"]))
            obs["temp_end"].add(float(s["schedule"]["temp_end"]))
            obs["decay"].add(float(s["schedule"]["decay"]))
            obs["momentum"].add(float(s["memory"]["momentum"]))
            obs["hist_win"].add(int(s["memory"]["history_window"]))
            obs["step_adapt"].add(float(s["memory"]["step_adapt_rate"]))
            obs["target_acc"].add(float(s["memory"]["target_accept_rate"]))
            obs["novelty"].add(float(s["diversity"]["novelty_weight"]))
            obs["archive_bins"].add(int(s["diversity"]["archive_bins"]))
            obs["sur_blend"].add(float(s["surrogate"]["blend_weight"]))
            obs["sur_min"].add(int(s["surrogate"]["min_samples"]))
            obs["exp_frac"].add(float(s["exploration_split"]["explore_fraction"]))
            obs["dyn_shift"].add(float(s["exploration_split"]["dynamic_shift"]))
            obs["stale_steps"].add(int(s["restart"]["stale_steps"]))
            obs["b_warm"].add(float(s["budget_split"]["warmup_fraction"]))
            obs["b_search"].add(float(s["budget_split"]["search_fraction"]))
            obs["b_refine"].add(float(s["budget_split"]["refine_fraction"]))

        # Verify all 5 kind_weights escaped 0.0 and hit > 4.0 and 10.0.
        self.assertEqual(obs["kw_zero_escaped"], set(obean._MUT_KINDS))
        self.assertIn(10.0, obs["kw_max"])
        self.assertIn(0.0, obs["kw_max"])

        # Endpoints and widened interior regions across EVERY tunable parameter.
        self.assertIn(1, obs["pop"])
        self.assertIn(64, obs["pop"])
        self.assertTrue(any(p % 2 == 1 and p > 1 for p in obs["pop"]))
        self.assertIn(1, obs["elite"])
        self.assertIn(16, obs["elite"])
        self.assertIn(1, obs["islands"])
        self.assertIn(8, obs["islands"])
        self.assertIn(1, obs["mig_int"])
        self.assertIn(100, obs["mig_int"])
        self.assertIn(0.0, obs["mig_rate"])
        self.assertIn(1.0, obs["mig_rate"])
        self.assertTrue(any(t > 2.0 for t in obs["acc_thresh"]))
        self.assertTrue(any(t < 0.05 for t in obs["temp_start"]))
        self.assertTrue(any(t > 20.0 for t in obs["temp_start"]))
        self.assertTrue(any(t < 0.01 for t in obs["temp_end"]))
        self.assertTrue(any(d < 0.75 for d in obs["decay"]))
        self.assertIn(1.0, obs["decay"])
        self.assertIn(0.99, obs["momentum"])
        self.assertIn(1, obs["hist_win"])
        self.assertIn(64, obs["hist_win"])
        self.assertIn(0.0, obs["step_adapt"])
        self.assertIn(0.5, obs["step_adapt"])
        self.assertTrue(any(v < 0.1 for v in obs["target_acc"]))
        self.assertTrue(any(v > 0.6 for v in obs["target_acc"]))
        self.assertIn(0.0, obs["novelty"])
        self.assertIn(1.0, obs["novelty"])
        self.assertIn(1, obs["archive_bins"])
        self.assertIn(64, obs["archive_bins"])
        self.assertIn(2, obs["sur_min"])
        self.assertIn(64, obs["sur_min"])
        self.assertIn(0.0, obs["exp_frac"])
        self.assertIn(1.0, obs["exp_frac"])
        self.assertIn(-1.0, obs["dyn_shift"])
        self.assertIn(1.0, obs["dyn_shift"])
        self.assertIn(1, obs["stale_steps"])
        self.assertIn(1000, obs["stale_steps"])
        self.assertIn(0.0, obs["b_warm"])
        self.assertIn(1.0, obs["b_search"])
        self.assertIn(1.0, obs["b_refine"])

        # Every mutation operator must have high effective (non-noop) syntactic change rate.
        for kind, flags in changed_by_kind.items():
            eff_rate = sum(flags) / max(1, len(flags))
            self.assertGreater(eff_rate, 0.85, f"Operator {kind} had high noop rate: {1.0 - eff_rate:.2f}")

    def test_surrogate_selection_differs_from_unguided_and_tie_aware_spearman(self) -> None:
        # Tie-aware Spearman handles ties identically to exact average ranks.
        rho = obean.spearman_tie_aware([1.0, 2.0, 2.0, 4.0], [10.0, 20.0, 20.0, 40.0])
        self.assertAlmostEqual(float(rho), 1.0, places=9)
        self.assertIsNone(obean.spearman_tie_aware([1.0, 1.0, 1.0], [1.0, 2.0, 3.0]))
        self.assertAlmostEqual(float(obean.pairwise_ranking_accuracy([0.1, 0.5, 0.9], [1.0, 2.0, 3.0])), 1.0, places=9)

        # Surrogate-guided selection on real archive scores picks a DIFFERENT candidate than unguided index 0.
        rng = random.Random(12)
        archive: list[tuple[list[float], float]] = []
        for i in range(10):
            # High feature coord 0 => high score.
            fv = [float(i) / 9.0] + [rng.random() * 0.1 for _ in range(obean.SBEAN_OPT_FEATURE_DIM - 1)]
            archive.append((fv, 0.1 + 0.8 * fv[0]))
        # Pool[0] has low coord 0 (bad), Pool[3] has high coord 0 (good).
        pool = [
            ("bad_first", [0.05] * obean.SBEAN_OPT_FEATURE_DIM),
            ("mid_a", [0.35] * obean.SBEAN_OPT_FEATURE_DIM),
            ("mid_b", [0.55] * obean.SBEAN_OPT_FEATURE_DIM),
            ("best_last", [0.95] * obean.SBEAN_OPT_FEATURE_DIM),
        ]
        idx_guided, info_guided = obean.surrogate_select_candidate(pool, archive, min_samples=6, blend_weight=0.8, maximize=True)
        idx_unguided, info_unguided = obean.surrogate_select_candidate(pool, archive, min_samples=6, blend_weight=0.0, maximize=True)
        self.assertTrue(info_guided["used"])
        self.assertFalse(info_unguided["used"])
        self.assertEqual(idx_unguided, 0)
        self.assertEqual(idx_guided, 3)
        self.assertNotEqual(idx_guided, idx_unguided)
        self.assertTrue(info_guided["changed_from_first"])

        # SbeanOptimiser records prospective predictions and changes proposal vs pool[0].
        src = _base_text(surrogate={"enabled": True, "blend_weight": 0.8, "min_samples": 4})
        space = interface.SearchSpace("continuous", 3, bounds=((-1.0, 1.0),) * 3)
        opt = obean.SbeanOptimiser(src, space, seed=5, budget_evals=20, allow_legacy_obean=False)
        for _ in range(14):
            req = opt.ask(1)[0]
            obj = sum((x - 0.5) ** 2 for x in req.candidate)
            opt.tell([req], [interface.EvaluationFeedback(obj, True)])
        diag = opt.surrogate_diagnostics()
        self.assertTrue(diag["enabled"])
        self.assertGreater(diag["n_surrogate_selections"], 0)
        self.assertGreater(diag["n_changed_from_first"], 0)
        self.assertGreater(diag["n_prospective"], 0)

    def test_alpha_r4_suite_matched_dims_and_disjoint_pools(self) -> None:
        for rid in ("OPT-01", "OPT-02", "OPT-03", "OPT-04", "OPT-05"):
            with self.subTest(race_id=rid):
                pools = alpha_r4_suite.build_alpha_r4_pools(rid, seed=0, instances_per_family=2)
                self.assertTrue(pools["integrity"]["disjoint"])
                # Verify matched dimensions across ALL splits (NO 12->16, NO 512->1024, NO 4->6!).
                dev_dims = [(t.family, t.space.dimension) for t in pools["dev"]]
                val_dims = [(t.family, t.space.dimension) for t in pools["validation"]]
                conf_dims = [(t.family, t.space.dimension) for t in pools["fresh_confirmation"]]
                self.assertEqual(dev_dims, val_dims)
                self.assertEqual(dev_dims, conf_dims)
        # Reusing dev_salt for confirmation must fail closed!
        doc = alpha_r4_suite.load_alpha_r4_contracts()
        with self.assertRaises(alpha_r4_suite.ContractValidationError):
            alpha_r4_suite.build_alpha_r4_race_suite("OPT-05", "fresh_confirmation", salt=doc["dev_salt"])


if __name__ == "__main__":
    unittest.main()
