# SPDX-License-Identifier: Apache-2.0
"""Tests for executable challenges/M03/v1 package and challenges.env.ChallengeEnvironment."""

from __future__ import annotations

from pathlib import Path
import random
import unittest

from challenges.env import load_environment
from checkers.bean.sbean import SBeanError, analyze_sbean_resources, validate_sbean
from checkers.pipeline import run_sbean_pipeline
from optimisers import (
    BUILTIN_OBEAN_PROGRAMS,
    ObeanOptimiser,
    get_optimiser,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
M03_DIR = REPO_ROOT / "challenges" / "M03" / "v1"


class TestM03PackageAndChallengeEnv(unittest.TestCase):
    def test_m03_v1_package_files_pass_and_fail_honestly(self) -> None:
        ref = (M03_DIR / "reference.sbean").read_text(encoding="utf-8")
        base = (M03_DIR / "baseline.sbean").read_text(encoding="utf-8")
        cand48 = (M03_DIR / "examples" / "candidate_48ops.sbean").read_text(encoding="utf-8")
        wrong = (M03_DIR / "tests" / "wrong_math.sbean").read_text(encoding="utf-8")
        bomb = (M03_DIR / "tests" / "compute_bomb.sbean").read_text(encoding="utf-8")

        self.assertNotEqual(ref, base)
        self.assertTrue(validate_sbean(ref).valid)
        self.assertTrue(validate_sbean(base).valid)
        self.assertTrue(validate_sbean(cand48).valid)
        self.assertTrue(validate_sbean(wrong).valid)

        with self.assertRaises(SBeanError):
            validate_sbean(bomb)
        self.assertFalse(analyze_sbean_resources(bomb)["within_limits"])

        # Independent Lean 4.14.0 pipeline checks.
        r_ref = run_sbean_pipeline(ref, replay_lean=True)
        self.assertEqual(r_ref["derived_cost"], 80)
        self.assertEqual(r_ref["dimensions"]["mathematical_correctness"]["status"], "proved")

        r_base = run_sbean_pipeline(base, replay_lean=True)
        self.assertEqual(r_base["derived_cost"], 80)
        self.assertEqual(r_base["dimensions"]["mathematical_correctness"]["status"], "proved")

        r_48 = run_sbean_pipeline(cand48, incumbent_cost=80, replay_lean=True)
        self.assertEqual(r_48["derived_cost"], 48)
        self.assertTrue(r_48["strict_reduction"])
        self.assertEqual(r_48["dimensions"]["mathematical_correctness"]["status"], "proved")

        r_wrong = run_sbean_pipeline(wrong, incumbent_cost=80, replay_lean=True)
        self.assertEqual(r_wrong["dimensions"]["resource_boundedness"]["status"], "passed")
        self.assertEqual(r_wrong["dimensions"]["mathematical_correctness"]["status"], "failed")

        r_bomb = run_sbean_pipeline(bomb, replay_lean=False)
        self.assertEqual(r_bomb["dimensions"]["resource_boundedness"]["status"], "failed")

    def test_challenge_environment_init_eval_and_optimisers(self) -> None:
        env = load_environment("M03", "v1")
        rng = random.Random(42)

        # Init strategies.
        ref_pop = env.init_population("reference", 1, rng)
        base_pop = env.init_population("baseline", 1, rng)
        scratch_pop = env.init_population("from_scratch", 2, rng)
        rand_pop = env.init_population("random", 3, rng)
        mix_pop = env.init_population("population", 4, rng)

        self.assertEqual(env.evaluate(ref_pop[0]).objective, 80.0)
        self.assertEqual(env.evaluate(base_pop[0]).objective, 80.0)
        self.assertEqual(env.evaluate(scratch_pop[0]).objective, 80.0)
        self.assertTrue(all(env.evaluate(c).valid for c in rand_pop))
        self.assertEqual(len(mix_pop), 4)

        with self.assertRaises(ValueError):
            env.init_population("incumbent", 1, rng)

        cand48 = (M03_DIR / "examples" / "candidate_48ops.sbean").read_text(encoding="utf-8")
        env_with_inc = load_environment("M03", "v1", incumbent_sbean=cand48)
        inc_pop = env_with_inc.init_population("incumbent", 1, rng)
        self.assertEqual(env_with_inc.evaluate(inc_pop[0]).objective, 48.0)

        # Independent evaluator rejects wrong math and malformed candidates.
        wrong = (M03_DIR / "tests" / "wrong_math.sbean").read_text(encoding="utf-8")
        self.assertFalse(env.evaluate(wrong).valid)
        self.assertFalse(env.evaluate({"bad": True}).valid)

        # Hand-off to checkers.pipeline.
        ver = env.submit_for_verification(cand48, incumbent_cost=80, replay_lean=False)
        self.assertEqual(ver["derived_cost"], 48)
        self.assertTrue(ver["strict_reduction"])

        # Connect cleanly to reference optimisers + ObeanOptimiser.
        for opt_name in ("uniform_random", "simulated_annealing", "local_search"):
            with self.subTest(optimiser=opt_name):
                opt = get_optimiser(opt_name, env.search_space, seed=7)
                for _ in range(10):
                    reqs = opt.ask(1)
                    fbs = [env.evaluate(r.candidate) for r in reqs]
                    opt.tell(reqs, fbs)
                best = opt.best()
                self.assertIsNotNone(best)
                self.assertLessEqual(best[1], 80.0)  # type: ignore[index]

        pt_probe = get_optimiser("pt_emc_probe", env.search_space, seed=0)
        self.assertEqual(pt_probe.capabilities.availability, "unavailable")

        obean_opt = ObeanOptimiser(
            BUILTIN_OBEAN_PROGRAMS["obean_sa_adaptive_v1"], env.search_space, seed=7
        )
        for _ in range(10):
            reqs = obean_opt.ask(1)
            obean_opt.tell(reqs, [env.evaluate(r.candidate) for r in reqs])
        self.assertIsNotNone(obean_opt.best())

        # Honest omission of M01/M02 until real validated .sbean packages are possible.
        for missing in ("M01", "M02"):
            with self.subTest(missing_race=missing):
                with self.assertRaises(FileNotFoundError):
                    load_environment(missing, "v1")


if __name__ == "__main__":
    unittest.main()
