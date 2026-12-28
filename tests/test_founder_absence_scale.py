# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Wave 1 tests: independent subsystem suspension, dynamic policies, and founder-absence scale sims."""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline.boundaries import BOT_DATA_PUBLISHER
from pipeline.engine import AutonomousPipeline, PipelineDisabledError
from pipeline.flags import (
    AUTONOMOUS_GPU_DISPATCH_ENABLED,
    AUTONOMOUS_INTAKE_ENABLED,
    AUTONOMOUS_PIPELINE_ENABLED,
    AUTONOMOUS_PUBLICATION_ENABLED,
    SUBSYSTEMS,
    AutonomyFlagError,
    SuspensionController,
)
from pipeline.policies import get_acceptance_policy, load_acceptance_policies
from pipeline.scale_sim import (
    run_10k_simulation,
    run_30day_founder_absence_sim,
    run_primary_acceptance_test,
)
from security.roles import ActorIdentity, Role, RoleRegistry


class TestSubsystemSuspensionAndPolicies(unittest.TestCase):
    def test_flags_remain_disabled_and_each_subsystem_suspends_independently(self) -> None:
        self.assertFalse(AUTONOMOUS_PIPELINE_ENABLED)
        self.assertFalse(AUTONOMOUS_INTAKE_ENABLED)
        self.assertFalse(AUTONOMOUS_PUBLICATION_ENABLED)
        self.assertFalse(AUTONOMOUS_GPU_DISPATCH_ENABLED)

        roles = RoleRegistry()
        low = ActorIdentity(user_id=10, login="contrib")
        m1 = ActorIdentity(user_id=20, login="maint-1")
        m2 = ActorIdentity(user_id=21, login="maint-2")
        m3 = ActorIdentity(user_id=22, login="maint-3")
        roles.grant_role(10, Role.T1_CONTRIBUTOR)
        roles.grant_role(20, Role.T4_REVIEWER)
        roles.grant_role(21, Role.T4_REVIEWER)
        roles.grant_role(22, Role.T5_MAINTAINER)

        sc = SuspensionController(roles, min_resume_maintainers=2)
        self.assertEqual(SUBSYSTEMS, ("intake", "verification", "benchmarking", "publication"))

        for bad_actor in (low, BOT_DATA_PUBLISHER):
            with self.assertRaises(AutonomyFlagError):
                sc.suspend_subsystem(bad_actor, "intake", reason="nope")

        with self.assertRaises(AutonomyFlagError):
            sc.suspend_subsystem(m1, "not-a-subsystem", reason="bad")

        for sub in SUBSYSTEMS:
            sc.suspend_subsystem(m1, sub, reason=f"pause {sub}")
            self.assertTrue(sc.is_subsystem_suspended(sub))
            for other in SUBSYSTEMS:
                if other != sub:
                    self.assertFalse(
                        sc.is_subsystem_suspended(other),
                        f"Suspending {sub} must not suspend {other}",
                    )
            with self.assertRaises(AutonomyFlagError):
                sc.resume_subsystem(m1, sub)
            r1 = sc.resume_subsystem(m2, sub)
            self.assertFalse(r1["resumed"])
            r2 = sc.resume_subsystem(m3, sub)
            self.assertTrue(r2["resumed"])
            self.assertFalse(sc.is_subsystem_suspended(sub))

        # Engine respects each subsystem boundary independently.
        with tempfile.TemporaryDirectory(prefix="rtz_sub_") as td:
            pipe = AutonomousPipeline(root_dir=td, simulation_mode=True, suspension=sc)
            sc.suspend_subsystem(m1, "intake", reason="intake pause")
            with self.assertRaises(PipelineDisabledError):
                pipe.submit(contributor_id="a", race_id="M03", payload={"x": 1}, cost_claim=80)
            sc.resume_subsystem(m2, "intake")
            sc.resume_subsystem(m3, "intake")

            sub = pipe.submit(contributor_id="a", race_id="M03", payload={"x": 1}, cost_claim=80)
            self.assertTrue(sub["accepted"])
            sc.suspend_subsystem(m1, "verification", reason="verif pause")
            with self.assertRaises(PipelineDisabledError):
                pipe.claim_next_job("w1")
            sc.resume_subsystem(m2, "verification")
            sc.resume_subsystem(m3, "verification")

            job = pipe.claim_next_job("w1")
            assert job is not None
            pipe.record_verifier_receipt(
                job.job_id,
                "w1",
                {
                    "proof_verified": True,
                    "formal_replay_digest": job.canonical_sha256,
                    "cost": 80,
                    "llm_judgement_used": False,
                },
            )
            sc.suspend_subsystem(m1, "benchmarking", reason="bench pause")
            with self.assertRaises(PipelineDisabledError):
                pipe.record_benchmark_observation(
                    discovery_id=sub["discovery_id"], race_id="M03", evidence_level="T1", median_speedup=1.1
                )
            sc.resume_subsystem(m2, "benchmarking")
            sc.resume_subsystem(m3, "benchmarking")

            sc.suspend_subsystem(m1, "publication", reason="pub pause")
            with self.assertRaises(PipelineDisabledError):
                pipe.reconcile_and_publish_batch()
            sc.resume_subsystem(m2, "publication")
            sc.resume_subsystem(m3, "publication")
            pub = pipe.reconcile_and_publish_batch()
            self.assertTrue(pub["commit"]["committed"])

    def test_dynamic_acceptance_policies_from_contracts_and_matrix(self) -> None:
        policies = load_acceptance_policies()
        self.assertEqual(len(policies), 144)

        for rid in ("M03", "N03"):
            p = get_acceptance_policy(rid)
            self.assertEqual(p.acceptance_track, "formal_proof_record")
            self.assertTrue(p.formal_record_eligible)
            self.assertFalse(p.llm_judgement_allowed)
            self.assertTrue(p.empirical_gpu_separate)
            self.assertFalse(p.work_record_from_gpu_timing)

        a01 = get_acceptance_policy("A01")
        self.assertEqual(a01.acceptance_track, "tile_plan_only")
        self.assertTrue(a01.tile_plan_only)
        self.assertFalse(a01.formal_record_eligible)

        for rid in ("M01", "E08"):
            p = get_acceptance_policy(rid)
            self.assertEqual(p.acceptance_track, "timing_only_empirical")
            self.assertTrue(p.timing_only)
            self.assertFalse(p.formal_record_eligible)


class TestFounderAbsenceAndScale(unittest.TestCase):
    def test_primary_offline_acceptance_test(self) -> None:
        res = run_primary_acceptance_test()
        self.assertTrue(res["passed"])
        self.assertEqual(res["founder_actions"], 0)
        self.assertFalse(res["founder_credentials_used"])
        self.assertEqual(res["final_incumbent_cost"], 46)
        self.assertEqual(res["bob_parent_id"], res["alice_discovery_id"])
        self.assertEqual(res["alice_attribution"], "@alice · Human")
        self.assertEqual(res["bob_attribution"], "@bob · Human")

    def test_10k_multi_race_simulation(self) -> None:
        res = run_10k_simulation(total_submissions=10_000, seed=20261228)
        self.assertTrue(res["passed"])
        self.assertEqual(res["total_submissions"], 10_000)
        self.assertGreater(res["verified_count"], 7000)
        self.assertGreater(res["duplicate_rejected"], 0)
        self.assertGreater(res["hostile_or_rate_rejected"], 0)
        self.assertGreater(res["unproved_or_llm_rejected"], 0)
        self.assertTrue(res["abuser_quarantine_triggered"])
        self.assertTrue(res["interrupted_batch_rolled_back"])
        self.assertTrue(res["idempotent_retry_matched"])
        self.assertEqual(res["founder_actions"], 0)
        self.assertLess(res["elapsed_s"], 5.0)

    def test_30day_founder_absence_simulation(self) -> None:
        res = run_30day_founder_absence_sim(days=30, seed=20261228)
        self.assertTrue(res["passed"])
        self.assertEqual(res["days_simulated"], 30)
        self.assertEqual(res["founder_actions"], 0)
        self.assertGreater(res["discoveries_accepted"], 15)
        self.assertGreaterEqual(res["worker_outages_recovered"], 4)
        self.assertGreaterEqual(res["conflicting_reports_rejected"], 1)
        self.assertEqual(res["revocations"], 1)
        self.assertGreaterEqual(res["descendants_flagged_for_recheck"], 1)
        self.assertEqual(res["appeals_filed"], 1)
        self.assertEqual(res["subsystem_suspensions"], 1)
        self.assertEqual(res["malicious_changesets_blocked"], 4)


if __name__ == "__main__":
    unittest.main()
