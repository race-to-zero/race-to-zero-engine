# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive unit tests for the disabled-by-default autonomous data-only pipeline."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline import (
    AUTONOMOUS_GPU_DISPATCH_ENABLED,
    AUTONOMOUS_INTAKE_ENABLED,
    AUTONOMOUS_PIPELINE_ENABLED,
    AUTONOMOUS_PUBLICATION_ENABLED,
    BOT_DATA_PUBLISHER,
    BOT_INTAKE_SCREENER,
    BOT_VERIFIER_RUNNER,
    AbuseController,
    AutonomousPipeline,
    AutonomyFlagError,
    BotRole,
    BoundaryError,
    PipelineDisabledError,
    ReconciliationError,
    SuspensionController,
    assert_formal_proof_evidence,
    assert_no_llm_acceptance,
    commit_data_batch_atomically,
    default_production_config,
    reconcile_records,
    validate_publication_changeset,
)
from security.roles import ActorIdentity, Role, RoleRegistry


class TestFlagsAndSuspension(unittest.TestCase):
    def test_production_flags_all_disabled_by_default(self) -> None:
        self.assertFalse(AUTONOMOUS_PIPELINE_ENABLED)
        self.assertFalse(AUTONOMOUS_INTAKE_ENABLED)
        self.assertFalse(AUTONOMOUS_PUBLICATION_ENABLED)
        self.assertFalse(AUTONOMOUS_GPU_DISPATCH_ENABLED)
        cfg = default_production_config()
        self.assertFalse(cfg.pipeline_enabled)
        self.assertFalse(cfg.intake_enabled)
        self.assertFalse(cfg.publication_enabled)
        self.assertFalse(cfg.gpu_dispatch_enabled)
        with self.assertRaises(PipelineDisabledError):
            AutonomousPipeline(cfg)

    def test_schema_exists_and_enforces_admin_bypass_false(self) -> None:
        schema_path = REPO_ROOT / "challenges" / "schemas" / "autonomy-config.schema.json"
        schema = json.loads(schema_path.read_text(encoding="utf-8"))
        self.assertEqual(schema["properties"]["schema_version"]["const"], "rtz-autonomy-config-v1")
        self.assertIs(schema["additionalProperties"], False)
        self.assertIs(schema["$defs"]["bot_role_binding"]["properties"]["admin_bypass"]["const"], False)

    def test_non_founder_maintainer_suspension_and_distinct_resume(self) -> None:
        roles = RoleRegistry()
        visitor = ActorIdentity(user_id=10, login="visitor")
        contrib = ActorIdentity(user_id=11, login="contrib")
        verif = ActorIdentity(user_id=12, login="verif")
        gpu_op = ActorIdentity(user_id=13, login="gpuop")
        rev1 = ActorIdentity(user_id=20, login="maintainer-a")
        rev2 = ActorIdentity(user_id=21, login="maintainer-b")
        rev3 = ActorIdentity(user_id=22, login="maintainer-c")

        roles.grant_role(11, Role.T1_CONTRIBUTOR)
        roles.grant_role(12, Role.T2_INDEPENDENT_VERIFIER)
        roles.grant_role(13, Role.T3_APPROVED_GPU_OPERATOR)
        roles.grant_role(20, Role.T4_REVIEWER)
        roles.grant_role(21, Role.T4_REVIEWER)
        roles.grant_role(22, Role.T5_MAINTAINER)

        sc = SuspensionController(roles, min_resume_maintainers=2)

        # T0-T3 and bots MUST be rejected!
        for low in (visitor, contrib, verif, gpu_op, BOT_DATA_PUBLISHER):
            with self.assertRaises(AutonomyFlagError):
                sc.suspend_race(low, "M03", reason="nope")
            with self.assertRaises(AutonomyFlagError):
                sc.suspend_all(low, reason="nope")

        # Any T4/T5 (non-founder) can immediately suspend a race.
        sc.suspend_race(rev1, "M03", reason="suspicious proof")
        self.assertTrue(sc.is_suspended("M03"))
        self.assertFalse(sc.is_suspended("N03"))

        # Suspender alone cannot unilaterally resume.
        with self.assertRaises(AutonomyFlagError):
            sc.resume_race(rev1, "M03")

        # Two distinct maintainers resume cleanly.
        r1 = sc.resume_race(rev2, "M03")
        self.assertFalse(r1["resumed"])
        self.assertTrue(sc.is_suspended("M03"))
        r2 = sc.resume_race(rev3, "M03")
        self.assertTrue(r2["resumed"])
        self.assertFalse(sc.is_suspended("M03"))


class TestBoundariesAndBotRoles(unittest.TestCase):
    def test_bot_admin_bypass_rejected(self) -> None:
        with self.assertRaises(BoundaryError):
            BotRole(
                name="evil-bot",
                permissions=("publish_data_batch",),
                allowed_prefixes=("data/competition/",),
                admin_bypass=True,
            )

    def test_non_publisher_bot_rejected(self) -> None:
        for bot in (BOT_INTAKE_SCREENER, BOT_VERIFIER_RUNNER):
            res = validate_publication_changeset(
                {"data/competition/ok.json": '{"a": 1}'},
                actor_role=bot,
            )
            self.assertFalse(res["ok"])

    def test_protected_prefixes_extensions_traversal_dup_json_atomic_rejection(self) -> None:
        bad_paths = [
            "checkers/bean/sbean.py",
            "challenges/registry/problems.json",
            "security/roles.py",
            "tools/scoring.py",
            "pipeline/engine.py",
            "optimisers/obean.py",
            "bench/federation.py",
            "worker/session.py",
            "comms/cli.py",
            "transparency/keys/keyring.json",
            "transparency/cas.py",
            "transparency/log.py",
            "transparency/signing.py",
            "transparency/custom_evil.py",
            ".github/workflows/ci.yml",
            "src/pages/index.astro",
            "scripts/verify-dist.mjs",
            "public/join.sh",
            "AGENTS.md",
            "SECURITY.md",
            "pyproject.toml",
            "package.json",
            "package-lock.json",
            "data/competition/evil.py",
            "data/competition/evil.sh",
            "data/competition/secret.pem",
            "data/competition/../security/roles.py",
            "/etc/passwd",
            "data\\competition\\file.json",
        ]
        for path in bad_paths:
            # Atomic: pairing a valid file with ONE bad path rejects the ENTIRE batch!
            res = validate_publication_changeset(
                {
                    "data/competition/good.json": '{"ok": true}',
                    path: '{"x": 1}' if path.endswith(".json") else "payload",
                },
                actor_role=BOT_DATA_PUBLISHER,
            )
            self.assertFalse(res["ok"], f"Expected rejection for {path}")
            self.assertEqual(res["validated_paths"], [])

        # Duplicate JSON key & NaN rejected atomically.
        dup_res = validate_publication_changeset(
            {
                "data/competition/good.json": '{"ok": true}',
                "data/competition/dup.json": '{"a": 1, "a": 2}',
            },
            actor_role=BOT_DATA_PUBLISHER,
        )
        self.assertFalse(dup_res["ok"])
        nan_res = validate_publication_changeset(
            {"data/competition/nan.json": '{"x": NaN}'},
            actor_role=BOT_DATA_PUBLISHER,
        )
        self.assertFalse(nan_res["ok"])

        # Clean valid batch passes.
        good = validate_publication_changeset(
            {
                "data/competition/incumbents.json": '{"M03:v1": {"cost": 48}}',
                "events/autonomous/ledger.jsonl": '{"seq": 1}\n{"seq": 2}\n',
            },
            actor_role=BOT_DATA_PUBLISHER,
        )
        self.assertTrue(good["ok"])


class TestAbuseAndReconciliation(unittest.TestCase):
    def test_per_race_quarantine_isolation_and_appeals(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_abuse_") as td:
            state_path = Path(td) / "abuse.json"
            ac = AbuseController(state_path=state_path, max_submissions_per_contributor_race=2)

            self.assertTrue(ac.screen_submission(contributor_id="mallory", race_id="M03", payload={"i": 1}).accepted)
            self.assertTrue(ac.screen_submission(contributor_id="mallory", race_id="M03", payload={"i": 2}).accepted)
            burst = ac.screen_submission(contributor_id="mallory", race_id="M03", payload={"i": 3})
            self.assertFalse(burst.accepted)
            self.assertEqual(burst.reason_code, "per_race_rate_limit_quarantine")
            self.assertTrue(burst.can_appeal)

            # Unrelated race N03 remains open for mallory, and M03 remains open for alice!
            other_race = ac.screen_submission(contributor_id="mallory", race_id="N03", payload={"i": 9})
            self.assertTrue(other_race.accepted)
            other_user = ac.screen_submission(contributor_id="alice", race_id="M03", payload={"i": 99})
            self.assertTrue(other_user.accepted)

            appeal = ac.file_appeal(
                contributor_id="mallory",
                race_id="M03",
                submission_sha256=burst.canonical_sha256,
                reason="Request manual review",
            )
            self.assertEqual(appeal.appeal_id, "AUTO-APPEAL-00001")

            # Durable reload keeps quarantine & appeals.
            ac2 = AbuseController(state_path=state_path, max_submissions_per_contributor_race=2)
            self.assertEqual(len(ac2.list_appeals()), 1)
            recheck = ac2.screen_submission(contributor_id="mallory", race_id="M03", payload={"i": 4})
            self.assertFalse(recheck.accepted)

    def test_zero_llm_and_worker_agreement_is_not_proof(self) -> None:
        with self.assertRaises(ReconciliationError):
            assert_no_llm_acceptance({"llm_judgement_used": True})
        with self.assertRaises(ReconciliationError):
            assert_formal_proof_evidence(
                {
                    "proof_verified": False,
                    "workers_agreed": 5,
                    "formal_replay_digest": "a" * 64,
                    "llm_judgement_used": False,
                },
                "a" * 64,
            )

        res = reconcile_records([
            {
                "discovery_id": "RTZ-000001",
                "race_id": "M03",
                "spec_version": 1,
                "cost": 40,
                "seq": 1,
                "timestamp_utc": "2026-12-28T15:00:00Z",
                "canonical_sha256": "a" * 64,
                "formal_replay_digest": "b" * 64,  # mismatch!
                "proof_verified": True,
                "llm_judgement_used": False,
            },
            {
                "discovery_id": "RTZ-000002",
                "race_id": "M03",
                "spec_version": 1,
                "cost": 48,
                "seq": 2,
                "timestamp_utc": "2026-12-28T15:00:01Z",
                "canonical_sha256": "c" * 64,
                "formal_replay_digest": "c" * 64,
                "proof_verified": True,
                "llm_judgement_used": False,
            },
            {
                # Tie on cost 48 MUST preserve earlier RTZ-000002!
                "discovery_id": "RTZ-000003",
                "race_id": "M03",
                "spec_version": 1,
                "cost": 48,
                "seq": 3,
                "timestamp_utc": "2026-12-28T15:00:02Z",
                "canonical_sha256": "d" * 64,
                "formal_replay_digest": "d" * 64,
                "proof_verified": True,
                "llm_judgement_used": False,
            },
            {
                "kind": "gpu_timing",
                "discovery_id": "RTZ-000002",
                "race_id": "M03",
                "evidence_level": "T1",
                "median_speedup": 1.3,
            },
        ])
        self.assertEqual(len(res["rejected_candidates"]), 1)
        self.assertEqual(res["incumbents"]["M03:v1"]["discovery_id"], "RTZ-000002")
        self.assertEqual(res["gpu_timings"][0]["work_record_awarded"], False)

    def test_atomic_crash_rollback_and_idempotent_retry(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_atomic_") as td:
            root = Path(td)
            batch = {
                "data/competition/a.json": '{"step": 1}',
                "data/competition/b.json": '{"step": 2}',
            }
            fail = commit_data_batch_atomically(root, batch, inject_failure_after=1)
            self.assertFalse(fail["committed"])
            self.assertTrue(fail["rolled_back"])
            self.assertFalse((root / "data/competition/a.json").exists())
            self.assertFalse((root / "data/competition/b.json").exists())

            ok1 = commit_data_batch_atomically(root, batch)
            self.assertTrue(ok1["committed"])
            ok2 = commit_data_batch_atomically(root, batch)
            self.assertTrue(ok2["committed"])
            self.assertEqual(json.loads((root / "data/competition/b.json").read_text())["step"], 2)


class TestAutonomousPipelineEndToEnd(unittest.TestCase):
    def test_full_pull_lifecycle_failover_and_revocation_restores_prior_incumbent(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_pipe_") as td:
            root = Path(td)
            roles = RoleRegistry()
            maint = ActorIdentity(user_id=50, login="sec-maint")
            roles.grant_role(50, Role.T4_REVIEWER)
            susp = SuspensionController(roles)

            # Live repo root refused in simulation mode.
            with self.assertRaises(PipelineDisabledError):
                AutonomousPipeline(root_dir=REPO_ROOT, simulation_mode=True)

            pipe = AutonomousPipeline(root_dir=root, simulation_mode=True, suspension=susp)

            s1 = pipe.submit(contributor_id="alice", race_id="M03", payload={"ops": 60}, cost_claim=60)
            s2 = pipe.submit(contributor_id="bob", race_id="M03", payload={"ops": 48}, cost_claim=48)
            self.assertTrue(s1["accepted"] and s2["accepted"])

            # Pull-based worker 1 claims job 1 then goes offline -> lease expires -> worker 2 picks it up!
            j1_w1 = pipe.claim_next_job("worker-offline", now_mono=100.0)
            assert j1_w1 is not None
            j1_w2 = pipe.claim_next_job("worker-healthy", now_mono=100.0 + pipe.config.lease_timeout_seconds + 1.0)
            assert j1_w2 is not None
            self.assertEqual(j1_w2.job_id, j1_w1.job_id)
            self.assertEqual(j1_w2.attempts, 2)

            r1 = pipe.record_verifier_receipt(
                j1_w2.job_id,
                "worker-healthy",
                {
                    "proof_verified": True,
                    "formal_replay_digest": j1_w2.canonical_sha256,
                    "cost": 60,
                    "llm_judgement_used": False,
                },
            )
            self.assertTrue(r1["accepted"])

            j2 = pipe.claim_next_job("worker-healthy", now_mono=200.0)
            assert j2 is not None
            r2 = pipe.record_verifier_receipt(
                j2.job_id,
                "worker-healthy",
                {
                    "proof_verified": True,
                    "formal_replay_digest": j2.canonical_sha256,
                    "cost": 48,
                    "llm_judgement_used": False,
                },
            )
            self.assertTrue(r2["accepted"])

            pub = pipe.reconcile_and_publish_batch()
            self.assertTrue(pub["commit"]["committed"])
            self.assertEqual(pipe.incumbents["M03:v1"]["discovery_id"], s2["discovery_id"])
            self.assertEqual(pipe.incumbents["M03:v1"]["cost"], 48)
            self.assertIsNotNone(pipe.task_index)
            self.assertTrue((root / "data/competition/incumbents.json").is_file())
            self.assertTrue((root / "events/autonomous/ledger.jsonl").is_file())

            # Revoking RTZ-000002 (cost 48) preserves history and restores prior valid incumbent (cost 60)!
            rec_state = pipe.revoke_discovery(s2["discovery_id"], reason="Bug found in candidate")
            self.assertIn(s2["discovery_id"], rec_state["revoked_discoveries"])
            self.assertEqual(pipe.incumbents["M03:v1"]["discovery_id"], s1["discovery_id"])
            self.assertEqual(pipe.incumbents["M03:v1"]["cost"], 60)

            # Security maintainer suspension blocks new submissions.
            susp.suspend_all(maint, reason="emergency pause")
            with self.assertRaises(PipelineDisabledError):
                pipe.submit(contributor_id="carol", race_id="N03", payload={"order": [0]}, cost_claim=12)

    def test_transitive_revocation_chain_diamond_and_cycle_safety(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_rev_bfs_") as td:
            root = Path(td)
            pipe = AutonomousPipeline(root_dir=root, simulation_mode=True)

            # Build A -> B -> C -> D plus diamond edge (D also has sibling E via B), and an unrelated root U.
            def _accept(contrib: str, payload: dict, cost: int, parent: str | None = None) -> str:
                sub = pipe.submit(
                    contributor_id=contrib,
                    race_id="M03",
                    payload=payload,
                    cost_claim=cost,
                    parent_discovery_id=parent,
                )
                self.assertTrue(sub["accepted"])
                job = pipe.claim_next_job("verifier-1")
                assert job is not None
                rec = pipe.record_verifier_receipt(
                    job.job_id,
                    "verifier-1",
                    {
                        "proof_verified": True,
                        "formal_replay_digest": job.canonical_sha256,
                        "cost": cost,
                        "llm_judgement_used": False,
                    },
                )
                self.assertTrue(rec["accepted"])
                return sub["discovery_id"]

            d_u = _accept("unrel", {"node": "U"}, 75, None)
            d_a = _accept("a", {"node": "A"}, 70, None)
            d_b = _accept("b", {"node": "B"}, 60, d_a)
            d_c = _accept("c", {"node": "C"}, 50, d_b)
            d_d = _accept("d", {"node": "D"}, 40, d_c)
            d_e = _accept("e", {"node": "E"}, 45, d_b)
            self.assertTrue(pipe.reconcile_and_publish_batch()["commit"]["committed"])
            self.assertEqual(pipe.incumbents["M03:v1"]["discovery_id"], d_d)

            # Inject a synthetic cyclic parent edge A -> D to prove BFS terminates cleanly.
            for ev in pipe._events:
                if ev.get("event_type") == "discovery" and ev.get("discovery_id") == d_a:
                    ev["payload"]["parent_discovery_id"] = d_d

            state = pipe.revoke_discovery(d_a, reason="Root proof bug", recheck_descendants=True)
            self.assertIn(d_a, state["revoked_discoveries"])
            for dep in (d_b, d_c, d_d, d_e):
                self.assertIn(dep, state["suspended_discoveries"])
                self.assertNotIn(dep, state["active_discoveries"])
            # Unrelated discovery U remains active and becomes the active incumbent.
            self.assertIn(d_u, state["active_discoveries"])
            self.assertEqual(pipe.incumbents["M03:v1"]["discovery_id"], d_u)
            self.assertEqual(pipe.incumbents["M03:v1"]["cost"], 75)

            # Calling revoke_discovery again does not duplicate pending reverification events.
            before_count = sum(1 for e in pipe.events if e.get("event_type") == "reverification_required")
            pipe.revoke_discovery(d_a, reason="Duplicate revocation notice", recheck_descendants=True)
            after_count = sum(1 for e in pipe.events if e.get("event_type") == "reverification_required")
            self.assertEqual(before_count, after_count)


if __name__ == "__main__":
    unittest.main()
