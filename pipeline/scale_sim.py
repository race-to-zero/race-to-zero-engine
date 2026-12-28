# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Offline founder-absence & scale simulations for the autonomous data-only pipeline.

Pure Python stdlib (zero `bean-lang`, zero network, zero founder credentials).
All writes occur strictly inside isolated temporary directories.
"""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
from pathlib import Path
import random
import tempfile
import time
from typing import Any

from security.roles import ActorIdentity, Role, RoleRegistry

from .abuse import AbuseController
from .boundaries import BOT_DATA_PUBLISHER, validate_publication_changeset
from .engine import AutonomousPipeline, PipelineDisabledError, verify_m03_sbean_independently
from .flags import AutonomyConfig, SuspensionController
from .reconciler import rebuild_state_from_events

_REPO_ROOT = Path(__file__).resolve().parent.parent


def run_primary_acceptance_test() -> dict[str, Any]:
    """End-to-end offline acceptance test with ZERO founder credentials or actions."""
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="rtz_accept_") as td:
        pipe = AutonomousPipeline(root_dir=td, simulation_mode=True)

        # 1. Baseline M03 submission (cost 80) verified by independent worker.
        s0 = pipe.submit(
            contributor_id="seed-bot",
            contributor_user_id=1000,
            race_id="M03",
            payload={"algo": "m03_baseline_80"},
            cost_claim=80,
            submitted_at="2026-12-28T10:00:00Z",
        )
        j0 = pipe.claim_next_job("indep-worker-1")
        assert j0 is not None
        pipe.record_verifier_receipt(
            j0.job_id,
            "indep-worker-1",
            {
                "proof_verified": True,
                "formal_replay_digest": j0.canonical_sha256,
                "cost": 80,
                "llm_judgement_used": False,
                "timestamp_utc": "2026-12-28T10:00:05Z",
            },
        )
        pipe.reconcile_and_publish_batch()

        # 2. Contributor Alice improves M03 (80 -> 48).
        s1 = pipe.submit(
            contributor_id="alice",
            contributor_user_id=1001,
            race_id="M03",
            payload={"algo": "m03_cse_48"},
            cost_claim=48,
            submitted_at="2026-12-28T10:05:00Z",
            parent_discovery_id=s0["discovery_id"],
        )
        j1 = pipe.claim_next_job("indep-worker-2")
        assert j1 is not None
        v1 = pipe.record_verifier_receipt(
            j1.job_id,
            "indep-worker-2",
            {
                "proof_verified": True,
                "formal_replay_digest": j1.canonical_sha256,
                "cost": 48,
                "llm_judgement_used": False,
                "timestamp_utc": "2026-12-28T10:05:10Z",
            },
        )
        assert v1["accepted"]
        pub1 = pipe.reconcile_and_publish_batch()
        assert pub1["commit"]["committed"]

        # 3. Subsequent agent Bob fetches Alice's new incumbent and builds on it (48 -> 46).
        fetched = pipe.get_current_incumbent("M03", 1)
        assert fetched is not None and fetched["discovery_id"] == s1["discovery_id"]
        assert fetched["cost"] == 48 and fetched["contributor_handle"] == "alice"
        assert fetched["agent_name"] == s1["agent_name"]

        s2 = pipe.submit(
            contributor_id="bob",
            contributor_user_id=2002,
            race_id="M03",
            payload={"algo": "m03_cse_46_from_alice"},
            cost_claim=46,
            submitted_at="2026-12-28T10:15:00Z",
            parent_discovery_id=fetched["discovery_id"],
        )
        j2 = pipe.claim_next_job("indep-worker-1")
        assert j2 is not None
        pipe.record_verifier_receipt(
            j2.job_id,
            "indep-worker-1",
            {
                "proof_verified": True,
                "formal_replay_digest": j2.canonical_sha256,
                "cost": 46,
                "llm_judgement_used": False,
                "timestamp_utc": "2026-12-28T10:15:10Z",
            },
        )
        pub2 = pipe.reconcile_and_publish_batch()
        assert pub2["commit"]["committed"]

        final_inc = pipe.get_current_incumbent("M03", 1)
        assert final_inc is not None and final_inc["cost"] == 46
        assert final_inc["parent_discovery_id"] == s1["discovery_id"]

        return {
            "passed": True,
            "elapsed_s": round(time.monotonic() - t0, 4),
            "founder_actions": 0,
            "founder_credentials_used": False,
            "alice_discovery_id": s1["discovery_id"],
            "alice_attribution": s1["display_attribution"],
            "bob_discovery_id": s2["discovery_id"],
            "bob_attribution": s2["display_attribution"],
            "bob_parent_id": final_inc["parent_discovery_id"],
            "final_incumbent_cost": final_inc["cost"],
            "handoffs_emitted": len(pipe.handoffs),
            "notifications_emitted": len(pipe.notifications),
        }


def run_10k_simulation(
    *,
    total_submissions: int = 10_000,
    seed: int = 20261228,
) -> dict[str, Any]:
    """Fast pure-stdlib simulation of 10,000 multi-race submissions with faults & recovery."""
    t0 = time.monotonic()
    rng = random.Random(seed)
    races = ("M03", "N03", "A01", "M01")
    base_dt = datetime(2026, 12, 28, 0, 0, 0, tzinfo=timezone.utc)

    with tempfile.TemporaryDirectory(prefix="rtz_10k_") as td:
        cfg = AutonomyConfig(
            max_submissions_per_contributor=200,
            max_submissions_per_race=10_000,
            max_verify_compute_units=100_000,
        )
        abuse = AbuseController(
            max_submissions_per_contributor_race=120,
            max_submissions_per_contributor=200,
            max_submissions_per_race=10_000,
            max_verify_compute_units=100_000,
        )
        pipe = AutonomousPipeline(cfg, root_dir=td, simulation_mode=True, abuse=abuse)

        accepted_count = 0
        duplicate_rejected = 0
        hostile_rejected = 0
        unproved_rejected = 0
        verified_count = 0
        best_cost_seen: dict[str, int] = {"M03": 80, "N03": 21, "A01": 147456, "M01": 1000}
        seen_payload_templates: list[dict[str, Any]] = []
        abuser_triggered = False

        # Track submissions per batch and commit periodically for fast O(N) runtime.
        batch_verified: list[dict[str, Any]] = []
        for idx in range(total_submissions):
            race = races[idx % 4]
            contributor = f"c-{idx % 250}"
            uid = 5000 + (idx % 250)
            ts = (base_dt + timedelta(seconds=idx)).strftime("%Y-%m-%dT%H:%M:%SZ")

            roll = rng.random()
            if roll < 0.08 and seen_payload_templates:
                payload = seen_payload_templates[rng.randrange(len(seen_payload_templates))]
                cost_claim = 50
                malicious = False
            elif roll < 0.11:
                payload = {"race": race, "idx": idx, "hostile": True}
                cost_claim = 1
                malicious = True
                contributor = f"abuser-{idx % 5}"
                uid = 99000 + (idx % 5)
            else:
                cur = best_cost_seen[race]
                # Occasional strict improvement, frequent ties & higher costs.
                if idx % 97 == 0 and cur > 10:
                    cost_claim = cur - 1
                    best_cost_seen[race] = cost_claim
                elif idx % 17 == 0:
                    cost_claim = cur
                else:
                    cost_claim = cur + rng.randint(1, 5)
                payload = {"race": race, "idx": idx, "cost_hint": cost_claim}
                malicious = False
                if len(seen_payload_templates) < 200:
                    seen_payload_templates.append(payload)

            sub = pipe.submit(
                contributor_id=contributor,
                contributor_user_id=uid,
                race_id=race,
                payload=payload,
                cost_claim=cost_claim,
                estimated_compute_units=1,
                malicious=malicious,
                submitted_at=ts,
            )
            if not sub["accepted"]:
                if sub["reason_code"] == "duplicate_canonical_sha256":
                    duplicate_rejected += 1
                else:
                    hostile_rejected += 1
                    if "quarantine" in sub["reason_code"]:
                        abuser_triggered = True
                continue

            accepted_count += 1
            job = pipe._jobs[sub["job_id"]]
            job.status = "leased"
            job.claimed_by = f"worker-{idx % 8}"
            job.attempts = 1

            # Inject unproved/LLM-judgement rejects on ~4% of accepted jobs.
            if idx % 29 == 0:
                res = pipe.record_verifier_receipt(
                    job.job_id,
                    job.claimed_by,
                    {
                        "proof_verified": False,
                        "workers_agreed": 3,
                        "formal_replay_digest": job.canonical_sha256,
                        "cost": 1,
                        "llm_judgement_used": False,
                    },
                )
                assert not res["accepted"]
                unproved_rejected += 1
            elif idx % 37 == 0:
                res = pipe.record_verifier_receipt(
                    job.job_id,
                    job.claimed_by,
                    {
                        "proof_verified": True,
                        "formal_replay_digest": job.canonical_sha256,
                        "cost": 1,
                        "llm_judgement_used": True,
                    },
                )
                assert not res["accepted"]
                unproved_rejected += 1
            else:
                res = pipe.record_verifier_receipt(
                    job.job_id,
                    job.claimed_by,
                    {
                        "proof_verified": True,
                        "formal_replay_digest": job.canonical_sha256,
                        "cost": cost_claim,
                        "llm_judgement_used": False,
                        "timestamp_utc": ts,
                    },
                )
                assert res["accepted"]
                verified_count += 1
                batch_verified.append(job.discovery_id)

        # Simulate interrupted batch failure -> exact rollback -> idempotent retry!
        failed_pub = pipe.reconcile_and_publish_batch(inject_failure_after=1)
        assert not failed_pub["commit"]["committed"]
        assert failed_pub["commit"].get("rolled_back") is True
        assert pipe.incumbents == {}

        recovered_pub = pipe.reconcile_and_publish_batch()
        assert recovered_pub["commit"]["committed"]
        retry_pub = pipe.reconcile_and_publish_batch()
        assert retry_pub["commit"]["committed"]
        assert retry_pub["incumbents"] == recovered_pub["incumbents"]

        elapsed = round(time.monotonic() - t0, 4)
        return {
            "passed": True,
            "total_submissions": total_submissions,
            "accepted_for_verification": accepted_count,
            "verified_count": verified_count,
            "duplicate_rejected": duplicate_rejected,
            "hostile_or_rate_rejected": hostile_rejected,
            "unproved_or_llm_rejected": unproved_rejected,
            "abuser_quarantine_triggered": abuser_triggered,
            "interrupted_batch_rolled_back": True,
            "idempotent_retry_matched": True,
            "incumbents": {k: v["cost"] for k, v in sorted(pipe.incumbents.items())},
            "founder_actions": 0,
            "elapsed_s": elapsed,
        }


def run_30day_founder_absence_sim(
    *,
    days: int = 30,
    seed: int = 20261228,
) -> dict[str, Any]:
    """Simulate 30 days of autonomous operation with zero founder intervention."""
    t0 = time.monotonic()
    rng = random.Random(seed)
    base_dt = datetime(2026, 12, 1, 0, 0, 0, tzinfo=timezone.utc)

    roles = RoleRegistry()
    maint_a = ActorIdentity(user_id=701, login="maint-alpha")
    maint_b = ActorIdentity(user_id=702, login="maint-beta")
    maint_c = ActorIdentity(user_id=703, login="maint-gamma")
    roles.grant_role(701, Role.T4_REVIEWER)
    roles.grant_role(702, Role.T4_REVIEWER)
    roles.grant_role(703, Role.T5_MAINTAINER)
    susp = SuspensionController(roles, min_resume_maintainers=2)

    with tempfile.TemporaryDirectory(prefix="rtz_30d_") as td:
        abuse = AbuseController(
            max_submissions_per_contributor_race=3,
            max_submissions_per_contributor=100,
            max_submissions_per_race=500,
            max_verify_compute_units=10_000,
        )
        pipe = AutonomousPipeline(
            root_dir=td,
            simulation_mode=True,
            suspension=susp,
            abuse=abuse,
        )

        discoveries_accepted = 0
        worker_outages_recovered = 0
        conflicting_rejected = 0
        revocations = 0
        appeals_filed = 0
        malicious_changesets_blocked = 0
        subsystem_suspensions = 0
        disputed_did: str | None = None
        child_of_disputed_did: str | None = None
        prior_valid_did: str | None = None

        for day in range(1, days + 1):
            ts = (base_dt + timedelta(days=day)).strftime("%Y-%m-%dT12:00:00Z")

            # Day 6: Independent intake suspension (verification/benchmarking/publication stay active!).
            if day == 6:
                susp.suspend_subsystem(maint_a, "intake", reason="Day 6 spam investigation")
                subsystem_suspensions += 1
                assert susp.is_subsystem_suspended("intake")
                assert not susp.is_subsystem_suspended("verification")
                assert not susp.is_subsystem_suspended("benchmarking")
                assert not susp.is_subsystem_suspended("publication")
                try:
                    pipe.submit(contributor_id="late", race_id="M03", payload={"day": 6}, cost_claim=70, submitted_at=ts)
                    raise AssertionError("intake suspension failed to block submit")
                except PipelineDisabledError:
                    pass
                susp.resume_subsystem(maint_b, "intake")
                susp.resume_subsystem(maint_c, "intake")
                assert not susp.is_subsystem_suspended("intake")

            # Day 10: Abuse burst on M03 quarantines offender on M03 only; N03 stays open!
            if day == 10:
                for b_i in range(4):
                    b_res = pipe.submit(
                        contributor_id="flooder",
                        contributor_user_id=8888,
                        race_id="M03",
                        payload={"burst": b_i},
                        cost_claim=50,
                        submitted_at=ts,
                    )
                assert not b_res["accepted"]
                abuse.file_appeal(
                    contributor_id="flooder",
                    race_id="M03",
                    submission_sha256=b_res["canonical_sha256"],
                    reason="Automated burst appeal",
                )
                appeals_filed += 1
                n03_ok = pipe.submit(
                    contributor_id="flooder",
                    contributor_user_id=8888,
                    race_id="N03",
                    payload={"n03_legit": 1},
                    cost_claim=18,
                    submitted_at=ts,
                )
                assert n03_ok["accepted"]

            # Day 14: Malicious publication changeset targeting protected software paths blocked atomically!
            if day == 14:
                for bad_path in (
                    "checkers/bean/sbean.py",
                    ".github/workflows/ci.yml",
                    "security/roles.py",
                    "transparency/cas.py",
                ):
                    bad_pub = validate_publication_changeset(
                        {
                            "data/competition/ok.json": '{"ok": true}',
                            bad_path: "# malicious edit",
                        },
                        actor_role=BOT_DATA_PUBLISHER,
                    )
                    assert not bad_pub["ok"]
                    malicious_changesets_blocked += 1

            # Daily legitimate submission across M03 / N03 / A01 / M01.
            race = ("M03", "N03", "A01", "M01")[day % 4]
            if day in (4, 12, 18):
                race = "M03"
            cost = max(10, 80 - day) if race == "M03" else max(5, 25 - (day % 10))
            parent_id = disputed_did if day == 18 else None
            sub = pipe.submit(
                contributor_id=f"dev-{day}",
                contributor_user_id=3000 + day,
                race_id=race,
                payload={"day": day, "race": race, "cost": cost},
                cost_claim=cost,
                submitted_at=ts,
                parent_discovery_id=parent_id,
            )
            if sub["accepted"]:
                if day == 4:
                    prior_valid_did = sub["discovery_id"]
                elif day == 12:
                    disputed_did = sub["discovery_id"]
                elif day == 18:
                    child_of_disputed_did = sub["discovery_id"]

                # Drain queued jobs (simulating pull-based workers keeping up with intake).
                # Worker outage simulation every 5th day: lease expires, backup worker completes.
                while (j_a := pipe.claim_next_job(f"worker-a-{day}", now_mono=day * 1000.0)) is not None:
                    if day % 5 == 0:
                        j_b = pipe.claim_next_job(
                            f"worker-b-{day}",
                            now_mono=day * 1000.0 + pipe.config.lease_timeout_seconds + 1.0,
                        )
                        assert j_b is not None and j_b.job_id == j_a.job_id
                        worker_outages_recovered += 1
                        active_job = j_b
                        worker_name = f"worker-b-{day}"
                    else:
                        active_job = j_a
                        worker_name = f"worker-a-{day}"

                    # Day 20: conflicting unproved report rejected on the first job.
                    if day == 20 and active_job.discovery_id == sub["discovery_id"]:
                        c_res = pipe.record_verifier_receipt(
                            active_job.job_id,
                            worker_name,
                            {
                                "proof_verified": False,
                                "workers_agreed": 4,
                                "formal_replay_digest": active_job.canonical_sha256,
                                "cost": 1,
                                "llm_judgement_used": False,
                            },
                        )
                        assert not c_res["accepted"]
                        conflicting_rejected += 1
                    else:
                        v_res = pipe.record_verifier_receipt(
                            active_job.job_id,
                            worker_name,
                            {
                                "proof_verified": True,
                                "formal_replay_digest": active_job.canonical_sha256,
                                "cost": active_job.cost_claim,
                                "llm_judgement_used": False,
                                "timestamp_utc": active_job.submitted_at,
                            },
                        )
                        assert v_res["accepted"]
                        discoveries_accepted += 1

            # Periodic atomic batch publish.
            if day in (5, 13, 19, 25, 30):
                pub = pipe.reconcile_and_publish_batch()
                assert pub["commit"]["committed"]

            # Day 22: Disputed M03 record revoked + descendant queued for recheck!
            if day == 22 and disputed_did is not None:
                rev_state = pipe.revoke_discovery(
                    disputed_did,
                    reason="Independent audit found invalid assumption",
                    recheck_descendants=True,
                )
                revocations += 1
                assert disputed_did in rev_state["revoked_discoveries"]
                if child_of_disputed_did is not None:
                    assert child_of_disputed_did in rev_state["suspended_discoveries"]

        rebuilt = rebuild_state_from_events(pipe.events)
        assert len(rebuilt["revoked_discoveries"]) == revocations
        if prior_valid_did is not None:
            assert prior_valid_did in rebuilt["active_discoveries"]

        return {
            "passed": True,
            "days_simulated": days,
            "founder_actions": 0,
            "discoveries_accepted": discoveries_accepted,
            "worker_outages_recovered": worker_outages_recovered,
            "conflicting_reports_rejected": conflicting_rejected,
            "revocations": revocations,
            "descendants_flagged_for_recheck": len(rebuilt["suspended_discoveries"]),
            "appeals_filed": appeals_filed,
            "subsystem_suspensions": subsystem_suspensions,
            "malicious_changesets_blocked": malicious_changesets_blocked,
            "final_active_leaderboard": {
                k: v["cost"] for k, v in sorted(rebuilt["active_leaderboard"].items())
            },
            "elapsed_s": round(time.monotonic() - t0, 4),
        }


def run_real_m03_proof_demo(tmp_dir: str | Path) -> dict[str, Any]:
    """End-to-end M03 demo using REAL Lean 4.14.0 kernel replay (zero synthetic flags).

    Runs strictly in `simulation_mode=True` against caller-supplied isolated `tmp_dir`:
      1. Initializes M03 at real `baseline.sbean` (80 ops).
      2. Submits real `candidate_48ops.sbean` (48 ops), replays in Lean 4.14.0, accepts.
      3. Submits real `wrong_math.sbean` — rejected by Lean 4.14.0, incumbent stays 48.
      4. Resubmits exact `candidate_48ops.sbean` — rejected as duplicate, incumbent stays 48.
      5. Submits non-duplicate 48-op variant — rejected for lacking strict cost reduction.
    """
    t0 = time.monotonic()
    root = Path(tmp_dir)
    baseline_bytes = (_REPO_ROOT / "challenges" / "M03" / "v1" / "baseline.sbean").read_bytes()
    cand_bytes = (_REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean").read_bytes()
    wrong_bytes = (_REPO_ROOT / "challenges" / "M03" / "v1" / "tests" / "wrong_math.sbean").read_bytes()

    pipe = AutonomousPipeline(root_dir=root, simulation_mode=True)

    # 1. Baseline (80 ops).
    s0 = pipe.submit(
        contributor_id="baseline-seed",
        contributor_user_id=1000,
        race_id="M03",
        payload=baseline_bytes,
        cost_claim=80,
        submitted_at="2026-12-28T16:00:00Z",
    )
    assert s0["accepted"]
    j0 = pipe.claim_next_job("lean-verifier-1")
    assert j0 is not None
    v0 = verify_m03_sbean_independently(j0.payload_bytes, incumbent_cost=None, use_sandbox=False)
    assert v0["proof_verified"] is True and v0["cost"] == 80
    rec0 = pipe.record_verifier_receipt(j0.job_id, "lean-verifier-1", {
        **v0,
        "timestamp_utc": "2026-12-28T16:00:05Z",
    })
    assert rec0["accepted"]
    pub0 = pipe.reconcile_and_publish_batch()
    assert pub0["commit"]["committed"]

    inc0 = pipe.get_current_incumbent("M03", 1)
    assert inc0 is not None and inc0["cost"] == 80

    # 2. Candidate 48 ops (strict reduction 80 -> 48).
    s1 = pipe.submit(
        contributor_id="alice",
        contributor_user_id=1001,
        race_id="M03",
        payload=cand_bytes,
        cost_claim=48,
        submitted_at="2026-12-28T16:05:00Z",
        parent_discovery_id=s0["discovery_id"],
    )
    assert s1["accepted"]
    j1 = pipe.claim_next_job("lean-verifier-2")
    assert j1 is not None
    v1 = verify_m03_sbean_independently(
        j1.payload_bytes,
        incumbent_cost=inc0["cost"],
        use_sandbox=False,
    )
    assert v1["proof_verified"] is True and v1["cost"] == 48 and v1["strict_improvement"] is True
    rec1 = pipe.record_verifier_receipt(j1.job_id, "lean-verifier-2", {
        **v1,
        "timestamp_utc": "2026-12-28T16:05:10Z",
    })
    assert rec1["accepted"]
    pub1 = pipe.reconcile_and_publish_batch()
    assert pub1["commit"]["committed"]

    inc1 = pipe.get_current_incumbent("M03", 1)
    assert inc1 is not None and inc1["discovery_id"] == s1["discovery_id"] and inc1["cost"] == 48

    # 3. Wrong math rejected by real Lean 4.14.0 semantic/proof replay.
    s_bad = pipe.submit(
        contributor_id="bob",
        contributor_user_id=1002,
        race_id="M03",
        payload=wrong_bytes,
        cost_claim=48,
        submitted_at="2026-12-28T16:10:00Z",
        parent_discovery_id=s1["discovery_id"],
    )
    assert s_bad["accepted"]
    j_bad = pipe.claim_next_job("lean-verifier-2")
    assert j_bad is not None
    v_bad = verify_m03_sbean_independently(
        j_bad.payload_bytes,
        incumbent_cost=inc1["cost"],
        use_sandbox=False,
    )
    assert v_bad["proof_verified"] is False and v_bad["semantic_proved"] is False
    rec_bad = pipe.record_verifier_receipt(j_bad.job_id, "lean-verifier-2", v_bad)
    assert rec_bad["accepted"] is False

    # 4. Exact duplicate candidate_48ops.sbean rejected at intake.
    s_dup = pipe.submit(
        contributor_id="carol",
        contributor_user_id=1003,
        race_id="M03",
        payload=cand_bytes,
        cost_claim=48,
        submitted_at="2026-12-28T16:15:00Z",
        parent_discovery_id=s1["discovery_id"],
    )
    assert s_dup["accepted"] is False
    assert s_dup["reason_code"] == "duplicate_canonical_sha256"

    # 5. Non-duplicate equal-cost 48-op variant rejected for no strict cost reduction.
    eq_bytes = cand_bytes + b"\n// equal-cost resubmission\n"
    s_eq = pipe.submit(
        contributor_id="carol",
        contributor_user_id=1003,
        race_id="M03",
        payload=eq_bytes,
        cost_claim=48,
        submitted_at="2026-12-28T16:16:00Z",
        parent_discovery_id=s1["discovery_id"],
    )
    assert s_eq["accepted"]
    j_eq = pipe.claim_next_job("lean-verifier-2")
    assert j_eq is not None
    v_eq = verify_m03_sbean_independently(
        j_eq.payload_bytes,
        incumbent_cost=inc1["cost"],
        use_sandbox=False,
    )
    assert v_eq["semantic_proved"] is True
    assert v_eq["strict_improvement"] is False
    assert v_eq["proof_verified"] is False
    rec_eq = pipe.record_verifier_receipt(j_eq.job_id, "lean-verifier-2", v_eq)
    assert rec_eq["accepted"] is False

    pub_final = pipe.reconcile_and_publish_batch()
    assert pub_final["commit"]["committed"]
    final_inc = pipe.get_current_incumbent("M03", 1)
    assert final_inc is not None and final_inc["discovery_id"] == s1["discovery_id"] and final_inc["cost"] == 48

    return {
        "passed": True,
        "founder_actions": 0,
        "baseline_receipt": v0,
        "candidate_48ops_receipt": v1,
        "wrong_math_rejection": v_bad,
        "duplicate_rejection": s_dup,
        "equal_cost_rejection": v_eq,
        "alice_attribution": s1["display_attribution"],
        "handoffs_emitted": len(pipe.handoffs),
        "final_incumbent": final_inc,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }
