# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end human-agent attribution, quota, spoof-blocking, and provenance tests."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline.engine import AutonomousPipeline, PipelineDisabledError
from tools.export_snapshot import build_dev_fixtures_snapshot
from tools.identity import (
    AuthorshipMode,
    IdentityRegistry,
    MAX_ACTIVE_TASKS_PER_OWNER,
    QuotaExceededError,
)
from tools.intake import IntakeProcessor, RaceGate
from tools.scoring import replay_events, write_events_jsonl


def _verify_and_record(pipe: AutonomousPipeline, job_id: str, worker: str, cost: int, ts: str) -> dict:
    job = pipe._jobs[job_id]
    return pipe.record_verifier_receipt(
        job_id,
        worker,
        {
            "proof_verified": True,
            "formal_replay_digest": job.canonical_sha256,
            "cost": cost,
            "llm_judgement_used": False,
            "timestamp_utc": ts,
        },
    )


class TestAttributionEndToEnd(unittest.TestCase):
    def test_pipeline_to_scoring_to_snapshot_all_authorship_modes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_attr_e2e_") as td:
            root = Path(td)
            reg = IdentityRegistry(bird_pool=("KESTREL", "PEREGRINE", "ROBIN"))
            pipe = AutonomousPipeline(root_dir=root, simulation_mode=True, identity_registry=reg)

            # 1. Human-only (@alice · Human) — NO bird slot assigned (ROBIN not consumed!).
            s_alice = pipe.submit(
                contributor_id="alice",
                contributor_user_id=1001,
                race_id="M03",
                payload={"algo": "alice_human_70"},
                cost_claim=70,
                authorship_mode="human",
                submitted_at="2026-12-28T16:01:00Z",
            )
            self.assertTrue(s_alice["accepted"])
            self.assertEqual(s_alice["authorship_mode"], "human")
            self.assertEqual(s_alice["agent_id"], "")
            self.assertEqual(s_alice["agent_name"], "")
            self.assertEqual(s_alice["display_attribution"], "@alice · Human")
            self.assertEqual(reg.slots_for_owner(1001), [])
            self.assertFalse(reg.is_name_allocated("ROBIN"))
            self.assertFalse(reg.is_name_allocated("KESTREL"))

            # 2. AI-assisted (@diana · AI-assisted) — NO bird slot assigned.
            s_diana = pipe.submit(
                contributor_id="diana",
                contributor_user_id=4004,
                race_id="M03",
                payload={"algo": "diana_ai_assisted_60"},
                cost_claim=60,
                authorship_mode="ai_assisted",
                submitted_at="2026-12-28T16:02:00Z",
            )
            self.assertTrue(s_diana["accepted"])
            self.assertEqual(s_diana["agent_id"], "")
            self.assertEqual(s_diana["agent_name"], "")
            self.assertEqual(s_diana["display_attribution"], "@diana · AI-assisted")
            self.assertEqual(reg.slots_for_owner(4004), [])

            # 3. Agent-only (@bob via Kestrel · @bob · Agent).
            s_bob = pipe.submit(
                contributor_id="bob",
                contributor_user_id=2002,
                race_id="M03",
                payload={"algo": "bob_agent_50"},
                cost_claim=50,
                authorship_mode="agent",
                submitted_at="2026-12-28T16:03:00Z",
            )
            self.assertTrue(s_bob["accepted"])
            self.assertEqual(s_bob["agent_name"], "KESTREL")
            self.assertEqual(s_bob["display_attribution"], "Kestrel · @bob · Agent")

            # 4. Mixed human + agent (@charlie): direct human step + Peregrine agent step.
            s_ch_h = pipe.submit(
                contributor_id="charlie",
                contributor_user_id=3003,
                race_id="M03",
                payload={"algo": "charlie_human_48"},
                cost_claim=48,
                authorship_mode="human",
                submitted_at="2026-12-28T16:04:00Z",
            )
            # Rename @charlie -> @charlie-renamed before submitting agent step: same numeric owner_id!
            s_ch_a = pipe.submit(
                contributor_id="charlie-renamed",
                contributor_user_id=3003,
                race_id="M03",
                payload={"algo": "charlie_agent_46"},
                cost_claim=46,
                authorship_mode="agent",
                submitted_at="2026-12-28T16:05:00Z",
            )
            self.assertEqual(s_ch_h["display_attribution"], "@charlie · Human")
            self.assertEqual(s_ch_a["agent_name"], "PEREGRINE")
            self.assertEqual(s_ch_a["display_attribution"], "Peregrine · @charlie-renamed · Agent")
            self.assertEqual(reg.get_owner(3003).handle_history, ["charlie", "charlie-renamed"])

            # Verify & publish each step so incumbent handoffs are emitted for human, ai_assisted, and agent modes.
            while (job := pipe.claim_next_job("verifier-1")) is not None:
                res = _verify_and_record(pipe, job.job_id, "verifier-1", job.cost_claim, job.submitted_at)
                self.assertTrue(res["accepted"])
                pub = pipe.publish_batch()
                self.assertTrue(pub["commit"]["committed"])

            # Inspect emitted handoffs: human/ai_assisted have agent_name=None (no dangling bird names!).
            by_parent = {h["parent_entry_id"]: h for h in pub["handoffs"]}
            self.assertIsNone(by_parent[s_alice["discovery_id"]]["agent_name"])
            self.assertEqual(by_parent[s_alice["discovery_id"]]["authorship_mode"], "human")
            self.assertIsNone(by_parent[s_diana["discovery_id"]]["agent_name"])
            self.assertEqual(by_parent[s_diana["discovery_id"]]["authorship_mode"], "ai_assisted")
            self.assertEqual(by_parent[s_bob["discovery_id"]]["agent_name"], "KESTREL")
            self.assertIsNone(by_parent[s_ch_h["discovery_id"]]["agent_name"])
            self.assertEqual(by_parent[s_ch_a["discovery_id"]]["agent_name"], "PEREGRINE")

            # Bridge verified pipeline events into tools.scoring.replay_events() + export_snapshot!
            scoring_events: list[dict] = [
                {
                    "event_id": "race-m03",
                    "type": "race_registered",
                    "fixture_mode": "development_only",
                    "recorded_at": "2026-12-28T16:00:00Z",
                    "race_id": "M03",
                    "spec_version": 1,
                    "work_unit": "binary_add_sub_ops",
                    "baseline_cost": 80,
                    "baseline_plan_digest": "0" * 64,
                    "require_backward": False,
                    "expected_precision": "int",
                }
            ]
            for ev in pipe.events:
                if ev.get("event_type") != "discovery":
                    continue
                p = ev["payload"]
                scoring_events.append(
                    {
                        "event_id": f"ev-{ev['discovery_id']}",
                        "type": "plan_evaluated",
                        "fixture_mode": "development_only",
                        "recorded_at": ev["timestamp_utc"],
                        "entry_id": ev["discovery_id"],
                        "race_id": p["race_id"],
                        "spec_version": p["spec_version"],
                        "owner_id": p["contributor_user_id"],
                        "owner_handle": p["contributor_handle"],
                        "authorship_mode": p["authorship_mode"],
                        "agent_id": p["agent_id"] or None,
                        "agent_name": p["agent_name"],
                        "slot": p["slot"],
                        "proof_verified": True,
                        "precision_matched": True,
                        "all_cases_present": True,
                        "zero_threshold_valid": True,
                        "work_cost": p["cost"],
                        "metric_unit": "binary_add_sub_ops",
                        "plan_digest": ev["content_sha256"],
                    }
                )

            replay = replay_events(scoring_events)
            by_owner = {c["owner_id"]: c for c in replay.contributors}
            self.assertEqual(by_owner["1001"]["direct_human_points"], 100)
            self.assertEqual(by_owner["1001"]["agent_breakdown"], [])
            self.assertEqual(by_owner["4004"]["direct_human_points"], 0)
            self.assertEqual(by_owner["4004"]["ai_assisted_points"], 100)
            self.assertEqual(by_owner["4004"]["agent_points"], 0)
            self.assertEqual(by_owner["4004"]["agent_breakdown"], [])
            self.assertEqual(by_owner["2002"]["direct_human_points"], 0)
            self.assertEqual(by_owner["2002"]["agent_breakdown"][0]["agent_name"], "KESTREL")
            self.assertEqual(by_owner["2002"]["agent_breakdown"][0]["total_points"], 100)
            # Mixed owner @charlie-renamed (3003): 100 human + 100 Peregrine = 200 reconciled!
            ch = by_owner["3003"]
            self.assertEqual(ch["owner_handle"], "charlie-renamed")
            self.assertEqual(ch["total_points"], 200)
            self.assertEqual(ch["direct_human_points"], 100)
            self.assertEqual(sum(a["total_points"] for a in ch["agent_breakdown"]), 100)
            self.assertEqual(ch["agent_breakdown"][0]["agent_name"], "PEREGRINE")

            # Feed straight into build_dev_fixtures_snapshot() to verify full schema conformance!
            ledger_path = root / "dev_attr.jsonl"
            write_events_jsonl(ledger_path, scoring_events)
            snap = build_dev_fixtures_snapshot(dev_ledger_path=ledger_path)
            snap_by_owner = {c["owner_id"]: c for c in snap["contributors"]}
            self.assertEqual(snap_by_owner["3003"]["direct_human_points"], 100)
            self.assertEqual(snap_by_owner["3003"]["total_points"], 200)
            self.assertEqual(snap_by_owner["1001"]["aliases"], [])

    def test_combined_30_task_cap_across_human_and_agent_tasks(self) -> None:
        reg = IdentityRegistry(automation_enabled=True, bird_pool=("KESTREL",))
        now = datetime(2026, 12, 28, 17, 0, 0, tzinfo=timezone.utc)
        reg.register_human_contributor(5001, "mixed-owner", at=now)
        reg.resolve_or_assign(5001, "mixed-owner", at=now)  # slot 1 KESTREL

        # 15 direct human/AI-assisted tasks (slot=None) + 15 agent tasks (slot=1) == 30!
        for i in range(15):
            r_h = reg.reserve_task(5001, slot=None, task_id=f"human-task-{i}", device_id="laptop", now=now)
            self.assertTrue(r_h.created)
            self.assertEqual(r_h.lease.slot, 0)
            self.assertEqual(r_h.lease.agent_id, "")
            r_a = reg.reserve_task(5001, slot=1, task_id=f"agent-task-{i}", device_id="server", now=now)
            self.assertTrue(r_a.created)
            self.assertEqual(r_a.lease.slot, 1)

        self.assertEqual(len(reg.active_tasks_for_owner(5001, now=now)), MAX_ACTIVE_TASKS_PER_OWNER)
        # 31st task blocked regardless of whether it is human or agent!
        with self.assertRaises(QuotaExceededError):
            reg.reserve_task(5001, slot=None, task_id="overflow-human", device_id="laptop", now=now)
        with self.assertRaises(QuotaExceededError):
            reg.reserve_task(5001, slot=1, task_id="overflow-agent", device_id="server", now=now)

    def test_self_declared_identity_spoofing_rejected_in_pipeline_and_intake(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_spoof_") as td:
            pipe = AutonomousPipeline(root_dir=Path(td), simulation_mode=True)
            for key, bad_val in (
                ("owner_id", 9999),
                ("author_id", 9999),
                ("contributor_user_id", 9999),
                ("owner_handle", "mallory"),
            ):
                res = pipe.submit(
                    contributor_id="alice",
                    contributor_user_id=1001,
                    race_id="M03",
                    payload={"algo": "x", key: bad_val},
                    cost_claim=50,
                )
                self.assertFalse(res["accepted"])
                self.assertEqual(res["reason_code"], "self_declared_identity_conflict")

            # Also verify human mode rejects slot requests.
            slot_err = pipe.submit(
                contributor_id="alice",
                contributor_user_id=1001,
                race_id="M03",
                payload={"algo": "no_slot"},
                cost_claim=50,
                authorship_mode="human",
                request_new_slot=True,
            )
            self.assertFalse(slot_err["accepted"])
            self.assertEqual(slot_err["reason_code"], "slot_requires_agent_mode")

        # Also verify IntakeProcessor rejects contributor_user_id and human+slot conflict.
        intake = IntakeProcessor(
            intake_paused=False,
            race_gates={"M03": RaceGate(race_id="M03", spec_version=1, publication="approved", status="open")},
        )
        sub1 = intake.process_issue(
            issue_number=1,
            author_id=1001,
            handle="alice",
            revision_utc="2026-12-28T17:00:00Z",
            raw_body=json.dumps({"race_id": "M03", "spec_version": 1, "contributor_user_id": 9999, "plan": {"a": 1}}),
        )
        self.assertFalse(sub1.accepted_for_review)
        self.assertEqual(sub1.rejection_code, "forbidden_key")

        sub2 = intake.process_issue(
            issue_number=2,
            author_id=1001,
            handle="alice",
            revision_utc="2026-12-28T17:01:00Z",
            raw_body=json.dumps({"race_id": "M03", "spec_version": 1, "authorship_mode": "human", "request_new_slot": True, "plan": {"a": 1}}),
        )
        self.assertFalse(sub2.accepted_for_review)
        self.assertEqual(sub2.rejection_code, "slot_requires_agent_mode")

    def test_publish_batch_rejects_gm_citing_race_m01(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_prov_block_") as td:
            pipe = AutonomousPipeline(root_dir=Path(td), simulation_mode=True)
            s = pipe.submit(
                contributor_id="alice",
                contributor_user_id=1001,
                race_id="M01",
                payload={"algo": "gemv_attempt"},
                cost_claim=100,
                authorship_mode="human",
            )
            self.assertTrue(s["accepted"])
            j = pipe.claim_next_job("verifier-1")
            assert j is not None
            rec = _verify_and_record(pipe, j.job_id, "verifier-1", 100, "2026-12-28T17:00:00Z")
            self.assertTrue(rec["accepted"])
            with self.assertRaises(PipelineDisabledError) as ctx:
                pipe.publish_batch(enforce_provenance=True)
            self.assertIn("gm", str(ctx.exception))
            self.assertIn("excluded_pending_legal_review", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
