# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for disjoint human / ai_assisted / agent point attribution and slot-1 assignment."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.identity import BIRD_NAMES
from tools.publish_verified_receipt import _resolve_agent_slot_for_receipt
from tools.scoring import (
    EVENT_SCHEMA_VERSION,
    POINTS_ASSIST,
    POINTS_CONFIRMED_BUG,
    POINTS_PROVED_STEP,
    POINTS_REPRODUCTION,
    ScoringError,
    assert_replay_invariants,
    replay_events,
)


def _race_event(race_id: str = "O02", spec_version: int = 1, baseline: int = 100) -> dict:
    return {
        "schema_version": EVENT_SCHEMA_VERSION,
        "event_id": f"evt-race-{race_id}-v{spec_version}",
        "type": "race_registered",
        "race_id": race_id,
        "spec_version": spec_version,
        "work_unit": "ops",
        "baseline_cost": baseline,
        "baseline_plan_digest": "0" * 64,
        "require_backward": False,
        "recorded_at": "2026-12-28T00:00:00Z",
    }


def _plan_event(
    event_id: str,
    entry_id: str,
    *,
    owner_id: str,
    owner_handle: str,
    work_cost: int,
    authorship_mode: str,
    agent_id: str = "",
    agent_name: str = "",
    slot: int = 1,
    recorded_at: str = "2026-12-29T00:00:00Z",
) -> dict:
    return {
        "schema_version": EVENT_SCHEMA_VERSION,
        "event_id": event_id,
        "type": "plan_evaluated",
        "entry_id": entry_id,
        "race_id": "O02",
        "spec_version": 1,
        "parent_id": None,
        "owner_id": owner_id,
        "owner_handle": owner_handle,
        "agent_id": agent_id,
        "agent_name": agent_name,
        "slot": slot,
        "authorship_mode": authorship_mode,
        "work_cost": work_cost,
        "plan_digest": f"{abs(hash(entry_id)):064x}"[:64],
        "proof_verified": True,
        "backward_verified": False,
        "precision_matched": True,
        "all_cases_present": True,
        "zero_threshold_valid": True,
        "recorded_at": recorded_at,
    }


class TestBotAttributionScoring(unittest.TestCase):
    def test_live_origin_competition_data_fixture_has_zero_direct_human_points(self) -> None:
        proc = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "show", "origin/competition-data:events/ledger.jsonl"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            self.skipTest("origin/competition-data ledger not available locally")

        events = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
        res = replay_events(events, mode="production")
        assert_replay_invariants(res)

        total_human = sum(c["direct_human_points"] for c in res.contributors)
        total_ai_assisted = sum(c["ai_assisted_points"] for c in res.contributors)
        total_agent = sum(c["agent_points"] for c in res.contributors)
        grand_total = sum(c["total_points"] for c in res.contributors)

        self.assertEqual(total_human, 0)
        self.assertGreater(total_ai_assisted, 0)
        self.assertGreater(total_agent, 0)
        self.assertEqual(total_human + total_ai_assisted + total_agent, grand_total)

        for aw in res.awards:
            self.assertIn(aw["authorship_mode"], ("human", "ai_assisted", "agent"))

        for c in res.contributors:
            self.assertEqual(c["direct_human_points"], 0)
            self.assertEqual(
                sum(a["total_points"] for a in c["agent_breakdown"]),
                c["agent_points"],
            )
            self.assertEqual(
                c["direct_human_points"] + c["ai_assisted_points"] + c["agent_points"],
                c["total_points"],
            )
            if c["agent_points"] > 0:
                legacy_rows = [
                    a for a in c["agent_breakdown"] if a["agent_id"] == f"agent-{c['owner_id']}-slot-1"
                ]
                self.assertEqual(len(legacy_rows), 1)
                self.assertEqual(legacy_rows[0]["agent_name"], "Autonomous Agent")
                self.assertEqual(legacy_rows[0]["slot"], 1)

    def test_mixed_human_ai_assisted_and_agent_buckets_are_strictly_disjoint(self) -> None:
        events = [
            _race_event(baseline=100),
            # Owner 1001 earns 1 human + 1 ai_assisted + 1 legacy empty-agent_id agent step.
            _plan_event(
                "e1", "E1", owner_id="1001", owner_handle="mixed_dev",
                work_cost=90, authorship_mode="human", recorded_at="2026-12-29T00:01:00Z",
            ),
            _plan_event(
                "e2", "E2", owner_id="1001", owner_handle="mixed_dev",
                work_cost=80, authorship_mode="ai_assisted", recorded_at="2026-12-29T00:02:00Z",
            ),
            _plan_event(
                "e3", "E3", owner_id="1001", owner_handle="mixed_dev",
                work_cost=70, authorship_mode="agent", recorded_at="2026-12-29T00:03:00Z",
            ),
            # Owner 2002 has an explicit slot-1 bird alias AND a legacy empty-agent_id agent step -> merges into slot 1.
            _plan_event(
                "e4", "E4", owner_id="2002", owner_handle="bot_owner",
                work_cost=60, authorship_mode="agent", agent_id="agt_2002_s1", agent_name="KESTREL", slot=1,
                recorded_at="2026-12-29T00:04:00Z",
            ),
            _plan_event(
                "e5", "E5", owner_id="2002", owner_handle="bot_owner",
                work_cost=50, authorship_mode="agent", agent_id="", agent_name="", slot=1,
                recorded_at="2026-12-29T00:05:00Z",
            ),
            {
                "schema_version": EVENT_SCHEMA_VERSION,
                "event_id": "e-assist",
                "type": "assist_recorded",
                "entry_id": "E1",
                "owner_id": "3003",
                "owner_handle": "helper",
                "authorship_mode": "ai_assisted",
                "documented": True,
                "reason": "idea",
                "recorded_at": "2026-12-29T00:06:00Z",
            },
            {
                "schema_version": EVENT_SCHEMA_VERSION,
                "event_id": "e-repro",
                "type": "independent_reproduction",
                "entry_id": "E1",
                "owner_id": "3003",
                "owner_handle": "helper",
                "authorship_mode": "agent",
                "agent_id": "agt_3003_s1",
                "agent_name": "ROBIN",
                "slot": 1,
                "reproduction_verified": True,
                "checks_passed": True,
                "matching_hardware": True,
                "operator_id": "op-helper",
                "reason": "independent replay",
                "recorded_at": "2026-12-29T00:07:00Z",
            },
            {
                "schema_version": EVENT_SCHEMA_VERSION,
                "event_id": "e-bug",
                "type": "bug_confirmed",
                "bug_id": "BUG-1",
                "race_id": "O02",
                "owner_id": "3003",
                "owner_handle": "helper",
                "authorship_mode": "human",
                "confirmed": True,
                "reason": "soundness check",
                "recorded_at": "2026-12-29T00:08:00Z",
            },
        ]
        res = replay_events(events, mode="development")
        assert_replay_invariants(res)
        by_owner = {c["owner_id"]: c for c in res.contributors}

        c1 = by_owner["1001"]
        self.assertEqual(c1["direct_human_points"], POINTS_PROVED_STEP)
        self.assertEqual(c1["ai_assisted_points"], POINTS_PROVED_STEP)
        self.assertEqual(c1["agent_points"], POINTS_PROVED_STEP)
        self.assertEqual(c1["total_points"], 3 * POINTS_PROVED_STEP)
        self.assertEqual(len(c1["agent_breakdown"]), 1)
        self.assertEqual(c1["agent_breakdown"][0]["agent_id"], "agent-1001-slot-1")
        self.assertEqual(c1["agent_breakdown"][0]["agent_name"], "Autonomous Agent")

        c2 = by_owner["2002"]
        self.assertEqual(c2["direct_human_points"], 0)
        self.assertEqual(c2["ai_assisted_points"], 0)
        self.assertEqual(c2["agent_points"], 2 * POINTS_PROVED_STEP)
        self.assertEqual(len(c2["agent_breakdown"]), 1)
        self.assertEqual(c2["agent_breakdown"][0]["agent_id"], "agt_2002_s1")
        self.assertEqual(c2["agent_breakdown"][0]["agent_name"], "KESTREL")
        self.assertEqual(c2["agent_breakdown"][0]["total_points"], 2 * POINTS_PROVED_STEP)

        c3 = by_owner["3003"]
        self.assertEqual(c3["direct_human_points"], POINTS_CONFIRMED_BUG)
        self.assertEqual(c3["ai_assisted_points"], POINTS_ASSIST)
        self.assertEqual(c3["agent_points"], POINTS_REPRODUCTION)

        # Invariant rejects tampered bucket sums.
        c1["ai_assisted_points"] += 1
        with self.assertRaises(ScoringError):
            assert_replay_invariants(res)

    def test_publish_verified_receipt_assigns_and_reuses_slot1_only_for_agent(self) -> None:
        self.assertEqual(
            _resolve_agent_slot_for_receipt(
                [], owner_id="1001", owner_handle="alice", authorship_mode="human", ts="2026-12-29T00:00:00Z"
            ),
            ("", ""),
        )
        self.assertEqual(
            _resolve_agent_slot_for_receipt(
                [], owner_id="1001", owner_handle="alice", authorship_mode="ai_assisted", ts="2026-12-29T00:00:00Z"
            ),
            ("", ""),
        )
        aid1, aname1 = _resolve_agent_slot_for_receipt(
            [], owner_id="1001", owner_handle="alice", authorship_mode="agent", ts="2026-12-29T00:00:00Z"
        )
        self.assertTrue(aid1)
        self.assertIn(aname1, BIRD_NAMES)

        existing = [
            {"owner_id": "1001", "slot": 1, "agent_id": aid1, "agent_name": aname1},
        ]
        # Same owner reuses exact slot-1 alias.
        self.assertEqual(
            _resolve_agent_slot_for_receipt(
                existing, owner_id="1001", owner_handle="alice_renamed", authorship_mode="agent", ts="2026-12-29T01:00:00Z"
            ),
            (aid1, aname1),
        )
        # Different owner gets a distinct bird name (no collision).
        aid2, aname2 = _resolve_agent_slot_for_receipt(
            existing, owner_id="2002", owner_handle="bob", authorship_mode="agent", ts="2026-12-29T01:00:00Z"
        )
        self.assertNotEqual(aid2, aid1)
        self.assertNotEqual(aname2, aname1)
        self.assertIn(aname2, BIRD_NAMES)


if __name__ == "__main__":
    unittest.main()
