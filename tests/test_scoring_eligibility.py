# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Exhaustive P0 reward-integrity & centralised AwardEligibilityPolicy tests."""

from __future__ import annotations

from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.scoring import (
    ELIGIBILITY_MATRIX,
    POINTS_ASSIST,
    POINTS_CONFIRMED_BUG,
    POINTS_PROVED_STEP,
    POINTS_REPRODUCTION,
    evaluate_award_eligibility,
    replay_events,
)


def _race_ev(race_id: str = "M03", *, baseline_cost: int = 80, timing_only: bool = False) -> dict:
    return {
        "event_id": f"race-{race_id}",
        "type": "race_registered",
        "recorded_at": "2026-12-28T16:00:00Z",
        "race_id": race_id,
        "spec_version": 1,
        "work_unit": "binary_add_sub_ops",
        "baseline_cost": baseline_cost,
        "baseline_plan_digest": "0" * 64,
        "timing_only": timing_only,
        "require_backward": False,
        "expected_precision": "int",
    }


def _bundle(
    prefix: str,
    *,
    proof_verified: bool,
    work_cost: int = 48,
    race_id: str = "M03",
    assist_extra: dict | None = None,
    repro_extra: dict | None = None,
    bug_extra: dict | None = None,
    include_race: bool = True,
    plan_ts: str = "2026-12-28T16:05:00Z",
    authorship_mode: str = "human",
    agent_id: str | None = None,
    agent_name: str = "",
    slot: int = 0,
) -> list[dict]:
    evs: list[dict] = []
    if include_race:
        evs.append(_race_ev(race_id))
    evs.append(
        {
            "event_id": f"{prefix}-plan",
            "type": "plan_evaluated",
            "recorded_at": plan_ts,
            "entry_id": f"{prefix}-E1",
            "race_id": race_id,
            "spec_version": 1,
            "owner_id": 1001,
            "owner_handle": "alice",
            "agent_id": agent_id,
            "agent_name": agent_name,
            "slot": slot,
            "authorship_mode": authorship_mode,
            "proof_verified": proof_verified,
            "work_cost": work_cost,
            "metric_unit": "binary_add_sub_ops",
            "plan_digest": f"{prefix:0<64}"[:64].replace("-", "a"),
        }
    )
    assist_ev = {
        "event_id": f"{prefix}-assist",
        "type": "assist_recorded",
        "recorded_at": "2026-12-28T16:06:00Z",
        "entry_id": f"{prefix}-E1",
        "owner_id": 2002,
        "owner_handle": "bob",
        "reason": "Documented CSE grouping insight",
    }
    if assist_extra:
        assist_ev.update(assist_extra)
    evs.append(assist_ev)

    repro_ev = {
        "event_id": f"{prefix}-repro",
        "type": "independent_reproduction",
        "recorded_at": "2026-12-28T16:07:00Z",
        "entry_id": f"{prefix}-E1",
        "owner_id": 3003,
        "owner_handle": "charlie",
        "matching_hardware": True,
        "operator_id": "op-charlie",
    }
    if repro_extra:
        repro_ev.update(repro_extra)
    evs.append(repro_ev)

    if bug_extra is not None:
        bug_ev = {
            "event_id": f"{prefix}-bug",
            "type": "bug_confirmed",
            "recorded_at": "2026-12-28T16:08:00Z",
            "race_id": race_id,
            "entry_id": f"{prefix}-E1",
            "bug_id": f"BUG-{prefix}",
            "owner_id": 4004,
            "owner_handle": "diana",
            "reason": "Confirmed counterexample",
        }
        bug_ev.update(bug_extra)
        evs.append(bug_ev)
    return evs


class TestScoringEligibilityMatrix(unittest.TestCase):
    def test_declarative_matrix_contains_all_four_kinds(self) -> None:
        self.assertEqual(
            set(ELIGIBILITY_MATRIX.keys()),
            {"proved_step", "assist", "reproduction", "confirmed_bug"},
        )
        self.assertEqual(ELIGIBILITY_MATRIX["proved_step"].points, POINTS_PROVED_STEP)
        self.assertEqual(ELIGIBILITY_MATRIX["assist"].points, POINTS_ASSIST)
        self.assertEqual(ELIGIBILITY_MATRIX["reproduction"].points, POINTS_REPRODUCTION)
        self.assertEqual(ELIGIBILITY_MATRIX["confirmed_bug"].points, POINTS_CONFIRMED_BUG)
        # Assist only targets accepted_record; reproduction covers verified records/equal_work/timing_only.
        self.assertEqual(
            ELIGIBILITY_MATRIX["assist"].allowed_target_decisions,
            frozenset({"accepted_record"}),
        )
        self.assertEqual(
            ELIGIBILITY_MATRIX["reproduction"].allowed_target_decisions,
            frozenset({"accepted_record", "accepted_equal_work", "accepted_timing_only"}),
        )

    def test_valid_vs_failed_proof_blocks_all_associated_rewards(self) -> None:
        ok_res = replay_events(_bundle("ok", proof_verified=True))
        ok_pts = {c["owner_handle"]: c["total_points"] for c in ok_res.contributors}
        self.assertEqual(ok_pts, {"alice": 100, "bob": 25, "charlie": 10})
        self.assertEqual(ok_res.blocked_events, [])

        bad_res = replay_events(_bundle("bad", proof_verified=False, bug_extra={}))
        bad_pts = {c["owner_handle"]: c["total_points"] for c in bad_res.contributors}
        # Failed proof pays 0/0/0 to discoverer/assistant/reproducer; confirmed bug still earns 50!
        self.assertEqual(bad_pts, {"alice": 0, "bob": 0, "charlie": 0, "diana": 50})
        reasons = {b["event_id"]: b["reason"] for b in bad_res.blocked_events}
        self.assertEqual(reasons["bad-assist"], "ineligible_target_decision:rejected")
        self.assertEqual(reasons["bad-repro"], "ineligible_target_decision:rejected")

    def test_equal_work_and_timing_only_target_rules(self) -> None:
        # Equal work (cost 80 == baseline 80): proved_step=0, assist=0, repro=10.
        eq_res = replay_events(_bundle("eq", proof_verified=True, work_cost=80))
        eq_pts = {c["owner_handle"]: c["total_points"] for c in eq_res.contributors}
        self.assertEqual(eq_res.entries[0]["decision"], "accepted_equal_work")
        self.assertEqual(eq_pts, {"alice": 0, "bob": 0, "charlie": 10})
        reasons = {b["event_id"]: b["reason"] for b in eq_res.blocked_events}
        self.assertEqual(reasons["eq-assist"], "ineligible_target_decision:accepted_equal_work")

        # Timing-only race: proved_step=0, assist=0, repro=10.
        to_evs = [_race_ev("M01", timing_only=True)] + _bundle(
            "to", race_id="M01", proof_verified=True, work_cost=40, include_race=False
        )
        to_res = replay_events(to_evs)
        self.assertEqual(to_res.entries[0]["decision"], "accepted_timing_only")
        to_pts = {c["owner_handle"]: c["total_points"] for c in to_res.contributors}
        self.assertEqual(to_pts, {"alice": 0, "bob": 0, "charlie": 10})

    def test_disputed_withdrawn_and_superseded_targets(self) -> None:
        # Disputed (suspended): all 3 awards frozen (0 active pts).
        disp_evs = _bundle("disp", proof_verified=True) + [
            {
                "event_id": "ev-dispute",
                "type": "entry_disputed",
                "recorded_at": "2026-12-28T16:10:00Z",
                "correction_id": "CORR-D1",
                "race_id": "M03",
                "spec_version": 1,
                "entry_id": "disp-E1",
                "summary": "Under audit",
                "changed_assumption": "Pending check",
            }
        ]
        disp_res = replay_events(disp_evs)
        self.assertTrue(all(a["status"] == "frozen" for a in disp_res.awards))
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in disp_res.contributors},
                         {"alice": 0, "bob": 0, "charlie": 0})

        # Withdrawn proved entry: all 3 reversed (0 active pts).
        wd_evs = _bundle("wd", proof_verified=True, bug_extra={}) + [
            {
                "event_id": "ev-withdraw",
                "type": "entry_withdrawn",
                "recorded_at": "2026-12-28T16:11:00Z",
                "correction_id": "CORR-W1",
                "race_id": "M03",
                "spec_version": 1,
                "entry_id": "wd-E1",
                "summary": "Withdrawn after bug",
                "changed_assumption": "Overflow found",
            }
        ]
        wd_res = replay_events(wd_evs)
        by_kind = {a["kind"]: a["status"] for a in wd_res.awards}
        self.assertEqual(by_kind["proved_step"], "reversed")
        self.assertEqual(by_kind["assist"], "reversed")
        self.assertEqual(by_kind["reproduction"], "reversed")
        self.assertEqual(by_kind["confirmed_bug"], "active")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in wd_res.contributors},
                         {"alice": 0, "bob": 0, "charlie": 0, "diana": 50})

        # Withdrawn UNPROVED entry: emits NO reversed awards at all (blocked!).
        wd_unproved = _bundle("wdu", proof_verified=False) + [
            {
                "event_id": "ev-withdraw-u",
                "type": "entry_withdrawn",
                "recorded_at": "2026-12-28T16:11:00Z",
                "correction_id": "CORR-W2",
                "race_id": "M03",
                "spec_version": 1,
                "entry_id": "wdu-E1",
                "summary": "Withdrawn unproved",
                "changed_assumption": "Never proved",
            }
        ]
        wdu_res = replay_events(wd_unproved)
        self.assertEqual(wdu_res.awards, [])
        self.assertEqual(len(wdu_res.blocked_events), 2)

        # Superseded valid record: superseded_by populated, earned credit preserved!
        sup_evs = _bundle("s1", proof_verified=True, work_cost=60) + [
            {
                "event_id": "s2-plan",
                "type": "plan_evaluated",
                "recorded_at": "2026-12-28T16:20:00Z",
                "entry_id": "s2-E1",
                "race_id": "M03",
                "spec_version": 1,
                "owner_id": 5005,
                "owner_handle": "eve",
                "proof_verified": True,
                "work_cost": 48,
                "metric_unit": "binary_add_sub_ops",
                "plan_digest": "e" * 64,
            }
        ]
        sup_res = replay_events(sup_evs)
        by_eid = {e["id"]: e for e in sup_res.entries}
        self.assertEqual(by_eid["s1-E1"]["superseded_by"], "s2-E1")
        self.assertIsNone(by_eid["s2-E1"]["superseded_by"])
        sup_pts = {c["owner_handle"]: c["total_points"] for c in sup_res.contributors}
        self.assertEqual(sup_pts, {"alice": 100, "bob": 25, "charlie": 10, "eve": 100})

    def test_own_evidence_gates_and_formal_proof_repro(self) -> None:
        # Undocumented assist & empty reason blocked.
        r1 = replay_events(_bundle("a1", proof_verified=True, assist_extra={"documented": False}))
        r2 = replay_events(_bundle("a2", proof_verified=True, assist_extra={"reason": "   "}))
        self.assertEqual(dict((b["event_id"], b["reason"]) for b in r1.blocked_events)["a1-assist"], "undocumented_assist")
        self.assertEqual(dict((b["event_id"], b["reason"]) for b in r2.blocked_events)["a2-assist"], "missing_assist_evidence")

        # Unverified repro, failed repro checks, hw mismatch blocked.
        r3 = replay_events(_bundle("r3", proof_verified=True, repro_extra={"reproduction_verified": False}))
        r4 = replay_events(_bundle("r4", proof_verified=True, repro_extra={"checks_passed": False}))
        r5 = replay_events(_bundle("r5", proof_verified=True, repro_extra={"matching_hardware": False}))
        self.assertEqual(dict((b["event_id"], b["reason"]) for b in r3.blocked_events)["r3-repro"], "unverified_reproduction")
        self.assertEqual(dict((b["event_id"], b["reason"]) for b in r4.blocked_events)["r4-repro"], "reproduction_checks_failed")
        self.assertEqual(dict((b["event_id"], b["reason"]) for b in r5.blocked_events)["r5-repro"], "hardware_mismatch")

        # Formal proof replay reproduction on pending_gpu target EARNS 10 pts even without GPU hardware!
        r6 = replay_events(
            _bundle(
                "r6",
                proof_verified=True,
                repro_extra={
                    "matching_hardware": False,
                    "reproduction_kind": "formal_proof",
                    "proof_replayed": True,
                },
            )
        )
        self.assertEqual(r6.entries[0]["status"], "pending_gpu")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in r6.contributors}["charlie"], 10)

        # Unconfirmed bug earns 0 pts.
        r7 = replay_events(_bundle("b7", proof_verified=True, bug_extra={"confirmed": False}))
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in r7.contributors}["diana"], 0)
        self.assertEqual(dict((b["event_id"], b["reason"]) for b in r7.blocked_events)["b7-bug"], "unconfirmed_bug")

        # Direct helper sanity check for unknown kind.
        ok, st, reason = evaluate_award_eligibility("bogus", actor_owner_id="1")
        self.assertFalse(ok)
        self.assertIsNone(st)
        self.assertEqual(reason, "unknown_award_kind:bogus")

    def test_split_batch_and_equal_human_ai_agent_scoring_and_shuffle_invariance(self) -> None:
        events = [
            _race_ev("M03", baseline_cost=100),
            # Human, AI-assisted, and Agent steps in distinct owners earn identical 100 pts each.
            {
                "event_id": "h1", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:01:00Z",
                "entry_id": "H-1", "race_id": "M03", "spec_version": 1,
                "owner_id": 10, "owner_handle": "h-user", "authorship_mode": "human",
                "proof_verified": True, "work_cost": 90, "plan_digest": "1" * 64,
            },
            {
                "event_id": "ai1", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:02:00Z",
                "entry_id": "AI-1", "race_id": "M03", "spec_version": 1,
                "owner_id": 20, "owner_handle": "ai-user", "authorship_mode": "ai_assisted",
                "proof_verified": True, "work_cost": 80, "plan_digest": "2" * 64,
            },
            # Split batch for agent owner (80 -> 70 -> 60): ONE 100-pt award only!
            {
                "event_id": "ag1", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:03:00Z",
                "entry_id": "AG-1", "race_id": "M03", "spec_version": 1,
                "owner_id": 30, "owner_handle": "ag-user", "authorship_mode": "agent",
                "agent_id": "agt_30_s1", "agent_name": "KESTREL", "slot": 1,
                "search_batch_id": "batch-1", "proof_verified": True, "work_cost": 70, "plan_digest": "3" * 64,
            },
            {
                "event_id": "ag2", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:04:00Z",
                "entry_id": "AG-2", "race_id": "M03", "spec_version": 1,
                "owner_id": 30, "owner_handle": "ag-user", "authorship_mode": "agent",
                "agent_id": "agt_30_s1", "agent_name": "KESTREL", "slot": 1,
                "search_batch_id": "batch-1", "proof_verified": True, "work_cost": 60, "plan_digest": "4" * 64,
            },
            # Rejected plan in same batch never wins the batch award.
            {
                "event_id": "ag3", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:05:00Z",
                "entry_id": "AG-3", "race_id": "M03", "spec_version": 1,
                "owner_id": 30, "owner_handle": "ag-user", "authorship_mode": "agent",
                "agent_id": "agt_30_s1", "agent_name": "KESTREL", "slot": 1,
                "search_batch_id": "batch-1", "proof_verified": False, "work_cost": 10, "plan_digest": "5" * 64,
            },
        ]
        baseline = replay_events(events)
        pts = {c["owner_handle"]: c["total_points"] for c in baseline.contributors}
        self.assertEqual(pts, {"h-user": 100, "ai-user": 100, "ag-user": 100})
        self.assertEqual(baseline.incumbents[("M03", 1)]["entry_id"], "AG-2")

        # Deterministic replay invariance across 10 random shuffles.
        rng = random.Random(20261228)
        for _ in range(10):
            shuffled = list(events)
            rng.shuffle(shuffled)
            r = replay_events(shuffled)
            self.assertEqual(r.contributors, baseline.contributors)
            self.assertEqual(r.awards, baseline.awards)
            self.assertEqual(r.entries, baseline.entries)
            self.assertEqual(r.incumbents, baseline.incumbents)


if __name__ == "__main__":
    unittest.main()
