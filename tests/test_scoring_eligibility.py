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
    POINTS_LOWER_BOUND_STEP,
    POINTS_PROVED_STEP,
    POINTS_REPRODUCTION,
    ScoringError,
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
            "precision_matched": True,
            "all_cases_present": True,
            "zero_threshold_valid": True,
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
        "documented": True,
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
        "reproduction_verified": True,
        "checks_passed": True,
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
            "confirmed": True,
            "reason": "Confirmed counterexample",
        }
        bug_ev.update(bug_extra)
        evs.append(bug_ev)
    return evs


class TestScoringEligibilityMatrix(unittest.TestCase):
    def test_declarative_matrix_contains_all_four_kinds(self) -> None:
        self.assertEqual(
            set(ELIGIBILITY_MATRIX.keys()),
            {"proved_step", "lower_bound_step", "assist", "reproduction", "confirmed_bug"},
        )
        self.assertEqual(ELIGIBILITY_MATRIX["proved_step"].points, POINTS_PROVED_STEP)
        self.assertEqual(ELIGIBILITY_MATRIX["lower_bound_step"].points, POINTS_LOWER_BOUND_STEP)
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
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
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

        # Formal proof replay reproduction on formally verified (T0, no GPU) target EARNS 10 pts!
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
        self.assertEqual(r6.entries[0]["status"], "verified")
        self.assertEqual(r6.entries[0]["formal_status"], "verified")
        self.assertEqual(r6.entries[0]["performance_evidence"], "T0")
        self.assertEqual(r6.entries[0]["gpu_benchmarking"], "disabled_by_policy")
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
                "proof_verified": True, "precision_matched": True, "all_cases_present": True,
                "zero_threshold_valid": True, "work_cost": 90, "plan_digest": "1" * 64,
            },
            {
                "event_id": "ai1", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:02:00Z",
                "entry_id": "AI-1", "race_id": "M03", "spec_version": 1,
                "owner_id": 20, "owner_handle": "ai-user", "authorship_mode": "ai_assisted",
                "proof_verified": True, "precision_matched": True, "all_cases_present": True,
                "zero_threshold_valid": True, "work_cost": 80, "plan_digest": "2" * 64,
            },
            # Split batch for agent owner (80 -> 70 -> 60): ONE 100-pt award only!
            {
                "event_id": "ag1", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:03:00Z",
                "entry_id": "AG-1", "race_id": "M03", "spec_version": 1,
                "owner_id": 30, "owner_handle": "ag-user", "authorship_mode": "agent",
                "agent_id": "agt_30_s1", "agent_name": "KESTREL", "slot": 1,
                "search_batch_id": "batch-1", "proof_verified": True, "precision_matched": True,
                "all_cases_present": True, "zero_threshold_valid": True, "work_cost": 70, "plan_digest": "3" * 64,
            },
            {
                "event_id": "ag2", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:04:00Z",
                "entry_id": "AG-2", "race_id": "M03", "spec_version": 1,
                "owner_id": 30, "owner_handle": "ag-user", "authorship_mode": "agent",
                "agent_id": "agt_30_s1", "agent_name": "KESTREL", "slot": 1,
                "search_batch_id": "batch-1", "proof_verified": True, "precision_matched": True,
                "all_cases_present": True, "zero_threshold_valid": True, "work_cost": 60, "plan_digest": "4" * 64,
            },
            # Rejected plan in same batch never wins the batch award.
            {
                "event_id": "ag3", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:05:00Z",
                "entry_id": "AG-3", "race_id": "M03", "spec_version": 1,
                "owner_id": 30, "owner_handle": "ag-user", "authorship_mode": "agent",
                "agent_id": "agt_30_s1", "agent_name": "KESTREL", "slot": 1,
                "search_batch_id": "batch-1", "proof_verified": False, "precision_matched": True,
                "all_cases_present": True, "zero_threshold_valid": True, "work_cost": 10, "plan_digest": "5" * 64,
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

    def test_strict_boolean_evidence_rejects_all_non_bool_values(self) -> None:
        bad_values = (None, "false", "true", 1, 0, ["no"], {})

        # race_registered rejects null/non-bool timing_only / require_backward with ScoringError.
        for field_name in ("timing_only", "require_backward"):
            for bad in bad_values:
                ev = _race_ev("M03")
                ev[field_name] = bad
                with self.assertRaises(ScoringError, msg=f"{field_name}={bad!r}"):
                    replay_events([ev])

        # plan_evaluated rejects null/non-bool scientific/evidence fields (fail closed -> 0/0/0 pts).
        for field_name in (
            "proof_verified",
            "backward_verified",
            "precision_matched",
            "all_cases_present",
            "zero_threshold_valid",
            "had_prior_record",
            "is_fixture",
        ):
            for idx, bad in enumerate(bad_values):
                evs = _bundle(f"nb-{field_name}-{idx}", proof_verified=True)
                evs[1][field_name] = bad
                res = replay_events(evs)
                self.assertEqual(res.entries[0]["decision"], "rejected", f"{field_name}={bad!r}")
                self.assertEqual(sum(c["total_points"] for c in res.contributors), 0, f"{field_name}={bad!r}")

        # assist/repro/bug own evidence rejects null/non-bool values.
        for bad in bad_values:
            expected_prefix = "explicit_null_evidence" if bad is None else "non_boolean_evidence"
            r_doc = replay_events(_bundle("doc", proof_verified=True, assist_extra={"documented": bad}))
            self.assertEqual(dict((b["event_id"], b["reason"]) for b in r_doc.blocked_events)["doc-assist"],
                             f"{expected_prefix}:documented")

            r_hw = replay_events(_bundle("hw", proof_verified=True, repro_extra={"matching_hardware": bad}))
            self.assertEqual(dict((b["event_id"], b["reason"]) for b in r_hw.blocked_events)["hw-repro"],
                             f"{expected_prefix}:matching_hardware")

            r_rv = replay_events(_bundle("rv", proof_verified=True, repro_extra={"reproduction_verified": bad}))
            self.assertEqual(dict((b["event_id"], b["reason"]) for b in r_rv.blocked_events)["rv-repro"],
                             f"{expected_prefix}:reproduction_verified")

            r_cp = replay_events(_bundle("cp", proof_verified=True, repro_extra={"checks_passed": bad}))
            self.assertEqual(dict((b["event_id"], b["reason"]) for b in r_cp.blocked_events)["cp-repro"],
                             f"{expected_prefix}:checks_passed")

            r_pr = replay_events(_bundle("pr", proof_verified=True, repro_extra={"reproduction_kind": "formal_proof", "proof_replayed": bad}))
            self.assertEqual(dict((b["event_id"], b["reason"]) for b in r_pr.blocked_events)["pr-repro"],
                             f"{expected_prefix}:proof_replayed")

            r_cf = replay_events(_bundle("cf", proof_verified=True, bug_extra={"confirmed": bad}))
            self.assertEqual(dict((b["event_id"], b["reason"]) for b in r_cf.blocked_events)["cf-bug"],
                             f"{expected_prefix}:confirmed")

        # gpu_timing_recorded rejects null/non-bool checks_passed / omitted_slow_case / zero_threshold_valid.
        for field_name in ("checks_passed", "omitted_slow_case", "zero_threshold_valid"):
            for bad in bad_values:
                tev = {
                    "event_id": "t1", "type": "gpu_timing_recorded", "timing_id": "TIM-1",
                    "entry_id": "ok-E1", "race_id": "M03", "spec_version": 1,
                    "device": "H100", "precision": "int", "workload_summary": "w",
                    "operator_id": "op-a", "checks_passed": True, "zero_threshold_valid": True,
                    "median_ratio": 1.5, "recorded_at": "2026-12-28T16:10:00Z",
                }
                tev[field_name] = bad
                res = replay_events(_bundle("ok", proof_verified=True) + [tev])
                self.assertFalse(res.gpu_timings[0]["checks_passed"], f"timing {field_name}={bad!r}")
                self.assertIsNone(res.gpu_timings[0]["median_ratio"])

    def test_multi_hop_withdrawn_descendants_suspended_and_frozen(self) -> None:
        events = [
            _race_ev("M03", baseline_cost=100),
            # Valid root incumbent E0 (cost 80).
            {
                "event_id": "p0", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:01:00Z",
                "entry_id": "E0", "race_id": "M03", "spec_version": 1,
                "owner_id": 10, "owner_handle": "valid_root", "proof_verified": True,
                "precision_matched": True, "all_cases_present": True, "zero_threshold_valid": True,
                "work_cost": 80, "plan_digest": "0" * 64,
            },
            # Chain: E1 (withdrawn, 70) -> E2 (child, 60) -> E3 (grandchild, 50, batched).
            {
                "event_id": "p1", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:02:00Z",
                "entry_id": "E1", "race_id": "M03", "spec_version": 1,
                "owner_id": 11, "owner_handle": "bad_parent", "proof_verified": True,
                "precision_matched": True, "all_cases_present": True, "zero_threshold_valid": True,
                "work_cost": 70, "plan_digest": "1" * 64,
            },
            {
                "event_id": "p2", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:03:00Z",
                "entry_id": "E2", "parent_id": "E1", "race_id": "M03", "spec_version": 1,
                "owner_id": 12, "owner_handle": "child", "proof_verified": True,
                "precision_matched": True, "all_cases_present": True, "zero_threshold_valid": True,
                "work_cost": 60, "plan_digest": "2" * 64,
            },
            {
                "event_id": "a2", "type": "assist_recorded", "recorded_at": "2026-12-28T16:03:10Z",
                "entry_id": "E2", "owner_id": 22, "owner_handle": "child_helper",
                "documented": True, "reason": "assist E2",
            },
            {
                "event_id": "r2", "type": "independent_reproduction", "recorded_at": "2026-12-28T16:03:20Z",
                "entry_id": "E2", "owner_id": 32, "owner_handle": "child_repro",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
            },
            {
                "event_id": "p3", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:04:00Z",
                "entry_id": "E3", "parent_id": "E2", "race_id": "M03", "spec_version": 1,
                "owner_id": 13, "owner_handle": "grandchild", "search_batch_id": "b-gc",
                "proof_verified": True, "precision_matched": True, "all_cases_present": True,
                "zero_threshold_valid": True, "work_cost": 50, "plan_digest": "3" * 64,
            },
            {
                "event_id": "a3", "type": "assist_recorded", "recorded_at": "2026-12-28T16:04:10Z",
                "entry_id": "E3", "owner_id": 23, "owner_handle": "gc_helper",
                "documented": True, "reason": "assist E3",
            },
            {
                "event_id": "r3", "type": "independent_reproduction", "recorded_at": "2026-12-28T16:04:20Z",
                "entry_id": "E3", "owner_id": 33, "owner_handle": "gc_repro",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
            },
            {
                "event_id": "w1", "type": "entry_withdrawn", "recorded_at": "2026-12-28T16:05:00Z",
                "correction_id": "C-W1", "race_id": "M03", "spec_version": 1, "entry_id": "E1",
                "summary": "withdrawn root", "changed_assumption": "bug",
            },
            # Unrelated reinstatement without parent_recheck_cleared=True MUST NOT unfreeze E2!
            {
                "event_id": "ri-unrel", "type": "entry_reinstated", "recorded_at": "2026-12-28T16:06:00Z",
                "correction_id": "C-RI", "race_id": "M03", "spec_version": 1, "entry_id": "E2",
                "summary": "typo closed", "changed_assumption": "none",
            },
        ]
        res = replay_events(events)
        by_id = {e["id"]: e for e in res.entries}
        self.assertEqual(res.incumbents[("M03", 1)]["entry_id"], "E0")
        self.assertIsNone(by_id["E0"]["superseded_by"])
        for dep in ("E2", "E3"):
            self.assertEqual(by_id[dep]["status"], "suspended")
            self.assertIn("parent_withdrawn_recheck", by_id[dep]["pending_checks"])
            dep_awards = [a for a in res.awards if a["entry_id"] == dep]
            self.assertEqual(len(dep_awards), 3)  # 100 + 25 + 10
            self.assertTrue(all(a["status"] == "frozen" for a in dep_awards))
            self.assertEqual(sum(a["points"] for a in dep_awards if a["status"] == "active"), 0)
        pts = {c["owner_handle"]: c["total_points"] for c in res.contributors}
        self.assertEqual(pts["valid_root"], 100)
        self.assertEqual(pts["child"], 0)
        self.assertEqual(pts["child_helper"], 0)
        self.assertEqual(pts["child_repro"], 0)
        self.assertEqual(pts["grandchild"], 0)
        self.assertEqual(pts["gc_helper"], 0)
        self.assertEqual(pts["gc_repro"], 0)

    def test_disputed_equal_work_and_timing_only_freeze_repro_awards(self) -> None:
        events = [
            _race_ev("M03", baseline_cost=100, timing_only=False),
            _race_ev("M01", baseline_cost=100, timing_only=True),
            # Equal-work (cost 100 == baseline 100).
            {
                "event_id": "p-eq", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:01:00Z",
                "entry_id": "EQ", "race_id": "M03", "spec_version": 1,
                "owner_id": 1, "owner_handle": "alice", "proof_verified": True,
                "precision_matched": True, "all_cases_present": True, "zero_threshold_valid": True,
                "work_cost": 100, "plan_digest": "1" * 64,
            },
            # Higher-cost timing-only (cost 120 > baseline 100).
            {
                "event_id": "p-hi", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:01:05Z",
                "entry_id": "HI", "race_id": "M03", "spec_version": 1,
                "owner_id": 1, "owner_handle": "alice", "proof_verified": True,
                "precision_matched": True, "all_cases_present": True, "zero_threshold_valid": True,
                "work_cost": 120, "plan_digest": "2" * 64,
            },
            # Timing-only race (M01).
            {
                "event_id": "p-to", "type": "plan_evaluated", "recorded_at": "2026-12-28T16:01:10Z",
                "entry_id": "TO", "race_id": "M01", "spec_version": 1,
                "owner_id": 1, "owner_handle": "alice", "proof_verified": True,
                "precision_matched": True, "all_cases_present": True, "zero_threshold_valid": True,
                "work_cost": 50, "plan_digest": "3" * 64,
            },
            # Reproductions on all 3 entries.
            {
                "event_id": "r-eq", "type": "independent_reproduction", "recorded_at": "2026-12-28T16:02:00Z",
                "entry_id": "EQ", "owner_id": 3, "owner_handle": "charlie",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
            },
            {
                "event_id": "r-hi", "type": "independent_reproduction", "recorded_at": "2026-12-28T16:02:05Z",
                "entry_id": "HI", "owner_id": 3, "owner_handle": "charlie",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
            },
            {
                "event_id": "r-to", "type": "independent_reproduction", "recorded_at": "2026-12-28T16:02:10Z",
                "entry_id": "TO", "owner_id": 3, "owner_handle": "charlie",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
            },
            # Dispute all 3.
            {
                "event_id": "d-eq", "type": "entry_disputed", "recorded_at": "2026-12-28T16:03:00Z",
                "correction_id": "D1", "race_id": "M03", "spec_version": 1, "entry_id": "EQ",
                "summary": "dispute eq", "changed_assumption": "q",
            },
            {
                "event_id": "d-hi", "type": "entry_disputed", "recorded_at": "2026-12-28T16:03:05Z",
                "correction_id": "D2", "race_id": "M03", "spec_version": 1, "entry_id": "HI",
                "summary": "dispute hi", "changed_assumption": "q",
            },
            {
                "event_id": "d-to", "type": "entry_disputed", "recorded_at": "2026-12-28T16:03:10Z",
                "correction_id": "D3", "race_id": "M01", "spec_version": 1, "entry_id": "TO",
                "summary": "dispute to", "changed_assumption": "q",
            },
        ]
        res = replay_events(events)
        by_id = {e["id"]: e for e in res.entries}
        self.assertEqual(by_id["EQ"]["decision"], "accepted_equal_work")
        self.assertEqual(by_id["HI"]["decision"], "accepted_timing_only")
        self.assertEqual(by_id["TO"]["decision"], "accepted_timing_only")
        for eid in ("EQ", "HI", "TO"):
            self.assertEqual(by_id[eid]["status"], "suspended")
        self.assertEqual(len(res.awards), 3)
        self.assertTrue(all(a["status"] == "frozen" for a in res.awards))
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res.contributors}["charlie"], 0)


if __name__ == "__main__":
    unittest.main()
