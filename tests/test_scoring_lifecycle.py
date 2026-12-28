# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive Wave 1A tests: strict null/type validation & lifecycle A-P, S, T."""

from __future__ import annotations

import json
from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.intake import IntakeValidationError, parse_strict_json
from tools.scoring import (
    ScoringError,
    assert_replay_invariants,
    replay_events,
)


def _race(race_id: str = "M03", *, baseline_cost: int = 100, timing_only: bool = False) -> dict:
    return {
        "schema_version": "rtz-event-v1",
        "event_id": f"race-{race_id}",
        "type": "race_registered",
        "recorded_at": "2026-12-28T09:00:00Z",
        "race_id": race_id,
        "spec_version": 1,
        "work_unit": "binary_add_sub_ops",
        "baseline_cost": baseline_cost,
        "baseline_plan_digest": "0" * 64,
        "timing_only": timing_only,
        "require_backward": False,
        "expected_precision": "int",
    }


def _valid_plan(
    eid: str,
    owner_id: int,
    handle: str,
    cost: int,
    ts: str,
    *,
    parent_id: str | None = None,
    race_id: str = "M03",
    mode: str = "human",
    agent_id: str | None = None,
    agent_name: str = "",
    slot: int = 0,
    proof_verified: bool = True,
) -> dict:
    return {
        "schema_version": "rtz-event-v1",
        "event_id": f"ev-{eid}",
        "type": "plan_evaluated",
        "recorded_at": ts,
        "entry_id": eid,
        "parent_id": parent_id,
        "race_id": race_id,
        "spec_version": 1,
        "owner_id": owner_id,
        "owner_handle": handle,
        "authorship_mode": mode,
        "agent_id": agent_id,
        "agent_name": agent_name,
        "slot": slot,
        "proof_verified": proof_verified,
        "precision_matched": True,
        "all_cases_present": True,
        "zero_threshold_valid": True,
        "work_cost": cost,
        "metric_unit": "binary_add_sub_ops",
        "plan_digest": (eid.encode().hex() + "a" * 64)[:64],
    }


class TestStrictNullAndTypeValidation(unittest.TestCase):
    def test_explicit_null_and_absent_affirmative_fields_rejected(self) -> None:
        required_plan = (
            "proof_verified",
            "precision_matched",
            "all_cases_present",
            "zero_threshold_valid",
        )
        for fld in required_plan:
            # Explicit null rejected.
            p_null = _valid_plan("E-NULL", 1, "alice", 50, "2026-12-28T10:00:00Z")
            p_null[fld] = None
            res_null = replay_events([
                _race(),
                p_null,
                {
                    "event_id": "a-null", "type": "assist_recorded", "recorded_at": "2026-12-28T10:01:00Z",
                    "entry_id": "E-NULL", "owner_id": 2, "owner_handle": "bob", "documented": True, "reason": "help",
                },
                {
                    "event_id": "r-null", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:02:00Z",
                    "entry_id": "E-NULL", "owner_id": 3, "owner_handle": "charlie",
                    "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
                },
            ])
            assert_replay_invariants(res_null)
            self.assertEqual(res_null.entries[0]["decision"], "rejected", f"{fld}=None")
            self.assertEqual(res_null.entries[0]["change_note"], f"explicit_null_evidence:{fld}")
            self.assertEqual(sum(c["total_points"] for c in res_null.contributors), 0)

            # Absent key rejected.
            p_abs = _valid_plan("E-ABS", 1, "alice", 50, "2026-12-28T10:00:00Z")
            del p_abs[fld]
            res_abs = replay_events([_race(), p_abs])
            assert_replay_invariants(res_abs)
            self.assertEqual(res_abs.entries[0]["decision"], "rejected", f"{fld} absent")
            self.assertEqual(res_abs.entries[0]["change_note"], f"missing_affirmative_evidence:{fld}")
            self.assertEqual(sum(c["total_points"] for c in res_abs.contributors), 0)

        # Absent documented / reproduction_verified / checks_passed / confirmed rejected.
        ok_plan = _valid_plan("E-OK", 1, "alice", 50, "2026-12-28T10:00:00Z")
        res = replay_events([
            _race(),
            ok_plan,
            {
                "event_id": "a-miss", "type": "assist_recorded", "recorded_at": "2026-12-28T10:01:00Z",
                "entry_id": "E-OK", "owner_id": 2, "owner_handle": "bob", "reason": "help",
            },
            {
                "event_id": "r-miss-rv", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:02:00Z",
                "entry_id": "E-OK", "owner_id": 3, "owner_handle": "charlie", "checks_passed": True, "matching_hardware": True,
            },
            {
                "event_id": "r-miss-cp", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:02:05Z",
                "entry_id": "E-OK", "owner_id": 4, "owner_handle": "diana", "reproduction_verified": True, "matching_hardware": True,
            },
            {
                "event_id": "b-miss", "type": "bug_confirmed", "recorded_at": "2026-12-28T10:03:00Z",
                "race_id": "M03", "bug_id": "B-1", "owner_id": 5, "owner_handle": "eve", "reason": "bug",
            },
        ])
        assert_replay_invariants(res)
        blocked = {b["event_id"]: b["reason"] for b in res.blocked_events}
        self.assertEqual(blocked["a-miss"], "missing_affirmative_evidence:documented")
        self.assertEqual(blocked["r-miss-rv"], "missing_affirmative_evidence:reproduction_verified")
        self.assertEqual(blocked["r-miss-cp"], "missing_affirmative_evidence:checks_passed")
        self.assertEqual(blocked["b-miss"], "missing_affirmative_evidence:confirmed")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res.contributors}, {"alice": 100, "bob": 0, "charlie": 0, "diana": 0, "eve": 0})

    def test_nan_infinity_bool_as_int_negative_dup_keys_schema_version_enum(self) -> None:
        # Unsupported schema_version rejected.
        bad_sv = _race()
        bad_sv["schema_version"] = "rtz-event-v999"
        with self.assertRaises(ScoringError):
            replay_events([bad_sv])

        # Bool-as-int spec_version and negative baseline_cost rejected.
        bad_spec_v = _race()
        bad_spec_v["spec_version"] = True
        with self.assertRaises(ScoringError):
            replay_events([bad_spec_v])
        bad_base = _race()
        bad_base["baseline_cost"] = -10
        with self.assertRaises(ScoringError):
            replay_events([bad_base])

        # Unknown authorship_mode rejected.
        bad_enum = _valid_plan("E-ENUM", 1, "alice", 50, "2026-12-28T10:00:00Z", mode="oracle")
        with self.assertRaises(ScoringError):
            replay_events([_race(), bad_enum])

        # Bool-as-int and negative work_cost rejected fail-closed.
        for bad_cost in (True, -5, 12.5, float("nan"), float("inf")):
            p = _valid_plan("E-COST", 1, "alice", 50, "2026-12-28T10:00:00Z")
            p["work_cost"] = bad_cost
            r = replay_events([_race(), p])
            assert_replay_invariants(r)
            self.assertEqual(r.entries[0]["decision"], "rejected")

        # NaN / Infinity / negative numeric timing fields fail checks cleanly.
        for bad_ratio in (float("nan"), float("inf"), float("-inf"), -1.2, True):
            r = replay_events([
                _race(),
                _valid_plan("E-OK", 1, "alice", 50, "2026-12-28T10:00:00Z"),
                {
                    "event_id": "t-bad", "type": "gpu_timing_recorded", "timing_id": "TIM-BAD",
                    "entry_id": "E-OK", "race_id": "M03", "spec_version": 1,
                    "device": "H100", "precision": "int", "workload_summary": "w",
                    "operator_id": "op-a", "checks_passed": True, "zero_threshold_valid": True,
                    "median_ratio": bad_ratio, "recorded_at": "2026-12-28T10:05:00Z",
                },
            ])
            assert_replay_invariants(r)
            self.assertFalse(r.gpu_timings[0]["checks_passed"])
            self.assertIsNone(r.gpu_timings[0]["median_ratio"])

        # Duplicate JSON keys & NaN rejected by strict intake parser.
        for raw in ('{"a": 1, "a": 2}', '{"x": NaN}', '{"x": Infinity}'):
            with self.assertRaises(IntakeValidationError):
                parse_strict_json(raw)


class TestFullLifecycleAToT(unittest.TestCase):
    def test_lifecycle_a_through_t_with_revalidation_and_restart_determinism(self) -> None:
        events: list[dict] = [
            _race("M03", baseline_cost=100, timing_only=False),
            _race("M01", baseline_cost=100, timing_only=True),
            # A. Direct human valid strict record (100 -> 80) -> @alice (1001)
            _valid_plan("E-A", 1001, "alice", 80, "2026-12-28T10:01:00Z", mode="human"),
            # B. AI-assisted valid strict record (80 -> 70) -> @diana (4004)
            _valid_plan("E-B", 4004, "diana", 70, "2026-12-28T10:02:00Z", parent_id="E-A", mode="ai_assisted"),
            # C. Agent valid strict record (70 -> 60) -> Kestrel · @bob (2002)
            _valid_plan(
                "E-C", 2002, "bob", 60, "2026-12-28T10:03:00Z",
                parent_id="E-B", mode="agent", agent_id="agt_2002_s1", agent_name="KESTREL", slot=1,
            ),
            # D. Invalid discovery -> 0 pts (+ blocked assist/repro)
            _valid_plan("E-D", 5005, "eve", 10, "2026-12-28T10:04:00Z", proof_verified=False),
            {
                "event_id": "a-bad", "type": "assist_recorded", "recorded_at": "2026-12-28T10:04:10Z",
                "entry_id": "E-D", "owner_id": 6006, "owner_handle": "frank", "documented": True, "reason": "bad",
            },
            # E/F. Equal-work (60) + timing-only race M01 -> 0 record pts, 10 repro pts each allowed
            _valid_plan("E-EQ", 5005, "eve", 60, "2026-12-28T10:05:00Z", parent_id="E-C"),
            _valid_plan("E-TO", 5005, "eve", 50, "2026-12-28T10:05:30Z", race_id="M01"),
            # G. Valid assist on E-C (25 pts to @alice) + duplicate rejected
            {
                "event_id": "a-ok", "type": "assist_recorded", "recorded_at": "2026-12-28T10:06:00Z",
                "entry_id": "E-C", "owner_id": 1001, "owner_handle": "alice", "documented": True, "reason": "CSE hint",
            },
            {
                "event_id": "a-dup", "type": "assist_recorded", "recorded_at": "2026-12-28T10:06:05Z",
                "entry_id": "E-C", "owner_id": 1001, "owner_handle": "alice", "documented": True, "reason": "dup",
            },
            # H. Independent reproduction on E-C (10 pts to @charlie) + duplicate rejected
            {
                "event_id": "r-ok", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:07:00Z",
                "entry_id": "E-C", "owner_id": 3003, "owner_handle": "charlie",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True, "operator_id": "op-c",
            },
            {
                "event_id": "r-dup", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:07:05Z",
                "entry_id": "E-C", "owner_id": 3003, "owner_handle": "charlie",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True, "operator_id": "op-c",
            },
            # Branching multi-generation chain: E-C (60) -> E-CHILD1 (50) -> E-GRAND (40); E-C -> E-CHILD2 (55)
            _valid_plan("E-CHILD1", 6006, "frank", 50, "2026-12-28T10:08:00Z", parent_id="E-C"),
            _valid_plan("E-GRAND", 7007, "grace", 40, "2026-12-28T10:09:00Z", parent_id="E-CHILD1"),
            _valid_plan("E-CHILD2", 8008, "heidi", 55, "2026-12-28T10:09:30Z", parent_id="E-C"),
            # Rename @alice -> @alice-new preserves immutable numeric owner_id 1001!
            {
                "event_id": "log-rename", "type": "log_recorded", "recorded_at": "2026-12-28T10:10:00Z",
                "log_id": "LOG-1", "log_type": "note", "race_id": "M03", "spec_version": 1,
                "owner_id": 1001, "owner_handle": "alice-new", "message": "Renamed handle",
            },
            # I. Dispute freezes E-CHILD1
            {
                "event_id": "d-c1", "type": "entry_disputed", "recorded_at": "2026-12-28T10:11:00Z",
                "correction_id": "CORR-D1", "race_id": "M03", "spec_version": 1, "entry_id": "E-CHILD1",
                "summary": "audit", "changed_assumption": "pending",
            },
        ]
        res_disputed = replay_events(events)
        assert_replay_invariants(res_disputed)
        self.assertEqual({c["owner_id"]: c["total_points"] for c in res_disputed.contributors}["6006"], 0)
        self.assertEqual({c["owner_id"]: c["owner_handle"] for c in res_disputed.contributors}["1001"], "alice-new")
        self.assertEqual({c["owner_id"]: c["total_points"] for c in res_disputed.contributors}["1001"], 125)

        # J/K/L. Withdraw E-C: reverses E-C (+ assist + repro), suspends ALL branching descendants (E-CHILD1, E-GRAND, E-CHILD2),
        #        and GPU timing event CANNOT clear suspension!
        events.extend([
            {
                "event_id": "w-ec", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:12:00Z",
                "correction_id": "CORR-W1", "race_id": "M03", "spec_version": 1, "entry_id": "E-C",
                "summary": "withdrawn", "changed_assumption": "bug",
            },
            {
                "event_id": "t-no-clear", "type": "gpu_timing_recorded", "timing_id": "TIM-NC",
                "entry_id": "E-CHILD2", "race_id": "M03", "spec_version": 1,
                "device": "H100", "precision": "int", "workload_summary": "w",
                "operator_id": "op-a", "checks_passed": True, "zero_threshold_valid": True,
                "median_ratio": 1.3, "recorded_at": "2026-12-28T10:12:30Z",
            },
            # Bare reinstatement without receipt MUST fail closed!
            {
                "event_id": "ri-bare", "type": "entry_reinstated", "recorded_at": "2026-12-28T10:13:00Z",
                "correction_id": "CORR-BARE", "race_id": "M03", "spec_version": 1, "entry_id": "E-CHILD2",
                "summary": "bare", "changed_assumption": "none", "parent_recheck_cleared": True,
            },
            # Disallowed axiom on revalidation receipt MUST fail closed!
            {
                "event_id": "rv-sorry", "type": "descendant_revalidated", "recorded_at": "2026-12-28T10:13:30Z",
                "correction_id": "CORR-BADAX", "race_id": "M03", "spec_version": 1, "entry_id": "E-CHILD2",
                "revalidation_proof_verified": True, "revalidation_receipt_sha256": "1" * 64,
                "revalidated_cost": 55, "axioms": ["sorryAx"],
            },
        ])
        res_wd = replay_events(events)
        assert_replay_invariants(res_wd)
        self.assertEqual(res_wd.incumbents[("M03", 1)]["entry_id"], "E-B")
        by_id_wd = {e["id"]: e for e in res_wd.entries}
        for dep in ("E-CHILD1", "E-GRAND", "E-CHILD2"):
            self.assertEqual(by_id_wd[dep]["status"], "suspended")
        pts_wd = {c["owner_id"]: c["total_points"] for c in res_wd.contributors}
        self.assertEqual(pts_wd["2002"], 0)   # E-C reversed
        self.assertEqual(pts_wd["3003"], 0)   # E-C repro reversed
        self.assertEqual(pts_wd["1001"], 100) # E-A preserved, E-C assist reversed
        self.assertEqual(pts_wd["6006"], 0)
        self.assertEqual(pts_wd["7007"], 0)
        self.assertEqual(pts_wd["8008"], 0)

        # M/N. Fresh authoritative descendant_revalidated receipt on E-CHILD2 (cost 55) restores eligibility & updates incumbent!
        events.append({
            "event_id": "rv-ok", "type": "descendant_revalidated", "recorded_at": "2026-12-28T10:15:00Z",
            "correction_id": "CORR-RV1", "race_id": "M03", "spec_version": 1, "entry_id": "E-CHILD2",
            "revalidation_proof_verified": True, "revalidation_receipt_sha256": "a" * 64,
            "revalidated_cost": 55, "axioms": ["Classical.choice", "Quot.sound", "propext"],
        })
        res_final = replay_events(events)
        assert_replay_invariants(res_final)
        self.assertEqual(res_final.incumbents[("M03", 1)]["entry_id"], "E-CHILD2")
        self.assertEqual(res_final.incumbents[("M03", 1)]["work_cost"], 55)
        self.assertEqual({c["owner_id"]: c["total_points"] for c in res_final.contributors}["8008"], 100)
        # E-CHILD1 and E-GRAND remain suspended!
        by_id_final = {e["id"]: e for e in res_final.entries}
        self.assertEqual(by_id_final["E-CHILD1"]["status"], "suspended")
        self.assertEqual(by_id_final["E-GRAND"]["status"], "suspended")

        # S/T. Clean restart determinism across random shuffles -> byte-identical canonical JSON!
        canon_ref = json.dumps(
            {
                "contributors": res_final.contributors,
                "awards": res_final.awards,
                "entries": res_final.entries,
                "incumbents": {f"{k[0]}:v{k[1]}": v for k, v in sorted(res_final.incumbents.items())},
                "blocked": res_final.blocked_events,
            },
            sort_keys=True,
        )
        rng = random.Random(20261228)
        for _ in range(10):
            shuffled = list(events)
            rng.shuffle(shuffled)
            rep = replay_events(shuffled)
            assert_replay_invariants(rep)
            canon = json.dumps(
                {
                    "contributors": rep.contributors,
                    "awards": rep.awards,
                    "entries": rep.entries,
                    "incumbents": {f"{k[0]}:v{k[1]}": v for k, v in sorted(rep.incumbents.items())},
                    "blocked": rep.blocked_events,
                },
                sort_keys=True,
            )
            self.assertEqual(canon, canon_ref)


if __name__ == "__main__":
    unittest.main()
