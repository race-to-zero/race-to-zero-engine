# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive Wave 1A tests: strict null/type validation & lifecycle A-P, S, T."""

from __future__ import annotations

import json
from pathlib import Path
import random
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.intake import IntakeValidationError, parse_strict_json
from tools.scoring import (
    ScoringError,
    assert_replay_invariants,
    build_revalidation_receipt,
    load_events_jsonl,
    replay_events,
    write_events_jsonl,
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
        child2_plan = next(e for e in events if e.get("entry_id") == "E-CHILD2")
        rv_receipt, rv_sha = build_revalidation_receipt(
            entry_id="E-CHILD2",
            submission_sha256=child2_plan["plan_digest"],
            race_id="M03",
            spec_version=1,
            contract_sha256="0" * 64,
            applicable_invalidation_event_id="w-ec",
            checker_version="rtz-checker-v1",
            toolchain_version="Lean 4.14.0",
            theorem="RaceToZero.M03.checkM03_sound",
            axioms=["Classical.choice", "Quot.sound", "propext"],
            recomputed_work_cost=55,
            replay_result="proved",
            verifier_id="indep-verifier-1",
            verifier_provenance="offline_lean_replay",
            verifier_owner_id=9999,
        )
        events.append({
            "event_id": "rv-ok", "type": "descendant_revalidated", "recorded_at": "2026-12-28T10:15:00Z",
            "correction_id": "CORR-RV1", "race_id": "M03", "spec_version": 1, "entry_id": "E-CHILD2",
            "revalidation_proof_verified": True, "revalidation_receipt_sha256": rv_sha,
            "revalidation_receipt": rv_receipt,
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

        # S/T. Clean restart determinism (JSONL write -> reload -> identical replay) + 10 random shuffles.
        def _canon_proj(rep) -> str:
            return json.dumps(
                {
                    "contributors": rep.contributors,
                    "awards": rep.awards,
                    "entries": rep.entries,
                    "corrections": rep.corrections,
                    "incumbents": {f"{k[0]}:v{k[1]}": v for k, v in sorted(rep.incumbents.items())},
                    "blocked": rep.blocked_events,
                },
                sort_keys=True,
            )

        canon_ref = _canon_proj(res_final)
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "ledger.jsonl"
            write_events_jsonl(lp, events)
            reloaded = replay_events(load_events_jsonl(lp))
            assert_replay_invariants(reloaded)
            self.assertEqual(_canon_proj(reloaded), canon_ref)

        rng = random.Random(20261228)
        for _ in range(10):
            shuffled = list(events)
            rng.shuffle(shuffled)
            rep = replay_events(shuffled)
            assert_replay_invariants(rep)
            self.assertEqual(_canon_proj(rep), canon_ref)


def _mk_reval_event(
    event_id: str,
    ts: str,
    plan_ev: dict,
    *,
    invalidation_event_id: str,
    contract_sha256: str = "0" * 64,
    verifier_owner_id: int = 9999,
    overrides: dict | None = None,
    ev_overrides: dict | None = None,
) -> dict:
    kwargs = {
        "entry_id": plan_ev["entry_id"],
        "submission_sha256": plan_ev["plan_digest"],
        "race_id": plan_ev["race_id"],
        "spec_version": plan_ev["spec_version"],
        "contract_sha256": contract_sha256,
        "applicable_invalidation_event_id": invalidation_event_id,
        "checker_version": "rtz-checker-v1",
        "toolchain_version": "Lean 4.14.0",
        "theorem": plan_ev.get("theorem", "RaceToZero.M03.checkM03_sound"),
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "recomputed_work_cost": plan_ev["work_cost"],
        "replay_result": "proved",
        "verifier_id": "indep-verifier-1",
        "verifier_provenance": "offline_lean_replay",
        "verifier_owner_id": verifier_owner_id,
    }
    if overrides:
        kwargs.update(overrides)
    receipt, sha = build_revalidation_receipt(**kwargs)
    ev = {
        "event_id": event_id,
        "type": "descendant_revalidated",
        "recorded_at": ts,
        "correction_id": f"CORR-{event_id}",
        "race_id": plan_ev["race_id"],
        "spec_version": plan_ev["spec_version"],
        "entry_id": plan_ev["entry_id"],
        "revalidation_proof_verified": True,
        "revalidation_receipt_sha256": sha,
        "revalidation_receipt": receipt,
        "revalidated_cost": kwargs["recomputed_work_cost"],
        "axioms": list(kwargs["axioms"]),
    }
    if ev_overrides:
        ev.update(ev_overrides)
    return ev


class TestWave1AFullAncestryAndReceipts(unittest.TestCase):
    def test_p0_audit_bug_a_b_c_withdraw_b_revalidate_c_then_withdraw_a(self) -> None:
        p_a = _valid_plan("A", 101, "alice", 90, "2026-12-28T10:01:00Z")
        p_b = _valid_plan("B", 102, "bob", 80, "2026-12-28T10:02:00Z", parent_id="A")
        p_c = _valid_plan("C", 103, "carol", 70, "2026-12-28T10:03:00Z", parent_id="B")
        p_c["theorem"] = "RaceToZero.M03.checkM03_sound"
        events = [
            _race("M03", baseline_cost=100),
            p_a, p_b, p_c,
            {
                "event_id": "ass-c", "type": "assist_recorded", "recorded_at": "2026-12-28T10:03:10Z",
                "entry_id": "C", "owner_id": 201, "owner_handle": "helper", "documented": True, "reason": "hint",
            },
            {
                "event_id": "rep-c", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:03:20Z",
                "entry_id": "C", "owner_id": 202, "owner_handle": "repro",
                "reproduction_verified": True, "checks_passed": True, "matching_hardware": True,
            },
            # 1. Withdraw B -> C suspended (0 pts for C, helper, repro), A is incumbent.
            {
                "event_id": "w-b", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:04:00Z",
                "correction_id": "C-WB", "race_id": "M03", "spec_version": 1, "entry_id": "B",
                "summary": "B withdrawn", "changed_assumption": "bug",
            },
        ]
        r1 = replay_events(events)
        assert_replay_invariants(r1)
        self.assertEqual(r1.incumbents[("M03", 1)]["entry_id"], "A")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in r1.contributors}["carol"], 0)
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in r1.contributors}["helper"], 0)
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in r1.contributors}["repro"], 0)

        # 2. Validly revalidate C after w-b -> C becomes incumbent again (100+25+10).
        events.append(_mk_reval_event("rv-b", "2026-12-28T10:05:00Z", p_c, invalidation_event_id="w-b"))
        r2 = replay_events(events)
        assert_replay_invariants(r2)
        self.assertEqual(r2.incumbents[("M03", 1)]["entry_id"], "C")
        pts2 = {c["owner_handle"]: c["total_points"] for c in r2.contributors}
        self.assertEqual((pts2["carol"], pts2["helper"], pts2["repro"]), (100, 25, 10))

        # 3. Withdraw A (above already-withdrawn B!) -> MUST cascade through B and suspend C again!
        events.append({
            "event_id": "w-a", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:06:00Z",
            "correction_id": "C-WA", "race_id": "M03", "spec_version": 1, "entry_id": "A",
            "summary": "A withdrawn", "changed_assumption": "root bug",
        })
        # Attempting to reuse stale invalidation_event_id="w-b" MUST be rejected!
        events.append(_mk_reval_event("rv-stale", "2026-12-28T10:07:00Z", p_c, invalidation_event_id="w-b"))
        r3 = replay_events(events)
        assert_replay_invariants(r3)
        by_id = {e["id"]: e for e in r3.entries}
        self.assertEqual(by_id["A"]["status"], "withdrawn")
        self.assertEqual(by_id["B"]["status"], "withdrawn")
        self.assertEqual(by_id["C"]["status"], "suspended")
        self.assertNotIn(("M03", 1), r3.incumbents)
        pts3 = {c["owner_handle"]: c["total_points"] for c in r3.contributors}
        self.assertEqual((pts3["carol"], pts3["helper"], pts3["repro"]), (0, 0, 0))
        corr_by_ev = {c["event_id"]: c for c in r3.corrections}
        self.assertEqual(corr_by_ev["rv-stale"]["status"], "rejected")

        # 4. Sequential valid revalidation covering w-a restores C cleanly!
        events.append(_mk_reval_event("rv-a", "2026-12-28T10:08:00Z", p_c, invalidation_event_id="w-a"))
        r4 = replay_events(events)
        assert_replay_invariants(r4)
        self.assertEqual(r4.incumbents[("M03", 1)]["entry_id"], "C")
        pts4 = {c["owner_handle"]: c["total_points"] for c in r4.contributors}
        self.assertEqual((pts4["carol"], pts4["helper"], pts4["repro"]), (100, 25, 10))

    def test_deep_chain_branching_overlapping_disputes_and_simultaneous_corrections(self) -> None:
        p_a = _valid_plan("A", 1, "u1", 90, "2026-12-28T10:01:00Z")
        p_b = _valid_plan("B", 2, "u2", 80, "2026-12-28T10:02:00Z", parent_id="A")
        p_c = _valid_plan("C", 3, "u3", 70, "2026-12-28T10:03:00Z", parent_id="A")
        p_d = _valid_plan("D", 4, "u4", 60, "2026-12-28T10:04:00Z", parent_id="B")
        p_e = _valid_plan("E", 5, "u5", 50, "2026-12-28T10:05:00Z", parent_id="B")
        events = [
            _race("M03", baseline_cost=100),
            p_a, p_b, p_c, p_d, p_e,
            # Simultaneous corrections at identical timestamp (10:10:00Z): dispute D, withdraw A & B!
            {
                "event_id": "d-d", "type": "entry_disputed", "recorded_at": "2026-12-28T10:10:00Z",
                "correction_id": "CD", "race_id": "M03", "spec_version": 1, "entry_id": "D",
                "summary": "dispute D", "changed_assumption": "q",
            },
            {
                "event_id": "w-a", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:10:00Z",
                "correction_id": "WA", "race_id": "M03", "spec_version": 1, "entry_id": "A",
                "summary": "withdraw A", "changed_assumption": "bugA",
            },
            {
                "event_id": "w-b", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:10:00Z",
                "correction_id": "WB", "race_id": "M03", "spec_version": 1, "entry_id": "B",
                "summary": "withdraw B", "changed_assumption": "bugB",
            },
            # Orthogonal clearing check on D: revalidate D while dispute stays active -> STILL suspended!
            _mk_reval_event("rv-d", "2026-12-28T10:11:00Z", p_d, invalidation_event_id="w-b"),
            # Clearing dispute on C while A remains uncleared -> pending_verification, STILL suspended!
            {
                "event_id": "d-c", "type": "entry_disputed", "recorded_at": "2026-12-28T10:10:00Z",
                "correction_id": "DC", "race_id": "M03", "spec_version": 1, "entry_id": "C",
                "summary": "dispute C", "changed_assumption": "q",
            },
            {
                "event_id": "ri-c", "type": "entry_reinstated", "recorded_at": "2026-12-28T10:12:00Z",
                "correction_id": "RIC", "race_id": "M03", "spec_version": 1, "entry_id": "C",
                "summary": "dispute closed", "changed_assumption": "ok",
            },
        ]
        res = replay_events(events)
        assert_replay_invariants(res)
        by_id = {e["id"]: e for e in res.entries}
        for dep in ("C", "D", "E"):
            self.assertEqual(by_id[dep]["status"], "suspended")
        self.assertEqual(sum(c["total_points"] for c in res.contributors), 0)
        corr_by_ev = {c["event_id"]: c for c in res.corrections}
        self.assertEqual(corr_by_ev["rv-d"]["status"], "successfully_revalidated")
        self.assertEqual(corr_by_ev["ri-c"]["status"], "pending_verification")

        # Now clear dispute on D -> D is now active & incumbent (60)!
        events.append({
            "event_id": "ri-d", "type": "entry_reinstated", "recorded_at": "2026-12-28T10:13:00Z",
            "correction_id": "RID", "race_id": "M03", "spec_version": 1, "entry_id": "D",
            "summary": "dispute closed on D", "changed_assumption": "ok",
        })
        res2 = replay_events(events)
        assert_replay_invariants(res2)
        self.assertEqual(res2.incumbents[("M03", 1)]["entry_id"], "D")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res2.contributors}["u4"], 100)

        # Shuffled order invariance across simultaneous corrections!
        rng = random.Random(42)
        for _ in range(10):
            sh = list(events)
            rng.shuffle(sh)
            sr = replay_events(sh)
            assert_replay_invariants(sr)
            self.assertEqual(sr.corrections, res2.corrections)
            self.assertEqual(sr.incumbents, res2.incumbents)
            self.assertEqual(sr.contributors, res2.contributors)

    def test_invalid_ancestry_rejected(self) -> None:
        # Self-parent
        with self.assertRaises(ScoringError):
            replay_events([_race("M03"), _valid_plan("SELF", 1, "a", 80, "2026-12-28T10:01:00Z", parent_id="SELF")])
        # Cycle (X -> Y -> X at same timestamp)
        with self.assertRaises(ScoringError):
            replay_events([
                _race("M03"),
                _valid_plan("X", 1, "a", 80, "2026-12-28T10:01:00Z", parent_id="Y"),
                _valid_plan("Y", 2, "b", 70, "2026-12-28T10:01:00Z", parent_id="X"),
            ])
        # Cross-race parent
        with self.assertRaises(ScoringError):
            replay_events([
                _race("M03"), _race("N03"),
                _valid_plan("P", 1, "a", 80, "2026-12-28T10:01:00Z", race_id="M03"),
                _valid_plan("Q", 2, "b", 70, "2026-12-28T10:02:00Z", race_id="N03", parent_id="P"),
            ])
        # Cross-spec_version parent
        r2 = _race("M03")
        r2["event_id"] = "race-M03-v2"
        r2["spec_version"] = 2
        q_v2 = _valid_plan("Q2", 2, "b", 70, "2026-12-28T10:02:00Z", race_id="M03", parent_id="P")
        q_v2["spec_version"] = 2
        with self.assertRaises(ScoringError):
            replay_events([
                _race("M03"), r2,
                _valid_plan("P", 1, "a", 80, "2026-12-28T10:01:00Z", race_id="M03"),
                q_v2,
            ])
        # Child recorded strictly before parent
        with self.assertRaises(ScoringError):
            replay_events([
                _race("M03"),
                _valid_plan("P", 1, "a", 80, "2026-12-28T10:05:00Z"),
                _valid_plan("Q", 2, "b", 70, "2026-12-28T10:01:00Z", parent_id="P"),
            ])

    def test_forged_metadata_only_and_invalid_revalidation_receipts_rejected(self) -> None:
        p_a = _valid_plan("A", 1, "alice", 90, "2026-12-28T10:01:00Z")
        p_b = _valid_plan("B", 2, "bob", 70, "2026-12-28T10:02:00Z", parent_id="A")
        p_b["theorem"] = "RaceToZero.M03.checkM03_sound"
        base = [
            _race("M03", baseline_cost=100),
            p_a, p_b,
            {
                "event_id": "w-a", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:03:00Z",
                "correction_id": "WA", "race_id": "M03", "spec_version": 1, "entry_id": "A",
                "summary": "withdrawn", "changed_assumption": "bug",
            },
        ]
        bad_cases = [
            # Metadata-only (no revalidation_receipt dict)
            {"ev_overrides": {"revalidation_receipt": None}},
            # Digest mismatch
            {"ev_overrides": {"revalidation_receipt_sha256": "f" * 64}},
            # Wrong submission_sha256
            {"overrides": {"submission_sha256": "e" * 64}},
            # Wrong contract_sha256
            {"overrides": {"contract_sha256": "d" * 64}},
            # Wrong recomputed cost
            {"overrides": {"recomputed_work_cost": 65}},
            # Wrong theorem
            {"overrides": {"theorem": "Fake.theorem"}},
            # Disallowed axiom
            {"overrides": {"axioms": ["sorryAx"]}},
            # Failed replay result
            {"overrides": {"replay_result": "failed"}},
            # Self-revalidation by owner 2
            {"overrides": {"verifier_owner_id": 2}},
            # Unrelated invalidation event id
            {"overrides": {"applicable_invalidation_event_id": "w-unrelated"}},
        ]
        for idx, cfg in enumerate(bad_cases):
            rv = _mk_reval_event(
                f"rv-bad-{idx}",
                "2026-12-28T10:04:00Z",
                p_b,
                invalidation_event_id="w-a",
                overrides=cfg.get("overrides"),
                ev_overrides=cfg.get("ev_overrides"),
            )
            res = replay_events(base + [rv])
            assert_replay_invariants(res)
            self.assertEqual(next(e for e in res.entries if e["id"] == "B")["status"], "suspended", f"case {idx}")
            self.assertNotIn(("M03", 1), res.incumbents, f"case {idx}")
            self.assertEqual(sum(c["total_points"] for c in res.contributors), 0, f"case {idx}")
            corr = next(c for c in res.corrections if c["event_id"] == f"rv-bad-{idx}")
            self.assertEqual(corr["status"], "rejected", f"case {idx}")


class TestProductionModeRevalidationAndDimensions(unittest.TestCase):
    def _make_keyring(
        self,
        pub_pem: str,
        *,
        key_id: str = "verif-ed25519-1",
        roles: list[str] | None = None,
        status: str = "active",
    ) -> dict:
        return {
            "schema_version": "rtz-keyring-v1",
            "keys": [
                {
                    "key_id": key_id,
                    "algorithm": "Ed25519",
                    "roles": ["verifier"] if roles is None else roles,
                    "public_key_pem": pub_pem,
                    "status": status,
                }
            ],
        }

    def test_invalid_mode_and_dev_fixture_blocked_in_production(self) -> None:
        with self.assertRaises(ScoringError):
            replay_events([], mode="staging")
        for bad_ev in (
            {**_race("M03"), "is_fixture": True},
            {**_race("M03"), "fixture_mode": "development_only"},
        ):
            with self.assertRaises(ScoringError) as ctx:
                replay_events([bad_ev], mode="production")
            self.assertEqual(str(ctx.exception), "development_fixture_forbidden_in_production_replay")

    def test_production_revalidation_requires_signed_independent_verifier_keyring(self) -> None:
        from transparency.signing import ALG_ED25519, generate_ed25519_keypair, sign_receipt

        with tempfile.TemporaryDirectory(prefix="rtz_prod_rev_") as td:
            key_dir = Path(td)
            priv_path, pub_path = generate_ed25519_keypair(key_dir, "verif-ed25519-1")
            pub_pem = pub_path.read_text(encoding="utf-8")
            good_kr = self._make_keyring(pub_pem)
            empty_kr = {"schema_version": "rtz-keyring-v1", "keys": []}
            revoked_kr = self._make_keyring(pub_pem, status="revoked")
            wrong_role_kr = self._make_keyring(pub_pem, roles=["benchmark_operator"])

            p_a = _valid_plan("A", 101, "alice", 90, "2026-12-28T10:01:00Z")
            p_b = _valid_plan("B", 102, "bob", 80, "2026-12-28T10:02:00Z", parent_id="A")
            p_c = _valid_plan("C", 103, "carol", 70, "2026-12-28T10:03:00Z", parent_id="B")
            p_c["theorem"] = "RaceToZero.M03.checkM03_sound"
            base = [
                _race("M03", baseline_cost=100),
                p_a, p_b, p_c,
                {
                    "event_id": "ass-c", "type": "assist_recorded", "recorded_at": "2026-12-28T10:03:10Z",
                    "entry_id": "C", "owner_id": 201, "owner_handle": "helper",
                    "documented": True, "reason": "hint",
                },
                {
                    "event_id": "rep-c", "type": "independent_reproduction", "recorded_at": "2026-12-28T10:03:20Z",
                    "entry_id": "C", "owner_id": 202, "owner_handle": "repro",
                    "reproduction_verified": True, "checks_passed": True,
                    "reproduction_kind": "formal_proof", "proof_replayed": True,
                },
                {
                    "event_id": "w-b", "type": "entry_withdrawn", "recorded_at": "2026-12-28T10:04:00Z",
                    "correction_id": "WB", "race_id": "M03", "spec_version": 1, "entry_id": "B",
                    "summary": "B withdrawn", "changed_assumption": "bug",
                },
            ]

            unsigned_rv = _mk_reval_event("rv-unsigned", "2026-12-28T10:05:00Z", p_c, invalidation_event_id="w-b")
            signed_receipt = sign_receipt(
                unsigned_rv["revalidation_receipt"],
                priv_path,
                "verif-ed25519-1",
                algorithm=ALG_ED25519,
            )
            signed_rv = {
                **unsigned_rv,
                "event_id": "rv-signed",
                "revalidation_receipt": signed_receipt,
            }
            tampered_sig = dict(signed_receipt)
            tampered_sig["signature"] = {
                **signed_receipt["signature"],
                "sig_b64": "AAAA" + signed_receipt["signature"]["sig_b64"][4:],
            }
            tampered_rv = {**signed_rv, "event_id": "rv-tampered", "revalidation_receipt": tampered_sig}

            # Missing verifier_owner_id (signed)
            no_oid_rec, no_oid_sha = build_revalidation_receipt(
                entry_id="C",
                submission_sha256=p_c["plan_digest"],
                race_id="M03",
                spec_version=1,
                contract_sha256="0" * 64,
                applicable_invalidation_event_id="w-b",
                checker_version="rtz-checker-v1",
                toolchain_version="Lean 4.14.0",
                theorem="RaceToZero.M03.checkM03_sound",
                axioms=["Classical.choice", "Quot.sound", "propext"],
                recomputed_work_cost=70,
                replay_result="proved",
                verifier_id="indep-verifier-1",
                verifier_provenance="offline_lean_replay",
                verifier_owner_id=None,
            )
            no_oid_signed = sign_receipt(no_oid_rec, priv_path, "verif-ed25519-1", algorithm=ALG_ED25519)
            no_oid_rv = {
                **unsigned_rv,
                "event_id": "rv-no-oid",
                "revalidation_receipt": no_oid_signed,
                "revalidation_receipt_sha256": no_oid_sha,
            }

            # Self-revalidation (signed, verifier_owner_id == C's owner 103)
            self_rec, self_sha = build_revalidation_receipt(
                entry_id="C",
                submission_sha256=p_c["plan_digest"],
                race_id="M03",
                spec_version=1,
                contract_sha256="0" * 64,
                applicable_invalidation_event_id="w-b",
                checker_version="rtz-checker-v1",
                toolchain_version="Lean 4.14.0",
                theorem="RaceToZero.M03.checkM03_sound",
                axioms=["Classical.choice", "Quot.sound", "propext"],
                recomputed_work_cost=70,
                replay_result="proved",
                verifier_id="indep-verifier-1",
                verifier_provenance="offline_lean_replay",
                verifier_owner_id=103,
            )
            self_signed = sign_receipt(self_rec, priv_path, "verif-ed25519-1", algorithm=ALG_ED25519)
            self_rv = {
                **unsigned_rv,
                "event_id": "rv-self",
                "revalidation_receipt": self_signed,
                "revalidation_receipt_sha256": self_sha,
            }

            # Synthetic/mock provenance (signed)
            synth_rec, synth_sha = build_revalidation_receipt(
                entry_id="C",
                submission_sha256=p_c["plan_digest"],
                race_id="M03",
                spec_version=1,
                contract_sha256="0" * 64,
                applicable_invalidation_event_id="w-b",
                checker_version="rtz-checker-v1",
                toolchain_version="Lean 4.14.0",
                theorem="RaceToZero.M03.checkM03_sound",
                axioms=["Classical.choice", "Quot.sound", "propext"],
                recomputed_work_cost=70,
                replay_result="proved",
                verifier_id="indep-verifier-1",
                verifier_provenance="synthetic_mock_replay",
                verifier_owner_id=9999,
            )
            synth_signed = sign_receipt(synth_rec, priv_path, "verif-ed25519-1", algorithm=ALG_ED25519)
            synth_rv = {
                **unsigned_rv,
                "event_id": "rv-synth",
                "revalidation_receipt": synth_signed,
                "revalidation_receipt_sha256": synth_sha,
            }

            rejected_matrix = [
                ("missing_keyring", signed_rv, None, "missing_approved_verifier_keyring"),
                ("empty_keyring", signed_rv, empty_kr, "missing_approved_verifier_keyring"),
                ("revoked_key", signed_rv, revoked_kr, "missing_approved_verifier_keyring"),
                ("wrong_role", signed_rv, wrong_role_kr, "missing_approved_verifier_keyring"),
                ("unsigned", unsigned_rv, good_kr, "missing_revalidation_signature"),
                ("tampered_sig", tampered_rv, good_kr, "invalid_revalidation_signature:"),
                ("missing_oid", no_oid_rv, good_kr, "missing_verifier_owner_id"),
                ("self_reval", self_rv, good_kr, "self_revalidation_blocked"),
                ("synthetic_prov", synth_rv, good_kr, "forbidden_non_production_verifier_provenance"),
            ]
            for label, rv_ev, kr, expected_prefix in rejected_matrix:
                res = replay_events(base + [rv_ev], mode="production", verifier_keyring=kr)
                assert_replay_invariants(res)
                self.assertEqual(next(e for e in res.entries if e["id"] == "C")["status"], "suspended", label)
                self.assertEqual(res.incumbents[("M03", 1)]["entry_id"], "A", label)
                pts = {c["owner_handle"]: c["total_points"] for c in res.contributors}
                self.assertEqual((pts["carol"], pts["helper"], pts["repro"]), (0, 0, 0), label)
                corr = next(c for c in res.corrections if c["event_id"] == rv_ev["event_id"])
                self.assertEqual(corr["status"], "rejected", label)
                self.assertTrue(corr["rejection_reason"].startswith(expected_prefix), f"{label}: {corr['rejection_reason']}")

            # Valid independently signed production revalidation succeeds!
            ok_res = replay_events(base + [signed_rv], mode="production", verifier_keyring=good_kr)
            assert_replay_invariants(ok_res)
            ent_c = next(e for e in ok_res.entries if e["id"] == "C")
            self.assertEqual(ent_c["status"], "verified")
            self.assertEqual(ent_c["formal_status"], "verified")
            self.assertEqual(ent_c["performance_evidence"], "T0")
            self.assertEqual(ent_c["gpu_benchmarking"], "disabled_by_policy")
            self.assertEqual(ok_res.incumbents[("M03", 1)]["entry_id"], "C")
            pts_ok = {c["owner_handle"]: c["total_points"] for c in ok_res.contributors}
            self.assertEqual((pts_ok["carol"], pts_ok["helper"], pts_ok["repro"]), (100, 25, 10))

    def test_formal_status_separated_from_t0_t1_t2_t3_performance_tiers(self) -> None:
        base_timing = {
            "type": "gpu_timing_recorded", "race_id": "M03", "spec_version": 1,
            "device": "H100", "precision": "int", "workload_summary": "w",
            "operator_id": "op-a", "checks_passed": True, "zero_threshold_valid": True,
            "omitted_slow_case": False, "median_ratio": 1.2, "recorded_at": "2026-12-28T10:10:00Z",
        }
        events = [
            _race("M03", baseline_cost=100),
            _valid_plan("E0", 1, "a", 90, "2026-12-28T10:01:00Z"),
            _valid_plan("E1", 2, "b", 80, "2026-12-28T10:02:00Z"),
            _valid_plan("E2", 3, "c", 70, "2026-12-28T10:03:00Z"),
            _valid_plan("E3", 4, "d", 60, "2026-12-28T10:04:00Z"),
            {**base_timing, "event_id": "t1", "timing_id": "T-1", "entry_id": "E1", "replication_operator_ids": []},
            {**base_timing, "event_id": "t2", "timing_id": "T-2", "entry_id": "E2", "replication_operator_ids": ["op-b"]},
            {**base_timing, "event_id": "t3", "timing_id": "T-3", "entry_id": "E3", "replication_operator_ids": ["op-b", "op-c"]},
        ]
        res = replay_events(events)
        assert_replay_invariants(res)
        by_id = {e["id"]: e for e in res.entries}
        for eid, expected_tier in (("E0", "T0"), ("E1", "T1"), ("E2", "T2"), ("E3", "T3")):
            self.assertEqual(by_id[eid]["status"], "verified", eid)
            self.assertEqual(by_id[eid]["formal_status"], "verified", eid)
            self.assertEqual(by_id[eid]["performance_evidence"], expected_tier, eid)
            self.assertEqual(by_id[eid]["gpu_benchmarking"], "disabled_by_policy", eid)


class TestPerCaseMultiCaseScoring(unittest.TestCase):
    def _o02_race(self) -> dict:
        return {
            "event_id": "race-O02-v1",
            "type": "race_registered",
            "recorded_at": "2026-12-28T23:00:00Z",
            "race_id": "O02",
            "spec_version": 1,
            "work_unit": "Compare-exchanges",
            "baseline_cost": 663,
            "baseline_plan_digest": "0" * 64,
            "require_backward": False,
            "expected_precision": "exact",
            "case_baselines": {"O02-1": 42, "O02-2": 145, "O02-3": 476},
            "case_reference_costs": {"O02-1": 35, "O02-2": 102, "O02-3": 292},
        }

    def _n03_race(self) -> dict:
        return {
            "event_id": "race-N03-v2",
            "type": "race_registered",
            "recorded_at": "2026-12-28T23:00:00Z",
            "race_id": "N03",
            "spec_version": 2,
            "work_unit": "Block transfers including reordering",
            "baseline_cost": 524,
            "baseline_plan_digest": "0" * 64,
            "require_backward": False,
            "expected_precision": "exact",
            "case_baselines": {"N03-1": 72, "N03-2": 155, "N03-3": 297},
            "case_reference_costs": {"N03-1": 28, "N03-2": 62, "N03-3": 118},
        }

    def _case_plan(
        self,
        eid: str,
        owner_id: int,
        handle: str,
        *,
        race_id: str = "O02",
        spec_version: int = 1,
        case_id: str = "O02-1",
        cost: int = 35,
        unit: str = "Compare-exchanges",
        all_cases_present: bool = False,
        authorship_mode: str = "ai_assisted",
        ts: str = "2026-12-29T00:01:00Z",
    ) -> dict:
        return {
            "event_id": f"evt-{eid}",
            "type": "plan_evaluated",
            "entry_id": eid,
            "race_id": race_id,
            "spec_version": spec_version,
            "parent_id": None,
            "owner_id": owner_id,
            "owner_handle": handle,
            "agent_id": "",
            "agent_name": "",
            "slot": 1,
            "authorship_mode": authorship_mode,
            "case_id": case_id,
            "work_cost": cost,
            "metric_unit": unit,
            "plan_digest": f"{eid:0<64}"[:64].replace("-", "a"),
            "proof_verified": True,
            "backward_verified": False,
            "precision_matched": True,
            "all_cases_present": all_cases_present,
            "zero_threshold_valid": True,
            "recorded_at": ts,
        }

    def test_pr1_pr2_ties_earn_zero_and_strict_improvements_update_aggregate(self) -> None:
        events = [
            self._o02_race(),
            self._n03_race(),
            # Real PR #1 and PR #2 tying reference floors -> equal work, 0 pts.
            self._case_plan("PR1", 101, "contrib1", case_id="O02-1", cost=35, ts="2026-12-29T00:01:00Z"),
            self._case_plan("PR2", 102, "contrib2", case_id="O02-2", cost=102, ts="2026-12-29T00:02:00Z"),
            # Strictly improving independent per-case submissions.
            self._case_plan("O1-34", 103, "alice", case_id="O02-1", cost=34, ts="2026-12-29T00:03:00Z"),
            self._case_plan("O2-101", 104, "bob", case_id="O02-2", cost=101, ts="2026-12-29T00:04:00Z"),
            self._case_plan(
                "N1-27", 105, "carol", race_id="N03", spec_version=2,
                case_id="N03-1", cost=27, unit="Block transfers including reordering",
                ts="2026-12-29T00:05:00Z",
            ),
        ]
        res = replay_events(events)
        assert_replay_invariants(res)
        by_id = {e["id"]: e for e in res.entries}
        pts = {c["owner_handle"]: c["total_points"] for c in res.contributors}

        self.assertEqual(by_id["PR1"]["decision"], "accepted_equal_work")
        self.assertEqual(by_id["PR2"]["decision"], "accepted_equal_work")
        self.assertEqual(by_id["PR1"]["savings_pct"], round(100.0 * (1.0 - 35 / 42), 6))
        self.assertEqual(by_id["PR2"]["savings_pct"], round(100.0 * (1.0 - 102 / 145), 6))
        self.assertEqual(pts["contrib1"], 0)
        self.assertEqual(pts["contrib2"], 0)

        self.assertEqual(by_id["O1-34"]["decision"], "accepted_record")
        self.assertEqual(by_id["O2-101"]["decision"], "accepted_record")
        self.assertEqual(by_id["N1-27"]["decision"], "accepted_record")
        self.assertEqual(by_id["O1-34"]["case_baseline_cost"], 42)
        self.assertEqual(by_id["O2-101"]["case_baseline_cost"], 145)
        self.assertEqual(by_id["N1-27"]["case_baseline_cost"], 72)
        self.assertFalse(by_id["O1-34"]["all_cases_present"])
        self.assertEqual(by_id["O1-34"]["authorship_mode"], "ai_assisted")
        self.assertEqual(by_id["O1-34"]["case_costs"], {"O02-1": 34})
        self.assertEqual(pts["alice"], 100)
        self.assertEqual(pts["bob"], 100)
        self.assertEqual(pts["carol"], 100)

        # Aggregate incumbents must derive exact sums without touching full-race incumbents!
        self.assertEqual(res.incumbents, {})
        self.assertEqual(res.aggregate_incumbents[("O02", 1)]["aggregate_cost"], 427)
        self.assertEqual(res.aggregate_incumbents[("N03", 2)]["aggregate_cost"], 207)

        # Withdrawal rolls case_incumbents & aggregate_incumbents cleanly back to reference floor.
        withdrawn = events + [
            {
                "event_id": "w-o1",
                "type": "entry_withdrawn",
                "recorded_at": "2026-12-29T00:06:00Z",
                "correction_id": "WO1",
                "race_id": "O02",
                "spec_version": 1,
                "entry_id": "O1-34",
                "summary": "withdrawn",
                "changed_assumption": "test rollback",
            }
        ]
        res_w = replay_events(withdrawn)
        assert_replay_invariants(res_w)
        self.assertNotIn(("O02", 1, "O02-1"), res_w.case_incumbents)
        self.assertEqual(res_w.aggregate_incumbents[("O02", 1)]["aggregate_cost"], 428)
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res_w.contributors}["alice"], 0)

    def test_case_id_validation_rejections_and_bool_guards(self) -> None:
        # Bool in case_baselines rejected
        bad_race = self._o02_race()
        bad_race["case_baselines"] = {"O02-1": True, "O02-2": 145, "O02-3": 476}
        with self.assertRaises(ScoringError):
            replay_events([bad_race])

        # Sum mismatch rejected
        bad_sum = self._o02_race()
        bad_sum["baseline_cost"] = 999
        with self.assertRaises(ScoringError):
            replay_events([bad_sum])

        # all_cases_present=True rejected on single-case multi-case entry; unknown case rejected
        res = replay_events([
            self._o02_race(),
            self._case_plan("BAD-ALL", 1, "a", all_cases_present=True, cost=30, ts="2026-12-29T00:01:00Z"),
            self._case_plan("BAD-CID", 2, "b", case_id="O02-99", cost=30, ts="2026-12-29T00:02:00Z"),
        ])
        assert_replay_invariants(res)
        by_id = {e["id"]: e for e in res.entries}
        self.assertEqual(by_id["BAD-ALL"]["decision"], "rejected")
        self.assertIn("all_cases_present=true", by_id["BAD-ALL"]["change_note"])
        self.assertEqual(by_id["BAD-CID"]["decision"], "rejected")
        self.assertIn("Unknown case_id", by_id["BAD-CID"]["change_note"])

        # Missing case_baselines on a race MUST fail closed when case_id is supplied (never fall back to aggregate).
        no_cb_race = self._o02_race()
        no_cb_race.pop("case_baselines")
        no_cb_race.pop("case_reference_costs")
        res_ncb = replay_events([
            no_cb_race,
            self._case_plan("NO-CB", 1, "a", cost=30, ts="2026-12-29T00:01:00Z"),
        ])
        self.assertEqual(res_ncb.entries[0]["decision"], "rejected")
        self.assertIn("Missing case_baseline", res_ncb.entries[0]["change_note"])


if __name__ == "__main__":
    unittest.main()
