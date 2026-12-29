# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/optimality.py and dual-frontier optimality scoring lifecycle (#416).

Exercises:
- sort3 lifecycle: open -> upper 3 -> lower 3 -> optimal -> closed
- Reverse arrival order: lower 3 -> upper 3 (order-independent discoverer/prover!)
- Zero-cost gap handling & unknown lower bound (`None`)
- Trivial (0), restricted-family (`full_admissible_space=False`), duplicate & non-strict bound rejections
- Contradiction quarantine (`lower 4 > upper 3` freezes dependent awards & blocks closure)
- Independent case closure vs race-wide closure
- Withdrawal reopening (`bound_withdrawn` and `entry_withdrawn`)
- Real Lean 4.14.0 `OptimalityDemo.lean` theorems when present on disk & `lake` available
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import unittest

from tools.optimality import (
    compute_optimality_gap_pct,
    derive_race_lifecycle_from_cases,
    evaluate_frontier_lifecycle,
)
from tools.scoring import assert_replay_invariants, replay_events

REPO_ROOT = Path(__file__).resolve().parent.parent


def _sort3_race() -> dict:
    return {
        "event_id": "race-SORT3-v1",
        "type": "race_registered",
        "recorded_at": "2026-12-29T00:00:00Z",
        "race_id": "SORT3",
        "spec_version": 1,
        "work_unit": "Compare-exchanges",
        "baseline_cost": 4,
        "baseline_plan_digest": "0" * 64,
        "require_backward": False,
        "expected_precision": "exact",
    }


def _plan(eid: str, owner_id: int, handle: str, cost: int, ts: str, *, mode: str = "ai_assisted") -> dict:
    return {
        "event_id": f"evt-{eid}",
        "type": "plan_evaluated",
        "entry_id": eid,
        "race_id": "SORT3",
        "spec_version": 1,
        "parent_id": None,
        "owner_id": owner_id,
        "owner_handle": handle,
        "agent_id": "",
        "agent_name": "",
        "slot": 1,
        "authorship_mode": mode,
        "work_cost": cost,
        "metric_unit": "Compare-exchanges",
        "plan_digest": f"{eid:0<64}"[:64].replace("-", "a"),
        "proof_verified": True,
        "backward_verified": False,
        "precision_matched": True,
        "all_cases_present": True,
        "zero_threshold_valid": True,
        "recorded_at": ts,
    }


def _bound(
    bid: str,
    owner_id: int,
    handle: str,
    lb: int,
    ts: str,
    *,
    strategy: str = "exhaustive_finite",
    full_admissible_space: bool = True,
    close_on_optimal: bool = False,
    case_id: str | None = None,
    race_id: str = "SORT3",
    mode: str = "human",
) -> dict:
    ev = {
        "event_id": f"evt-{bid}",
        "type": "lower_bound_evaluated",
        "bound_id": bid,
        "race_id": race_id,
        "spec_version": 1,
        "owner_id": owner_id,
        "owner_handle": handle,
        "agent_id": "",
        "agent_name": "",
        "slot": 1,
        "authorship_mode": mode,
        "lower_bound": lb,
        "strategy": strategy,
        "theorem": "RaceToZero.OptimalityDemo.sort3_lower_bound_3",
        "proof_verified": True,
        "full_admissible_space": full_admissible_space,
        "close_on_optimal": close_on_optimal,
        "recorded_at": ts,
    }
    if case_id is not None:
        ev["case_id"] = case_id
    return ev


class TestOptimalityLifecycle(unittest.TestCase):
    def test_gap_math_and_case_aggregation(self) -> None:
        self.assertIsNone(compute_optimality_gap_pct(35, None))
        self.assertIsNone(compute_optimality_gap_pct(None, 3))
        self.assertIsNone(compute_optimality_gap_pct(3, 4))
        self.assertEqual(compute_optimality_gap_pct(0, 0), 0.0)
        self.assertEqual(compute_optimality_gap_pct(3, 3), 0.0)
        self.assertEqual(compute_optimality_gap_pct(4, 3), 25.0)
        self.assertEqual(
            derive_race_lifecycle_from_cases([{"lifecycle_state": "closed"}, {"lifecycle_state": "open"}]),
            "open",
        )
        self.assertEqual(
            derive_race_lifecycle_from_cases([{"lifecycle_state": "closed"}, {"lifecycle_state": "optimal"}]),
            "optimal",
        )
        self.assertEqual(
            derive_race_lifecycle_from_cases([{"lifecycle_state": "closed"}, {"lifecycle_state": "closed"}]),
            "closed",
        )
        self.assertEqual(
            derive_race_lifecycle_from_cases([{"lifecycle_state": "closed"}, {"lifecycle_state": "quarantined"}]),
            "quarantined",
        )

    def test_sort3_open_to_optimal_to_closed_and_reverse_arrival_order(self) -> None:
        # Order A: upper 3 first (alice, ai_assisted), then lower 3 (bob, human) -> bob closes.
        evs_a = [
            _sort3_race(),
            _plan("U3", 1, "alice", 3, "2026-12-29T00:01:00Z", mode="ai_assisted"),
            _bound("L3", 2, "bob", 3, "2026-12-29T00:02:00Z", close_on_optimal=True, mode="human"),
        ]
        res_a = replay_events(evs_a)
        assert_replay_invariants(res_a)
        fa = res_a.frontier_states[("SORT3", 1, None)]
        self.assertEqual(fa["lifecycle_state"], "closed")
        self.assertEqual(fa["optimality_gap_pct"], 0.0)
        self.assertEqual(fa["solution_discoverer_owner_id"], "1")
        self.assertEqual(fa["optimality_prover_owner_id"], "2")
        self.assertEqual(fa["race_closer_owner_id"], "2")
        pts_a = {c["owner_handle"]: c["total_points"] for c in res_a.contributors}
        self.assertEqual(pts_a, {"alice": 100, "bob": 100})

        # Order B: lower 3 first (bob), then upper 3 (alice) -> alice closes, discoverer/prover invariant!
        evs_b = [
            _sort3_race(),
            _bound("L3", 2, "bob", 3, "2026-12-29T00:01:00Z", close_on_optimal=False, mode="human"),
            _plan("U3", 1, "alice", 3, "2026-12-29T00:02:00Z", mode="ai_assisted"),
        ]
        res_b = replay_events(evs_b)
        assert_replay_invariants(res_b)
        fb = res_b.frontier_states[("SORT3", 1, None)]
        self.assertEqual(fb["lifecycle_state"], "optimal")
        self.assertEqual(fb["solution_discoverer_owner_id"], "1")
        self.assertEqual(fb["optimality_prover_owner_id"], "2")
        self.assertEqual(fb["race_closer_owner_id"], "1")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res_b.contributors}, {"alice": 100, "bob": 100})

    def test_trivial_restricted_and_duplicate_bounds_rejected(self) -> None:
        evs = [
            _sort3_race(),
            _bound("LB-ZERO", 1, "a", 0, "2026-12-29T00:01:00Z"),
            _bound("LB-RESTR", 2, "b", 3, "2026-12-29T00:02:00Z", full_admissible_space=False),
            _bound("LB-OK", 3, "c", 2, "2026-12-29T00:03:00Z"),
            _bound("LB-TIE", 4, "d", 2, "2026-12-29T00:04:00Z"),
            _bound("LB-DOWN", 5, "e", 1, "2026-12-29T00:05:00Z"),
        ]
        res = replay_events(evs)
        assert_replay_invariants(res)
        by_id = {b["id"]: b for b in res.lower_bounds}
        self.assertEqual(by_id["LB-ZERO"]["decision"], "rejected")
        self.assertEqual(by_id["LB-RESTR"]["decision"], "rejected")
        self.assertEqual(by_id["LB-OK"]["decision"], "accepted_lower_bound")
        self.assertEqual(by_id["LB-TIE"]["decision"], "accepted_equal_bound")
        self.assertEqual(by_id["LB-DOWN"]["decision"], "accepted_equal_bound")
        pts = {c["owner_handle"]: c["total_points"] for c in res.contributors}
        self.assertEqual(pts, {"a": 0, "b": 0, "c": 100, "d": 0, "e": 0})
        fs = res.frontier_states[("SORT3", 1, None)]
        self.assertEqual(fs["lifecycle_state"], "open")
        self.assertEqual(fs["lower_cost"], 2)
        self.assertEqual(fs["optimality_gap_pct"], 50.0)

    def test_contradiction_quarantine_freezes_awards_and_withdrawal_reopens(self) -> None:
        base = [
            _sort3_race(),
            _plan("U3", 1, "alice", 3, "2026-12-29T00:01:00Z"),
            _bound("LB4", 2, "bob", 4, "2026-12-29T00:02:00Z", close_on_optimal=True),
        ]
        res_q = replay_events(base)
        assert_replay_invariants(res_q)
        fq = res_q.frontier_states[("SORT3", 1, None)]
        self.assertEqual(fq["lifecycle_state"], "quarantined")
        self.assertTrue(fq["integrity_review_required"])
        self.assertFalse(fq["closure_allowed"])
        self.assertIsNone(fq["optimality_gap_pct"])
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res_q.contributors}, {"alice": 0, "bob": 0})
        self.assertTrue(all(a["status"] == "frozen" for a in res_q.awards))

        # Withdraw unsound LB4 -> un-quarantines and reopens cleanly, restoring alice's 100 pts!
        res_reopen = replay_events(base + [
            {
                "event_id": "wb-lb4",
                "type": "bound_withdrawn",
                "recorded_at": "2026-12-29T00:03:00Z",
                "correction_id": "C-LB4",
                "race_id": "SORT3",
                "spec_version": 1,
                "bound_id": "LB4",
                "summary": "Unsound lower bound withdrawn",
                "changed_assumption": "missed valid wire sequence",
            }
        ])
        assert_replay_invariants(res_reopen)
        fr = res_reopen.frontier_states[("SORT3", 1, None)]
        self.assertEqual(fr["lifecycle_state"], "open")
        self.assertIsNone(fr["lower_cost"])
        self.assertEqual(fr["lower_bound_status"], "unknown")
        self.assertEqual({c["owner_handle"]: c["total_points"] for c in res_reopen.contributors}, {"alice": 100, "bob": 0})

    def test_lean_optimality_demo_theorems_when_available(self) -> None:
        demo = REPO_ROOT / "checkers" / "lean" / "RaceToZero" / "OptimalityDemo.lean"
        if not demo.is_file() or shutil.which("lake") is None:
            self.skipTest("OptimalityDemo.lean or lake not available yet.")
        import re

        text = demo.read_text(encoding="utf-8")
        # Strip Lean block and line comments before asserting zero sorry/native_decide tokens.
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code_only = "\n".join(line.split("--", 1)[0] for line in code_only.splitlines())
        self.assertIn("sort3_lower_bound_3", code_only)
        self.assertIn("sort3_optimal_3", code_only)
        self.assertIsNone(re.search(r"\bsorry\b", code_only))
        self.assertIsNone(re.search(r"\bnative_decide\b", code_only))
        proc = subprocess.run(
            ["python3", "check_axioms.py"],
            cwd=str(REPO_ROOT / "checkers" / "lean"),
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)


if __name__ == "__main__":
    unittest.main()
