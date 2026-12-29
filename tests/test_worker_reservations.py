# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for `include_drafts=False`, empty queue honesty, and durable reservations."""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from worker import policy as w_policy
from worker import selector as w_selector
from worker import session as w_session

SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"


class TestSelectorCompetitiveDefaults(unittest.TestCase):
    def test_default_selection_excludes_drafts_and_n03_tutorial(self) -> None:
        snap = json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))
        idx = w_selector.build_task_index_from_snapshot(snap)
        pol = w_policy.build_default_policy()
        # Live Stage 2 snapshot opens only clean-room N03 v2 & O02 v1 (never drafts, tutorials, or M03).
        live_selected = w_selector.select_tasks(idx, pol, seed=0, limit=5)
        open_ids = {r["id"] for r in snap["open_races"]}
        expected_open_ids = {
            r["race_id"]
            for r in json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))["races"]
        }
        self.assertEqual(open_ids, expected_open_ids)
        self.assertGreaterEqual(len(open_ids), 53)
        self.assertTrue(live_selected)
        selected_ids = {t["race_id"] for t in live_selected}
        self.assertTrue(selected_ids.issubset(open_ids))
        self.assertNotIn("M03", selected_ids)
        self.assertNotIn("demo-spmv", selected_ids)

        # Empty open_races snapshot -> default MUST return [].
        empty_snap = {**snap, "intake_paused": True, "open_races": []}
        empty_snap["families"] = [{**f, "publication": "draft", "status": "draft", "record_enabled": False} for f in snap["families"]]
        empty_idx = w_selector.build_task_index_from_snapshot(empty_snap)
        self.assertEqual(w_selector.select_tasks(empty_idx, pol, seed=0), [])

        # Even if demo-spmv is marked open/learn, competitive selection must exclude it.
        mixed_index = {
            "schema_version": "rtz-task-index-v1",
            "intake_paused": False,
            "tasks": [
                {"task_id": "demo-spmv-v1", "race_id": "demo-spmv", "status": "open", "family": "Tutorial", "hardware_class": "cpu-only"},
                {"task_id": "A01-v1", "race_id": "A01", "status": "draft", "family": "Attention", "hardware_class": "gpu"},
                {"task_id": "M03-v2", "race_id": "M03", "status": "open", "family": "Matrix", "hardware_class": "cpu-only", "has_search_adapter": True},
                {"task_id": "N03-v2", "race_id": "N03", "status": "open", "family": "Sparse", "hardware_class": "cpu-only", "has_search_adapter": True},
            ],
        }
        selected = w_selector.select_tasks(mixed_index, pol, seed=3, limit=5)
        rids = {t["race_id"] for t in selected}
        self.assertNotIn("demo-spmv", rids)
        self.assertNotIn("A01", rids)
        self.assertTrue(rids.issubset({"M03", "N03"}))

    def test_weighting_breakdown_includes_all_factors(self) -> None:
        pol = w_policy.build_default_policy(time_budget_seconds=1800, cpu_limit=2, preferred_races=("N03",))
        fresh = {
            "race_id": "N03", "family": "Sparse", "hardware_class": "cpu-only", "has_search_adapter": True,
            "headroom_score": 0.8, "exploration_count": 0, "days_since_improvement": 10.0,
            "outstanding_verifications": 2, "missing_reproductions": 3,
            "prior_unsuccessful_attempts": 0, "recent_activity_count": 0, "estimated_compute_units": 10,
        }
        hot = {
            **fresh,
            "race_id": "M03", "exploration_count": 12, "prior_unsuccessful_attempts": 8,
            "recent_activity_count": 10, "missing_reproductions": 0, "outstanding_verifications": 0,
        }
        w_fresh, bd_fresh = w_selector.score_task(fresh, pol)
        w_hot, bd_hot = w_selector.score_task(hot, pol)
        self.assertGreater(w_fresh, w_hot)
        for key in (
            "underexplored", "preference_boost", "hardware_fit", "budget_fit",
            "unsuccessful_penalty", "repro_demand", "recent_activity_factor", "diminishing_returns",
        ):
            self.assertIn(key, bd_fresh)
            self.assertIn(key, bd_hot)

    def test_empty_queue_never_substitutes_n03_tutorial(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_empty_q_") as td:
            snap = json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))
            empty_snap = {**snap, "intake_paused": True, "open_races": []}
            empty_snap["families"] = [{**f, "publication": "draft", "status": "draft", "record_enabled": False} for f in snap["families"]]
            empty_path = Path(td) / "empty_snapshot.json"
            empty_path.write_text(json.dumps(empty_snap), encoding="utf-8")
            rep = w_session.run_discover_session(
                snapshot_path=empty_path,
                state_dir=td,
                seed=7,
            )
            self.assertEqual(rep["status"], "no_eligible_open_tasks")
            self.assertFalse(rep["substituted_tutorial"])
            self.assertEqual(rep["selected_races"], [])
            self.assertEqual(rep["results"], [])
            self.assertIn("suggested_local_work", rep["empty_queue"])
            self.assertGreaterEqual(len(rep["empty_queue"]["suggested_local_work"]), 3)


class TestDurableReservations(unittest.TestCase):
    def test_non_exclusive_idempotent_expiry_and_release(self) -> None:
        t0 = datetime(2026, 12, 28, 21, 0, 0, tzinfo=timezone.utc)
        with tempfile.TemporaryDirectory(prefix="rtz_res_") as td:
            mgr = w_session.ReservationManager(td)
            r1 = mgr.reserve(owner_id=101, task_id="M03-v1", agent_id="slot-1", device_id="dev-a", now=t0)
            self.assertTrue(r1["created"])
            self.assertFalse(r1["github_issue_opened"])
            res_id = r1["reservation"]["reservation_id"]

            # Idempotent replay returns same reservation without consuming another slot.
            r1_dup = mgr.reserve(owner_id=101, task_id="M03-v1", agent_id="slot-1", device_id="dev-a", now=t0 + timedelta(seconds=10))
            self.assertFalse(r1_dup["created"])
            self.assertTrue(r1_dup["idempotent_replay"])
            self.assertEqual(r1_dup["reservation"]["reservation_id"], res_id)

            # Non-exclusive: another owner CAN reserve the exact same task.
            r2 = mgr.reserve(owner_id=202, task_id="M03-v1", agent_id="slot-1", device_id="dev-b", now=t0 + timedelta(seconds=20))
            self.assertTrue(r2["created"])
            self.assertEqual(len(mgr.active_for_task("M03-v1", now=t0 + timedelta(seconds=30))), 2)

            # Check-in at 5 minutes extends expiry.
            checked = mgr.checkin(res_id, owner_id=101, now=t0 + timedelta(minutes=5))
            self.assertEqual(checked.last_checkin_at, "2026-12-28T21:05:00Z")
            self.assertEqual(checked.expires_at, "2026-12-28T21:20:00Z")

            # After 15 minutes of silence (t0+20m), expires cleanly and cannot silently renew.
            expired = mgr.sweep_expired(now=t0 + timedelta(minutes=20))
            self.assertEqual({e.reservation_id for e in expired}, {res_id, r2["reservation"]["reservation_id"]})
            with self.assertRaises(w_session.ReservationError):
                mgr.checkin(res_id, owner_id=101, now=t0 + timedelta(minutes=21))

            # Explicit release on completion and stop.
            r3 = mgr.reserve(owner_id=101, task_id="N03-v2", agent_id="slot-1", device_id="dev-a", now=t0 + timedelta(minutes=22))
            rel = mgr.release(r3["reservation"]["reservation_id"], owner_id=101, reason="completed", now=t0 + timedelta(minutes=23))
            self.assertEqual(rel.status, "released")
            self.assertEqual(rel.release_reason, "completed")

            r4 = mgr.reserve(owner_id=101, task_id="O02-v1", agent_id="slot-1", device_id="dev-a", now=t0 + timedelta(minutes=24))
            stopped = mgr.release_all_for_agent(owner_id=101, agent_id="slot-1", reason="stop", now=t0 + timedelta(minutes=25))
            self.assertEqual([s.reservation_id for s in stopped], [r4["reservation"]["reservation_id"]])
            self.assertEqual(stopped[0].release_reason, "stop")

            # Verify durable JSONL log recorded zero GitHub Issues opened.
            events = [json.loads(ln) for ln in (Path(td) / "reservations.jsonl").read_text(encoding="utf-8").splitlines()]
            self.assertTrue(events)
            self.assertTrue(all(ev["github_issue_opened"] is False for ev in events))

    def test_owner_cross_device_cap_30_and_deterministic_reconcile(self) -> None:
        t0 = datetime(2026, 12, 28, 21, 0, 0, tzinfo=timezone.utc)
        with tempfile.TemporaryDirectory(prefix="rtz_res_cap_") as td:
            with self.assertRaises(w_session.ReservationError):
                w_session.ReservationManager(td, max_per_owner=2, cross_device_opt_in=False)
            mgr = w_session.ReservationManager(td, max_per_owner=30, max_per_agent=1, cross_device_opt_in=True)
            for i in range(30):
                out = mgr.reserve(
                    owner_id=999,
                    task_id=f"T-{i:02d}",
                    agent_id=f"agt-{i:02d}",
                    device_id=f"dev-{i % 5}",
                    now=t0 + timedelta(seconds=i),
                )
                self.assertTrue(out["created"])
            with self.assertRaises(w_session.ReservationError):
                mgr.reserve(
                    owner_id=999,
                    task_id="T-30",
                    agent_id="agt-30",
                    device_id="dev-extra",
                    now=t0 + timedelta(seconds=40),
                )

            # Reconciling a 31st remote active reservation deterministically cancels the newest overflow.
            overflow = {
                "reservation_id": "res-overflow-31",
                "task_id": "T-30",
                "owner_id": "999",
                "agent_id": "agt-30",
                "device_id": "dev-extra",
                "idempotency_key": "k-31",
                "status": "active",
                "release_reason": None,
                "reserved_at": "2026-12-28T21:00:55Z",
                "last_checkin_at": "2026-12-28T21:00:55Z",
                "checkin_due_at": "2026-12-28T21:05:55Z",
                "expires_at": "2026-12-28T21:15:55Z",
                "updated_at": "2026-12-28T21:00:55Z",
            }
            rec = mgr.reconcile_records([overflow], now=t0 + timedelta(seconds=56))
            self.assertEqual(rec["active_records"], 30)
            self.assertEqual(rec["overflow_cancelled"], ["res-overflow-31"])


if __name__ == "__main__":
    unittest.main()
