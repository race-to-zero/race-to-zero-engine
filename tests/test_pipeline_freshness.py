#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/check_pipeline_freshness.py and freshness-watchdog.yml security invariants."""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path
import unittest

from comms import discussions
from tools.check_pipeline_freshness import (
    AUTOMOD_CLEARANCE_URL,
    AUTOMOD_QUARANTINE_URL,
    ENGINE_REPO,
    FLAGSHIP_REPO,
    LEDGER_URL,
    LIVE_ACTIVITY_URL,
    check_pipeline_freshness,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestPipelineFreshness(unittest.TestCase):
    def test_watchdog_workflow_has_zero_community_triggers_and_sha_pins(self) -> None:
        wf = REPO_ROOT / ".github" / "workflows" / "freshness-watchdog.yml"
        self.assertTrue(wf.is_file())
        text = wf.read_text(encoding="utf-8")
        self.assertIn('cron: "5,25,45 * * * *"', text)
        self.assertIn("1515109377", text)
        audit = discussions.audit_workflows_no_community_triggers([REPO_ROOT / ".github" / "workflows"])
        self.assertTrue(audit["ok"], audit)

    def test_recovers_stale_subsystems_with_cooldown_and_active_skip(self) -> None:
        now = datetime(2026, 12, 30, 8, 30, 0, tzinfo=timezone.utc)
        dispatched: list[str] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST" and url.endswith("/dispatches"):
                dispatched.append(url)
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                return 200, {"last_scan_utc": "2026-12-30T07:00:00Z", "coverage_complete": True}
            if url == LIVE_ACTIVITY_URL:
                return 200, {"synced_utc": "2026-12-30T07:00:00Z"}
            if "/pulls?state=open" in url:
                return 200, [{"number": 1}]
            if "/contents/queue/pending" in url:
                return 200, [{"name": "pr-11.json"}, {"name": "pr-12.json"}]
            if "/automod.yml/runs" in url:
                # Last run 40m ago -> eligible for recovery dispatch.
                return 200, {"workflow_runs": [{"id": 1, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T07:50:00Z"}]}
            if "/sweep-open-prs.yml/runs" in url:
                # Last run 5m ago -> inside 10m cooldown -> MUST skip!
                return 200, {"workflow_runs": [{"id": 2, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T08:25:00Z"}]}
            if "/publish-queue-drain.yml/runs" in url:
                # Pending tickets exist and last run 10m ago -> MUST dispatch!
                return 200, {"workflow_runs": [{"id": 3, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T08:20:00Z"}]}
            if "/sync-discussions.yml/runs" in url:
                # Already running -> MUST skip!
                return 200, {"workflow_runs": [{"id": 4, "status": "in_progress", "conclusion": None, "created_at": "2026-12-30T08:29:00Z"}]}
            return 404, {}

        report = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            stale_after_seconds=120,
            cooldown_seconds=600,
            now=now,
            http_fn=fake_http,
        )
        self.assertTrue(report["fail_closed_intact"])
        self.assertTrue(report["moderation_freshness"]["is_stale"])
        self.assertEqual(report["moderation_freshness"]["recovery"]["action"], "dispatched")
        self.assertEqual(report["sweep_freshness"]["recovery"]["action"], "skipped_cooldown")
        self.assertEqual(report["queue_freshness"]["recovery"]["action"], "dispatched")
        self.assertEqual(report["community_snapshot_freshness"]["recovery"]["action"], "skipped_active_run")
        self.assertEqual(
            sorted(dispatched),
            [
                f"https://api.github.com/repos/{FLAGSHIP_REPO}/actions/workflows/automod.yml/dispatches",
                f"https://api.github.com/repos/{FLAGSHIP_REPO}/actions/workflows/publish-queue-drain.yml/dispatches",
            ],
        )

    def test_fresh_state_dispatches_nothing_and_fetch_error_fails_closed(self) -> None:
        now = datetime(2026, 12, 30, 8, 30, 0, tzinfo=timezone.utc)
        dispatched: list[str] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST":
                dispatched.append(url)
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                return 503, {}
            if url == LIVE_ACTIVITY_URL:
                return 200, {"synced_utc": "2026-12-30T08:25:00Z"}
            if "/pulls?state=open" in url:
                return 200, []
            if "/contents/queue/pending" in url:
                return 404, {}
            return 200, {"workflow_runs": []}

        report = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            dry_run=True,
            now=now,
            http_fn=fake_http,
        )
        self.assertTrue(report["fail_closed_intact"])
        self.assertTrue(report["moderation_freshness"]["is_stale"])
        self.assertEqual(report["moderation_freshness"]["reason"], "clearance_fetch_http_503")
        self.assertEqual(report["moderation_freshness"]["recovery"]["action"], "would_dispatch")
        self.assertFalse(report["community_snapshot_freshness"]["is_stale"])
        self.assertEqual(dispatched, [])

    def test_pending_publication_and_post_publication_trigger_bounded_automod_recovery(self) -> None:
        now = datetime(2026, 12, 30, 12, 0, 0, tzinfo=timezone.utc)
        payloads: list[tuple[str, dict | None]] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST" and url.endswith("/dispatches"):
                payloads.append((url, payload))
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                return 200, {"last_scan_utc": "2026-12-30T11:55:00Z", "coverage_complete": True}
            if url == AUTOMOD_QUARANTINE_URL:
                return 200, {"entries": {"IC_1": {"active": True, "pending_publication_reconcile": True}}}
            if url == LIVE_ACTIVITY_URL:
                return 200, {"synced_utc": "2026-12-30T11:45:00Z"}
            if "/pulls?state=open" in url:
                return 200, []
            if "/contents/queue/pending" in url:
                return 200, []
            if "/automod.yml/runs" in url:
                return 200, {"workflow_runs": [{"id": 10, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T11:55:00Z"}]}
            if "/sync-discussions.yml/runs" in url:
                return 200, {"workflow_runs": [{"id": 11, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T11:50:00Z"}]}
            return 200, {"workflow_runs": []}

        rep = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            post_publication=True,
            pending_cooldown_seconds=180,
            now=now,
            http_fn=fake_http,
        )
        self.assertEqual(rep["moderation_freshness"]["pending_publication_count"], 1)
        self.assertEqual(rep["moderation_freshness"]["reason"], "pending_publication_reconcile:1")
        self.assertEqual(rep["moderation_freshness"]["recovery"]["action"], "dispatched")
        self.assertEqual(rep["community_snapshot_freshness"]["reason"], "post_publication_refresh:900s")
        self.assertEqual(rep["community_snapshot_freshness"]["recovery"]["action"], "dispatched")
        am_payload = next(p for u, p in payloads if "automod.yml" in u)
        self.assertEqual(am_payload, {"ref": "main", "inputs": {"reconcile_quarantine": "true"}})

        # Within pending cooldown (180s), duplicate dispatch is suppressed.
        payloads.clear()
        def fake_http_cd(method: str, url: str, payload, headers):
            if url == "/automod.yml/runs" or "/automod.yml/runs" in url:
                return 200, {"workflow_runs": [{"id": 10, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T11:59:00Z"}]}
            return fake_http(method, url, payload, headers)

        rep_cd = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            post_publication=True,
            pending_cooldown_seconds=180,
            now=now,
            http_fn=fake_http_cd,
        )
        self.assertEqual(rep_cd["moderation_freshness"]["recovery"]["action"], "skipped_cooldown")

    def test_proactive_pre_expiry_refresh_keeps_30m_ttl_intact(self) -> None:
        now = datetime(2026, 12, 31, 11, 30, 0, tzinfo=timezone.utc)
        dispatched: list[str] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST" and url.endswith("/dispatches"):
                dispatched.append(url)
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                # 17 minutes old: past 900s proactive refresh, strictly below 1800s TTL.
                return 200, {"last_scan_utc": "2026-12-31T11:13:00Z", "coverage_complete": True}
            if url == LIVE_ACTIVITY_URL:
                return 200, {"synced_utc": "2026-12-31T11:25:00Z"}
            if "/pulls?state=open" in url:
                return 200, []
            if "/contents/queue/pending" in url:
                return 200, []
            return 200, {"workflow_runs": []}

        rep = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            stale_after_seconds=1800,
            proactive_refresh_seconds=900,
            now=now,
            http_fn=fake_http,
        )
        self.assertEqual(rep["stale_after_seconds"], 1800)
        self.assertFalse(rep["moderation_freshness"]["is_stale"])
        self.assertEqual(rep["moderation_freshness"]["reason"], "proactive_pre_expiry_refresh:1020s>=900s")
        self.assertEqual(rep["moderation_freshness"]["recovery"]["action"], "dispatched")
        self.assertEqual(
            dispatched,
            [f"https://api.github.com/repos/{FLAGSHIP_REPO}/actions/workflows/automod.yml/dispatches"],
        )

    def test_post_automod_clearance_refreshes_community_snapshot(self) -> None:
        now = datetime(2026, 12, 31, 11, 45, 0, tzinfo=timezone.utc)
        dispatched: list[str] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST" and url.endswith("/dispatches"):
                dispatched.append(url)
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                return 200, {"last_scan_utc": "2026-12-31T11:40:00Z", "coverage_complete": True}
            if url == LIVE_ACTIVITY_URL:
                # Older than AutoMod clearance (even though within 1800s TTL!).
                return 200, {"synced_utc": "2026-12-31T11:25:00Z"}
            if "/pulls?state=open" in url:
                return 200, []
            if "/contents/queue/pending" in url:
                return 200, []
            return 200, {"workflow_runs": []}

        rep = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            stale_after_seconds=1800,
            proactive_refresh_seconds=900,
            now=now,
            http_fn=fake_http,
        )
        self.assertTrue(rep["community_snapshot_freshness"]["is_stale"])
        self.assertIn("post_automod_clearance_refresh", rep["community_snapshot_freshness"]["reason"])
        self.assertEqual(rep["community_snapshot_freshness"]["recovery"]["action"], "dispatched")
        self.assertEqual(
            dispatched,
            [f"https://api.github.com/repos/{ENGINE_REPO}/actions/workflows/sync-discussions.yml/dispatches"],
        )

    def test_catches_sync_race_when_synced_utc_newer_but_embedded_clearance_older(self) -> None:
        """Regression: sync started before AutoMod finished, published afterwards with stale clearance."""
        now = datetime(2026, 12, 31, 11, 47, 0, tzinfo=timezone.utc)
        dispatched: list[str] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST" and url.endswith("/dispatches"):
                dispatched.append(url)
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                return 200, {"last_scan_utc": "2026-12-31T11:46:12Z", "coverage_complete": True}
            if url == LIVE_ACTIVITY_URL:
                return 200, {
                    "synced_utc": "2026-12-31T11:46:30Z",
                    "moderation_freshness": {
                        "state": "fresh",
                        "last_scan_utc": "2026-12-31T11:24:55Z",
                    },
                }
            if "/pulls?state=open" in url:
                return 200, []
            if "/contents/queue/pending" in url:
                return 200, []
            return 200, {"workflow_runs": []}

        rep = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            stale_after_seconds=1800,
            proactive_refresh_seconds=900,
            now=now,
            http_fn=fake_http,
        )
        cs = rep["community_snapshot_freshness"]
        self.assertTrue(cs["is_stale"])
        self.assertEqual(cs["embedded_moderation_last_scan_utc"], "2026-12-31T11:24:55Z")
        self.assertEqual(
            cs["reason"],
            "post_automod_clearance_refresh:2026-12-31T11:46:12Z>2026-12-31T11:24:55Z",
        )
        self.assertEqual(cs["recovery"]["action"], "dispatched")
        self.assertEqual(
            dispatched,
            [f"https://api.github.com/repos/{ENGINE_REPO}/actions/workflows/sync-discussions.yml/dispatches"],
        )

    def test_detects_merged_opt_pr_missing_ledger_event(self) -> None:
        now = datetime(2026, 12, 30, 16, 30, 0, tzinfo=timezone.utc)

        def fake_http(method: str, url: str, payload, headers):
            if url == AUTOMOD_CLEARANCE_URL:
                return 200, {"last_scan_utc": "2026-12-30T16:25:00Z", "coverage_complete": True}
            if url == LIVE_ACTIVITY_URL:
                return 200, {"synced_utc": "2026-12-30T16:25:00Z"}
            if "/pulls?state=open" in url:
                return 200, []
            if "/pulls?state=closed" in url:
                return 200, [
                    {
                        "number": 1786,
                        "title": "[OPT-01 v1] confirmed",
                        "merged_at": "2026-12-30T16:00:00Z",
                        "merge_commit_sha": "aaa111",
                    },
                    {
                        "number": 1790,
                        "title": "[OPT-02 v1] missing-ledger",
                        "merged_at": "2026-12-30T16:05:00Z",
                        "merge_commit_sha": "bbb222",
                    },
                    {
                        "number": 1791,
                        "title": "[OPT-03 v1] inside-grace",
                        "merged_at": "2026-12-30T16:28:00Z",
                        "merge_commit_sha": "ccc333",
                    },
                ]
            if url == LEDGER_URL:
                return 200, '{"type":"optimiser_evaluated","pr_number":1786,"merge_commit_sha":"aaa111"}\n'
            if "/contents/queue/pending" in url:
                return 200, []
            return 200, {"workflow_runs": []}

        rep = check_pipeline_freshness(now=now, http_fn=fake_http, dry_run=True)
        rsi = rep["rsi_publication_freshness"]
        self.assertFalse(rsi["ok"])
        self.assertEqual(rsi["reason"], "missing_optimiser_ledger_events:1")
        self.assertEqual([x["pr_number"] for x in rsi["missing_ledger_prs"]], [1790])

    def test_detects_merged_alg_pr_missing_gt15m_and_dispatches_reconcile(self) -> None:
        now = datetime(2026, 12, 30, 18, 0, 0, tzinfo=timezone.utc)
        dispatched: list[str] = []

        def fake_http(method: str, url: str, payload, headers):
            if method == "POST" and url.endswith("/dispatches"):
                dispatched.append(url)
                return 204, None
            if url == AUTOMOD_CLEARANCE_URL:
                return 200, {"last_scan_utc": "2026-12-30T17:55:00Z", "coverage_complete": True}
            if url == LIVE_ACTIVITY_URL:
                return 200, {"synced_utc": "2026-12-30T17:55:00Z"}
            if "/pulls?state=open" in url:
                return 200, []
            if "/pulls?state=closed" in url:
                return 200, [
                    {
                        "number": 1807,
                        "title": "[C01 v1 (C01-1)] c01-v1-case1-opt-73",
                        "merged_at": "2026-12-30T16:45:56Z",
                        "merge_commit_sha": "93698f4f",
                    },
                    {
                        "number": 1850,
                        "title": "[C01 v1 (C01-2)] inside-15m-grace",
                        "merged_at": "2026-12-30T17:50:00Z",
                        "merge_commit_sha": "ddd444",
                    },
                ]
            if url == LEDGER_URL:
                return 200, '{"type":"plan_evaluated","event_id":"E-C01-v1-PR100","merge_commit_sha":"aaa000"}\n'
            if "/reconcile-submissions.yml/runs" in url:
                return 200, {"workflow_runs": [{"id": 99, "status": "completed", "conclusion": "success", "created_at": "2026-12-30T17:00:00Z"}]}
            if "/contents/queue/pending" in url:
                return 200, []
            return 200, {"workflow_runs": []}

        rep = check_pipeline_freshness(
            flagship_token="ftok",
            engine_token="etok",
            now=now,
            http_fn=fake_http,
        )
        alg = rep["algorithm_publication_freshness"]
        self.assertFalse(alg["ok"])
        self.assertEqual(alg["reason"], "missing_algorithm_ledger_events_gt15m:1")
        self.assertEqual([x["pr_number"] for x in alg["missing_ledger_prs"]], [1807])
        self.assertEqual(alg["recovery"]["action"], "dispatched")
        self.assertIn(f"https://api.github.com/repos/{ENGINE_REPO}/actions/workflows/reconcile-submissions.yml/dispatches", dispatched)


if __name__ == "__main__":
    unittest.main()
