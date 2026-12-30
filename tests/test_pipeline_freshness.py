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
    ENGINE_REPO,
    FLAGSHIP_REPO,
    LIVE_ACTIVITY_URL,
    check_pipeline_freshness,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestPipelineFreshness(unittest.TestCase):
    def test_watchdog_workflow_has_zero_community_triggers_and_sha_pins(self) -> None:
        wf = REPO_ROOT / ".github" / "workflows" / "freshness-watchdog.yml"
        self.assertTrue(wf.is_file())
        text = wf.read_text(encoding="utf-8")
        self.assertIn('cron: "20,50 * * * *"', text)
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


if __name__ == "__main__":
    unittest.main()
