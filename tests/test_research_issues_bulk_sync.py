# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for bulk Research Issues snapshot sync & fail-closed note reuse."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import tempfile
import unittest
from urllib.parse import parse_qs, urlparse

from comms.automod import DEFAULT_POLICY_VERSION, DEFAULT_REPOSITORY, DEFAULT_REPOSITORY_ID, compute_content_sha256
from comms.github_discussions import ChatPermissions
from comms.research_issues import GitHubResearchIssuesClient


def _now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _make_clearance(entries: dict[str, dict], ts: str) -> dict:
    return {
        "schema_version": "rtz-automod-clearance-v1",
        "repository": DEFAULT_REPOSITORY,
        "repository_id": DEFAULT_REPOSITORY_ID,
        "policy_version": DEFAULT_POLICY_VERSION,
        "mode": "shadow",
        "last_scan_utc": ts,
        "warn_after_seconds": 900,
        "stale_after_seconds": 1800,
        "coverage_complete": True,
        "backlog_remaining": False,
        "partial_failures": [],
        "entries": entries,
    }


def _allow_row(nid: str, title: str, body: str, rev: str, ctype: str = "issue") -> dict:
    return {
        "repository_id": DEFAULT_REPOSITORY_ID,
        "content_node_id": nid,
        "content_type": ctype,
        "revision": rev,
        "updated_at": rev,
        "content_sha256": compute_content_sha256(title, body),
        "policy_version": DEFAULT_POLICY_VERSION,
        "decision": "ALLOW",
        "would_enforce_decision": "ALLOW",
        "evaluated_utc": rev,
        "override_applied": False,
    }


class TestResearchIssuesBulkSync(unittest.TestCase):
    def test_300_issues_sync_uses_le_10_rest_calls_and_fail_closed_reuse(self) -> None:
        ts = _now_iso()
        calls: list[str] = []
        issues: list[dict] = []
        reg_rows: list[dict] = []
        comments_by_num: dict[int, list[dict]] = {}
        clr_entries: dict[str, dict] = {}

        for i in range(1, 301):
            num = 1000 + i
            nid = f"I_BLK_{i:04d}"
            title = f"[B{i:03d}-1 v1] Bulk problem {i}"
            body = f"Spec {i}"
            ccount = 1 if i <= 5 else 0
            issues.append(
                {
                    "number": num,
                    "node_id": nid,
                    "title": title,
                    "body": body,
                    "comments": ccount,
                    "state": "open",
                    "labels": [],
                    "updated_at": ts,
                    "html_url": f"https://github.com/{DEFAULT_REPOSITORY}/issues/{num}",
                    "user": {"login": "Chokyotager", "id": 39216971},
                }
            )
            reg_rows.append(
                {
                    "repository_id": DEFAULT_REPOSITORY_ID,
                    "race_id": f"B{i:03d}",
                    "spec_version": 1,
                    "case_id": f"B{i:03d}-1",
                    "issue_number": num,
                    "issue_node_id": nid,
                    "title": title,
                    "url": f"https://github.com/{DEFAULT_REPOSITORY}/issues/{num}",
                    "status": "open",
                }
            )
            clr_entries[nid] = _allow_row(nid, title, body, ts, ctype="issue")
            if ccount:
                cnid = f"IC_BLK_{i:04d}"
                cbody = f"Observed clean bound {i}"
                comments_by_num[num] = [
                    {
                        "id": 9000 + i,
                        "node_id": cnid,
                        "body": cbody,
                        "created_at": ts,
                        "updated_at": ts,
                        "html_url": f"https://github.com/{DEFAULT_REPOSITORY}/issues/{num}#issuecomment-{9000 + i}",
                        "user": {"login": "alice", "id": 12345},
                    }
                ]
                clr_entries[cnid] = _allow_row(cnid, "", cbody, ts, ctype="issue_comment")

        def transport(method: str, url: str, payload: dict | None, headers: dict):
            del method, payload, headers
            calls.append(url)
            parsed = urlparse(url)
            qs = parse_qs(parsed.query)
            if parsed.path.endswith("/issues"):
                page = int(qs.get("page", ["1"])[0])
                per_page = int(qs.get("per_page", ["100"])[0])
                start = (page - 1) * per_page
                return 200, {}, issues[start : start + per_page]
            if parsed.path.endswith("/comments"):
                inum = int(parsed.path.split("/")[-2])
                return 200, {}, comments_by_num.get(inum, [])
            return 404, {}, {"message": "unexpected"}

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            reg_p = td / "reg.json"
            snap_p = td / "snap.json"
            q_p = td / "q.json"
            c_p = td / "c.json"
            reg_p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-research-issues-v1",
                        "repository": DEFAULT_REPOSITORY,
                        "repository_id": DEFAULT_REPOSITORY_ID,
                        "issues": reg_rows,
                    }
                ),
                encoding="utf-8",
            )
            q_p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-automod-quarantine-v1",
                        "repository_id": DEFAULT_REPOSITORY_ID,
                        "entries": {},
                    }
                ),
                encoding="utf-8",
            )
            c_p.write_text(json.dumps(_make_clearance(clr_entries, ts)), encoding="utf-8")

            client = GitHubResearchIssuesClient(
                repository=DEFAULT_REPOSITORY,
                repository_id=DEFAULT_REPOSITORY_ID,
                permissions=ChatPermissions(allow_read=True),
                token="fake",
                transport=transport,
                cache_path=td / "cache.json",
            )
            # Scan 1: 4 bulk pages (100,100,100,0) + 5 commented issues = 9 REST calls total!
            s1 = client.sync_research_issues_snapshot(
                registry_path=reg_p,
                snapshot_path=snap_p,
                quarantine_index=q_p,
                clearance_index=c_p,
            )
            self.assertLessEqual(len(calls), 10, calls)
            self.assertEqual(len(s1["issues"]), 300)
            self.assertEqual(len(s1["recent_activity"]), 5)

            # Scan 2: unchanged -> ZERO comment fetches (only 4 bulk issue pages)!
            calls.clear()
            s2 = client.sync_research_issues_snapshot(
                registry_path=reg_p,
                snapshot_path=snap_p,
                quarantine_index=q_p,
                clearance_index=c_p,
            )
            self.assertEqual(sum(1 for u in calls if "/comments" in u), 0, calls)
            self.assertEqual(len(s2["recent_activity"]), 5)

            # Scan 3: newly quarantined cached note IC_BLK_0001 MUST be dropped fail-closed!
            calls.clear()
            q_p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-automod-quarantine-v1",
                        "repository_id": DEFAULT_REPOSITORY_ID,
                        "entries": {
                            "IC_BLK_0001": {
                                "content_node_id": "IC_BLK_0001",
                                "content_type": "issue_comment",
                                "body_sha256": compute_content_sha256("", "Observed clean bound 1"),
                                "decision": "FLAG",
                                "would_enforce_decision": "QUARANTINE",
                                "exclude_from_agent_ingestion": True,
                                "exclude_from_website": True,
                                "active": True,
                            }
                        },
                    }
                ),
                encoding="utf-8",
            )
            s3 = client.sync_research_issues_snapshot(
                registry_path=reg_p,
                snapshot_path=snap_p,
                quarantine_index=q_p,
                clearance_index=c_p,
            )
            self.assertEqual(sum(1 for u in calls if "/comments" in u), 0, calls)
            self.assertEqual(len(s3["recent_activity"]), 4)
            self.assertNotIn("IC_BLK_0001", {r["content_node_id"] for r in s3["recent_activity"]})

            # Scan 4: removing IC_BLK_0002 from clearance_index MUST also drop it fail-closed!
            clr_entries.pop("IC_BLK_0002", None)
            c_p.write_text(json.dumps(_make_clearance(clr_entries, ts)), encoding="utf-8")
            s4 = client.sync_research_issues_snapshot(
                registry_path=reg_p,
                snapshot_path=snap_p,
                quarantine_index=q_p,
                clearance_index=c_p,
            )
            self.assertEqual(len(s4["recent_activity"]), 3)
            self.assertNotIn("IC_BLK_0002", {r["content_node_id"] for r in s4["recent_activity"]})


if __name__ == "__main__":
    unittest.main()
