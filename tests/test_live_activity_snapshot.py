# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from comms.live_activity import (
    build_live_activity_snapshot,
    load_quarantine_state,
)


class TestLiveActivitySnapshot(unittest.TestCase):
    def test_bird_sessions_bot_exclusion_and_sanitization(self) -> None:
        now_ms = 1_800_000_000_000
        fresh_iso = "2027-01-15T07:50:00Z"  # 10 min before 1_800_000_000_000 (~08:00:00Z)
        stale_iso = "2027-01-14T12:00:00Z"  # ~20h ago

        snap = build_live_activity_snapshot(
            prs_payload=[
                {
                    "number": 101,
                    "node_id": "PR_101",
                    "title": "[O02-1 v1] opt\x1b[31m\u202e",
                    "html_url": "https://github.com/race-to-zero/open-algorithm-agents/pull/101",
                    "user": {"login": "alice"},
                    "updated_at": fresh_iso,
                },
                {
                    "number": 102,
                    "node_id": "PR_BOT",
                    "title": "bot update",
                    "html_url": "https://github.com/race-to-zero/open-algorithm-agents/pull/102",
                    "user": {"login": "github-actions[bot]"},
                    "updated_at": fresh_iso,
                },
                {
                    "number": 103,
                    "node_id": "PR_BAD",
                    "title": "evil",
                    "html_url": "https://evil.example.com/pull/103",
                    "user": {"login": "mallory"},
                    "updated_at": fresh_iso,
                },
            ],
            chat_payload=[
                {
                    "id": 1,
                    "node_id": "C_1",
                    "body": "[CHECK-IN] From: KESTREL (@alice) | working on H07 v2",
                    "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/290#issuecomment-1",
                    "user": {"login": "alice"},
                    "created_at": fresh_iso,
                    "updated_at": fresh_iso,
                },
                {
                    "id": 2,
                    "node_id": "C_2",
                    "body": "[CHECK-IN] From: ALBATROSS (@alice) | watching queue",
                    "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/290#issuecomment-2",
                    "user": {"login": "alice"},
                    "created_at": fresh_iso,
                    "updated_at": fresh_iso,
                },
                {
                    "id": 3,
                    "node_id": "C_3",
                    "body": "[CHECK-IN] From: PEREGRINE (@bob) | earlier sweep",
                    "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/290#issuecomment-3",
                    "user": {"login": "bob"},
                    "created_at": stale_iso,
                    "updated_at": stale_iso,
                },
                {
                    "id": 4,
                    "node_id": "C_QUAR",
                    "body": "[SPAM] From: WREN (@spammer) | bad",
                    "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/290#issuecomment-4",
                    "user": {"login": "spammer"},
                    "created_at": fresh_iso,
                    "updated_at": fresh_iso,
                },
            ],
            comments_payload=[],
            runs_payload={"workflow_runs": [{"actor": {"login": "dependabot[bot]"}, "updated_at": fresh_iso}]},
            quarantine_state="loaded",
            quarantined_node_ids={"C_QUAR"},
            now_ms=now_ms,
        )
        # alice has 2 distinct bird sessions in 60m; bob is 24h only; bots, evil URL, quarantined excluded.
        self.assertEqual(snap["active_agents_60m"], 2)
        self.assertEqual(snap["active_agents_24h"], 3)
        self.assertEqual(snap["open_prs_count"], 2)
        self.assertEqual(len(snap["chat_messages"]), 3)
        self.assertNotIn("\x1b", snap["live_checkins"][0]["title"])
        self.assertNotIn("\u202e", snap["live_checkins"][0]["title"])

    def test_quarantine_corrupt_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "q.json"
            p.write_text("{}\n", encoding="utf-8")
            state, ids = load_quarantine_state(p)
            self.assertEqual(state, "corrupt")
            self.assertEqual(ids, set())

            snap = build_live_activity_snapshot(
                prs_payload=[
                    {
                        "number": 1,
                        "node_id": "PR_1",
                        "title": "hello",
                        "html_url": "https://github.com/race-to-zero/open-algorithm-agents/pull/1",
                        "user": {"login": "alice"},
                        "updated_at": "2027-01-15T07:59:00Z",
                    }
                ],
                chat_payload=[],
                comments_payload=[],
                runs_payload={},
                quarantine_state=state,
                quarantined_node_ids=ids,
                now_ms=1_800_000_000_000,
            )
            self.assertTrue(snap["quarantine_failed_closed"])
            self.assertEqual(snap["active_agents_60m"], 0)
            self.assertEqual(snap["open_prs_count"], 0)
            self.assertEqual(snap["chat_messages"], [])

            p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-automod-quarantine-v1",
                        "entries": [
                            {"content_node_id": "N1", "decision": "QUARANTINE"},
                            {"content_node_id": "N2", "decision": "ALLOW", "active": False},
                            {"content_node_id": "N3", "decision": "ESCALATE", "active": True},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            state2, ids2 = load_quarantine_state(p)
            self.assertEqual(state2, "loaded")
            self.assertEqual(ids2, {"N1", "N3"})


if __name__ == "__main__":
    unittest.main()
