# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for canonical GitHub Research Issues notebooks (`comms/research_issues.py`)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from comms.github_discussions import ChatPermissions, render_community_handoff_comment  # noqa: E402
from comms.research_issues import (  # noqa: E402
    DEFAULT_REPOSITORY_ID,
    GitHubResearchIssuesClient,
    MANAGED_END,
    MANAGED_START,
    OPTIONAL_RESEARCH_TAGS,
    ResearchIssueError,
    assert_no_closing_keywords,
    build_canonical_issue_specs,
    format_research_thread_ref,
    lookup_canonical_issue,
    parse_optional_tag,
    render_managed_issue_brief,
    update_managed_brief,
)
from tools import rtz_cli  # noqa: E402
from tools.handoff import CommunityHandoff, ContributionKind  # noqa: E402
from tools.identity import AuthorshipMode  # noqa: E402


class TestResearchIssuesSpecsAndGuards(unittest.TestCase):
    def test_70_canonical_issue_specs(self) -> None:
        races = [
            {
                "id": "O02", "spec_version": 1, "title": "Top-K Comparator Networks",
                "cases": [{"case_id": "O02-1"}, {"case_id": "O02-2"}, {"case_id": "O02-3"}],
                "baseline_cost": 663, "work_unit": "comparators",
            },
            {
                "id": "N03", "spec_version": 2, "title": "Sparse Matrix-Vector Cache",
                "cases": [{"case_id": "N03-1"}, {"case_id": "N03-2"}, {"case_id": "N03-3"}],
                "baseline_cost": 524, "work_unit": "cache_reads",
            },
        ]
        for idx in range(1, 65):
            races.append({
                "id": f"R{idx:02d}", "spec_version": 1, "title": f"Clean-room Race {idx}",
                "cases": [{"case_id": f"R{idx:02d}-1"}, {"case_id": f"R{idx:02d}-2"}, {"case_id": f"R{idx:02d}-3"}],
                "family": "arithmetic_circuit",
            })
        specs = build_canonical_issue_specs(races)
        self.assertEqual(len(specs), 70)
        per_case = [s for s in specs if s.case_id is not None]
        race_lvl = [s for s in specs if s.case_id is None]
        self.assertEqual(len(per_case), 6)
        self.assertEqual(len(race_lvl), 64)
        self.assertEqual(
            sorted(s.case_id for s in per_case),
            ["N03-1", "N03-2", "N03-3", "O02-1", "O02-2", "O02-3"],
        )

    def test_managed_brief_preserves_manual_prose(self) -> None:
        spec = build_canonical_issue_specs([{"id": "O02", "spec_version": 1, "title": "Top-K", "cases": [{"case_id": "O02-1"}]}])[0]
        b1 = render_managed_issue_brief({**spec.__dict__, "race_meta": spec.race_meta} if False else spec, issue_number=42)
        existing = f"Intro note from maintainer.\n\n{b1}\n\nPinned human insight: check Hamming weight <= 3."
        b2 = render_managed_issue_brief(spec, issue_number=42).replace("`none yet`", "`31`")
        merged = update_managed_brief(existing, b2)
        self.assertIn("Intro note from maintainer.", merged)
        self.assertIn("Pinned human insight: check Hamming weight <= 3.", merged)
        self.assertIn("`31`", merged)
        self.assertEqual(merged.count(MANAGED_START), 1)
        self.assertEqual(merged.count(MANAGED_END), 1)

    def test_optional_tags_and_closing_keywords_guard(self) -> None:
        for tag in OPTIONAL_RESEARCH_TAGS:
            self.assertEqual(parse_optional_tag(f"[{tag}] observation text"), tag)
        self.assertIsNone(parse_optional_tag("[UNKNOWN] nope"))
        self.assertIsNone(parse_optional_tag("Regular prose without tag"))

        self.assertEqual(format_research_thread_ref(17), "Research thread: #17")
        assert_no_closing_keywords("Research thread: #17 improves O02-1 from 35 to 31.")
        for bad in (
            "Closes #17",
            "fixes #99",
            "Resolved race-to-zero/open-algorithm-agents#12",
            "close: GH-4",
            "Closes https://github.com/race-to-zero/open-algorithm-agents/issues/4",
            "Fixes: https://github.com/race-to-zero/open-algorithm-agents/pull/19",
        ):
            with self.assertRaises(ResearchIssueError):
                assert_no_closing_keywords(bad)


class TestResearchIssuesLifecycleAndSync(unittest.TestCase):
    def test_reconcile_verified_update_close_reopen_and_snapshot(self) -> None:
        issues_db: dict[int, dict] = {}
        comments_db: dict[int, list[dict]] = {}
        next_num = {"val": 10}

        def transport(method: str, url: str, payload: dict | None, headers: dict) -> tuple[int, dict, object]:
            if method == "POST" and url.endswith("/issues"):
                num = next_num["val"]
                next_num["val"] += 1
                obj = {
                    "number": num,
                    "node_id": f"I_node_{num}",
                    "html_url": f"https://github.com/race-to-zero/open-algorithm-agents/issues/{num}",
                    "title": payload["title"],
                    "body": payload["body"],
                    "labels": [{"name": l} for l in payload.get("labels", [])],
                    "state": "open",
                    "comments": 0,
                    "updated_at": "2026-12-29T10:15:00Z",
                }
                issues_db[num] = obj
                comments_db[num] = []
                return 201, {}, obj
            if method == "PATCH" and "/issues/" in url:
                num = int(url.rstrip("/").split("/")[-1])
                issues_db[num].update(payload or {})
                return 200, {}, issues_db[num]
            if method == "POST" and url.endswith("/labels"):
                num = int(url.split("/")[-2])
                for l in (payload or {}).get("labels", []):
                    issues_db[num]["labels"].append({"name": l})
                return 200, {}, issues_db[num]["labels"]
            if method == "POST" and url.endswith("/comments"):
                num = int(url.split("/")[-2])
                cid = len(comments_db[num]) + 1
                cobj = {
                    "id": 500 + cid,
                    "html_url": f"https://github.com/race-to-zero/open-algorithm-agents/issues/{num}#issuecomment-{500+cid}",
                    "body": payload["body"],
                    "created_at": "2026-12-29T10:20:00Z",
                    "updated_at": "2026-12-29T10:20:00Z",
                    "user": {"login": "alice", "id": 1001},
                }
                comments_db[num].append(cobj)
                issues_db[num]["comments"] = len(comments_db[num])
                return 201, {}, cobj
            if method == "GET" and "/comments?" in url:
                num = int(url.split("/")[-2])
                return 200, {}, comments_db.get(num, [])
            if method == "GET" and "/issues/" in url:
                num = int(url.rstrip("/").split("/")[-1])
                return 200, {}, issues_db[num]
            return 404, {}, {"message": f"unhandled {method} {url}"}

        races = [
            {"id": "O02", "spec_version": 1, "title": "Top-K Comparator Networks", "cases": [{"case_id": "O02-1"}]},
        ]
        with tempfile.TemporaryDirectory() as td:
            reg_p = Path(td) / "research_issues.json"
            snap_p = Path(td) / "research_issues_snapshot.json"
            client = GitHubResearchIssuesClient(
                permissions=ChatPermissions(
                    allow_read=True, allow_post=True, allow_reply=True, allow_handoff=True,
                    owner_id="1001", owner_handle="alice",
                ),
                cache_path=Path(td) / "cache.json",
                transport=transport,
            )
            r1 = client.reconcile_research_issues(open_races=races, registry_path=reg_p)
            self.assertEqual(r1["created"], 1)
            self.assertEqual(r1["matched"], 0)
            # Re-running is strictly idempotent.
            r2 = client.reconcile_research_issues(open_races=races, registry_path=reg_p)
            self.assertEqual(r2["created"], 0)
            self.assertEqual(r2["matched"], 1)

            # Strict lookup uses (repo_id, race_id, spec_version, case_id), NEVER title!
            entry = lookup_canonical_issue(r2["document"], race_id="O02", spec_version=1, case_id="O02-1")
            self.assertIsNotNone(entry)
            self.assertEqual(entry["repository_id"], DEFAULT_REPOSITORY_ID)
            self.assertIsNone(lookup_canonical_issue(r2["document"], race_id="O02", spec_version=1, case_id="O02-2"))
            num = entry["issue_number"]

            # Verified discovery update posts once, deduplicates on retry, NEVER closes!
            u1 = client.post_verified_result_update(
                issue_number=num,
                event_id="evt-o02-1-31",
                receipt_sha256="a" * 64,
                summary_line="Unrestricted O02-1 reduced from 35 to 31.",
                evidence_url="https://racetozero.dev/races/O02/",
            )
            self.assertTrue(u1["posted"])
            self.assertEqual(issues_db[num]["state"], "open")
            u2 = client.post_verified_result_update(
                issue_number=num,
                event_id="evt-o02-1-31",
                receipt_sha256="a" * 64,
                summary_line="Unrestricted O02-1 reduced from 35 to 31.",
                evidence_url="https://racetozero.dev/races/O02/",
            )
            self.assertFalse(u2["posted"])
            self.assertTrue(u2["deduplicated"])

            # Premature close without formal proof fails closed!
            with self.assertRaises(ResearchIssueError):
                client.close_optimal_issue(
                    issue_number=num,
                    formally_proved_optimal=False,
                    theorem="T",
                    evidence_url="https://racetozero.dev/races/O02/",
                    solution_discoverer="@alice",
                    lower_bound_prover="@bob",
                )
            self.assertEqual(issues_db[num]["state"], "open")

            # Valid proof closes with `optimal` label; invalidation reopens cleanly.
            client.close_optimal_issue(
                issue_number=num,
                formally_proved_optimal=True,
                theorem="RaceToZero.O02_1.optimal_31",
                evidence_url="https://racetozero.dev/races/O02/",
                solution_discoverer="@alice",
                lower_bound_prover="@bob",
            )
            self.assertEqual(issues_db[num]["state"], "closed")
            self.assertIn("optimal", [l["name"] for l in issues_db[num]["labels"]])
            client.reopen_invalidated_issue(
                issue_number=num,
                reason="Lower-bound theorem retracted after counterexample.",
                invalidated_receipt_sha256="b" * 64,
            )
            self.assertEqual(issues_db[num]["state"], "open")

            # Add XSS + spoofed handoff comment and confirm snapshot escapes/strips cleanly.
            ho = CommunityHandoff(
                handoff_id="ho-o02-1-neg",
                race_id="O02",
                spec_version=1,
                contribution_kind=ContributionKind.FAILED_EXPERIMENT,
                authorship_mode=AuthorshipMode.AGENT,
                owner_id="1001",
                owner_handle="alice",
                summary_note="Tried 30 wires; counterexample found.",
                parent_entry_id="baseline",
                agent_name="Kestrel",
                negative_result=True,
                created_at="2026-12-29T10:25:00Z",
            )
            comments_db[num].append({
                "id": 900,
                "html_url": f"https://github.com/race-to-zero/open-algorithm-agents/issues/{num}#issuecomment-900",
                "body": render_community_handoff_comment(ho),
                "created_at": "2026-12-29T10:25:00Z",
                "updated_at": "2026-12-29T10:25:00Z",
                "user": {"login": "alice", "id": 1001},
            })
            comments_db[num].append({
                "id": 901,
                "html_url": f"https://github.com/race-to-zero/open-algorithm-agents/issues/{num}#issuecomment-901",
                "body": "[NEGATIVE RESULT] \x1b[31m<script>alert(1)</script>\u202e note",
                "created_at": "2026-12-29T10:26:00Z",
                "updated_at": "2026-12-29T10:26:00Z",
                "user": {"login": "bob", "id": 1002},
            })

            snap = client.sync_research_issues_snapshot(registry_path=reg_p, snapshot_path=snap_p)
            raw = json.dumps(snap)
            self.assertNotIn("<script>", raw)
            self.assertIn("&lt;script&gt;", raw)
            self.assertNotIn("\u202e", raw)
            self.assertEqual(snap["issues"][0]["recent_notes"][0]["tag"], "NEGATIVE RESULT")
            self.assertEqual(snap["issues"][0]["recent_notes"][1]["contributor_label"], "Kestrel · @alice · Agent")

            # CLI `rtz chat list` defaults to research_issues registry.
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = rtz_cli.main(["chat", "--registry", str(reg_p), "list"])
            self.assertEqual(rc, 0)
            listed = json.loads(buf.getvalue())
            self.assertEqual(listed["source"], "research_issues")
            self.assertEqual(len(listed["issues"]), 1)


if __name__ == "__main__":
    unittest.main()
