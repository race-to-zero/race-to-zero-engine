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
    PER_CASE_FLAGSHIP_RACES,
    ResearchIssueError,
    assert_no_closing_keywords,
    build_canonical_issue_specs,
    build_milestone1_dry_run_plan,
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
    def test_one_to_one_per_case_canonical_issue_specs(self) -> None:
        races = [
            {
                "id": "O02", "spec_version": 1, "title": "Top-k network",
                "cases": [
                    {"case_id": "O02-1", "search_space_status": "open", "spec_data": {"width": 16, "top_k": 3}},
                    {"case_id": "O02-2", "search_space_status": "verifier_limited", "spec_data": {"width": 32, "top_k": 5}},
                    {"case_id": "O02-3", "search_space_status": "potentially_verifier_limited", "spec_data": {"width": 64, "top_k": 7}},
                ],
                "baseline_cost": 663, "work_unit": "comparators", "checker_family": "ComparatorNetwork",
            },
            {
                "id": "N03", "spec_version": 2, "title": "Sparse matrix times vector",
                "cases": [
                    {"case_id": "N03-1", "spec_data": {"num_rows": 16, "cache_capacity": 5}},
                    {"case_id": "N03-2", "spec_data": {"num_rows": 24, "cache_capacity": 6}},
                    {"case_id": "N03-3", "spec_data": {"num_rows": 32, "cache_capacity": 8}},
                ],
                "baseline_cost": 524, "work_unit": "cache_reads", "checker_family": "PermutationCache",
            },
        ]
        for idx in range(1, 21):
            races.append({
                "id": f"R{idx:02d}", "spec_version": 1, "title": f"Clean-room Race {idx}",
                "cases": [
                    {"case_id": f"R{idx:02d}-1", "spec_data": {"num_inputs": 4}},
                    {"case_id": f"R{idx:02d}-2", "spec_data": {"num_inputs": 6}},
                    {"case_id": f"R{idx:02d}-3", "spec_data": {"num_inputs": 8}},
                ],
                "checker_family": "ArithmeticCircuit",
            })
        specs = build_canonical_issue_specs(races)
        self.assertEqual(len(specs), 66)
        self.assertTrue(all(s.case_id is not None for s in specs))
        self.assertEqual(len({(s.race_id, s.spec_version, s.case_id) for s in specs}), 66)
        o02_specs = {s.case_id: s for s in specs if s.race_id == "O02"}
        self.assertEqual(o02_specs["O02-1"].title, "[O02-1 v1] Top-k network -- width=16, top_k=3")
        self.assertNotIn("verifier-limited", o02_specs["O02-1"].labels)
        self.assertNotIn("potentially-verifier-limited", o02_specs["O02-1"].labels)
        self.assertIn("verifier-limited", o02_specs["O02-2"].labels)
        self.assertIn("potentially-verifier-limited", o02_specs["O02-3"].labels)
        # Rule B: verifier_limited / formally_optimal / closed carry explicit DO NOT TARGET banner.
        self.assertNotIn("DO NOT TARGET WITH ALGORITHM SEARCH", render_managed_issue_brief(o02_specs["O02-1"], issue_number=4))
        self.assertIn("DO NOT TARGET WITH ALGORITHM SEARCH", render_managed_issue_brief(o02_specs["O02-2"], issue_number=5))
        self.assertNotIn("DO NOT TARGET WITH ALGORITHM SEARCH", render_managed_issue_brief(o02_specs["O02-3"], issue_number=6))
        opt_spec = build_canonical_issue_specs([{
            "id": "X01", "spec_version": 1, "title": "Solved", "lifecycle_state": "formally_optimal",
            "cases": [{"case_id": "X01-1", "search_space_status": "formally_optimal"}],
        }])[0]
        self.assertIn("DO NOT TARGET WITH ALGORITHM SEARCH", render_managed_issue_brief(opt_spec, issue_number=99))

        # Explicit legacy per_case_races override remains supported.
        legacy = build_canonical_issue_specs(races, per_case_races=PER_CASE_FLAGSHIP_RACES)
        self.assertEqual(len(legacy), 26)
        self.assertEqual(len([s for s in legacy if s.case_id is not None]), 6)
        self.assertEqual(len([s for s in legacy if s.case_id is None]), 20)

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
                patch = dict(payload or {})
                if "labels" in patch:
                    issues_db[num]["labels"] = [{"name": l} for l in patch.pop("labels")]
                issues_db[num].update(patch)
                return 200, {}, issues_db[num]
            if method == "DELETE" and "/labels/" in url:
                num = int(url.split("/")[-3])
                target_lbl = url.rsplit("/", 1)[-1]
                issues_db[num]["labels"] = [
                    l for l in issues_db[num]["labels"] if l["name"] != target_lbl
                ]
                return 200, {}, issues_db[num]["labels"]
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

            # Valid proof closes with `optimal` + `status:formally-optimal` and removes `status:open-for-search`/`open`.
            issues_db[num]["labels"].append({"name": "status:open-for-search"})
            # Non-standard axiom and mismatched bounds MUST fail closed.
            with self.assertRaises(ResearchIssueError):
                client.close_optimal_issue(
                    issue_number=num,
                    formally_proved_optimal=True,
                    theorem="RaceToZero.O02_1.optimal_31",
                    evidence_url="https://racetozero.dev/races/O02/",
                    solution_discoverer="@alice",
                    lower_bound_prover="@bob",
                    axioms=["sorryAx"],
                )
            with self.assertRaises(ResearchIssueError):
                client.close_optimal_issue(
                    issue_number=num,
                    formally_proved_optimal=True,
                    theorem="RaceToZero.O02_1.optimal_31",
                    evidence_url="https://racetozero.dev/races/O02/",
                    solution_discoverer="@alice",
                    lower_bound_prover="@bob",
                    upper_bound=32,
                    lower_bound=31,
                )
            client.close_optimal_issue(
                issue_number=num,
                formally_proved_optimal=True,
                theorem="RaceToZero.O02_1.optimal_31",
                evidence_url="https://racetozero.dev/races/O02/",
                solution_discoverer="@alice",
                lower_bound_prover="@bob",
                axioms=["propext", "Classical.choice", "Quot.sound"],
                replay_command="cd checkers/lean && lake build && python3 check_axioms.py",
                archive_url="https://racetozero.dev/archive/",
                upper_bound=31,
                lower_bound=31,
                attribution_note="Shipped reference (0 pts) — formally verified optimal under v1 contract",
            )
            self.assertEqual(issues_db[num]["state"], "closed")
            lbls_opt = {l["name"] for l in issues_db[num]["labels"]}
            self.assertIn("optimal", lbls_opt)
            self.assertIn("status:formally-optimal", lbls_opt)
            self.assertNotIn("status:open-for-search", lbls_opt)
            self.assertNotIn("open", lbls_opt)
            opt_body = comments_db[num][-1]["body"]
            self.assertIn("https://racetozero.dev/archive/", opt_body)
            self.assertIn("lake build", opt_body)
            self.assertIn("Classical.choice", opt_body)
            self.assertIn("upper=`31`, lower=`31`", opt_body)
            assert_no_closing_keywords(opt_body)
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

            snap = client.sync_research_issues_snapshot(
                registry_path=reg_p,
                snapshot_path=snap_p,
                require_positive_clearance=False,
            )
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

            # Updating briefs syncs title & managed labels while preserving maintainer labels.
            issues_db[num]["labels"].append({"name": "active-research"})
            issues_db[num]["labels"].append({"name": "potentially-verifier-limited"})
            races_upd = [
                {
                    "id": "O02",
                    "spec_version": 1,
                    "title": "Top-k network",
                    "checker_family": "ComparatorNetwork",
                    "cases": [{
                        "case_id": "O02-1",
                        "search_space_status": "open",
                        "lean_theorem": "RaceToZero.O02TopK.checkTopKHammingLeK_sound",
                        "spec_data": {"width": 16, "top_k": 3},
                    }],
                }
            ]
            ru = client.reconcile_research_issues(
                open_races=races_upd, registry_path=reg_p, update_existing_briefs=True
            )
            self.assertEqual(ru["updated"], 1)
            self.assertEqual(issues_db[num]["title"], "[O02-1 v1] Top-k network -- width=16, top_k=3")
            lbl_names = {l["name"] for l in issues_db[num]["labels"]}
            self.assertIn("active-research", lbl_names)
            self.assertIn("family:comparator-network", lbl_names)
            self.assertNotIn("potentially-verifier-limited", lbl_names)
            self.assertIn("checkTopKHammingLeK_sound", issues_db[num]["body"])

            # Closing a demoted race adds `superseded`, removes `open`, sets `not_planned`, zero closing keywords.
            dem = client.close_demoted_issue(
                issue_number=num,
                race_id="A05",
                spec_version=1,
                exclusion_reason="semantic_proxy_excluded",
                required_repair="Replace generic PermutationCache proxy with domain-faithful paged KV cache verifier.",
            )
            self.assertTrue(dem["closed"])
            self.assertEqual(issues_db[num]["state"], "closed")
            self.assertEqual(issues_db[num]["state_reason"], "not_planned")
            dem_lbls = {l["name"] for l in issues_db[num]["labels"]}
            self.assertIn("superseded", dem_lbls)
            self.assertNotIn("open", dem_lbls)
            self.assertIn("challenges/readiness_matrix.json", comments_db[num][-1]["body"])
            assert_no_closing_keywords(comments_db[num][-1]["body"])

    def test_milestone1_brief_fields_and_dry_run_plan(self) -> None:
        races = [
            {
                "race_id": "K04",
                "spec_version": 1,
                "title": "PCA covariance formation",
                "contract_classification": "mathematical_subproblem",
                "executable_scope_note": "Exact 3-input degree-2 monomial circuit (not 128x16 matrix PCA).",
                "work_unit": "Scalar multiplications",
                "checker_family": "ArithmeticCircuit",
                "lean_module": "RaceToZero.Families.ArithmeticCircuit",
                "lean_theorem": "RaceToZero.LowerBoundCerts.k04_1_optimal",
                "cases": [
                    {
                        "case_id": "K04-1",
                        "baseline_cost": 6,
                        "reference_cost": 3,
                        "spec_data": {"num_inputs": 3},
                    }
                ],
            },
            {
                "race_id": "O02",
                "spec_version": 1,
                "title": "Top-k network",
                "contract_classification": "complete_problem",
                "executable_scope_note": "Exact width-16 top-3 comparator network over all inputs.",
                "work_unit": "Compare-exchanges",
                "checker_family": "ComparatorNetwork",
                "cases": [
                    {
                        "case_id": "O02-1",
                        "baseline_cost": 42,
                        "reference_cost": 35,
                        "headroom_status": "HEADROOM_DEMONSTRATED",
                        "spec_data": {"width": 16, "top_k": 3},
                    }
                ],
            },
        ]
        headroom = {
            "cases": [
                {
                    "case_id": "K04-1",
                    "headroom_status": "PROVEN_OPTIMAL",
                    "lower_bound": 3,
                    "lower_bound_status": "proved",
                    "lower_bound_theorem": "RaceToZero.LowerBoundCerts.k04_1_optimal",
                }
            ]
        }
        registry = {
            "schema_version": "rtz-research-issues-v1",
            "repository_id": DEFAULT_REPOSITORY_ID,
            "issues": [
                {"repository_id": DEFAULT_REPOSITORY_ID, "race_id": "K04", "spec_version": 1, "case_id": "K04-1", "issue_number": 47},
                {"repository_id": DEFAULT_REPOSITORY_ID, "race_id": "O02", "spec_version": 1, "case_id": "O02-1", "issue_number": 4},
            ],
        }
        plan = build_milestone1_dry_run_plan(open_races=races, registry=registry, headroom_report=headroom)
        self.assertTrue(plan["dry_run"])
        self.assertEqual(plan["summary"], {"close_optimal_count": 1, "refresh_open_count": 1, "missing_count": 0})
        close_row = plan["to_close_optimal"][0]
        self.assertEqual(close_row["issue_number"], 47)
        self.assertEqual(close_row["add_labels"], ["optimal", "status:formally-optimal"])
        self.assertEqual(close_row["remove_labels"], ["status:open-for-search", "open"])
        self.assertIn("RaceToZero.LowerBoundCerts.k04_1_optimal", close_row["comment_body"])
        self.assertIn("https://racetozero.dev/archive/", close_row["comment_body"])
        self.assertIn("Shipped reference (0 pts)", close_row["comment_body"])
        open_row = plan["to_refresh_open"][0]
        brief = open_row["managed_brief"]
        self.assertIn("`complete_problem`", brief)
        self.assertIn("Exact width-16 top-3 comparator network", brief)
        self.assertIn("`HEADROOM_DEMONSTRATED`", brief)
        self.assertIn("https://racetozero.dev/challenges/O02/v1/reference.sbean", brief)
        self.assertIn("https://racetozero.dev/challenges/O02/v1/baseline.sbean", brief)
        self.assertIn("https://racetozero.dev/challenges/O02/v1/cases.json", brief)
        assert_no_closing_keywords(brief)

    def test_cli_sync_issues_snapshot_accepts_registry_flag(self) -> None:
        import argparse
        from comms.cli import add_chat_subparsers

        with tempfile.TemporaryDirectory() as td:
            perms_p = Path(td) / "perms.json"
            reg_p = Path(td) / "research_issues.json"
            snap_p = Path(td) / "research_issues_snapshot.json"
            parser = argparse.ArgumentParser(prog="rtz-agent")
            sub = parser.add_subparsers(dest="command", required=True)
            p_chat = sub.add_parser("chat")
            add_chat_subparsers(p_chat)
            args = parser.parse_args(
                [
                    "chat",
                    "--permissions-file",
                    str(perms_p),
                    "sync-issues-snapshot",
                    "--registry",
                    str(reg_p),
                    "--snapshot",
                    str(snap_p),
                ]
            )
            self.assertEqual(args.registry, str(reg_p))
            self.assertEqual(args.snapshot, str(snap_p))

    def test_sync_refetches_unchanged_issue_when_cached_notes_empty_after_recovery(self) -> None:
        from datetime import datetime, timezone
        from comms.automod import DEFAULT_POLICY_VERSION, compute_content_sha256
        from comms.github_discussions import ChatPermissions

        now_iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        iss_node = "I_kwDO_1573"
        iss_title = "[ML013-1 v1] Low-rank matrix factorization"
        iss_body = "Research notebook brief."
        cmt_node = "IC_kwDOWlgTcM8AAAAB6d8hLg"
        merge_sha = "057904d9eadccc62fc159720b44892e0cd3c6ff8"
        sbean_sha = "69c5ffb623329accb497a42d5f555f565eb4e7203e81866bf095e84db282da7c"
        thm = "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound"
        cmt_body = (
            "[DISCOVERY] Verified record merged for `ML013 v1` (`ML013-1`)\n"
            "- Discovery ID: `RTZ-001637` (PR #1637)\n"
            f"- Merge commit: `{merge_sha}`\n"
            "- New incumbent cost: **`0`** (baseline `4`, previous incumbent `3`)\n"
            f"- Theorem: `{thm}`\n"
            f"- Canonical Safe Bean SHA-256: `{sbean_sha}`"
        )
        spoof_node = "IC_SPOOF_999"
        comment_fetches = 0

        def _transport(method: str, url: str, payload, headers):
            nonlocal comment_fetches
            del method, payload, headers
            if "/issues?state=open" in url:
                return (
                    200,
                    {},
                    [
                        {
                            "number": 1573,
                            "node_id": iss_node,
                            "title": iss_title,
                            "body": iss_body,
                            "updated_at": now_iso,
                            "comments": 2,
                            "state": "open",
                            "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/1573",
                            "user": {"login": "Chokyotager", "id": 39216971, "type": "User"},
                            "labels": [],
                        }
                    ],
                )
            if "/issues/1573/comments" in url:
                comment_fetches += 1
                return (
                    200,
                    {},
                    [
                        {
                            "id": 8218681646,
                            "node_id": cmt_node,
                            "body": cmt_body,
                            "created_at": now_iso,
                            "updated_at": now_iso,
                            "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/1573#issuecomment-8218681646",
                            "user": {"login": "race-to-zero-publisher[bot]", "id": 375119594, "type": "Bot"},
                        },
                        {
                            "id": 8218689999,
                            "node_id": spoof_node,
                            "body": cmt_body,
                            "created_at": now_iso,
                            "updated_at": now_iso,
                            "html_url": "https://github.com/race-to-zero/open-algorithm-agents/issues/1573#issuecomment-8218689999",
                            "user": {"login": "race-to-zero-publisher[bot]", "id": 999999, "type": "User"},
                        },
                    ],
                )
            return 404, {}, {}

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            reg_p = td_p / "reg.json"
            snap_p = td_p / "snap.json"
            q_p = td_p / "q.json"
            c_p = td_p / "c.json"
            l_p = td_p / "ledger.jsonl"
            l_p.write_text(
                json.dumps(
                    {
                        "type": "plan_evaluated",
                        "proof_verified": True,
                        "is_fixture": False,
                        "discovery_id": "RTZ-001637",
                        "pr_number": 1637,
                        "race_id": "ML013",
                        "spec_version": 1,
                        "case_id": "ML013-1",
                        "work_cost": 0,
                        "theorem": thm,
                        "merge_commit_sha": merge_sha,
                        "canonical_sbean_sha256": sbean_sha,
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            reg_p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-research-issues-v1",
                        "repository": "race-to-zero/open-algorithm-agents",
                        "repository_id": DEFAULT_REPOSITORY_ID,
                        "issues": [
                            {
                                "repository_id": DEFAULT_REPOSITORY_ID,
                                "race_id": "ML013",
                                "spec_version": 1,
                                "case_id": "ML013-1",
                                "issue_number": 1573,
                                "issue_node_id": iss_node,
                                "title": iss_title,
                                "url": "https://github.com/race-to-zero/open-algorithm-agents/issues/1573",
                                "status": "open",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            q_p.write_text(
                json.dumps({"schema_version": "rtz-automod-quarantine-v1", "repository_id": DEFAULT_REPOSITORY_ID, "entries": {}}),
                encoding="utf-8",
            )
            c_p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-automod-clearance-v1",
                        "repository": "race-to-zero/open-algorithm-agents",
                        "repository_id": DEFAULT_REPOSITORY_ID,
                        "policy_version": DEFAULT_POLICY_VERSION,
                        "last_scan_utc": now_iso,
                        "reconciled_publication_count": 1,
                        "coverage_complete": True,
                        "backlog_remaining": False,
                        "partial_failures": [],
                        "warn_after_seconds": 900,
                        "stale_after_seconds": 1800,
                        "entries": {
                            iss_node: {
                                "repository_id": DEFAULT_REPOSITORY_ID,
                                "content_node_id": iss_node,
                                "content_type": "issue",
                                "revision": now_iso,
                                "updated_at": now_iso,
                                "content_sha256": compute_content_sha256(iss_title, iss_body),
                                "policy_version": DEFAULT_POLICY_VERSION,
                                "decision": "ALLOW",
                                "would_enforce_decision": "ALLOW",
                            },
                            cmt_node: {
                                "repository_id": DEFAULT_REPOSITORY_ID,
                                "content_node_id": cmt_node,
                                "content_type": "issue_comment",
                                "revision": now_iso,
                                "updated_at": now_iso,
                                "content_sha256": compute_content_sha256("", cmt_body),
                                "policy_version": DEFAULT_POLICY_VERSION,
                                "decision": "ALLOW",
                                "would_enforce_decision": "ALLOW",
                            },
                            # Even if clearance_index were compromised for spoof_node, SafeCommunityIngestor MUST reject it!
                            spoof_node: {
                                "repository_id": DEFAULT_REPOSITORY_ID,
                                "content_node_id": spoof_node,
                                "content_type": "issue_comment",
                                "revision": now_iso,
                                "updated_at": now_iso,
                                "content_sha256": compute_content_sha256("", cmt_body),
                                "policy_version": DEFAULT_POLICY_VERSION,
                                "decision": "ALLOW",
                                "would_enforce_decision": "ALLOW",
                            },
                        },
                    }
                ),
                encoding="utf-8",
            )
            snap_p.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-research-issues-snapshot-v1",
                        "last_clearance_scan_utc": "2026-12-30T10:00:00Z",
                        "issues": [
                            {
                                "issue_number": 1573,
                                "issue_node_id": iss_node,
                                "content_node_id": iss_node,
                                "revision": now_iso,
                                "comment_count": 2,
                                "recent_notes": [],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            client = GitHubResearchIssuesClient(
                repository="race-to-zero/open-algorithm-agents",
                repository_id=DEFAULT_REPOSITORY_ID,
                permissions=ChatPermissions(allow_read=True),
                token="tok",
                transport=_transport,
            )
            snap = client.sync_research_issues_snapshot(
                registry_path=reg_p,
                snapshot_path=snap_p,
                quarantine_index=q_p,
                clearance_index=c_p,
                verified_ledger_path=l_p,
            )
            self.assertEqual(comment_fetches, 1)
            self.assertEqual(len(snap["issues"]), 1)
            self.assertEqual(len(snap["issues"][0]["recent_notes"]), 1)
            self.assertEqual(snap["issues"][0]["recent_notes"][0]["content_node_id"], cmt_node)
            self.assertEqual(len(snap["recent_activity"]), 1)
            self.assertEqual(snap["recent_activity"][0]["content_node_id"], cmt_node)


if __name__ == "__main__":
    unittest.main()
