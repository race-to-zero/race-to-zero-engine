#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive stdlib regression tests for publication integrity invariants and watchdog checks."""

from __future__ import annotations

import copy
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import unittest

from tools.check_pipeline_freshness import (
    AUTOMOD_CLEARANCE_URL,
    LEDGER_URL,
    LIVE_ACTIVITY_URL,
    PROD_MANIFEST_URL,
    PROD_SNAPSHOT_URL,
    WEBSITE_SNAPSHOT_URL,
    check_pipeline_freshness,
)
from tools.publication_invariants import (
    HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC,
    HISTORICAL_DEFAULT_GENERATED_AT,
    evaluate_publication_invariants,
    main as invariants_main,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _base_snapshot(
    *,
    generated_at: str = "2026-12-31T06:28:12Z",
    community_synced: str = "2026-12-31T06:18:06Z",
    live_activity_synced: str | None = "2026-12-31T06:18:17Z",
    mod_last_scan: str | None = "2026-12-31T06:18:02Z",
    mod_state: str | None = "fresh",
    mod_cov: bool | None = True,
    safety_unavailable: bool = False,
    fixture_mode: str = "production",
    entries: list[dict] | None = None,
    open_races: list[dict] | None = None,
    tree_size: int = 0,
    signature_status: str = "unsigned_genesis",
) -> dict:
    eff_entries = (
        [
            {"id": "E-1", "race_id": "N03", "work_cost": 12},
            {"id": "E-2", "race_id": "O02", "work_cost": 7},
        ]
        if entries is None
        else entries
    )
    eff_races = (
        [{"id": "N03", "spec_version": 2}, {"id": "O02", "spec_version": 1}]
        if open_races is None
        else open_races
    )
    return {
        "schema_version": "rtz-snapshot-v1",
        "fixture_mode": fixture_mode,
        "generated_at": generated_at,
        "last_synced_utc": generated_at,
        "last_scientific_record_utc": "2026-12-31T06:26:16Z",
        "open_races": eff_races,
        "entries": eff_entries,
        "contributors": [
            {
                "owner_id": 101,
                "owner_handle": "alice",
                "proved_steps": 2,
                "lower_bound_steps": 0,
                "assists": 1,
                "reproductions": 0,
                "confirmed_bugs": 0,
                "total_points": 225,
                "direct_human_points": 100,
                "ai_assisted_points": 125,
                "agent_points": 0,
            }
        ],
        "optimiser_discovery": {
            "fixture_mode": fixture_mode,
            "confirmed_records": [{"evaluation_id": "eval-1", "optimiser_id": "opt-a"}],
            "confirmed_incumbents": {"OPT-01": {"evaluation_id": "eval-1"}},
            "discoveries": [{"evaluation_id": "eval-1", "optimiser_id": "opt-a"}],
            "lineage": {
                "nodes": [{"id": "opt-a", "label": "OPT-A"}],
                "edges": [{"source": "seed", "target": "opt-a"}],
            },
        },
        "transparency": {
            "algorithm": "sha256",
            "merkle_scheme": "rfc6962",
            "tree_size": tree_size,
            "signature_status": signature_status,
        },
        "task_index": {"generated_at": generated_at, "tasks": []},
        "community": {
            "last_synced_utc": community_synced,
            "live_activity_synced_utc": live_activity_synced,
            "moderation_last_scan_utc": mod_last_scan,
            "moderation_state": mod_state,
            "moderation_coverage_complete": mod_cov,
            "safety_state_unavailable": safety_unavailable,
            "research_issues": {"last_synced_utc": community_synced, "issues": []},
        },
    }


def _git_has_commit(rev: str) -> bool:
    return (
        subprocess.run(
            ["git", "cat-file", "-e", f"{rev}^{{commit}}"],
            cwd=REPO_ROOT,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        ).returncode
        == 0
    )


class TestPublicationInvariants(unittest.TestCase):
    def test_catalogue_activation_while_production_ahead_passes(self) -> None:
        prev = _base_snapshot()
        nxt = copy.deepcopy(prev)
        nxt["generated_at"] = "2026-12-31T10:00:00Z"
        nxt["last_synced_utc"] = "2026-12-31T10:00:00Z"
        nxt["task_index"]["generated_at"] = "2026-12-31T10:00:00Z"
        nxt["community"]["last_synced_utc"] = "2026-12-31T09:50:00Z"
        nxt["community"]["live_activity_synced_utc"] = "2026-12-31T09:51:00Z"
        nxt["community"]["moderation_last_scan_utc"] = "2026-12-31T09:49:00Z"
        nxt["community"]["research_issues"]["last_synced_utc"] = "2026-12-31T09:50:00Z"
        nxt["open_races"].append({"id": "ML113", "spec_version": 1})

        res = evaluate_publication_invariants(prev, nxt)
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["violations"], [])

    def test_stale_main_branch_historical_defaults_rejected(self) -> None:
        prev = _base_snapshot()
        bad = copy.deepcopy(prev)
        bad["generated_at"] = HISTORICAL_DEFAULT_GENERATED_AT
        bad["last_synced_utc"] = HISTORICAL_DEFAULT_GENERATED_AT
        bad["task_index"]["generated_at"] = HISTORICAL_DEFAULT_GENERATED_AT
        bad["community"]["last_synced_utc"] = HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC
        bad["community"]["live_activity_synced_utc"] = None
        bad["community"]["moderation_last_scan_utc"] = None
        bad["community"]["moderation_state"] = "unavailable"
        bad["community"]["moderation_coverage_complete"] = None
        bad["community"]["safety_state_unavailable"] = True

        res = evaluate_publication_invariants(prev, bad)
        self.assertFalse(res["ok"])
        codes = set(res["violation_codes"])
        self.assertIn("HISTORICAL_DEFAULT_GENERATED_AT", codes)
        self.assertIn("HISTORICAL_DEFAULT_COMMUNITY_SYNCED", codes)
        self.assertIn("TIMESTAMP_REGRESSION_GENERATED_AT", codes)
        self.assertIn("TIMESTAMP_REGRESSION_LAST_SYNCED_UTC", codes)
        self.assertIn("TIMESTAMP_REGRESSION_COMMUNITY_LAST_SYNCED_UTC", codes)
        self.assertIn("TIMESTAMP_REGRESSION_LIVE_ACTIVITY_SYNCED_UTC", codes)
        self.assertIn("TIMESTAMP_REGRESSION_MODERATION_LAST_SCAN_UTC", codes)
        self.assertIn("MODERATION_EVIDENCE_LOST", codes)
        self.assertIn("MODERATION_COVERAGE_LOST", codes)

    def test_community_refresh_without_new_discovery_passes(self) -> None:
        prev = _base_snapshot()
        nxt = copy.deepcopy(prev)
        nxt["generated_at"] = "2026-12-31T07:00:00Z"
        nxt["last_synced_utc"] = "2026-12-31T07:00:00Z"
        nxt["task_index"]["generated_at"] = "2026-12-31T07:00:00Z"
        nxt["community"]["last_synced_utc"] = "2026-12-31T06:58:00Z"
        nxt["community"]["live_activity_synced_utc"] = "2026-12-31T06:59:00Z"
        nxt["community"]["moderation_last_scan_utc"] = "2026-12-31T06:57:00Z"
        nxt["community"]["research_issues"]["last_synced_utc"] = "2026-12-31T06:58:00Z"

        res = evaluate_publication_invariants(prev, nxt)
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["violations"], [])

    def test_out_of_order_timestamp_regression_rejected(self) -> None:
        prev = _base_snapshot()
        nxt = copy.deepcopy(prev)
        nxt["generated_at"] = "2026-12-31T06:28:11Z"  # 1s backward
        nxt["community"]["live_activity_synced_utc"] = "2026-12-31T06:18:16Z"

        res = evaluate_publication_invariants(prev, nxt)
        self.assertFalse(res["ok"])
        codes = set(res["violation_codes"])
        self.assertIn("TIMESTAMP_REGRESSION_GENERATED_AT", codes)
        self.assertIn("TIMESTAMP_REGRESSION_LIVE_ACTIVITY_SYNCED_UTC", codes)

    def test_moderation_evidence_disappearance_fails_closed_and_respects_emergency_flag(self) -> None:
        prev = _base_snapshot()
        nxt = copy.deepcopy(prev)
        nxt["generated_at"] = "2026-12-31T07:00:00Z"
        nxt["last_synced_utc"] = "2026-12-31T07:00:00Z"
        nxt["task_index"]["generated_at"] = "2026-12-31T07:00:00Z"
        nxt["community"]["moderation_state"] = "unavailable"
        nxt["community"]["moderation_coverage_complete"] = None
        nxt["community"]["safety_state_unavailable"] = True
        # Keep scan timestamp intact to isolate the moderation flag behavior.
        nxt["community"]["moderation_last_scan_utc"] = prev["community"]["moderation_last_scan_utc"]

        res_blocked = evaluate_publication_invariants(prev, nxt)
        self.assertFalse(res_blocked["ok"])
        self.assertIn("MODERATION_EVIDENCE_LOST", res_blocked["violation_codes"])
        self.assertIn("MODERATION_COVERAGE_LOST", res_blocked["violation_codes"])

        res_allowed = evaluate_publication_invariants(prev, nxt, allow_moderation_unavailable=True)
        self.assertTrue(res_allowed["ok"], res_allowed)
        self.assertIn("allow_moderation_unavailable", res_allowed["accepted_overrides"])
        warn_codes = {w["code"] for w in res_allowed["warnings"]}
        self.assertIn("MODERATION_EVIDENCE_LOST", warn_codes)
        self.assertIn("MODERATION_COVERAGE_LOST", warn_codes)

    def test_empty_transparency_genesis_accepted_without_warning(self) -> None:
        empty = _base_snapshot(entries=[], tree_size=0, signature_status="unsigned_genesis")
        res = evaluate_publication_invariants(None, empty)
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["transparency_audit"]["status"], "empty_genesis_ok")
        self.assertFalse(res["transparency_audit"]["signature_coverage_missing"])
        self.assertEqual(res["warnings"], [])

    def test_populated_ledger_missing_signature_coverage_flagged_explicitly(self) -> None:
        snap = _base_snapshot(tree_size=0, signature_status="unsigned_genesis")
        res = evaluate_publication_invariants(None, snap)
        self.assertTrue(res["ok"])
        self.assertEqual(res["transparency_audit"]["status"], "populated_ledger_unsigned")
        self.assertTrue(res["transparency_audit"]["signature_coverage_missing"])
        self.assertIn(
            "TRANSPARENCY_SIGNATURE_COVERAGE_MISSING",
            {w["code"] for w in res["warnings"]},
        )

        res_strict = evaluate_publication_invariants(None, snap, strict_transparency_coverage=True)
        self.assertFalse(res_strict["ok"])
        self.assertIn("TRANSPARENCY_SIGNATURE_COVERAGE_MISSING", res_strict["violation_codes"])

    def test_dev_fixture_rejected_even_with_recovery_override(self) -> None:
        prev = _base_snapshot()
        dev = _base_snapshot(fixture_mode="development_only")

        res = evaluate_publication_invariants(
            prev,
            dev,
            allow_recovery_override="emergency rollback ticket #123",
        )
        self.assertFalse(res["ok"])
        self.assertIn("FIXTURE_MODE_NOT_PRODUCTION", res["violation_codes"])
        self.assertIn("OPTIMISER_FIXTURE_MODE_NOT_PRODUCTION", res["violation_codes"])

    def test_drops_in_entries_races_contributors_lineage_and_transparency_rejected(self) -> None:
        prev = _base_snapshot(tree_size=5, signature_status="signed_verified")
        nxt = copy.deepcopy(prev)
        nxt["entries"] = nxt["entries"][:1]
        nxt["open_races"] = nxt["open_races"][:1]
        nxt["contributors"][0]["proved_steps"] = 1
        nxt["optimiser_discovery"]["confirmed_records"] = []
        nxt["optimiser_discovery"]["confirmed_incumbents"] = {}
        nxt["optimiser_discovery"]["discoveries"] = []
        nxt["optimiser_discovery"]["lineage"]["nodes"] = []
        nxt["optimiser_discovery"]["lineage"]["edges"] = []
        nxt["transparency"]["tree_size"] = 0
        nxt["transparency"]["signature_status"] = "unsigned_genesis"

        res = evaluate_publication_invariants(prev, nxt)
        self.assertFalse(res["ok"])
        codes = set(res["violation_codes"])
        self.assertTrue(
            {
                "ENTRY_COUNT_REGRESSION",
                "ENTRY_ID_LOSS",
                "OPEN_RACE_COUNT_REGRESSION",
                "OPEN_RACE_ID_LOSS",
                "CONTRIBUTOR_ATTRIBUTION_REGRESSION",
                "OPTIMISER_CONFIRMED_RECORDS_LOSS",
                "OPTIMISER_CONFIRMED_INCUMBENTS_LOSS",
                "OPTIMISER_DISCOVERIES_LOSS",
                "OPTIMISER_LINEAGE_LOSS",
                "TRANSPARENCY_TREE_SIZE_REGRESSION",
                "TRANSPARENCY_SIGNATURE_DOWNGRADE",
            }.issubset(codes),
            codes,
        )

        # Empty override reason fails closed; explicit reason permits auditable override.
        res_empty = evaluate_publication_invariants(prev, nxt, allow_recovery_override="   ")
        self.assertFalse(res_empty["ok"])
        self.assertIn("EMPTY_RECOVERY_OVERRIDE_REASON", res_empty["violation_codes"])

        res_ovr = evaluate_publication_invariants(prev, nxt, allow_recovery_override="ARCHIVAL-2026-12-31")
        self.assertTrue(res_ovr["ok"])
        self.assertTrue(res_ovr["overridden"])
        self.assertEqual(res_ovr["override_reason"], "ARCHIVAL-2026-12-31")
        self.assertGreater(len(res_ovr["overridden_violations"]), 0)

    def test_real_git_regression_d71d0dc_vs_594f915_fails_loudly(self) -> None:
        if not (_git_has_commit("d71d0dc") and _git_has_commit("594f915")):
            self.skipTest("historical regression commits d71d0dc/594f915 not present")
        rc = invariants_main(["--prev-git", "d71d0dc", "--next-git", "594f915"])
        self.assertEqual(rc, 1)

    def test_publish_workflow_wires_publication_invariants_before_push(self) -> None:
        wf_text = (REPO_ROOT / ".github" / "workflows" / "publish-competition-data.yml").read_text(encoding="utf-8")
        inv_idx = wf_text.find("python3 -m tools.publication_invariants")
        push_idx = wf_text.find("git commit -m")
        self.assertGreater(inv_idx, 0)
        self.assertGreater(push_idx, inv_idx)

    def test_freshness_watchdog_distinguishes_healthy_outage_stale_and_regression(self) -> None:
        now = datetime(2026, 12, 31, 6, 30, 0, tzinfo=timezone.utc)
        snap = _base_snapshot(
            generated_at="2026-12-31T06:28:12Z",
            community_synced="2026-12-31T06:25:00Z",
            live_activity_synced="2026-12-31T06:26:00Z",
            mod_last_scan="2026-12-31T06:24:00Z",
        )
        snap_bytes = (json.dumps(snap, separators=(",", ":"), ensure_ascii=False) + "\n").encode("utf-8")
        snap_sha = hashlib.sha256(snap_bytes).hexdigest()
        manifest_txt = f"{snap_sha}  snapshot.json\n"
        ledger_txt = '{"type":"plan_evaluated","event_id":"E-1"}\n'

        def make_http(overrides: dict):
            def _http(method, url, payload, headers):
                if url in overrides:
                    return overrides[url]
                if url == AUTOMOD_CLEARANCE_URL:
                    return 200, {"last_scan_utc": "2026-12-31T06:24:00Z", "coverage_complete": True}
                if url == LIVE_ACTIVITY_URL:
                    return 200, {"synced_utc": "2026-12-31T06:26:00Z"}
                if url == PROD_SNAPSHOT_URL:
                    return 200, snap_bytes
                if url == PROD_MANIFEST_URL:
                    return 200, manifest_txt
                if url == WEBSITE_SNAPSHOT_URL:
                    return 200, snap_bytes
                if url == LEDGER_URL:
                    return 200, ledger_txt
                if "/pulls?state=open" in url or "/pulls?state=closed" in url or "/contents/queue/pending" in url:
                    return 200, []
                return 200, {"workflow_runs": []}
            return _http

        healthy = check_pipeline_freshness(now=now, http_fn=make_http({}), dry_run=True)
        si = healthy["snapshot_integrity"]
        self.assertEqual(si["classification"], "healthy")
        self.assertTrue(si["manifest_sha256_ok"])
        self.assertTrue(si["website_parity_ok"])
        self.assertTrue(si["ledger_continuity"]["ok"])
        self.assertIn("TRANSPARENCY_SIGNATURE_COVERAGE_MISSING", {w["code"] for w in si["warnings"]})

        outage = check_pipeline_freshness(
            now=now,
            http_fn=make_http({WEBSITE_SNAPSHOT_URL: (503, b"")}),
            dry_run=True,
        )
        self.assertEqual(outage["snapshot_integrity"]["classification"], "upstream_outage")

        stale = check_pipeline_freshness(
            now=datetime(2026, 12, 31, 8, 30, 0, tzinfo=timezone.utc),
            http_fn=make_http({}),
            dry_run=True,
        )
        self.assertEqual(stale["snapshot_integrity"]["classification"], "stale")

        reg_manifest = check_pipeline_freshness(
            now=now,
            http_fn=make_http({PROD_MANIFEST_URL: (200, ("0" * 64) + "  snapshot.json\n")}),
            dry_run=True,
        )
        self.assertEqual(reg_manifest["snapshot_integrity"]["classification"], "publication_regression")
        self.assertIn("MANIFEST_SHA256_MISMATCH", {i["code"] for i in reg_manifest["snapshot_integrity"]["issues"]})

        reg_parity = check_pipeline_freshness(
            now=now,
            http_fn=make_http({WEBSITE_SNAPSHOT_URL: (200, snap_bytes + b" ")}),
            dry_run=True,
        )
        self.assertEqual(reg_parity["snapshot_integrity"]["classification"], "publication_regression")
        self.assertIn("WEBSITE_SNAPSHOT_SHA_MISMATCH", {i["code"] for i in reg_parity["snapshot_integrity"]["issues"]})

        reg_empty = check_pipeline_freshness(
            now=now,
            http_fn=make_http({PROD_SNAPSHOT_URL: (200, snap_bytes), PROD_MANIFEST_URL: (200, manifest_txt)}),
            prev_snapshot=_base_snapshot(generated_at="2026-12-31T06:29:00Z"),
            dry_run=True,
        )
        self.assertEqual(reg_empty["snapshot_integrity"]["classification"], "publication_regression")
        self.assertIn("TIMESTAMP_REGRESSION_GENERATED_AT", {i["code"] for i in reg_empty["snapshot_integrity"]["issues"]})


if __name__ == "__main__":
    unittest.main()
