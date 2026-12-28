# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for optimiser lineage, anti-gaming attribution, packaging, and CLI routing."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tomllib
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.optimiser_lineage import (
    OptimiserLineageError,
    OptimiserLineageLedger,
    build_lineage_graph,
    compute_non_monetary_credit,
)
from tools.scoring import POINTS_ASSIST, POINTS_REPRODUCTION, UNPAID_FULL_NOTICE
from transparency import cli


def _sha(tag: str) -> str:
    return (tag.encode("utf-8").hex() * 64)[:64]


def _run_cli(argv: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli.main(argv)
    return rc, json.loads(buf.getvalue())


class TestOptimiserLineage(unittest.TestCase):
    def test_pyproject_includes_worker_and_optimisers(self) -> None:
        with (REPO_ROOT / "pyproject.toml").open("rb") as fh:
            data = tomllib.load(fh)
        inc = data["tool"]["setuptools"]["packages"]["find"]["include"]
        for pkg in (
            "challenges*",
            "checkers*",
            "search*",
            "bench*",
            "tools*",
            "transparency*",
            "comms*",
            "worker*",
            "optimisers*",
        ):
            self.assertIn(pkg, inc)

    def test_bob_uses_alice_optimiser_and_alice_stays_on_graph(self) -> None:
        ledger = OptimiserLineageLedger()
        ledger.register_optimiser(
            optimiser_id="opt-alice-v1",
            version="1.0.0",
            parent_id=None,
            contributor_login="alice",
            contributor_user_id=1001,
            search_method="pt-emc",
            sha256=_sha("a1"),
            benchmark_evidence_sha256=_sha("b1"),
        )
        ledger.record_downstream_discovery(
            "opt-alice-v1",
            discovery_id="RTZ-000101",
            race_id="M03",
            contributor_user_id=2002,
            evidence_sha256=_sha("d1"),
        )
        ledger.record_reproduction(
            "opt-alice-v1",
            reproducer_user_id=3003,
            reproducer_login="carol",
            evidence_sha256=_sha("r1"),
        )

        credit = compute_non_monetary_credit(ledger)
        self.assertEqual(credit["monetary_value"], 0)
        self.assertEqual(credit["unpaid_notice"], UNPAID_FULL_NOTICE)
        by_uid = {row["contributor_user_id"]: row for row in credit["totals_by_user"]}
        self.assertEqual(by_uid[1001]["direct_assists"], 1)
        self.assertEqual(by_uid[1001]["points"], POINTS_ASSIST)
        self.assertEqual(by_uid[3003]["reproductions"], 1)
        self.assertEqual(by_uid[3003]["points"], POINTS_REPRODUCTION)

        graph = build_lineage_graph(ledger)
        node_ids = {n["id"] for n in graph["nodes"]}
        self.assertIn("opt:opt-alice-v1", node_ids)
        self.assertIn("disc:RTZ-000101", node_ids)
        # Ensure JSON serializable.
        roundtrip = json.loads(json.dumps(graph))
        self.assertEqual(roundtrip["summary"]["optimiser_count"], 1)
        self.assertEqual(roundtrip["summary"]["discovery_count"], 1)

    def test_cycle_and_immutable_parent_rejected(self) -> None:
        ledger = OptimiserLineageLedger()
        ledger.register_optimiser(
            optimiser_id="opt-a",
            version="1.0.0",
            parent_id=None,
            contributor_login="alice",
            contributor_user_id=1001,
            search_method="local",
            sha256=_sha("aa"),
        )
        with self.assertRaises(OptimiserLineageError):
            ledger.register_optimiser(
                optimiser_id="opt-self",
                version="1.0.0",
                parent_id="opt-self",
                contributor_login="alice",
                contributor_user_id=1001,
                search_method="local",
                sha256=_sha("ss"),
            )
        ledger.register_optimiser(
            optimiser_id="opt-b",
            version="1.0.0",
            parent_id="opt-a",
            contributor_login="bob",
            contributor_user_id=2002,
            search_method="random",
            sha256=_sha("bb"),
        )
        with self.assertRaises(OptimiserLineageError):
            ledger.add_successor_link("opt-b", "opt-a")
        ledger.register_optimiser(
            optimiser_id="opt-c",
            version="1.0.0",
            parent_id="opt-b",
            contributor_login="carol",
            contributor_user_id=3003,
            search_method="cse",
            sha256=_sha("cc"),
        )
        # Attempting to reparent opt-c onto opt-a must fail (immutable parent_id).
        with self.assertRaises(OptimiserLineageError):
            ledger.add_successor_link("opt-a", "opt-c")
        # Attempting to link opt-c -> opt-a creates a 3-node cycle.
        with self.assertRaises(OptimiserLineageError):
            ledger.add_successor_link("opt-c", "opt-a")

    def test_self_attribution_and_self_reproduction_rejected(self) -> None:
        ledger = OptimiserLineageLedger()
        ledger.register_optimiser(
            optimiser_id="opt-alice",
            version="1.0.0",
            parent_id=None,
            contributor_login="alice",
            contributor_user_id=1001,
            search_method="cse",
            sha256=_sha("a2"),
        )
        with self.assertRaises(OptimiserLineageError):
            ledger.record_downstream_discovery(
                "opt-alice",
                discovery_id="RTZ-000201",
                race_id="M03",
                contributor_user_id=1001,
                evidence_sha256=_sha("d2"),
            )
        with self.assertRaises(OptimiserLineageError):
            ledger.record_reproduction(
                "opt-alice",
                reproducer_user_id=1001,
                reproducer_login="alice",
                evidence_sha256=_sha("r2"),
            )
        # Defense-in-depth: even if allow_self_attribution=True, zero assist points awarded.
        ledger.record_downstream_discovery(
            "opt-alice",
            discovery_id="RTZ-000202",
            race_id="M03",
            contributor_user_id=1001,
            evidence_sha256=_sha("d3"),
            allow_self_attribution=True,
        )
        credit = compute_non_monetary_credit(ledger)
        self.assertEqual(credit["awards"], [])
        self.assertEqual(len(credit["excluded_self_attributions"]), 1)

    def test_five_generation_chain_credit_is_flat_and_non_recursive(self) -> None:
        ledger = OptimiserLineageLedger()
        prev_id = None
        for gen in range(5):
            oid = f"opt-gen-{gen}"
            ledger.register_optimiser(
                optimiser_id=oid,
                version=f"{gen + 1}.0.0",
                parent_id=prev_id,
                contributor_login=f"user{gen}",
                contributor_user_id=1000 + gen,
                search_method="cse",
                sha256=_sha(f"g{gen}"),
            )
            prev_id = oid

        # Discovery uses generation 4 directly (owned by user_id 1004).
        ledger.record_downstream_discovery(
            "opt-gen-4",
            discovery_id="RTZ-000500",
            race_id="M02",
            contributor_user_id=9999,
            evidence_sha256=_sha("d500"),
        )
        credit = compute_non_monetary_credit(ledger)
        # Only direct optimiser owner (1004) receives flat POINTS_ASSIST (25); ancestors get 0!
        self.assertEqual(len(credit["awards"]), 1)
        self.assertEqual(credit["awards"][0]["recipient_user_id"], 1004)
        self.assertEqual(credit["awards"][0]["points"], POINTS_ASSIST)
        self.assertEqual(credit["awards"][0]["recursive_ancestor_bonus"], 0)
        by_uid = {row["contributor_user_id"]: row["points"] for row in credit["totals_by_user"]}
        self.assertEqual(sum(by_uid.values()), POINTS_ASSIST)
        for gen in range(4):
            self.assertEqual(by_uid[1000 + gen], 0)

    def test_revocation_preserves_history_and_suspends_credit(self) -> None:
        ledger = OptimiserLineageLedger()
        ledger.register_optimiser(
            optimiser_id="opt-rev",
            version="1.0.0",
            parent_id=None,
            contributor_login="alice",
            contributor_user_id=1001,
            search_method="random",
            sha256=_sha("rev1"),
        )
        ledger.record_downstream_discovery(
            "opt-rev",
            discovery_id="RTZ-000600",
            race_id="M03",
            contributor_user_id=2002,
            evidence_sha256=_sha("revd"),
        )
        ledger.revoke_optimiser("opt-rev", reason="Disputed benchmark harness", revoked_by="maintainer")

        rec = ledger.get("opt-rev")
        self.assertTrue(rec.revoked)
        self.assertEqual(len(rec.revocations), 1)
        self.assertEqual(len(rec.downstream_discoveries), 1)

        credit = compute_non_monetary_credit(ledger)
        self.assertEqual(credit["awards"], [])
        self.assertEqual(len(credit["suspended_credits"]), 1)
        self.assertEqual(credit["suspended_credits"][0]["status"], "suspended_revoked_optimiser")

        graph = build_lineage_graph(ledger)
        opt_node = next(n for n in graph["nodes"] if n["id"] == "opt:opt-rev")
        self.assertTrue(opt_node["revoked"])
        used_edge = next(e for e in graph["edges"] if e["kind"] == "used_by_discovery")
        self.assertEqual(used_edge["credit_status"], "suspended_revoked_optimiser")
        self.assertEqual(used_edge["points_awarded"], 0)

    def test_rtz_verify_discovery_id_with_offline_flag_routes_correctly(self) -> None:
        rc, rep = _run_cli(["verify", "RTZ-000184", "--offline", "--json"])
        self.assertEqual(rc, 1)
        self.assertEqual(rep["command"], "verify")
        self.assertEqual(rep["discovery_id"], "RTZ-000184")
        self.assertEqual(rep["status"], "not_found")


if __name__ == "__main__":
    unittest.main()
