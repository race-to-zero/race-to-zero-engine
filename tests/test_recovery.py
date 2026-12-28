# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for provenance tracing, impact analysis, and cascading re-verification."""

from __future__ import annotations

import copy
import hashlib
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from transparency import log, recovery  # noqa: E402


def _sha(label: str) -> str:
    return hashlib.sha256(label.encode("utf-8")).hexdigest()


def _append_disc(
    events: list[dict],
    did: str,
    *,
    parent_id: str | None = None,
    race_id: str = "M03",
    spec_version: int = 1,
    spec_sha: str | None = None,
    cost: int = 80,
    lean_version: str = "lean4:4.14.0",
    operator_id: str = "op-1",
    verifier_key_id: str = "ver-key-1",
    operator_key_id: str = "op-key-1",
    include_optional_links: bool = True,
    ts: str = "2026-12-28T15:00:00Z",
) -> dict:
    spec_digest = spec_sha or _sha(f"{race_id}-v{spec_version}")
    record: dict = {
        "schema_version": "rtz-discovery-v1",
        "discovery_id": did,
        "event_type": "discovery",
        "contributor": {"owner_id": "1001", "owner_handle": "alice", "agent_name": "WREN", "slot": 1},
        "parent": {
            "parent_discovery_id": parent_id,
            "parent_content_sha256": _sha(f"parent-{parent_id}") if parent_id else None,
        },
        "spec": {"race_id": race_id, "spec_version": spec_version, "spec_sha256": spec_digest},
        "source": {"source_kind": "sbean_bean", "source_sha256": _sha(f"src-{did}"), "source_ref": f"plans/{did}.sbean"},
        "proof": {
            "receipt_sha256": _sha(f"proof-{did}"),
            "theorem": "RaceToZero.M03.checkM03_sound",
            "axioms": ["propext", "Quot.sound"],
            "cost": cost,
            "lean_version": lean_version,
            "verifier_key_id": verifier_key_id,
        },
    }
    if include_optional_links:
        record["dependency_revisions"] = {"bean": "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7"}
        record["benchmarks"] = [{
            "receipt_sha256": _sha(f"bench-{did}"),
            "operator_id": operator_id,
            "operator_key_id": operator_key_id,
            "hardware_class": "ref-gpu",
            "precision": "int",
            "status": "provisional",
        }]
        record["review_decisions"] = [{"reviewer": "rev-1", "decision": "approve"}]

    prev_hash = events[-1]["event_sha256"] if events else log.ZERO_HASH
    ev = log.build_log_event(
        seq=len(events) + 1,
        prev_event_sha256=prev_hash,
        discovery_id=did,
        event_type="discovery",
        content_sha256=_sha(f"rec-{did}"),
        timestamp_utc=ts,
        payload={"record": record},
    )
    events.append(ev)
    return ev


class TestProvenanceAndRecovery(unittest.TestCase):
    """Full 10-link provenance, BFS cascade, cycle safety, and recovery reconstruction."""

    def test_full_10_link_provenance_trace_and_missing_flagging(self) -> None:
        events: list[dict] = []
        _append_disc(events, "RTZ-000001", cost=80, include_optional_links=True)
        _append_disc(events, "RTZ-000002", parent_id="RTZ-000001", cost=48, include_optional_links=False)

        full = recovery.trace_discovery_lineage(events, "RTZ-000001")
        self.assertTrue(full["found"])
        self.assertTrue(full["complete"], full["missing_links"])
        self.assertEqual(full["missing_links"], [])
        self.assertEqual(set(full["links"].keys()), set(recovery.PROVENANCE_LINKS))
        for k in recovery.PROVENANCE_LINKS:
            self.assertFalse(full["links"][k]["missing"], k)

        # Second discovery intentionally lacks dependency_revisions, benchmark_evidence, review_decisions.
        partial = recovery.trace_discovery_lineage(events, "RTZ-000002")
        self.assertTrue(partial["found"])
        self.assertFalse(partial["complete"])
        self.assertIn("dependency_revisions", partial["missing_links"])
        self.assertIn("benchmark_evidence", partial["missing_links"])
        self.assertIn("review_decisions", partial["missing_links"])
        self.assertTrue(partial["links"]["benchmark_evidence"]["missing"])

    def test_transitive_descendants_across_four_generations_and_recovery(self) -> None:
        events: list[dict] = []
        # 4-generation chain: 1 -> 2 -> 3 -> 4, plus unrelated branch 5.
        _append_disc(events, "RTZ-000001", cost=80)
        _append_disc(events, "RTZ-000002", parent_id="RTZ-000001", cost=64)
        _append_disc(events, "RTZ-000003", parent_id="RTZ-000002", cost=48)
        _append_disc(events, "RTZ-000004", parent_id="RTZ-000003", cost=40)
        _append_disc(events, "RTZ-000005", race_id="N03", cost=12)

        deps = recovery.find_dependent_discoveries(events, affected_discovery_id="RTZ-000001")
        self.assertEqual(deps, ["RTZ-000001", "RTZ-000002", "RTZ-000003", "RTZ-000004"])

        snapshot_before = copy.deepcopy(events)
        cascade = recovery.emit_correction_cascade(
            events,
            reason="Bug found in RTZ-000001 witness check",
            trigger_kind="discovery_defect",
            actor_id="auditor-1",
            affected_discovery_id="RTZ-000001",
            timestamp_utc="2026-12-28T15:10:00Z",
        )
        # Original events NEVER mutated!
        self.assertEqual(events, snapshot_before)
        self.assertEqual(len(cascade), 5)  # 1 correction + 4 reverification_required
        corr_id = cascade[0]["payload"]["correction_id"]

        combined = events + cascade
        state = recovery.reconstruct_clean_state_after_recovery(combined)
        self.assertEqual(state["active_discoveries"], ["RTZ-000005"])
        self.assertEqual(
            state["suspended_discoveries"],
            ["RTZ-000001", "RTZ-000002", "RTZ-000003", "RTZ-000004"],
        )
        self.assertNotIn("M03:v1", state["active_leaderboard"])
        self.assertEqual(state["active_leaderboard"]["N03:v1"]["discovery_id"], "RTZ-000005")
        self.assertEqual(len(state["reverification_queue"]), 4)

        # Reverify ONLY RTZ-000003 referencing exact corr_id -> restores it to active leaderboard!
        reverified_ev = {
            "seq": combined[-1]["seq"] + 1,
            "prev_event_sha256": combined[-1]["event_sha256"],
            "discovery_id": "RTZ-000003",
            "event_type": "reverified",
            "content_sha256": _sha("reverify-3"),
            "timestamp_utc": "2026-12-28T15:20:00Z",
            "payload": {
                "target_discovery_id": "RTZ-000003",
                "correction_id": corr_id,
                "reverified_passed": True,
            },
        }
        reverified_ev["event_sha256"] = log.compute_event_sha256(reverified_ev)
        state2 = recovery.reconstruct_clean_state_after_recovery(combined + [reverified_ev])
        self.assertIn("RTZ-000003", state2["active_discoveries"])
        self.assertEqual(state2["active_leaderboard"]["M03:v1"]["discovery_id"], "RTZ-000003")
        self.assertEqual(state2["active_leaderboard"]["M03:v1"]["cost"], 48)
        self.assertEqual(
            state2["suspended_discoveries"],
            ["RTZ-000001", "RTZ-000002", "RTZ-000004"],
        )

    def test_compiler_operator_and_key_compromise_cascades(self) -> None:
        events: list[dict] = []
        _append_disc(events, "RTZ-000010", lean_version="lean4:4.14.0-buggy", operator_id="op-a", verifier_key_id="k-old")
        _append_disc(events, "RTZ-000011", parent_id="RTZ-000010", lean_version="lean4:4.14.1", operator_id="op-b", verifier_key_id="k-new")
        _append_disc(events, "RTZ-000012", lean_version="lean4:4.14.1", operator_id="op-bad", operator_key_id="k-op-bad")
        _append_disc(events, "RTZ-000013", lean_version="lean4:4.14.1", operator_id="op-good", verifier_key_id="k-good")

        comp_deps = recovery.find_dependent_discoveries(events, affected_compiler_version="lean4:4.14.0-buggy")
        self.assertEqual(comp_deps, ["RTZ-000010", "RTZ-000011"])

        op_deps = recovery.find_dependent_discoveries(events, affected_operator_id="op-bad")
        self.assertEqual(op_deps, ["RTZ-000012"])

        key_deps = recovery.find_dependent_discoveries(events, affected_key_id="k-old")
        self.assertEqual(key_deps, ["RTZ-000010", "RTZ-000011"])

        op_key_deps = recovery.find_dependent_discoveries(events, affected_key_id="k-op-bad")
        self.assertEqual(op_key_deps, ["RTZ-000012"])

    def test_revocation_is_terminal_even_after_reverified_event(self) -> None:
        events: list[dict] = []
        _append_disc(events, "RTZ-000020", cost=48)
        cascade = recovery.emit_correction_cascade(
            events,
            reason="Initial review concern",
            trigger_kind="audit",
            actor_id="auditor",
            affected_discovery_id="RTZ-000020",
        )
        corr_id = cascade[0]["payload"]["correction_id"]
        rev_ev = {
            "seq": cascade[-1]["seq"] + 1,
            "prev_event_sha256": cascade[-1]["event_sha256"],
            "discovery_id": "RTZ-000020",
            "event_type": "revocation",
            "content_sha256": _sha("rev-20"),
            "timestamp_utc": "2026-12-28T15:30:00Z",
            "payload": {"revokes_discovery_id": "RTZ-000020", "reason": "Confirmed unsound proof"},
        }
        rev_ev["event_sha256"] = log.compute_event_sha256(rev_ev)
        fake_reverify = {
            "seq": rev_ev["seq"] + 1,
            "prev_event_sha256": rev_ev["event_sha256"],
            "discovery_id": "RTZ-000020",
            "event_type": "reverified",
            "content_sha256": _sha("reverify-20"),
            "timestamp_utc": "2026-12-28T15:31:00Z",
            "payload": {"target_discovery_id": "RTZ-000020", "correction_id": corr_id, "reverified_passed": True},
        }
        fake_reverify["event_sha256"] = log.compute_event_sha256(fake_reverify)
        state = recovery.reconstruct_clean_state_after_recovery(events + cascade + [rev_ev, fake_reverify])
        self.assertEqual(state["revoked_discoveries"], ["RTZ-000020"])
        self.assertEqual(state["active_discoveries"], [])

    def test_cycle_safety_in_parent_graph(self) -> None:
        events: list[dict] = []
        _append_disc(events, "RTZ-000030", parent_id="RTZ-000032")
        _append_disc(events, "RTZ-000031", parent_id="RTZ-000030")
        _append_disc(events, "RTZ-000032", parent_id="RTZ-000031")
        deps = recovery.find_dependent_discoveries(events, affected_discovery_id="RTZ-000030")
        self.assertEqual(deps, ["RTZ-000030", "RTZ-000031", "RTZ-000032"])


if __name__ == "__main__":
    unittest.main()
