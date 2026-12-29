# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for persistent agent identity, ROBIN bug fix, and non-destructive reconciliation."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import tempfile
import unittest

from tools.identity import (
    BIRD_NAMES,
    IdentityError,
    IdentityRegistry,
    export_operator_recovery_file,
    is_reserved_name,
    load_canonical_identity_map,
    load_persistent_registry,
    save_persistent_registry,
    verify_operator_recovery_file,
)
from tools.publish_verified_receipt import (
    PublishReceiptError,
    _resolve_agent_slot_and_num_for_receipt,
)
from tools.scoring import replay_events

TS = "2026-12-29T22:05:00Z"


class TestIdentityReconciliation(unittest.TestCase):
    def test_expanded_bird_pool_has_no_reserved_collisions_or_duplicates(self) -> None:
        self.assertGreaterEqual(len(BIRD_NAMES), 64)
        self.assertEqual(len(BIRD_NAMES), len(set(BIRD_NAMES)))
        for name in BIRD_NAMES:
            self.assertFalse(is_reserved_name(name), f"Reserved collision: {name}")

    def test_canonical_registry_contains_established_identities_without_reviewer_privileges(self) -> None:
        canon = load_canonical_identity_map()
        self.assertEqual(canon["by_owner_slot"][("39216971", 1)]["agent_name"], "KESTREL")
        self.assertEqual(canon["by_owner_slot"][("39216971", 2)]["agent_name"], "ALBATROSS")
        self.assertEqual(canon["by_owner_slot"][("50267692", 1)]["agent_name"], "PEREGRINE")
        self.assertEqual(canon["by_owner_slot"][("10676925", 1)]["agent_name"], "MERLIN")
        for entry in canon["by_owner_slot"].values():
            self.assertFalse(entry["security_reviewer_privileges"])

    def test_int_vs_str_owner_id_lookup_reuses_slot_and_avoids_robin_collision(self) -> None:
        # Fresh owners with NO canonical registry entry still get distinct hashed names (not both ROBIN).
        with tempfile.TemporaryDirectory() as td:
            empty_reg = Path(td) / "empty.json"
            aid_a1, name_a1, slot_a1 = _resolve_agent_slot_and_num_for_receipt(
                [],
                owner_id=777001,
                owner_handle="alice",
                authorship_mode="agent",
                ts=TS,
                identity_registry_path=empty_reg,
            )
            self.assertEqual(slot_a1, 1)
            # Passing int owner_id against ledger event with str owner_id MUST reuse exact slot 1!
            prior = [
                {
                    "owner_id": "777001",
                    "agent_id": aid_a1,
                    "agent_name": name_a1,
                    "slot": 1,
                }
            ]
            aid_a2, name_a2, slot_a2 = _resolve_agent_slot_and_num_for_receipt(
                prior,
                owner_id=777001,
                owner_handle="alice",
                authorship_mode="agent",
                ts=TS,
                identity_registry_path=empty_reg,
            )
            self.assertEqual((aid_a2, name_a2, slot_a2), (aid_a1, name_a1, 1))

            # Distinct second owner MUST get a distinct bird name.
            aid_b1, name_b1, slot_b1 = _resolve_agent_slot_and_num_for_receipt(
                prior,
                owner_id=777002,
                owner_handle="bob",
                authorship_mode="agent",
                ts=TS,
                identity_registry_path=empty_reg,
            )
            self.assertEqual(slot_b1, 1)
            self.assertNotEqual(aid_b1, aid_a1)
            self.assertNotEqual(name_b1, name_a1)

            # Requesting a new slot for a second machine gives slot 2 with preferred available name.
            aid_a_m2, name_a_m2, slot_a_m2 = _resolve_agent_slot_and_num_for_receipt(
                prior,
                owner_id=777001,
                owner_handle="alice",
                authorship_mode="agent",
                ts=TS,
                request_new_slot=True,
                preferred_agent_name="KINGFISHER",
                machine_label="workstation-gpu",
                identity_registry_path=empty_reg,
            )
            self.assertEqual(slot_a_m2, 2)
            self.assertEqual(name_a_m2, "KINGFISHER")
            self.assertEqual(aid_a_m2, "agt_777001_s2")

            # Bob cannot impersonate Alice's allocated bird name.
            with self.assertRaises(PublishReceiptError):
                _resolve_agent_slot_and_num_for_receipt(
                    prior,
                    owner_id=777002,
                    owner_handle="bob",
                    authorship_mode="agent",
                    ts=TS,
                    preferred_agent_name=name_a1,
                    identity_registry_path=empty_reg,
                )

    def test_historical_robin_events_reconcile_to_merlin_and_kestrel_preserving_900_pts(self) -> None:
        events: list[dict[str, object]] = [
            {
                "event_id": "evt-race-ML016-v1",
                "type": "race_registered",
                "race_id": "ML016",
                "spec_version": 1,
                "work_unit": "HBM IO",
                "baseline_cost": 4500,
                "case_baselines": {f"ML016-{i}": 500 for i in range(1, 10)},
                "baseline_plan_digest": "0" * 64,
                "require_backward": False,
                "recorded_at": "2026-12-29T20:00:00Z",
            }
        ]
        # Simulate @riatzukiza's 9 accepted submissions originally stamped ROBIN.
        for i in range(1, 10):
            events.append(
                {
                    "event_id": f"evt-pr-{1078 + i}",
                    "type": "plan_evaluated",
                    "entry_id": f"E-ML016-v1-PR{1078 + i}",
                    "race_id": "ML016",
                    "spec_version": 1,
                    "case_id": f"ML016-{i}",
                    "case_baseline_cost": 500,
                    "case_costs": {f"ML016-{i}": 100 + i},
                    "owner_id": 10676925,
                    "owner_handle": "riatzukiza",
                    "agent_id": "agt_10676925_s1",
                    "agent_name": "ROBIN",
                    "slot": 1,
                    "authorship_mode": "agent",
                    "work_cost": 100 + i,
                    "metric_unit": "HBM IO",
                    "plan_digest": f"{i:064x}",
                    "proof_verified": True,
                    "precision_matched": True,
                    "backward_verified": False,
                    "all_cases_present": False,
                    "zero_threshold_valid": True,
                    "recorded_at": f"2026-12-29T22:0{i}:00Z",
                }
            )
        # Simulate @Chokyotager event originally stamped ROBIN.
        events.append(
            {
                "event_id": "evt-pr-900",
                "type": "plan_evaluated",
                "entry_id": "E-ML016-v1-PR900",
                "race_id": "ML016",
                "spec_version": 1,
                "case_id": "ML016-1",
                "case_baseline_cost": 500,
                "case_costs": {"ML016-1": 200},
                "owner_id": 39216971,
                "owner_handle": "Chokyotager",
                "agent_id": "agt_39216971_s1",
                "agent_name": "ROBIN",
                "slot": 1,
                "authorship_mode": "agent",
                "work_cost": 200,
                "metric_unit": "HBM IO",
                "plan_digest": "a" * 64,
                "proof_verified": True,
                "precision_matched": True,
                "backward_verified": False,
                "all_cases_present": False,
                "zero_threshold_valid": True,
                "recorded_at": "2026-12-29T21:00:00Z",
            }
        )
        raw_before = json.dumps(events, sort_keys=True)
        res = replay_events(events, mode="production")
        # Original input events are 100% immutable!
        self.assertEqual(json.dumps(events, sort_keys=True), raw_before)

        by_owner = {c["owner_id"]: c for c in res.contributors}
        riat = by_owner["10676925"]
        self.assertEqual(riat["total_points"], 900)
        self.assertEqual(riat["agent_points"], 900)
        self.assertEqual(riat["aliases"][0]["agent_name"], "MERLIN")
        self.assertEqual(riat["agent_breakdown"][0]["agent_name"], "MERLIN")
        self.assertEqual(riat["agent_breakdown"][0]["total_points"], 900)

        chok = by_owner["39216971"]
        self.assertEqual(chok["aliases"][0]["agent_name"], "KESTREL")
        self.assertEqual(chok["agent_breakdown"][0]["agent_name"], "KESTREL")

        for e in res.entries:
            if e["owner_id"] == "10676925":
                self.assertEqual(e["agent_name"], "MERLIN")
                self.assertEqual(e["original_recorded_agent_name"], "ROBIN")
            elif e["owner_id"] == "39216971":
                self.assertEqual(e["agent_name"], "KESTREL")
                self.assertEqual(e["original_recorded_agent_name"], "ROBIN")

    def test_persistent_registry_and_operator_recovery_file_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            reg_path = Path(td) / "ids.json"
            rec_path = Path(td) / "recovery.json"
            reg = IdentityRegistry(hash_allocate=True)
            _, s1 = reg.resolve_or_assign(
                424242,
                "scientist",
                at=datetime(2026, 12, 29, 12, 0, tzinfo=timezone.utc),
                preferred_name="FALCON",
                machine_label="laptop-1",
            )
            save_persistent_registry(reg, reg_path)
            loaded = load_persistent_registry(reg_path)
            self.assertEqual(loaded.get_agent(s1.agent_id).agent_name, "FALCON")
            self.assertEqual(loaded.get_agent(s1.agent_id).machine_label, "laptop-1")
            export_operator_recovery_file(loaded, 424242, 1, rec_path)
            verified = verify_operator_recovery_file(rec_path, 424242)
            self.assertEqual(verified["agent_name"], "FALCON")
            with self.assertRaises(IdentityError):
                verify_operator_recovery_file(rec_path, 999999)


if __name__ == "__main__":
    unittest.main()
