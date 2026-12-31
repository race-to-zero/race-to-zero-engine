# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for strict full-identity receipt reconciliation."""

from __future__ import annotations

import unittest

from tools import archive_signed_receipts as asr


def _sample_event() -> dict:
    return {
        "type": "plan_evaluated",
        "race_id": "B02",
        "spec_version": 1,
        "case_id": "B02-3",
        "source_sha256": "a" * 64,
        "canonical_sbean_sha256": "a" * 64,
        "lowered_ir_sha256": "b" * 64,
        "discovery_id": "RTZ-001543",
        "pr_number": 1543,
        "pr_head_sha": "c" * 40,
        "submission_id": "b02-v1-case3-opt-64",
        "work_cost": 64,
        "verifier_commit_sha": "d" * 40,
        "verifier_repo_id": 1515109377,
        "theorem": "RaceToZero.check_sound",
    }


def _sample_receipt(**overrides) -> dict:
    r = {
        "race_id": "B02",
        "spec_version": 1,
        "source_sha256": "a" * 64,
        "canonical_plan_sha256": "b" * 64,
        "discovery_id": "RTZ-001543",
        "cost": 64,
        "theorem": "RaceToZero.check_sound",
        "assumptions": [
            "case_id=B02-3",
            "canonical_sbean_sha256=" + "a" * 64,
            "pr_number=1543",
            "pr_head_sha=" + "c" * 40,
            "submission_id=b02-v1-case3-opt-64",
            "verifier_commit_sha=" + "d" * 40,
            "verifier_repo_id=1515109377",
        ],
    }
    r.update(overrides)
    return r


class TestArchiveSignedReceiptsReconciliation(unittest.TestCase):
    def test_exact_match_passes(self) -> None:
        ev = _sample_event()
        r = _sample_receipt()
        res = asr.reconcile_ledger_against_receipts([ev], {"r1": r}, {"r1"})
        self.assertTrue(res["exact_match_complete"])
        self.assertEqual(res["verified_exact"], 1)
        self.assertEqual(res["non_ledger_verified_receipts"], 0)

    def test_partial_or_conflicting_field_is_rejected(self) -> None:
        ev = _sample_event()
        bad = _sample_receipt(cost=65)
        res = asr.reconcile_ledger_against_receipts([ev], {"r1": bad}, {"r1"})
        self.assertFalse(res["exact_match_complete"])
        self.assertEqual(res["verified_exact"], 0)
        self.assertEqual(res["conflicting"], 1)

        # Missing required signed field (case_id dropped from assumptions) must conflict!
        missing_case = _sample_receipt(
            assumptions=[x for x in _sample_receipt()["assumptions"] if not x.startswith("case_id=")]
        )
        res2 = asr.reconcile_ledger_against_receipts([ev], {"r1": missing_case}, {"r1"})
        self.assertEqual(res2["conflicting"], 1)
        self.assertEqual(res2["verified_exact"], 0)

    def test_ambiguous_unverifiable_and_missing(self) -> None:
        ev = _sample_event()
        r1 = _sample_receipt()
        r2 = _sample_receipt(cost=63)
        res_amb = asr.reconcile_ledger_against_receipts([ev], {"r1": r1, "r2": r2}, {"r1", "r2"})
        self.assertEqual(res_amb["ambiguous"], 1)
        self.assertEqual(res_amb["verified_exact"], 0)

        res_unv = asr.reconcile_ledger_against_receipts([ev], {"r1": r1}, set())
        self.assertEqual(res_unv["unverifiable"], 1)

        res_mis = asr.reconcile_ledger_against_receipts([ev], {}, set())
        self.assertEqual(res_mis["missing"], 1)


if __name__ == "__main__":
    unittest.main()
