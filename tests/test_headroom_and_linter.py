# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for Milestone 1 headroom audit, spec-vs-reality alignment, and 14-point challenge linter."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.provenance.validator import get_cleared_clean_room_specs
from challenges.registry.validator import load_json_strict
from tools.audit_headroom import (
    HEADROOM_REPORT_PATH,
    OPEN_RACES_PATH,
    PROVEN_OPTIMAL_THEOREMS,
    READINESS_MATRIX_PATH,
    VALID_CONTRACT_CLASSIFICATIONS,
    VALID_HEADROOM_STATUSES,
    build_headroom_report,
)
from tools.challenge_linter import lint_all_open, lint_race_package

O02_CASES_PATH = REPO_ROOT / "challenges" / "O02" / "v1" / "cases.json"
EXPECTED_O02_CASES_SHA256 = "63ddf0c29e40cdfe89db6980d73fa1260784c0f2f13579f0963e0cd0825fb8b8"
EXPECTED_SOLVED_FAMILIES: set[str] = set()
ARCHIVED_OPTIMAL_V1_FAMILIES = {"H05", "H07", "I05", "I06", "K04", "N06", "S02", "S03"}


class TestHeadroomAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = build_headroom_report()
        cls.on_disk = load_json_strict(HEADROOM_REPORT_PATH, max_bytes=2_097_152, max_depth=16)
        cls.open_doc = load_json_strict(OPEN_RACES_PATH, max_bytes=8_388_608, max_depth=16)

    def test_on_disk_headroom_report_matches_fresh_audit(self) -> None:
        self.assertEqual(self.on_disk, self.report)
        self.assertEqual(self.report["schema_version"], "rtz-headroom-report-v1")
        self.assertEqual(self.report["total_races"], len(self.open_doc["races"]))
        self.assertEqual(self.report["total_races"], 247)
        self.assertEqual(self.report["total_cases"], 741)
        self.assertEqual(self.report["active_open_races"], 219)
        self.assertEqual(self.report["solved_optimal_races"], 28)
        self.assertEqual(self.report["formally_optimal_cases"], 87)
        self.assertEqual(self.report["assignable_cases"], 651)

    def test_exact_status_breakdown_and_rule_b_invariants(self) -> None:
        counts = self.report["counts_by_status"]
        self.assertEqual(set(counts.keys()), VALID_HEADROOM_STATUSES)
        self.assertEqual(counts["PROVEN_OPTIMAL"], 87)
        self.assertEqual(counts["VERIFIER_LIMITED"], 1)
        self.assertEqual(counts["POTENTIALLY_VERIFIER_LIMITED"], 1)
        self.assertEqual(counts["HEADROOM_DEMONSTRATED"] + counts["HEADROOM_UNKNOWN"], 652)
        self.assertGreaterEqual(counts["HEADROOM_DEMONSTRATED"], 380)
        self.assertLessEqual(counts["HEADROOM_DEMONSTRATED"], 652)
        self.assertEqual(sum(counts.values()), 741)

        # Active open_races includes newly closed community-solved and Lean-certified optimal families.
        by_rid = self.report["by_race_id"]
        solved = {rid for rid, row in by_rid.items() if row["lifecycle_state"] == "optimal"}
        expected_wave_d_lb = {
            "A03", "A04", "A06", "S04", "P05", "V07", "V08", "C05", "Q05", "P02", "P03",
            "ML051",
        }
        expected_jcc_lb = {"ML032", "ML084", "ML085", "ML087", "ML097", "ML098"}
        expected_new_optimal = {
            "ML013", "ML025", "ML026", "ML029", "ML063", "ML064", "ML105", "P04",
        }
        self.assertEqual(
            solved,
            EXPECTED_SOLVED_FAMILIES | {"ML061", "ML062"} | expected_wave_d_lb | expected_jcc_lb | expected_new_optimal,
        )
        for rid in ARCHIVED_OPTIMAL_V1_FAMILIES:
            v1_cases = json.loads((REPO_ROOT / "challenges" / rid / "v1" / "cases.json").read_text(encoding="utf-8"))
            self.assertEqual(v1_cases.get("lifecycle_state"), "optimal", rid)
            self.assertEqual(v1_cases.get("headroom_status"), "PROVEN_OPTIMAL", rid)
            self.assertFalse(v1_cases.get("bot_eligible"), rid)
            for ch in v1_cases["cases"]:
                cid = ch["case_id"]
                self.assertEqual(ch.get("headroom_status"), "PROVEN_OPTIMAL", cid)
                self.assertFalse(ch["bot_eligible"], cid)
                self.assertEqual(ch["lower_bound"], ch["reference_cost"], cid)
                self.assertEqual(ch["lower_bound_theorem"], PROVEN_OPTIMAL_THEOREMS[cid]["theorem"], cid)

        # Verify O03-1 is PROVEN_OPTIMAL while O03 remains open for O03-2 and O03-3
        o03 = by_rid["O03"]
        self.assertEqual(o03["lifecycle_state"], "open")
        self.assertTrue(o03["bot_eligible"])
        self.assertEqual(o03["assignable_case_ids"], ["O03-2", "O03-3"])
        self.assertEqual(o03["cases"]["O03-1"]["headroom_status"], "PROVEN_OPTIMAL")
        self.assertFalse(o03["cases"]["O03-1"]["bot_eligible"])
        self.assertEqual(
            o03["cases"]["O03-1"]["lower_bound_theorem"],
            "RaceToZero.LowerBoundCerts.o03_1_lower_bound_3",
        )

        # Verify O02: O02-1 demonstrated (PR #74 31 < 35), O02-2 verifier-limited (excluded), O02-3 assignable
        o02 = by_rid["O02"]
        self.assertEqual(o02["lifecycle_state"], "open")
        self.assertEqual(o02["assignable_case_ids"], ["O02-1", "O02-3"])
        has_pr74 = "E-O02-v1-PR74" in (REPO_ROOT / "events" / "ledger.jsonl").read_text(encoding="utf-8")
        if has_pr74:
            self.assertEqual(o02["cases"]["O02-1"]["headroom_status"], "HEADROOM_DEMONSTRATED")
            self.assertEqual(o02["cases"]["O02-1"]["witness_cost"], 31)
        else:
            self.assertIn(o02["cases"]["O02-1"]["headroom_status"], {"HEADROOM_UNKNOWN", "HEADROOM_DEMONSTRATED"})
        self.assertEqual(o02["cases"]["O02-2"]["headroom_status"], "VERIFIER_LIMITED")
        self.assertFalse(o02["cases"]["O02-2"]["bot_eligible"])
        self.assertEqual(o02["cases"]["O02-3"]["headroom_status"], "POTENTIALLY_VERIFIER_LIMITED")
        self.assertTrue(o02["cases"]["O02-3"]["bot_eligible"])

    def test_o02_cases_json_immutable_for_pr74_and_spec_classifications_valid(self) -> None:
        digest = hashlib.sha256(O02_CASES_PATH.read_bytes()).hexdigest()
        self.assertEqual(digest, EXPECTED_O02_CASES_SHA256)

        for race in self.open_doc["races"]:
            self.assertIn(race["contract_classification"], VALID_CONTRACT_CLASSIFICATIONS)
            self.assertTrue(race["executable_scope_note"])
            # K04 v2 executable shape must reflect coupled 2x4 Winograd symmetric Gram (num_inputs=8, num_outputs=10)
            if race["race_id"] == "K04":
                self.assertEqual(race["contract_classification"], "mathematical_subproblem")
                self.assertEqual(race["cases"][0]["shape"]["num_inputs"], 8)
                self.assertEqual(race["cases"][0]["shape"]["num_outputs"], 10)


class TestChallengeLinter(unittest.TestCase):
    def test_all_open_packages_pass_all_14_checks(self) -> None:
        summary = lint_all_open()
        self.assertTrue(
            summary["ok"],
            f"Linter failures: {[r for r in summary['results'] if not r['ok']]}",
        )
        self.assertEqual(summary["audited_races"], 247)
        self.assertEqual(summary["passed_races"], 247)
        for res in summary["results"]:
            self.assertEqual(res["total_checks"], 14)
            self.assertEqual(res["passed_checks"], 14, res["race_id"])

    def test_linter_rejects_corrupted_headroom_shape_classification_and_bot_flag(self) -> None:
        open_doc = load_json_strict(OPEN_RACES_PATH, max_bytes=8_388_608, max_depth=16)
        hr_doc = load_json_strict(HEADROOM_REPORT_PATH, max_bytes=2_097_152, max_depth=16)
        rm_doc = load_json_strict(READINESS_MATRIX_PATH, max_bytes=4_194_304, max_depth=16)
        rm_by_id = {str(r["race_id"]): r for r in rm_doc["races"]}
        cleared = get_cleared_clean_room_specs()

        o03 = next(r for r in open_doc["races"] if r["race_id"] == "O03")
        k04 = next(r for r in open_doc["races"] if r["race_id"] == "K04")

        # 1. Misclassifying PROVEN_OPTIMAL case (O03-1) as bot_eligible=True fails check 07
        bad_bot = copy.deepcopy(o03)
        bad_bot["cases"][0]["bot_eligible"] = True
        res1 = lint_race_package(bad_bot, headroom_report=hr_doc, readiness_by_id=rm_by_id, cleared_specs=cleared)
        self.assertFalse(res1["ok"])
        self.assertIn("07_headroom_and_bot_eligibility", res1["failed_checks"])

        # 2. Mismatched high-level shape (e.g. K04 128x16) fails check 03
        bad_shape = copy.deepcopy(k04)
        bad_shape["cases"][0]["shape"] = {"samples": 128, "features": 16}
        res2 = lint_race_package(bad_shape, headroom_report=hr_doc, readiness_by_id=rm_by_id, cleared_specs=cleared)
        self.assertFalse(res2["ok"])
        self.assertIn("03_spec_vs_cases_fidelity", res2["failed_checks"])

        # 3. Missing scope_disclaimer on ExactTilingSchedule fails check 12
        a04 = copy.deepcopy(next(r for r in open_doc["races"] if r["race_id"] == "A04"))
        a04["scope_disclaimer"] = ""
        res3 = lint_race_package(a04, headroom_report=hr_doc, readiness_by_id=rm_by_id, cleared_specs=cleared)
        self.assertFalse(res3["ok"])
        self.assertIn("12_scope_and_backward_honesty", res3["failed_checks"])

        # 4. Uncleared license fails check 11
        bad_lic = copy.deepcopy(k04)
        bad_lic["production_clearance"] = "pending_upstream_review"
        res4 = lint_race_package(bad_lic, headroom_report=hr_doc, readiness_by_id=rm_by_id, cleared_specs=cleared)
        self.assertFalse(res4["ok"])
        self.assertIn("11_licence_clearance", res4["failed_checks"])


if __name__ == "__main__":
    unittest.main()
