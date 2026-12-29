# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for competitive N03 v2 (challenges/N03/v2, PermutationCacheChecker, RaceToZero.N03Competitive)."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import replay, semantic
from checkers.families import PermutationCacheCase, PermutationCacheChecker

N03_V1_DIR = REPO_ROOT / "challenges" / "N03" / "v1"
N03_V2_DIR = REPO_ROOT / "challenges" / "N03" / "v2"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class TestN03CompetitiveV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cases_doc = json.loads((N03_V2_DIR / "cases.json").read_text(encoding="utf-8"))
        cls.baseline_doc = json.loads((N03_V2_DIR / "baseline.json").read_text(encoding="utf-8"))
        cls.improved_doc = json.loads((N03_V2_DIR / "examples" / "improved_candidate.json").read_text(encoding="utf-8"))
        cls.checker = PermutationCacheChecker()
        cls.case_map: dict[str, PermutationCacheCase] = {}
        for c in cls.cases_doc["cases"]:
            rows = tuple(tuple(r) for r in c["rows"])
            cls.case_map[c["case_id"]] = PermutationCacheCase(
                race_id="N03",
                case_id=c["case_id"],
                num_rows=len(rows),
                cache_capacity=c["cache_capacity"],
                perm_table_blocks=c["perm_table_blocks"],
                restore_rows_per_block=c["restore_rows_per_block"],
                rows=rows,
            )

    def test_v1_preserved_and_v2_package_valid(self) -> None:
        rep_v1 = validate_challenge_package(N03_V1_DIR)
        self.assertTrue(rep_v1["valid"])
        self.assertEqual(rep_v1["version"], "v1")

        rep_v2 = validate_challenge_package(N03_V2_DIR)
        self.assertTrue(rep_v2["valid"])
        self.assertEqual(rep_v2["race_id"], "N03")
        self.assertEqual(rep_v2["version"], "v2")
        self.assertEqual(rep_v2["activation_status"], "open")
        self.assertEqual(rep_v2["case_count"], 3)

    def test_baseline_and_improved_exact_costs_and_reordering_accounting(self) -> None:
        expected_base = {"N03-1": 72, "N03-2": 155, "N03-3": 297}
        expected_imp = {"N03-1": 28, "N03-2": 62, "N03-3": 118}
        for cid in ("N03-1", "N03-2", "N03-3"):
            pcase = self.case_map[cid]
            b_plan = self.baseline_doc["cases"][cid]["order"]
            br = self.checker.verify_case(pcase, b_plan, claimed_cost=expected_base[cid])
            self.assertTrue(br.valid, br.error)
            self.assertEqual(br.cost, expected_base[cid])
            self.assertEqual(br.details["reordering_cost"], 0)

            i_plan = self.improved_doc["cases"][cid]["order"]
            ir = self.checker.verify_case(pcase, i_plan, claimed_cost=expected_imp[cid])
            self.assertTrue(ir.valid, ir.error)
            self.assertEqual(ir.cost, expected_imp[cid])
            self.assertGreater(ir.details["reordering_cost"], 0)
            self.assertLess(ir.cost, br.cost)

        self.assertEqual(self.baseline_doc["total_cost"], 524)
        self.assertEqual(self.improved_doc["total_cost"], 208)

    def test_negative_fixtures_rejected(self) -> None:
        tests_dir = N03_V2_DIR / "tests"
        for name in ("duplicate_row.json", "out_of_bounds.json", "wrong_length.json", "missing_row.json"):
            payload = json.loads((tests_dir / name).read_text(encoding="utf-8"))
            cid = payload["plan"]["case_id"]
            res = self.checker.verify_case(self.case_map[cid], payload["plan"]["order"])
            self.assertFalse(res.valid, f"{name} must be rejected")

        under = json.loads((tests_dir / "underreported_cost.json").read_text(encoding="utf-8"))
        res_u = self.checker.verify_case(
            self.case_map[under["case_id"]],
            under["order"],
            claimed_cost=under["claimed_cost"],
        )
        self.assertFalse(res_u.valid)

    def test_lean_kernel_replay_positive_and_negative(self) -> None:
        for cid, exp_cost in (("N03-1", 28), ("N03-2", 62), ("N03-3", 118)):
            sbean_text = (N03_V2_DIR / "examples" / f"improved_{cid}.sbean").read_text(encoding="utf-8")
            sem = semantic.verify_race_semantics(
                "n03-competitive-v2",
                sbean_text,
                replay_lean=True,
            )
            self.assertEqual(sem.status, "proved", sem.detail)
            self.assertTrue(sem.math_ok)
            self.assertEqual(sem.derived_cost, exp_cost)
            self.assertEqual(sem.theorem, "RaceToZero.N03Competitive.checkCase_sound")
            self.assertTrue(set(sem.axioms).issubset(ALLOWED_AXIOMS), sem.axioms)

        # Negative .sbean v2 fixture rejected
        dup_sbean = (N03_V2_DIR / "tests" / "duplicate_row.sbean").read_text(encoding="utf-8")
        sem_bad = semantic.verify_race_semantics("n03-competitive-v2", dup_sbean, replay_lean=True)
        self.assertEqual(sem_bad.status, "failed")
        self.assertFalse(sem_bad.math_ok)

        # Legacy raw JSON dict rejected by default under Safe Bean v2 cutover
        dup_json = json.loads((N03_V2_DIR / "tests" / "duplicate_row.json").read_text(encoding="utf-8"))
        sem_legacy = semantic.verify_race_semantics("n03-competitive-v2", dup_json, replay_lean=False)
        self.assertEqual(sem_legacy.status, "failed")
        self.assertFalse(sem_legacy.math_ok)

    def test_executable_local_search_beats_baseline(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(N03_V2_DIR / "search_n03_v2.py"), "--steps", "800"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        out = json.loads(proc.stdout)
        for cid in ("N03-1", "N03-2", "N03-3"):
            self.assertLess(out[cid]["discovered_cost"], out[cid]["baseline_cost"])


if __name__ == "__main__":
    unittest.main()
