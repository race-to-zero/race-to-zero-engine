# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for competitive O02 v1 (challenges/O02/v1, ComparatorNetworkChecker, RaceToZero.O02TopK)."""

from __future__ import annotations

import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import semantic
from checkers.families import (
    ComparatorCase,
    ComparatorNetworkChecker,
    apply_network_tagged_desc,
)

O02_V1_DIR = REPO_ROOT / "challenges" / "O02" / "v1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _expand_cert_nodes(nodes: list[dict]) -> dict:
    expanded: list[dict] = []
    for n in nodes:
        if n["kind"] == "split_merge":
            expanded.append({
                "kind": "split_merge",
                "left": expanded[n["left"]],
                "right": expanded[n["right"]],
                "k": n["k"],
                "merge_wires": n["merge_wires"],
            })
        else:
            expanded.append(n)
    return expanded[-1]


class TestO02TopKV1(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cases_doc = json.loads((O02_V1_DIR / "cases.json").read_text(encoding="utf-8"))
        cls.baseline_doc = json.loads((O02_V1_DIR / "baseline.json").read_text(encoding="utf-8"))
        cls.improved_doc = json.loads((O02_V1_DIR / "examples" / "improved_candidate.json").read_text(encoding="utf-8"))
        cls.checker = ComparatorNetworkChecker()
        cls.case_map: dict[str, ComparatorCase] = {
            c["case_id"]: ComparatorCase(
                race_id="O02",
                case_id=c["case_id"],
                width=c["shape"]["N"],
                top_k=c["shape"]["k"],
                max_comparators=c["max_comparators"],
                mode="topk",
            )
            for c in cls.cases_doc["cases"]
        }

    def test_package_valid(self) -> None:
        rep = validate_challenge_package(O02_V1_DIR)
        self.assertTrue(rep["valid"])
        self.assertEqual(rep["race_id"], "O02")
        self.assertEqual(rep["version"], "v1")
        self.assertEqual(rep["activation_status"], "open")
        self.assertEqual(rep["case_count"], 3)

    def test_baseline_and_improved_all_three_cases(self) -> None:
        expected_base = {"O02-1": 42, "O02-2": 145, "O02-3": 476}
        expected_imp = {"O02-1": 35, "O02-2": 102, "O02-3": 292}
        for cid in ("O02-1", "O02-2", "O02-3"):
            ccase = self.case_map[cid]
            b_entry = self.baseline_doc["cases"][cid]
            br = self.checker.verify_case(
                ccase,
                {"wires": b_entry["wires"], "certificate": _expand_cert_nodes(b_entry["cert_nodes"])},
                claimed_cost=expected_base[cid],
            )
            self.assertTrue(br.valid, br.error)
            self.assertEqual(br.cost, expected_base[cid])

            i_entry = self.improved_doc["cases"][cid]
            ir = self.checker.verify_case(
                ccase,
                {"wires": i_entry["wires"], "certificate": _expand_cert_nodes(i_entry["cert_nodes"])},
                claimed_cost=expected_imp[cid],
            )
            self.assertTrue(ir.valid, ir.error)
            self.assertEqual(ir.cost, expected_imp[cid])
            self.assertLess(ir.cost, br.cost)

        self.assertEqual(self.baseline_doc["total_cost"], 663)
        self.assertEqual(self.improved_doc["total_cost"], 429)

    def test_duplicate_key_original_index_tiebreaking(self) -> None:
        rng = random.Random(20261228)
        for cid in ("O02-1", "O02-2", "O02-3"):
            ccase = self.case_map[cid]
            wires = [tuple(w) for w in self.improved_doc["cases"][cid]["wires"]]
            # All equal keys
            all_eq = [(42, i) for i in range(ccase.width)]
            self.assertEqual(
                apply_network_tagged_desc(wires, all_eq)[: ccase.top_k],
                [(42, i) for i in range(ccase.top_k)],
            )
            # Random heavy-duplicate stress test
            for _ in range(50):
                inp = [(rng.randint(0, 3), i) for i in range(ccase.width)]
                expected = sorted(inp, key=lambda pair: (-pair[0], pair[1]))[: ccase.top_k]
                actual = apply_network_tagged_desc(wires, inp)[: ccase.top_k]
                self.assertEqual(actual, expected, cid)

    def test_negative_fixtures_rejected(self) -> None:
        tests_dir = O02_V1_DIR / "tests"
        for name in (
            "missing_wire.json",
            "unsorted_topk_boundary.json",
            "swapped_wire.json",
            "out_of_bounds_wire.json",
            "wrong_duplicate_tiebreak.json",
        ):
            payload = json.loads((tests_dir / name).read_text(encoding="utf-8"))
            plan = payload["plan"]
            cid = plan["case_id"]
            res = self.checker.verify_case(
                self.case_map[cid],
                {"wires": plan["wires"], "certificate": _expand_cert_nodes(plan["cert_nodes"])},
            )
            self.assertFalse(res.valid, f"{name} must be rejected")

    def test_lean_kernel_replay_positive_and_negative(self) -> None:
        for cid, exp_cost in (("O02-1", 35), ("O02-2", 102), ("O02-3", 292)):
            sbean_text = (O02_V1_DIR / "examples" / f"improved_{cid}.sbean").read_text(encoding="utf-8")
            sem = semantic.verify_race_semantics(
                "o02-topk-v1",
                sbean_text,
                replay_lean=True,
            )
            self.assertEqual(sem.status, "proved", sem.detail)
            self.assertTrue(sem.math_ok)
            self.assertEqual(sem.derived_cost, exp_cost)
            self.assertEqual(sem.theorem, "RaceToZero.O02TopK.checkO02Case_sound")
            self.assertTrue(set(sem.axioms).issubset(ALLOWED_AXIOMS), sem.axioms)

        # Negative .sbean v2 fixture (dropped merge wire) rejected by Lean
        bad_sbean = (O02_V1_DIR / "tests" / "missing_wire.sbean").read_text(encoding="utf-8")
        sem_bad = semantic.verify_race_semantics("o02-topk-v1", bad_sbean, replay_lean=True)
        self.assertEqual(sem_bad.status, "failed")
        self.assertFalse(sem_bad.math_ok)

        # Legacy raw JSON dict rejected by default under Safe Bean v2 cutover
        bad_json = json.loads((O02_V1_DIR / "tests" / "missing_wire.json").read_text(encoding="utf-8"))
        sem_legacy = semantic.verify_race_semantics("o02-topk-v1", bad_json, replay_lean=False)
        self.assertEqual(sem_legacy.status, "failed")
        self.assertFalse(sem_legacy.math_ok)

    def test_executable_local_search_beats_baseline(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(O02_V1_DIR / "search_o02_v1.py")],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        out = json.loads(proc.stdout)
        self.assertEqual(out["O02-1"]["discovered_cost"], 35)
        self.assertEqual(out["O02-2"]["discovered_cost"], 102)
        self.assertEqual(out["O02-3"]["discovered_cost"], 292)


if __name__ == "__main__":
    unittest.main()
