# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Positive, negative, adversarial, and axiom-hygiene tests for Lean 4 checkers."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import pathlib
import subprocess
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay  # noqa: E402

PROBLEMS_JSON = REPO_ROOT / "challenges" / "registry" / "problems.json"
CHECK_AXIOMS_SCRIPT = REPO_ROOT / "checkers" / "lean" / "check_axioms.py"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _load_check_axioms():
    spec = importlib.util.spec_from_file_location("rtz_check_axioms_test", CHECK_AXIOMS_SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _load_tutorials() -> dict[str, dict]:
    with PROBLEMS_JSON.open("r", encoding="utf-8") as fh:
        data = json.load(fh)
    return {t["id"]: t for t in data["tutorials"]}


def _make_a01_baseline_tiles(num_blocks: int = 8, block: int = 64) -> list[dict[str, int]]:
    tiles = []
    for bi in range(num_blocks):
        for bj in range(bi + 1):
            tiles.append({
                "q_start": bi * block,
                "q_end": (bi + 1) * block,
                "k_start": bj * block,
                "k_end": (bj + 1) * block,
            })
    return tiles


class TestRegistryConsistency(unittest.TestCase):
    """Ensure constants in replay.py match the in-repo registry JSON verbatim."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tutorials = _load_tutorials()

    def test_n03_rows_match_registry(self) -> None:
        expected = tuple(tuple(r) for r in self.tutorials["demo-spmv"]["block_columns_by_row"])
        self.assertEqual(replay._N03_ROWS, expected)

    def test_m03_matrix_matches_registry(self) -> None:
        expected = tuple(tuple(r) for r in self.tutorials["demo-ternary"]["W"])
        self.assertEqual(replay._M03_W, expected)


class TestReplayPositive(unittest.TestCase):
    """Positive end-to-end replay tests through the real Lean 4 kernel."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tutorials = _load_tutorials()

    def _assert_accepted(self, payload: dict, expected_cost: int, expected_theorem: str) -> dict:
        raw = json.dumps(payload).encode("utf-8")
        receipt = replay.verify_payload_bytes(raw)
        self.assertTrue(receipt["accepted"], msg=f"Unexpected rejection: {receipt['error']}")
        self.assertEqual(receipt["cost"], expected_cost)
        self.assertEqual(receipt["theorem"], expected_theorem)
        self.assertEqual(receipt["receipt_version"], "rtz-receipt-v1")
        self.assertIn("4.14.0", receipt["lean_version"])
        self.assertIsNone(receipt["error"])
        self.assertTrue(set(receipt["axioms"]).issubset(ALLOWED_AXIOMS), msg=receipt["axioms"])
        self.assertGreater(len(receipt["assumptions"]), 0)
        self.assertEqual(len(receipt["canonical_plan_sha256"]), 64)
        # Verify receipt_sha256 covers canonical JSON excluding receipt_sha256.
        body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
        expected_digest = hashlib.sha256(
            json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
        ).hexdigest()
        self.assertEqual(receipt["receipt_sha256"], expected_digest)
        return receipt

    def test_n03_baseline_and_example(self) -> None:
        tut = self.tutorials["demo-spmv"]
        r1 = self._assert_accepted(
            {"race_id": "demo-spmv", "spec_version": 1, "parent_id": None, "plan": {"order": tut["baseline"]}},
            21,
            "RaceToZero.N03.checkN03_full_sound",
        )
        r2 = self._assert_accepted(
            {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "n03-base", "plan": {"order": tut["example"]}},
            12,
            "RaceToZero.N03.checkN03_full_sound",
        )
        self.assertNotEqual(r1["canonical_plan_sha256"], r2["canonical_plan_sha256"])

    def test_a01_tutorial_baseline_and_example(self) -> None:
        tut = self.tutorials["demo-causal"]
        self._assert_accepted(
            {"race_id": "demo-causal", "spec_version": 1, "parent_id": None, "plan": {"heights": tut["baseline"]}},
            147456,
            "RaceToZero.A01Tutorial.checkBands_sound",
        )
        self._assert_accepted(
            {"race_id": "demo-causal", "spec_version": 1, "parent_id": None, "plan": {"heights": tut["example"]}},
            143360,
            "RaceToZero.A01Tutorial.checkBands_sound",
        )

    def test_m03_baseline_and_example(self) -> None:
        tut = self.tutorials["demo-ternary"]
        self._assert_accepted(
            {"race_id": "demo-ternary", "spec_version": 1, "parent_id": None, "plan": tut["baseline"]},
            80,
            "RaceToZero.M03.checkM03_sound",
        )
        self._assert_accepted(
            {"race_id": "demo-ternary", "spec_version": 1, "parent_id": None, "plan": tut["example"]},
            48,
            "RaceToZero.M03.checkM03_sound",
        )

    def test_a01_training_baseline(self) -> None:
        tiles = _make_a01_baseline_tiles()
        self._assert_accepted(
            {
                "race_id": "a01-training-tile",
                "spec_version": 1,
                "parent_id": None,
                "plan": {
                    "tile_m": 64,
                    "tile_n": 64,
                    "fwd_tiles": tiles,
                    "bwd_tiles": copy.deepcopy(tiles),
                    "recompute_forward_scores": True,
                    "bwd_order": "k_major",
                },
            },
            1056964608,
            "RaceToZero.A01Training.checkA01Training_sound",
        )

    def test_canonical_plan_hash_independent_of_formatting(self) -> None:
        a = replay.verify_payload_bytes(
            b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":[0,1,2,3,4,5,6,7]}}'
        )
        b = replay.verify_payload_bytes(
            b'{\n  "plan": { "order": [0, 1, 2, 3, 4, 5, 6, 7] },\n  "spec_version": 1,\n  "race_id": "demo-spmv"\n}'
        )
        self.assertTrue(a["accepted"] and b["accepted"])
        self.assertEqual(a["canonical_plan_sha256"], b["canonical_plan_sha256"])


class TestReplayNegative(unittest.TestCase):
    """Negative plans that must be rejected cleanly by the Lean 4 checker."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tutorials = _load_tutorials()

    def _assert_rejected(self, payload: dict, msg_fragment: str) -> None:
        receipt = replay.verify_payload_bytes(json.dumps(payload).encode("utf-8"))
        self.assertFalse(receipt["accepted"], msg=f"Should have rejected: {payload}")
        self.assertIsNone(receipt["cost"])
        self.assertIsNotNone(receipt["error"])
        self.assertIn(msg_fragment.lower(), receipt["error"].lower())
        self.assertTrue(set(receipt["axioms"]).issubset(ALLOWED_AXIOMS), msg=receipt["axioms"])

    def test_n03_duplicate_row(self) -> None:
        self._assert_rejected(
            {"race_id": "demo-spmv", "spec_version": 1, "plan": {"order": [0, 1, 2, 3, 4, 5, 6, 6]}},
            "permutation",
        )

    def test_a01_missing_64_rows(self) -> None:
        self._assert_rejected(
            {"race_id": "demo-causal", "spec_version": 1, "plan": {"heights": [64] * 7}},
            "448",
        )

    def test_a01_disallowed_height_48(self) -> None:
        self._assert_rejected(
            {"race_id": "demo-causal", "spec_version": 1, "plan": {"heights": [48, 16] + [64] * 7}},
            "48",
        )

    def test_a01_13_bands(self) -> None:
        self._assert_rejected(
            {"race_id": "demo-causal", "spec_version": 1, "plan": {"heights": [64] * 4 + [32] * 7 + [16, 16]}},
            "13",
        )

    def test_m03_bad_output_index_0(self) -> None:
        bad = copy.deepcopy(self.tutorials["demo-ternary"]["example"])
        bad["out"][0] = 0
        self._assert_rejected(
            {"race_id": "demo-ternary", "spec_version": 1, "plan": bad},
            "output 0",
        )

    def test_m03_forward_register_ref(self) -> None:
        bad = copy.deepcopy(self.tutorials["demo-ternary"]["example"])
        bad["ops"][0] = ["add", 0, 32]
        self._assert_rejected(
            {"race_id": "demo-ternary", "spec_version": 1, "plan": bad},
            "non-earlier",
        )

    def test_m03_over_96_ops(self) -> None:
        ops = [["add", 0, 1]] * 97
        self._assert_rejected(
            {"race_id": "demo-ternary", "spec_version": 1, "plan": {"ops": ops, "out": list(range(16))}},
            "97",
        )

    def test_a01_training_missing_tile(self) -> None:
        tiles = _make_a01_baseline_tiles()
        self._assert_rejected(
            {
                "race_id": "a01-training-tile",
                "spec_version": 1,
                "plan": {
                    "tile_m": 64,
                    "tile_n": 64,
                    "fwd_tiles": tiles[1:],
                    "bwd_tiles": tiles,
                    "recompute_forward_scores": True,
                    "bwd_order": "k_major",
                },
            },
            "causal pair count",
        )


class TestAdversarialJson(unittest.TestCase):
    """Adversarial JSON payloads must fail closed before invoking Lean."""

    def _assert_blocked(self, raw: bytes, expected_fragment: str) -> None:
        receipt = replay.verify_payload_bytes(raw)
        self.assertFalse(receipt["accepted"], msg=f"Adversarial payload accepted: {raw[:120]!r}")
        self.assertIsNone(receipt["cost"])
        self.assertIsNotNone(receipt["error"])
        self.assertIn(expected_fragment.lower(), receipt["error"].lower())
        self.assertEqual(receipt["axioms"], [])

    def test_duplicate_keys(self) -> None:
        raw = b'{"race_id":"demo-spmv","spec_version":1,"spec_version":1,"plan":{"order":[0,1,2,3,4,5,6,7]}}'
        self._assert_blocked(raw, "duplicate")

    def test_oversized_payload(self) -> None:
        pad = " " * (replay.MAX_PAYLOAD_BYTES + 10)
        raw = (f'{{"race_id":"demo-spmv","spec_version":1,"plan":{{"order":[0,1,2,3,4,5,6,7]}}}}{pad}').encode("utf-8")
        self._assert_blocked(raw, "exceeds limit")

    def test_deep_nesting(self) -> None:
        raw = (b"[" * 20) + (b"]" * 20)
        self._assert_blocked(raw, "depth")

    def test_unknown_top_level_field(self) -> None:
        raw = b'{"race_id":"demo-spmv","spec_version":1,"extra":1,"plan":{"order":[0,1,2,3,4,5,6,7]}}'
        self._assert_blocked(raw, "unknown key")

    def test_unknown_plan_field(self) -> None:
        raw = b'{"race_id":"demo-causal","spec_version":1,"plan":{"heights":[64],"mem_cap_bytes":999999999}}'
        self._assert_blocked(raw, "unknown key")

    def test_string_code_injection_in_order(self) -> None:
        raw = b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":["0]; import System; --"]}}'
        self._assert_blocked(raw, "integer")

    def test_code_injection_in_op_kind(self) -> None:
        raw = b'{"race_id":"demo-ternary","spec_version":1,"plan":{"ops":[["add]; #eval 1; --",0,1]],"out":[0]}}'
        self._assert_blocked(raw, "'add' or 'sub'")

    def test_code_injection_in_parent_id(self) -> None:
        raw = b'{"race_id":"demo-spmv","spec_version":1,"parent_id":"x\\nimport Evil","plan":{"order":[0,1,2,3,4,5,6,7]}}'
        self._assert_blocked(raw, "parent_id")

    def test_bool_masquerading_as_int(self) -> None:
        raw = b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":[true,1,2,3,4,5,6,7]}}'
        self._assert_blocked(raw, "integer")

    def test_negative_int(self) -> None:
        raw = b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":[-1,1,2,3,4,5,6,7]}}'
        self._assert_blocked(raw, "out of bounds")

    def test_float_value_rejected(self) -> None:
        raw = b'{"race_id":"demo-causal","spec_version":1,"plan":{"heights":[64.0]}}'
        self._assert_blocked(raw, "floating-point")

    def test_nan_constant_rejected(self) -> None:
        raw = b'{"race_id":"demo-causal","spec_version":1,"plan":{"heights":[NaN]}}'
        self._assert_blocked(raw, "non-standard")


class TestAxiomHygiene(unittest.TestCase):
    """Ensure check_axioms.py passes on real Lean output and rejects forbidden axioms."""

    def test_check_axioms_script_passes(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(CHECK_AXIOMS_SCRIPT)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
        self.assertIn("AXIOM CHECK PASSED", proc.stdout)

    def test_rejects_sorry_ax(self) -> None:
        mod = _load_check_axioms()
        text = "'RaceToZero.Fake.thm' depends on axioms: [propext, sorryAx]\n"
        _, errors = mod.verify_axioms_output(text, {"RaceToZero.Fake.thm"})
        self.assertTrue(any("sorryAx" in e for e in errors), msg=errors)

    def test_rejects_native_decide_of_reduce_bool(self) -> None:
        mod = _load_check_axioms()
        text = "'RaceToZero.Fake.thm' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler]\n"
        _, errors = mod.verify_axioms_output(text, {"RaceToZero.Fake.thm"})
        self.assertTrue(any("Lean.ofReduceBool" in e for e in errors), msg=errors)
        self.assertTrue(any("Lean.trustCompiler" in e for e in errors), msg=errors)

    def test_rejects_custom_axiom_and_missing_theorem(self) -> None:
        mod = _load_check_axioms()
        text = "'RaceToZero.Fake.thm' depends on axioms: [propext, MyCustomAxiom]\n"
        _, errors = mod.verify_axioms_output(text, {"RaceToZero.Fake.thm", "RaceToZero.Fake.missing"})
        self.assertTrue(any("MyCustomAxiom" in e for e in errors), msg=errors)
        self.assertTrue(any("RaceToZero.Fake.missing" in e for e in errors), msg=errors)


if __name__ == "__main__":
    unittest.main()
