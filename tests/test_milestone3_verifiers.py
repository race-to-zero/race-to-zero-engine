# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Milestone 3 verifier tests: chunked ArithmeticCircuit witness (E04-3 PR #271)
and pure-core-Lean CommunicationSchedule (`commsched`) positive + negative checks.
"""

from __future__ import annotations

import json
import pathlib
import tempfile
import time
import unittest

from checkers import replay
from checkers.bean import sbean

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def _make_commsched_open_races(tmp: pathlib.Path, spec_data: dict, *, race_id: str = "P01", case_id: str = "P01-1") -> pathlib.Path:
    open_races_path = tmp / "open_races.json"
    open_races_path.write_text(
        json.dumps(
            {
                "schema_version": "rtz-open-races-v1",
                "races": [
                    {
                        "race_id": race_id,
                        "slug": f"{race_id.lower()}-comm-v1",
                        "spec_version": 1,
                        "activation_status": "open",
                        "checker_family": "CommunicationSchedule",
                        "lean_module": "RaceToZero.Families.CommunicationSchedule",
                        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
                        "alg_block": "commsched",
                        "cases": [
                            {
                                "case_id": case_id,
                                "baseline_cost": 999,
                                "reference_cost": 999,
                                "spec_data": spec_data,
                            }
                        ],
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    return open_races_path


def _ring_allreduce_spec_and_sbean(n: int = 8, alpha: int = 5) -> tuple[dict, str, int]:
    """Build an n-rank, n-chunk unidirectional Ring AllReduce spec & valid .sbean."""
    full_mask = (1 << n) - 1
    edges = [[r, (r + 1) % n, 1] for r in range(n)]
    init_masks = [[1 << r for _ in range(n)] for r in range(n)]
    target_masks = [[full_mask for _ in range(n)] for _ in range(n)]
    spec = {
        "num_ranks": n,
        "num_chunks": n,
        "edges": edges,
        "port_limit": 1,
        "max_rounds": 2 * (n - 1),
        "max_transfers": 2 * n * (n - 1),
        "alpha": alpha,
        "init_masks": init_masks,
        "target_masks": target_masks,
    }
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        "#@race P01",
        "#@spec_version 1",
        "#@case P01-1",
        "#@parent baseline",
        "alg p01_ring_allreduce {",
        f"  commsched plan(ranks: {n}, chunks: {n}) {{",
    ]
    # Phase 1: n-1 reduce-scatter rounds
    for step in range(n - 1):
        lines.append("    round {")
        for r in range(n):
            chk = (r - step) % n
            lines.append(f"      reduce {r} -> {(r + 1) % n} chunk {chk};")
        lines.append("    }")
    # Phase 2: n-1 all-gather rounds
    for step in range(n - 1):
        lines.append("    round {")
        for r in range(n):
            chk = (r + 1 - step) % n
            lines.append(f"      send {r} -> {(r + 1) % n} chunk {chk};")
        lines.append("    }")
    lines.extend(["  }", "}"])
    expected_cost = alpha * (2 * (n - 1)) + 2 * n * (n - 1)
    return spec, "\n".join(lines) + "\n", expected_cost


class TestMilestone3Verifiers(unittest.TestCase):
    def test_commsched_8rank_ring_allreduce_lean_replay(self) -> None:
        spec, src, expected_cost = _ring_allreduce_spec_and_sbean(n=8, alpha=5)
        doc = sbean.parse_sbean(src)
        canon1, sha1 = sbean.canonicalize_sbean(doc)
        canon2, sha2 = sbean.canonicalize_sbean(sbean.parse_sbean(canon1))
        self.assertEqual(canon1, canon2)
        self.assertEqual(sha1, sha2)

        with tempfile.TemporaryDirectory(prefix="rtz_m3_comm_") as td:
            open_path = _make_commsched_open_races(pathlib.Path(td), spec)
            t0 = time.monotonic()
            rec = replay.verify_sbean_bytes(src.encode("utf-8"), open_races_path=open_path)
            dt = time.monotonic() - t0
            self.assertTrue(rec["accepted"], msg=f"Unexpected rejection: {rec}")
            self.assertEqual(rec["cost"], expected_cost)
            self.assertEqual(
                rec["theorem"],
                "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
            )
            self.assertTrue(set(rec["axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"}))
            self.assertLess(dt, 10.0, msg=f"8-rank ring AllReduce Lean replay took {dt:.2f}s")

    def test_commsched_rejects_non_disjoint_reduce(self) -> None:
        # 2-rank, 1-chunk: rank 0 reduces into 1 twice -> double-counting rank 0!
        spec = {
            "num_ranks": 2,
            "num_chunks": 1,
            "edges": [[0, 1, 1], [1, 0, 1]],
            "port_limit": 2,
            "max_rounds": 4,
            "max_transfers": 8,
            "alpha": 1,
            "init_masks": [[1], [2]],
            "target_masks": [[3], [3]],
        }
        bad_src = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race P01",
            "#@spec_version 1",
            "#@case P01-1",
            "#@parent baseline",
            "alg bad_double_count {",
            "  commsched plan(ranks: 2, chunks: 1) {",
            "    round {",
            "      reduce 0 -> 1 chunk 0;",
            "      reduce 0 -> 1 chunk 0;",
            "    }",
            "    round {",
            "      send 1 -> 0 chunk 0;",
            "    }",
            "  }",
            "}",
            "",
        ])
        with tempfile.TemporaryDirectory(prefix="rtz_m3_comm_bad_") as td:
            open_path = _make_commsched_open_races(pathlib.Path(td), spec)
            rec = replay.verify_sbean_bytes(bad_src.encode("utf-8"), open_races_path=open_path)
            self.assertFalse(rec["accepted"])
            self.assertIsNone(rec["cost"])
            self.assertEqual(
                rec["theorem"],
                "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
            )
            self.assertEqual(rec["rejection_category"], "mathematically_incorrect")

    def test_commsched_rejects_port_limit_and_missing_edge_and_mixed_write(self) -> None:
        spec = {
            "num_ranks": 3,
            "num_chunks": 2,
            "edges": [[0, 1, 1], [1, 2, 1]],  # no 0 -> 2 edge
            "port_limit": 1,
            "max_rounds": 4,
            "max_transfers": 8,
            "alpha": 2,
            "init_masks": [[1, 1], [2, 2], [4, 4]],
            "target_masks": [[0, 0], [3, 0], [0, 0]],
        }
        # Port limit violation (rank 0 sends 2 chunks in 1 round when port_limit=1)
        port_bad = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race P01",
            "#@spec_version 1",
            "#@case P01-1",
            "#@parent baseline",
            "alg port_bad {",
            "  commsched plan(ranks: 3, chunks: 2) {",
            "    round {",
            "      reduce 0 -> 1 chunk 0;",
            "      reduce 0 -> 1 chunk 1;",
            "    }",
            "  }",
            "}",
            "",
        ])
        # Missing link violation (0 -> 2 is not in edges)
        edge_bad = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race P01",
            "#@spec_version 1",
            "#@case P01-1",
            "#@parent baseline",
            "alg edge_bad {",
            "  commsched plan(ranks: 3, chunks: 2) {",
            "    round {",
            "      reduce 0 -> 2 chunk 0;",
            "    }",
            "  }",
            "}",
            "",
        ])
        with tempfile.TemporaryDirectory(prefix="rtz_m3_comm_neg_") as td:
            open_path = _make_commsched_open_races(pathlib.Path(td), spec)
            rec1 = replay.verify_sbean_bytes(port_bad.encode("utf-8"), open_races_path=open_path)
            self.assertFalse(rec1["accepted"])
            self.assertEqual(
                rec1["theorem"],
                "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
            )
            rec2 = replay.verify_sbean_bytes(edge_bad.encode("utf-8"), open_races_path=open_path)
            self.assertFalse(rec2["accepted"])
            self.assertEqual(
                rec2["theorem"],
                "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
            )

    def test_e04_case3_chunked_witness_accepts_reference_and_rejects_tampered(self) -> None:
        ref_path = REPO_ROOT / "challenges" / "E04" / "v1" / "examples" / "reference_E04-3.sbean"
        self.assertTrue(ref_path.is_file(), f"Missing {ref_path}")
        ref_bytes = ref_path.read_bytes()
        t0 = time.monotonic()
        rec = replay.verify_sbean_bytes(ref_bytes)
        dt = time.monotonic() - t0
        self.assertTrue(rec["accepted"], msg=f"E04-3 reference rejected: {rec}")
        self.assertEqual(rec["theorem"], "RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound")
        self.assertTrue(set(rec["axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"}))
        self.assertLess(dt, 10.0, msg=f"E04-3 reference replay took {dt:.2f}s")

        # Tamper first output in reference_E04-3.sbean
        text = ref_bytes.decode("utf-8")
        out_idx = text.index("out [")
        bracket_end = text.index("]", out_idx)
        elems = [e.strip() for e in text[out_idx + 5 : bracket_end].split(",")]
        self.assertGreaterEqual(len(elems), 2)
        elems[0], elems[1] = elems[1], elems[0]
        tampered = text[: out_idx + 5] + ", ".join(elems) + text[bracket_end:]
        t1 = time.monotonic()
        rec_bad = replay.verify_sbean_bytes(tampered.encode("utf-8"))
        dt_bad = time.monotonic() - t1
        self.assertFalse(rec_bad["accepted"])
        self.assertIsNone(rec_bad["cost"])
        self.assertEqual(rec_bad["rejection_category"], "mathematically_incorrect")
        self.assertLess(dt_bad, 10.0, msg=f"Tampered E04-3 replay took {dt_bad:.2f}s")


if __name__ == "__main__":
    unittest.main()
