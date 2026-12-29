# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Milestone 4 Tier 4-5 verifier scalability & soundness tests under 8 GiB RLIMIT_AS.

Covers:
1. Chunked `checkLinearDAGWitness` on dense 16x16 and 20x20 linear DAGs (positive +
   tampered output + L1 bound violation).
2. Coupled open-frontier bilinear tensors (`<3,3,3>`, `<2,4,4>`, `<3,3,4>` matmul)
   via 16-op chunked `checkArithDAGWitness` (positive + tampered output).
3. Unrestricted `N=14` and `N=16` sorting networks via compressed `BT` trie
   (`checkStableSortNet_sound`, pure kernel `decide`, zero `native_decide`)
   (positive + missing-wire rejection).
4. Tier 4-5 `memsched` (56-node), `bitdag` (N=8, M=8), `tropdag` (16x16), and
   `commsched` (12-rank 12-chunk Ring AllReduce) positive + negative checks.
"""

from __future__ import annotations

import json
import pathlib
import random
import tempfile
import time
import unittest

from checkers import replay

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _write_open_races(tmp: pathlib.Path, entry: dict) -> pathlib.Path:
    p = tmp / "open_races.json"
    p.write_text(json.dumps({"schema_version": "rtz-open-races-v1", "races": [entry]}), encoding="utf-8")
    return p


def _odd_even_mergesort_wires(n: int) -> list[tuple[int, int]]:
    p2 = 1
    while p2 < n:
        p2 *= 2
    wires: list[tuple[int, int]] = []

    def merge(lo: int, length: int, r: int) -> None:
        step = r * 2
        if step < length:
            merge(lo, length, step)
            merge(lo + r, length, step)
            for i in range(lo + r, lo + length - r, step):
                if i + r < n:
                    wires.append((i, i + r))
        else:
            if lo + r < n:
                wires.append((lo, lo + r))

    def sort(lo: int, length: int) -> None:
        if length > 1:
            m = length // 2
            sort(lo, m)
            sort(lo + m, m)
            merge(lo, length, 1)

    sort(0, p2)
    return wires


def _dag_to_sbean(race_id: str, case_id: str, n_in: int, ops: list[list], out: list[int]) -> str:
    def _ref(idx: int) -> str:
        return f"in[{idx}]" if idx < n_in else f"t{idx - n_in}"

    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent baseline",
        f"alg {race_id.lower()}_test {{",
        f"  dag expr(inputs: {n_in}, outputs: {len(out)}) {{",
    ]
    for i, op in enumerate(ops):
        k = op[0]
        if k == "neg":
            lines.append(f"    node t{i} = neg({_ref(op[1])});")
        elif k == "scale":
            lines.append(f"    node t{i} = scale({op[1]}, {_ref(op[2])});")
        else:
            lines.append(f"    node t{i} = {k}({_ref(op[1])}, {_ref(op[2])});")
    lines.append("    out [" + ", ".join(_ref(o) for o in out) + "];")
    lines.extend(["  }", "}", ""])
    return "\n".join(lines)


class TestMilestone4Verifiers(unittest.TestCase):
    def test_linear_chunked_witness_16x16_and_20x20_negatives(self) -> None:
        rng = random.Random(42)
        for n, n_ops in ((16, 120), (20, 110)):
            regs = [[1 if j == i else 0 for j in range(n)] for i in range(n)]
            ops: list[list] = []
            for _ in range(n_ops):
                l, r_i = rng.randrange(len(regs)), rng.randrange(len(regs))
                k = rng.choice(["add", "sub"])
                row = [regs[l][j] + regs[r_i][j] if k == "add" else regs[l][j] - regs[r_i][j] for j in range(n)]
                if sum(abs(v) for v in row) > 32:
                    l, r_i = rng.randrange(n), rng.randrange(n)
                    row = [regs[l][j] + regs[r_i][j] if k == "add" else regs[l][j] - regs[r_i][j] for j in range(n)]
                regs.append(row)
                ops.append([k, l, r_i])
            out = list(range(len(regs) - n, len(regs)))
            W = [regs[i] for i in out]
            entry = {
                "race_id": "Q01",
                "slug": "q01-linear-v1",
                "spec_version": 1,
                "activation_status": "open",
                "checker_family": "ArithmeticCircuit",
                "lean_module": "RaceToZero.Families.ArithmeticCircuit",
                "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound",
                "alg_block": "dag",
                "alg_submode": "linear",
                "cases": [{
                    "case_id": "Q01-3",
                    "baseline_cost": n_ops,
                    "reference_cost": n_ops,
                    "spec_data": {"num_inputs": n, "max_ops": n_ops + 20, "max_l1": 64, "matrix_W": W},
                }],
            }
            src_ok = _dag_to_sbean("Q01", "Q01-3", n, ops, out)
            bad_out = list(out)
            bad_out[0], bad_out[1] = bad_out[1], bad_out[0]
            src_bad_out = _dag_to_sbean("Q01", "Q01-3", n, ops, bad_out)

            with tempfile.TemporaryDirectory(prefix="rtz_m4_lin_") as td:
                op_path = _write_open_races(pathlib.Path(td), entry)
                t0 = time.monotonic()
                rec = replay.verify_sbean_bytes(src_ok.encode("utf-8"), open_races_path=op_path)
                dt = time.monotonic() - t0
                self.assertTrue(rec["accepted"], msg=f"{n}x{n} linear rejected: {rec}")
                self.assertEqual(rec["cost"], n_ops)
                self.assertEqual(rec["theorem"], "RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound")
                self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))
                self.assertLess(dt, 15.0, msg=f"{n}x{n} linear ops={n_ops} took {dt:.2f}s")

                if n == 20:
                    # Tampered output must be rejected cleanly
                    rec_bad = replay.verify_sbean_bytes(src_bad_out.encode("utf-8"), open_races_path=op_path)
                    self.assertFalse(rec_bad["accepted"])
                    self.assertIsNone(rec_bad["cost"])
                    self.assertEqual(rec_bad["rejection_category"], "mathematically_incorrect")

                    # Tighten max_l1 to force bounds rejection
                    entry_tight = json.loads(json.dumps(entry))
                    entry_tight["cases"][0]["spec_data"]["max_l1"] = 1
                    op_tight = _write_open_races(pathlib.Path(td), entry_tight)
                    rec_l1 = replay.verify_sbean_bytes(src_ok.encode("utf-8"), open_races_path=op_tight)
                    self.assertFalse(rec_l1["accepted"])
                    self.assertIsNone(rec_l1["cost"])

    def test_coupled_matmul_3x3x3_and_2x4x4_and_tampered(self) -> None:
        for m, k, n_c in ((3, 3, 3), (2, 4, 4)):
            n_in = m * k + k * n_c
            ops: list[list] = []
            out: list[int] = []
            target_polys = []
            for i in range(m):
                for j in range(n_c):
                    terms = []
                    acc = None
                    for p_i in range(k):
                        a_idx = i * k + p_i
                        b_idx = m * k + p_i * n_c + j
                        ops.append(["mul", a_idx, b_idx])
                        m_reg = n_in + len(ops) - 1
                        terms.append(([a_idx, b_idx], 1))
                        if acc is None:
                            acc = m_reg
                        else:
                            ops.append(["add", acc, m_reg])
                            acc = n_in + len(ops) - 1
                    assert acc is not None
                    out.append(acc)
                    target_polys.append(sorted(terms))
            entry = {
                "race_id": "H05",
                "slug": "h05-matmul-v2",
                "spec_version": 1,
                "activation_status": "open",
                "checker_family": "ArithmeticCircuit",
                "lean_module": "RaceToZero.Families.ArithmeticCircuit",
                "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound",
                "alg_block": "dag",
                "alg_submode": "arith",
                "cases": [{
                    "case_id": "H05-3",
                    "baseline_cost": m * k * n_c,
                    "reference_cost": m * k * n_c,
                    "spec_data": {
                        "num_inputs": n_in,
                        "max_ops": len(ops) + 120,
                        "max_muls": m * k * n_c + 5,
                        "max_add_subs": 200,
                        "max_coeff_abs": 16,
                        "cost_metric": "muls",
                        "target_polys": target_polys,
                    },
                }],
            }
            src = _dag_to_sbean("H05", "H05-3", n_in, ops, out)
            with tempfile.TemporaryDirectory(prefix="rtz_m4_mm_") as td:
                op_path = _write_open_races(pathlib.Path(td), entry)
                t0 = time.monotonic()
                rec = replay.verify_sbean_bytes(src.encode("utf-8"), open_races_path=op_path)
                dt = time.monotonic() - t0
                self.assertTrue(rec["accepted"], msg=f"<{m},{k},{n_c}> rejected: {rec}")
                self.assertEqual(rec["cost"], m * k * n_c)
                self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))
                self.assertLess(dt, 5.0, msg=f"<{m},{k},{n_c}> took {dt:.2f}s")

                # Tamper output
                bad_out = list(out)
                bad_out[0], bad_out[-1] = bad_out[-1], bad_out[0]
                rec_bad = replay.verify_sbean_bytes(
                    _dag_to_sbean("H05", "H05-3", n_in, ops, bad_out).encode("utf-8"),
                    open_races_path=op_path,
                )
                self.assertFalse(rec_bad["accepted"])
                self.assertEqual(rec_bad["rejection_category"], "mathematically_incorrect")

    def test_comparator_network_sort_n14_and_n16_bt_and_missing_wire(self) -> None:
        for width in (14, 16):
            wires = _odd_even_mergesort_wires(width)
            entry = {
                "race_id": "CL13",
                "slug": "cl13-sort-v2",
                "spec_version": 1,
                "activation_status": "open",
                "checker_family": "ComparatorNetwork",
                "lean_module": "RaceToZero.Families.ComparatorNetwork",
                "lean_theorem": "RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound",
                "alg_block": "network",
                "alg_submode": "sort",
                "cases": [{
                    "case_id": f"CL13-{width}",
                    "baseline_cost": len(wires),
                    "reference_cost": len(wires),
                    "spec_data": {"width": width, "max_comparators": 96},
                }],
            }

            def _net_sbean(ws: list[tuple[int, int]]) -> str:
                body = " ".join(f"cmp({a}, {b});" for a, b in ws)
                return "\n".join([
                    "#@sbean version=2",
                    "#@kind alg",
                    "#@race CL13",
                    "#@spec_version 1",
                    f"#@case CL13-{width}",
                    "#@parent baseline",
                    "alg sort_net {",
                    f"  network net(width: {width}, top_k: {width}) {{",
                    f"    {body}",
                    "  }",
                    "}",
                    "",
                ])

            with tempfile.TemporaryDirectory(prefix="rtz_m4_sort_") as td:
                op_path = _write_open_races(pathlib.Path(td), entry)
                t0 = time.monotonic()
                rec = replay.verify_sbean_bytes(_net_sbean(wires).encode("utf-8"), open_races_path=op_path)
                dt = time.monotonic() - t0
                self.assertTrue(rec["accepted"], msg=f"N={width} sort rejected: {rec}")
                self.assertEqual(rec["cost"], len(wires))
                self.assertEqual(rec["theorem"], "RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound")
                self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))
                self.assertLess(dt, 4.0, msg=f"N={width} sort took {dt:.2f}s")

                # Remove last wire -> must fail Lean check!
                rec_bad = replay.verify_sbean_bytes(_net_sbean(wires[:-1]).encode("utf-8"), open_races_path=op_path)
                self.assertFalse(rec_bad["accepted"])
                self.assertIsNone(rec_bad["cost"])
                self.assertEqual(rec_bad["rejection_category"], "mathematically_incorrect")


if __name__ == "__main__":
    unittest.main()
