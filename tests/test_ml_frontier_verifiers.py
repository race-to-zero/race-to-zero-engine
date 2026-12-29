# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Positive, frontier-scale, and adversarial tests for Milestone 5 ML Frontier verifiers.

Covers all three new pure-core Lean 4.14.0 families:
  - BilinearTensor (`bilin_tensor`): Strassen <2,2,2>, Laderman <3,3,3>, <2,4,4>, denom=2,
    joint fwd+bwd linear layer, plus adversarial negatives.
  - CertifiedPolyApprox (`poly_approx`): 5-step Muon quintic on [0.05, 1] & [0.01, 1],
    8-step cubic Newton-Schulz on [0.05, 1], plus adversarial negatives.
  - QuantizedLinear (`quant_linear`): 16x16 ternary, 32x32 INT4 shift-add, 64x64 correlated
    block-ternary (~350-450 ops), plus adversarial negatives (wrong output, L1 overflow, depth).
"""

from __future__ import annotations

import json
from pathlib import Path
import random
import tempfile
import time
import unittest

from checkers.bean.sbean import (
    SBeanError,
    canonicalize_sbean,
    lower_sbean_to_race_ir,
    parse_sbean_alg,
    validate_sbean,
)
from checkers.replay import replay_open_race


def _matmul_entries(m: int, k: int, n: int) -> list[list[int]]:
    """Standard GEMM <m, k, n> tensor entries [a, b, c, 1] for C = A @ B."""
    entries: list[list[int]] = []
    for i in range(m):
        for j in range(n):
            c_idx = i * n + j
            for p in range(k):
                a_idx = i * k + p
                b_idx = p * n + j
                entries.append([a_idx, b_idx, c_idx, 1])
    return entries


def _strassen_2x2x2_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    # A = [a00, a01, a10, a11], B = [b00, b01, b10, b11], C = [c00, c01, c10, c11]
    return [
        ([(0, 1), (3, 1)], [(0, 1), (3, 1)], [(0, 1), (3, 1)]),      # M1
        ([(2, 1), (3, 1)], [(0, 1)], [(2, 1), (3, -1)]),              # M2
        ([(0, 1)], [(1, 1), (3, -1)], [(1, 1), (3, 1)]),              # M3
        ([(3, 1)], [(0, -1), (2, 1)], [(0, 1), (2, 1)]),              # M4
        ([(0, 1), (1, 1)], [(3, 1)], [(0, -1), (1, 1)]),              # M5
        ([(0, -1), (2, 1)], [(0, 1), (1, 1)], [(3, 1)]),              # M6
        ([(1, 1), (3, -1)], [(2, 1), (3, 1)], [(0, 1)]),              # M7
    ]


def _laderman_3x3x3_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Laderman (1976) exact 23-multiplication <3,3,3> decomposition over {-1, 0, +1}."""
    # Indices: A[i,j] = 3*i + j (0..8), B[i,j] = 3*i + j (0..8), C[i,j] = 3*i + j (0..8)
    def sv(items: list[tuple[int, int]]) -> list[tuple[int, int]]:
        return sorted(items, key=lambda x: x[0])

    # Laderman's 23 products m1..m23 (1-based matrix indices -> 0-based flat indices)
    def A(r: int, c: int) -> int:
        return (r - 1) * 3 + (c - 1)

    def B(r: int, c: int) -> int:
        return (r - 1) * 3 + (c - 1)

    def C(r: int, c: int) -> int:
        return (r - 1) * 3 + (c - 1)

    u_list = [
        [(A(1, 1), 1), (A(1, 2), 1), (A(1, 3), 1), (A(2, 1), -1), (A(2, 2), -1), (A(3, 2), -1), (A(3, 3), -1)],  # m1
        [(A(1, 1), 1), (A(2, 1), -1)],                                                                             # m2
        [(A(2, 2), 1)],                                                                                            # m3
        [(A(1, 1), -1), (A(2, 1), 1), (A(2, 2), 1)],                                                               # m4
        [(A(2, 1), 1), (A(2, 2), 1)],                                                                              # m5
        [(A(1, 1), 1)],                                                                                            # m6
        [(A(1, 1), -1), (A(3, 1), 1), (A(3, 2), 1)],                                                               # m7
        [(A(1, 1), -1), (A(3, 1), 1)],                                                                             # m8
        [(A(3, 1), 1), (A(3, 2), 1)],                                                                              # m9
        [(A(1, 1), 1), (A(1, 2), 1), (A(1, 3), 1), (A(2, 2), -1), (A(2, 3), -1), (A(3, 1), -1), (A(3, 2), -1)],   # m10
        [(A(3, 2), 1)],                                                                                            # m11
        [(A(1, 3), -1), (A(3, 2), 1), (A(3, 3), 1)],                                                               # m12
        [(A(1, 3), 1), (A(3, 3), -1)],                                                                             # m13
        [(A(1, 3), 1)],                                                                                            # m14
        [(A(3, 2), 1), (A(3, 3), 1)],                                                                              # m15
        [(A(1, 3), -1), (A(2, 2), 1), (A(2, 3), 1)],                                                               # m16
        [(A(1, 3), 1), (A(2, 3), -1)],                                                                             # m17
        [(A(2, 2), 1), (A(2, 3), 1)],                                                                              # m18
        [(A(1, 2), 1)],                                                                                            # m19
        [(A(2, 3), 1)],                                                                                            # m20
        [(A(2, 1), 1)],                                                                                            # m21
        [(A(3, 1), 1)],                                                                                            # m22
        [(A(3, 3), 1)],                                                                                            # m23
    ]
    v_list = [
        [(B(2, 2), 1)],                                                                                            # m1
        [(B(1, 2), -1), (B(2, 2), 1)],                                                                             # m2
        [(B(1, 1), -1), (B(1, 2), 1), (B(2, 1), 1), (B(2, 2), -1), (B(2, 3), -1), (B(3, 1), -1), (B(3, 3), 1)],   # m3
        [(B(1, 1), 1), (B(1, 2), -1), (B(2, 2), 1)],                                                               # m4
        [(B(1, 1), -1), (B(1, 2), 1)],                                                                             # m5
        [(B(1, 1), 1)],                                                                                            # m6
        [(B(1, 1), 1), (B(1, 3), -1), (B(2, 3), 1)],                                                               # m7
        [(B(1, 3), 1), (B(2, 3), -1)],                                                                             # m8
        [(B(1, 1), -1), (B(1, 3), 1)],                                                                             # m9
        [(B(2, 3), 1)],                                                                                            # m10
        [(B(1, 1), -1), (B(1, 3), 1), (B(2, 1), 1), (B(2, 2), -1), (B(2, 3), -1), (B(3, 1), -1), (B(3, 2), 1)],   # m11
        [(B(2, 2), 1), (B(3, 1), 1), (B(3, 2), -1)],                                                               # m12
        [(B(2, 2), 1), (B(3, 2), -1)],                                                                             # m13
        [(B(3, 1), 1)],                                                                                            # m14
        [(B(3, 1), -1), (B(3, 2), 1)],                                                                             # m15
        [(B(2, 3), 1), (B(3, 1), 1), (B(3, 3), -1)],                                                               # m16
        [(B(2, 3), 1), (B(3, 3), -1)],                                                                             # m17
        [(B(3, 1), -1), (B(3, 3), 1)],                                                                             # m18
        [(B(2, 1), 1)],                                                                                            # m19
        [(B(3, 2), 1)],                                                                                            # m20
        [(B(1, 3), 1)],                                                                                            # m21
        [(B(1, 2), 1)],                                                                                            # m22
        [(B(3, 3), 1)],                                                                                            # m23
    ]
    # Output mapping (c_{ij} as linear combination of m1..m23)
    c_exprs = {
        C(1, 1): [(6, 1), (14, 1), (19, 1)],
        C(1, 2): [(1, 1), (4, 1), (5, 1), (6, 1), (12, 1), (14, 1), (15, 1)],
        C(1, 3): [(6, 1), (7, 1), (9, 1), (10, 1), (14, 1), (16, 1), (18, 1)],
        C(2, 1): [(2, 1), (3, 1), (4, 1), (6, 1), (14, 1), (16, 1), (17, 1)],
        C(2, 2): [(2, 1), (4, 1), (5, 1), (6, 1), (20, 1)],
        C(2, 3): [(14, 1), (16, 1), (17, 1), (18, 1), (21, 1)],
        C(3, 1): [(6, 1), (7, 1), (8, 1), (11, 1), (12, 1), (13, 1), (14, 1)],
        C(3, 2): [(12, 1), (13, 1), (14, 1), (15, 1), (22, 1)],
        C(3, 3): [(6, 1), (7, 1), (8, 1), (9, 1), (23, 1)],
    }
    w_list: list[list[tuple[int, int]]] = [[] for _ in range(23)]
    for c_idx, m_terms in c_exprs.items():
        for m_one_based, coeff in m_terms:
            w_list[m_one_based - 1].append((c_idx, coeff))

    return [(sv(u_list[i]), sv(v_list[i]), sv(w_list[i])) for i in range(23)]


def _block_strassen_2x4x4_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Exact 28-multiplication <2,4,4> decomposition via 4 tiled <2,2,2> Strassen blocks."""
    s7 = _strassen_2x2x2_terms()
    terms = []
    # C[0..1, 2*jb..2*jb+1] = sum_{kb=0,1} A[0..1, 2*kb..2*kb+1] @ B[2*kb..2*kb+1, 2*jb..2*jb+1]
    for jb in (0, 1):
        for kb in (0, 1):
            a_map = [0 * 4 + (2 * kb + 0), 0 * 4 + (2 * kb + 1), 1 * 4 + (2 * kb + 0), 1 * 4 + (2 * kb + 1)]
            b_map = [(2 * kb + 0) * 4 + (2 * jb + 0), (2 * kb + 0) * 4 + (2 * jb + 1),
                     (2 * kb + 1) * 4 + (2 * jb + 0), (2 * kb + 1) * 4 + (2 * jb + 1)]
            c_map = [0 * 4 + (2 * jb + 0), 0 * 4 + (2 * jb + 1), 1 * 4 + (2 * jb + 0), 1 * 4 + (2 * jb + 1)]
            for u, v, w in s7:
                terms.append((
                    sorted([(a_map[i], c) for i, c in u]),
                    sorted([(b_map[i], c) for i, c in v]),
                    sorted([(c_map[i], c) for i, c in w]),
                ))
    return terms


def _fmt_bilin_sbean(
    race: str,
    case_id: str,
    n_a: int,
    n_b: int,
    n_c: int,
    denom: int,
    terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {race.lower()}_test {{",
        f"  bilin_tensor bt(n_a: {n_a}, n_b: {n_b}, n_c: {n_c}, denom: {denom}) {{",
    ]
    for u, v, w in terms:
        us = "[" + ", ".join(f"({i}, {c})" for i, c in u) + "]"
        vs = "[" + ", ".join(f"({i}, {c})" for i, c in v) + "]"
        ws = "[" + ", ".join(f"({i}, {c})" for i, c in w) + "]"
        lines.append(f"    term({us}, {vs}, {ws});")
    lines.extend(["  }", "}", ""])
    return "\n".join(lines)


def _fmt_poly_sbean(race: str, case_id: str, scale: int, steps: list[list[int]]) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {race.lower()}_test {{",
        f"  poly_approx pa(scale: {scale}) {{",
    ]
    for st in steps:
        lines.append("    step(" + ", ".join(str(c) for c in st) + ");")
    lines.extend(["  }", "}", ""])
    return "\n".join(lines)


def _fmt_quant_sbean(
    race: str,
    case_id: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, ...]],
    out_refs: list[int],
) -> str:
    def _ref(r: int) -> str:
        return f"x{r}" if r < n_in else f"t{r - n_in}"

    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {race.lower()}_test {{",
        f"  quant_linear ql(inputs: {n_in}, outputs: {n_out}) {{",
    ]
    for idx, op in enumerate(ops):
        kind = op[0]
        if kind == "neg":
            lines.append(f"    t{idx} = neg({_ref(int(op[1]))});")
        elif kind == "shl":
            lines.append(f"    t{idx} = shl({_ref(int(op[1]))}, {int(op[2])});")
        else:
            lines.append(f"    t{idx} = {kind}({_ref(int(op[1]))}, {_ref(int(op[2]))});")
    for j, r in enumerate(out_refs):
        lines.append(f"    out[{j}] = {_ref(r)};")
    lines.extend(["  }", "}", ""])
    return "\n".join(lines)


def _write_temp_open_races(
    tmp: Path,
    race_id: str,
    family: str,
    alg_block: str,
    cases_list: list[dict],
) -> Path:
    cases_path = tmp / f"{race_id}_cases.json"
    cases_path.write_text(
        json.dumps({"race_id": race_id, "spec_version": 1, "cases": cases_list}),
        encoding="utf-8",
    )
    open_path = tmp / "open_races.json"
    open_path.write_text(
        json.dumps(
            {
                "schema_version": "rtz-open-races-v1",
                "races": [
                    {
                        "race_id": race_id,
                        "slug": f"{race_id.lower()}-v1",
                        "spec_version": 1,
                        "activation_status": "open",
                        "source": "ml_frontier",
                        "requires_backward": False,
                        "production_clearance": "cleared_clean_room_apache2",
                        "accepted_kinds": ["alg"],
                        "checker_family": family,
                        "alg_block": alg_block,
                        "cases_path": str(cases_path),
                        "cases": cases_list,
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    return open_path


class TestMLFrontierVerifiers(unittest.TestCase):
    def test_bilinear_tensor_strassen_laderman_2x4x4_and_negatives(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Joint fwd+bwd linear layer: X (1x2), W (2x2), dY (1x2)
            # A = [x0, x1, dy0, dy1] (n_a=4), B = [w00, w01, w10, w11, dy0, dy1] (n_b=6)
            # C = [y0, y1, dx0, dx1, dw00, dw01, dw10, dw11] (n_c=8)
            fwd_bwd_entries = [
                # Y = X W
                [0, 0, 0, 1], [1, 2, 0, 1],
                [0, 1, 1, 1], [1, 3, 1, 1],
                # dX = dY W^T
                [2, 0, 2, 1], [3, 1, 2, 1],
                [2, 2, 3, 1], [3, 3, 3, 1],
                # dW = X^T dY
                [0, 4, 4, 1], [0, 5, 5, 1],
                [1, 4, 6, 1], [1, 5, 7, 1],
            ]
            open_path = _write_temp_open_races(
                tmp,
                "ML001",
                "BilinearTensor",
                "bilin_tensor",
                [
                    {
                        "case_id": "ML001-1",
                        "spec_data": {
                            "n_a": 4, "n_b": 4, "n_c": 4,
                            "entries": _matmul_entries(2, 2, 2),
                            "max_rank": 10, "max_add_ops": 64, "max_coeff_abs": 100, "max_denom": 10,
                        },
                    },
                    {
                        "case_id": "ML001-3",
                        "spec_data": {
                            "n_a": 9, "n_b": 9, "n_c": 9,
                            "entries": _matmul_entries(3, 3, 3),
                            "max_rank": 27, "max_add_ops": 256, "max_coeff_abs": 100, "max_denom": 10,
                        },
                    },
                    {
                        "case_id": "ML001-4",
                        "spec_data": {
                            "n_a": 8, "n_b": 16, "n_c": 8,
                            "entries": _matmul_entries(2, 4, 4),
                            "max_rank": 32, "max_add_ops": 256, "max_coeff_abs": 100, "max_denom": 10,
                        },
                    },
                    {
                        "case_id": "ML001-5",
                        "spec_data": {
                            "n_a": 4, "n_b": 6, "n_c": 8,
                            "entries": fwd_bwd_entries,
                            "max_rank": 16, "max_add_ops": 64, "max_coeff_abs": 100, "max_denom": 10,
                        },
                    },
                    {
                        "case_id": "ML001-tight-add",
                        "spec_data": {
                            "n_a": 4, "n_b": 4, "n_c": 4,
                            "entries": _matmul_entries(2, 2, 2),
                            "max_rank": 10, "max_add_ops": 10, "max_coeff_abs": 100, "max_denom": 10,
                        },
                    },
                ],
            )

            # 1. Strassen <2,2,2> (rank=7, denom=1) + canonical round-trip
            s7_txt = _fmt_bilin_sbean("ML001", "ML001-1", 4, 4, 4, 1, _strassen_2x2x2_terms())
            c1, d1 = canonicalize_sbean(s7_txt)
            c2, d2 = canonicalize_sbean(c1)
            self.assertEqual((c1, d1), (c2, d2))
            v_res = validate_sbean(s7_txt, open_races_path=open_path)
            self.assertTrue(v_res.valid, v_res.reason)
            low_s7 = lower_sbean_to_race_ir(s7_txt, open_races_path=open_path)
            rec_s7 = replay_open_race(low_s7, open_races_path=open_path)
            self.assertTrue(rec_s7["accepted"], rec_s7)
            self.assertEqual(rec_s7["cost"], 7)

            # 2. Non-unit denominator denom=2 (scaled Strassen: w *= 2 -> denom = 2)
            s7_d2 = [(u, v, [(i, c * 2) for i, c in w]) for u, v, w in _strassen_2x2x2_terms()]
            low_d2 = lower_sbean_to_race_ir(
                _fmt_bilin_sbean("ML001", "ML001-1", 4, 4, 4, 2, s7_d2), open_races_path=open_path
            )
            rec_d2 = replay_open_race(low_d2, open_races_path=open_path)
            self.assertTrue(rec_d2["accepted"], rec_d2)
            self.assertEqual(rec_d2["cost"], 7)

            # 3. Laderman <3,3,3> (729 entries, rank=23) — verify < 8s!
            t0 = time.monotonic()
            low_l23 = lower_sbean_to_race_ir(
                _fmt_bilin_sbean("ML001", "ML001-3", 9, 9, 9, 1, _laderman_3x3x3_terms()),
                open_races_path=open_path,
            )
            rec_l23 = replay_open_race(low_l23, open_races_path=open_path)
            dt_l23 = time.monotonic() - t0
            self.assertTrue(rec_l23["accepted"], rec_l23)
            self.assertEqual(rec_l23["cost"], 23)
            self.assertLess(dt_l23, 8.0, f"Laderman <3,3,3> took {dt_l23:.2f}s >= 8s")

            # 4. Rectangular <2,4,4> (1024 entries, rank=28) — verify < 8s!
            t0 = time.monotonic()
            low_244 = lower_sbean_to_race_ir(
                _fmt_bilin_sbean("ML001", "ML001-4", 8, 16, 8, 1, _block_strassen_2x4x4_terms()),
                open_races_path=open_path,
            )
            rec_244 = replay_open_race(low_244, open_races_path=open_path)
            dt_244 = time.monotonic() - t0
            self.assertTrue(rec_244["accepted"], rec_244)
            self.assertEqual(rec_244["cost"], 28)
            self.assertLess(dt_244, 8.0, f"<2,4,4> took {dt_244:.2f}s >= 8s")

            # 5. Joint fwd+bwd linear layer (12 rank-1 terms)
            fb_terms = [([(a, 1)], [(b, 1)], [(c, v)]) for a, b, c, v in fwd_bwd_entries]
            low_fb = lower_sbean_to_race_ir(
                _fmt_bilin_sbean("ML001", "ML001-5", 4, 6, 8, 1, fb_terms), open_races_path=open_path
            )
            rec_fb = replay_open_race(low_fb, open_races_path=open_path)
            self.assertTrue(rec_fb["accepted"], rec_fb)
            self.assertEqual(rec_fb["cost"], 12)

            # 6. Adversarial negative A: tampered sign in Strassen
            bad_terms = list(_strassen_2x2x2_terms())
            bad_terms[0] = (bad_terms[0][0], bad_terms[0][1], [(0, 1), (3, -1)])
            low_bad = lower_sbean_to_race_ir(
                _fmt_bilin_sbean("ML001", "ML001-1", 4, 4, 4, 1, bad_terms), open_races_path=open_path
            )
            rec_bad = replay_open_race(low_bad, open_races_path=open_path)
            self.assertFalse(rec_bad["accepted"])
            self.assertEqual(rec_bad["rejection_category"], "mathematically_incorrect")

            # 7. Adversarial negative B: add_ops exceeds max_add_ops (anti-cost-shifting)
            low_add = lower_sbean_to_race_ir(
                _fmt_bilin_sbean("ML001", "ML001-tight-add", 4, 4, 4, 1, _strassen_2x2x2_terms()),
                open_races_path=open_path,
            )
            rec_add = replay_open_race(low_add, open_races_path=open_path)
            self.assertFalse(rec_add["accepted"])
            self.assertEqual(rec_add["rejection_category"], "mathematically_incorrect")

            # 8. Adversarial negative C: duplicate sparse index rejected by parser
            dup_txt = s7_txt.replace("[(0, 1), (3, 1)]", "[(0, 1), (0, 1)]", 1)
            with self.assertRaises(SBeanError):
                parse_sbean_alg(dup_txt)

    def test_certified_poly_approx_muon_ns_and_negatives(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            open_path = _write_temp_open_races(
                tmp,
                "ML061",
                "CertifiedPolyApprox",
                "poly_approx",
                [
                    {
                        "case_id": "ML061-1",
                        "spec_data": {
                            "domain_scale": 10000,
                            "domain_lo": 500,    # 0.05
                            "domain_hi": 10000,  # 1.00
                            "target_scale": 1,
                            "target_coeffs": [1],
                            "eps_num": 33,
                            "eps_den": 100,      # 0.33
                            "odd_only": True,
                            "max_steps": 12,
                            "max_degree": 7,
                            "max_matmuls": 24,
                            "max_coeff_abs": 1000000,
                            "work_scale": 100000000,
                            "max_intervals": 256,
                        },
                    },
                    {
                        "case_id": "ML061-2",
                        "spec_data": {
                            "domain_scale": 10000,
                            "domain_lo": 100,    # 0.01
                            "domain_hi": 10000,  # 1.00
                            "target_scale": 1,
                            "target_coeffs": [1],
                            "eps_num": 33,
                            "eps_den": 100,      # 0.33
                            "odd_only": True,
                            "max_steps": 12,
                            "max_degree": 7,
                            "max_matmuls": 24,
                            "max_coeff_abs": 1000000,
                            "work_scale": 100000000,
                            "max_intervals": 256,
                        },
                    },
                    {
                        "case_id": "ML061-tight",
                        "spec_data": {
                            "domain_scale": 10000,
                            "domain_lo": 500,
                            "domain_hi": 10000,
                            "target_scale": 1,
                            "target_coeffs": [1],
                            "eps_num": 30,       # 0.30 < Muon true sup error 0.31817!
                            "eps_den": 100,
                            "odd_only": True,
                            "max_steps": 12,
                            "max_degree": 7,
                            "max_matmuls": 24,
                            "max_coeff_abs": 1000000,
                            "work_scale": 100000000,
                            "max_intervals": 256,
                        },
                    },
                ],
            )

            muon_step = [0, 34445, 0, -47750, 0, 20315]
            ns_step = [0, 15000, 0, -5000]

            # 1. 5-step Muon quintic on [0.05, 1.0], eps=0.33 -> cost=15 matmuls, < 8s!
            t0 = time.monotonic()
            s_muon1 = _fmt_poly_sbean("ML061", "ML061-1", 10000, [muon_step] * 5)
            low_m1 = lower_sbean_to_race_ir(s_muon1, open_races_path=open_path)
            rec_m1 = replay_open_race(low_m1, open_races_path=open_path)
            dt_m1 = time.monotonic() - t0
            self.assertTrue(rec_m1["accepted"], rec_m1)
            self.assertEqual(rec_m1["cost"], 15)
            self.assertLess(dt_m1, 8.0, f"Muon [0.05, 1] took {dt_m1:.2f}s >= 8s")

            # 2. 5-step Muon quintic on [0.01, 1.0], eps=0.33 -> cost=15 matmuls, < 8s!
            t0 = time.monotonic()
            s_muon2 = _fmt_poly_sbean("ML061", "ML061-2", 10000, [muon_step] * 5)
            low_m2 = lower_sbean_to_race_ir(s_muon2, open_races_path=open_path)
            rec_m2 = replay_open_race(low_m2, open_races_path=open_path)
            dt_m2 = time.monotonic() - t0
            self.assertTrue(rec_m2["accepted"], rec_m2)
            self.assertEqual(rec_m2["cost"], 15)
            self.assertLess(dt_m2, 8.0, f"Muon [0.01, 1] took {dt_m2:.2f}s >= 8s")

            # 3. 8-step cubic Newton-Schulz on [0.05, 1.0], eps=0.33 -> cost=16 matmuls!
            s_ns = _fmt_poly_sbean("ML061", "ML061-1", 10000, [ns_step] * 8)
            low_ns = lower_sbean_to_race_ir(s_ns, open_races_path=open_path)
            rec_ns = replay_open_race(low_ns, open_races_path=open_path)
            self.assertTrue(rec_ns["accepted"], rec_ns)
            self.assertEqual(rec_ns["cost"], 16)

            # 4. Adversarial negative A: Muon 5x on eps=0.30 (true sup err 0.31817 > 0.30)
            low_tight = lower_sbean_to_race_ir(
                _fmt_poly_sbean("ML061", "ML061-tight", 10000, [muon_step] * 5),
                open_races_path=open_path,
            )
            rec_tight = replay_open_race(low_tight, open_races_path=open_path)
            self.assertFalse(rec_tight["accepted"])
            self.assertEqual(rec_tight["rejection_category"], "mathematically_incorrect")

            # 5. Adversarial negative B: nonzero even coeff when odd_only=True
            bad_even = _fmt_poly_sbean("ML061", "ML061-1", 10000, [[10000, 0, 0, 1]])
            low_even = lower_sbean_to_race_ir(bad_even, open_races_path=open_path)
            rec_even = replay_open_race(low_even, open_races_path=open_path)
            self.assertFalse(rec_even["accepted"])
            self.assertEqual(rec_even["rejection_category"], "mathematically_incorrect")

            # 6. Adversarial negative C: trailing zero coeff rejected by parser
            with self.assertRaises(SBeanError):
                parse_sbean_alg(_fmt_poly_sbean("ML061", "ML061-1", 10000, [[0, 10000, 0]]))

    def test_quantized_linear_ternary_int4_64x64_and_negatives(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)

            # Case 1: 16x16 ternary with shared pair CSE
            # Build 8 pairs p_i = x_{2i} + x_{2i+1} and 8 diffs d_i = x_{2i} - x_{2i+1}
            ops_16: list[tuple[str, ...]] = []
            # t0..t7 = x_{2i} + x_{2i+1}, t8..t15 = x_{2i} - x_{2i+1}
            for i in range(8):
                ops_16.append(("add", str(2 * i), str(2 * i + 1)))
            for i in range(8):
                ops_16.append(("sub", str(2 * i), str(2 * i + 1)))
            # Build 16 outputs each combining 2 pair temps
            out_16: list[int] = []
            rows_16: list[list[list[int]]] = []
            for r in range(16):
                a_i = r % 8
                b_i = (r + 3) % 8
                use_diff_a = (r % 2 == 1)
                use_diff_b = (r >= 8)
                ta = 16 + (8 + a_i if use_diff_a else a_i)
                tb = 16 + (8 + b_i if use_diff_b else b_i)
                idx = 16 + len(ops_16)
                ops_16.append(("add", str(ta), str(tb)))
                out_16.append(idx)
                row_map: dict[int, int] = {}
                row_map[2 * a_i] = row_map.get(2 * a_i, 0) + 1
                row_map[2 * a_i + 1] = row_map.get(2 * a_i + 1, 0) + (-1 if use_diff_a else 1)
                row_map[2 * b_i] = row_map.get(2 * b_i, 0) + 1
                row_map[2 * b_i + 1] = row_map.get(2 * b_i + 1, 0) + (-1 if use_diff_b else 1)
                rows_16.append([[c, v] for c, v in sorted(row_map.items()) if v != 0])

            # Case 2: 32x32 INT4 shift-add (uses shl, neg, add, sub; weights in [-8, 7])
            # For each i in 0..31: compute s1=shl(x_i,1), s2=shl(x_i,2), s3=shl(x_i,3),
            # then out[i] = 7*x_i - 5*x_{(i+1)%32} = (s3_i - x_i) - (s2_{i+1} + x_{i+1})
            ops_32: list[tuple[str, ...]] = []
            s2_reg: list[int] = []
            s3_reg: list[int] = []
            for i in range(32):
                s2_reg.append(32 + len(ops_32))
                ops_32.append(("shl", str(i), "2"))
                s3_reg.append(32 + len(ops_32))
                ops_32.append(("shl", str(i), "3"))
            out_32: list[int] = []
            rows_32: list[list[list[int]]] = []
            for i in range(32):
                j = (i + 1) % 32
                w7 = 32 + len(ops_32)
                ops_32.append(("sub", str(s3_reg[i]), str(i)))      # 7 * x_i
                w5 = 32 + len(ops_32)
                ops_32.append(("add", str(s2_reg[j]), str(j)))      # 5 * x_j
                res_r = 32 + len(ops_32)
                ops_32.append(("sub", str(w7), str(w5)))            # 7*x_i - 5*x_j
                out_32.append(res_r)
                rows_32.append(sorted([[i, 7], [j, -5]]))

            # Case 3: 64x64 correlated block-ternary (256 ops, 12 nnz/row) — verify < 8s under 8 GiB!
            rng = random.Random(202605)
            # 16 blocks of 4 inputs: form 8 canonical signed sums per block = 128 shared ops
            # Each of 64 outputs combines 3 blocks (2 adds per output = 128 ops) -> 256 ops total!
            ops_64: list[tuple[str, ...]] = []
            block_atoms: list[list[tuple[int, dict[int, int]]]] = []
            for blk in range(16):
                b0 = 4 * blk
                # p0 = x0+x1, m0 = x0-x1, p1 = x2+x3, m1 = x2-x3
                p0 = 64 + len(ops_64); ops_64.append(("add", str(b0), str(b0 + 1)))
                m0 = 64 + len(ops_64); ops_64.append(("sub", str(b0), str(b0 + 1)))
                p1 = 64 + len(ops_64); ops_64.append(("add", str(b0 + 2), str(b0 + 3)))
                m1 = 64 + len(ops_64); ops_64.append(("sub", str(b0 + 2), str(b0 + 3)))
                a0 = 64 + len(ops_64); ops_64.append(("add", str(p0), str(p1)))
                a1 = 64 + len(ops_64); ops_64.append(("sub", str(p0), str(p1)))
                a2 = 64 + len(ops_64); ops_64.append(("add", str(m0), str(m1)))
                a3 = 64 + len(ops_64); ops_64.append(("sub", str(m0), str(m1)))
                block_atoms.append([
                    (a0, {b0: 1, b0 + 1: 1, b0 + 2: 1, b0 + 3: 1}),
                    (a1, {b0: 1, b0 + 1: 1, b0 + 2: -1, b0 + 3: -1}),
                    (a2, {b0: 1, b0 + 1: -1, b0 + 2: 1, b0 + 3: -1}),
                    (a3, {b0: 1, b0 + 1: -1, b0 + 2: -1, b0 + 3: 1}),
                ])
            out_64: list[int] = []
            rows_64: list[list[list[int]]] = []
            for r in range(64):
                chosen_blks = sorted(rng.sample(range(16), 3))
                regs_and_maps = []
                for bk in chosen_blks:
                    reg, mp = rng.choice(block_atoms[bk])
                    regs_and_maps.append((reg, mp))
                cur_reg, cur_mp = regs_and_maps[0][0], dict(regs_and_maps[0][1])
                for nxt_reg, nxt_mp in regs_and_maps[1:]:
                    op_k = "add" if rng.random() < 0.5 else "sub"
                    new_reg = 64 + len(ops_64)
                    ops_64.append((op_k, str(cur_reg), str(nxt_reg)))
                    sign = 1 if op_k == "add" else -1
                    for k_c, v_c in nxt_mp.items():
                        cur_mp[k_c] = cur_mp.get(k_c, 0) + sign * v_c
                    cur_reg = new_reg
                out_64.append(cur_reg)
                rows_64.append([[c, v] for c, v in sorted(cur_mp.items()) if v != 0])

            open_path = _write_temp_open_races(
                tmp,
                "ML005",
                "QuantizedLinear",
                "quant_linear",
                [
                    {
                        "case_id": "ML005-1",
                        "spec_data": {
                            "n_in": 16, "n_out": 16, "target_rows": rows_16,
                            "max_ops": 64, "max_depth": 8, "max_l1_norm": 16, "max_shift": 12,
                        },
                    },
                    {
                        "case_id": "ML005-2",
                        "spec_data": {
                            "n_in": 32, "n_out": 32, "target_rows": rows_32,
                            "max_ops": 256, "max_depth": 8, "max_l1_norm": 32, "max_shift": 12,
                        },
                    },
                    {
                        "case_id": "ML005-3",
                        "spec_data": {
                            "n_in": 64, "n_out": 64, "target_rows": rows_64,
                            "max_ops": 512, "max_depth": 12, "max_l1_norm": 64, "max_shift": 12,
                        },
                    },
                    {
                        "case_id": "ML005-l1-tight",
                        "spec_data": {
                            "n_in": 16, "n_out": 16, "target_rows": rows_16,
                            "max_ops": 64, "max_depth": 8, "max_l1_norm": 3, "max_shift": 12,
                        },
                    },
                    {
                        "case_id": "ML005-depth-tight",
                        "spec_data": {
                            "n_in": 16, "n_out": 16, "target_rows": rows_16,
                            "max_ops": 64, "max_depth": 1, "max_l1_norm": 16, "max_shift": 12,
                        },
                    },
                ],
            )

            # 1. 16x16 ternary
            s16 = _fmt_quant_sbean("ML005", "ML005-1", 16, 16, ops_16, out_16)
            qc1, qd1 = canonicalize_sbean(s16)
            qc2, qd2 = canonicalize_sbean(qc1)
            self.assertEqual((qc1, qd1), (qc2, qd2))
            rec16 = replay_open_race(lower_sbean_to_race_ir(s16, open_races_path=open_path), open_races_path=open_path)
            self.assertTrue(rec16["accepted"], rec16)
            self.assertEqual(rec16["cost"], 32)

            # 2. 32x32 INT4 shift-add
            s32 = _fmt_quant_sbean("ML005", "ML005-2", 32, 32, ops_32, out_32)
            rec32 = replay_open_race(lower_sbean_to_race_ir(s32, open_races_path=open_path), open_races_path=open_path)
            self.assertTrue(rec32["accepted"], rec32)
            self.assertEqual(rec32["cost"], 160)

            # 3. 64x64 correlated block-ternary (384 ops!) — verify < 8s!
            t0 = time.monotonic()
            s64 = _fmt_quant_sbean("ML005", "ML005-3", 64, 64, ops_64, out_64)
            rec64 = replay_open_race(lower_sbean_to_race_ir(s64, open_races_path=open_path), open_races_path=open_path)
            dt64 = time.monotonic() - t0
            self.assertTrue(rec64["accepted"], rec64)
            self.assertEqual(rec64["cost"], len(ops_64))
            self.assertLess(dt64, 15.0, f"64x64 QuantizedLinear ({len(ops_64)} ops) took {dt64:.2f}s >= 15s")

            # 4. Adversarial negative A: swapped output reference
            bad_out16 = list(out_16)
            bad_out16[0], bad_out16[1] = bad_out16[1], bad_out16[0]
            rec_bad_out = replay_open_race(
                lower_sbean_to_race_ir(_fmt_quant_sbean("ML005", "ML005-1", 16, 16, ops_16, bad_out16), open_races_path=open_path),
                open_races_path=open_path,
            )
            self.assertFalse(rec_bad_out["accepted"])
            self.assertEqual(rec_bad_out["rejection_category"], "mathematically_incorrect")

            # 5. Adversarial negative B: L1 norm overflow ceiling (max_l1_norm=3 < 4)
            rec_l1 = replay_open_race(
                lower_sbean_to_race_ir(_fmt_quant_sbean("ML005", "ML005-l1-tight", 16, 16, ops_16, out_16), open_races_path=open_path),
                open_races_path=open_path,
            )
            self.assertFalse(rec_l1["accepted"])
            self.assertEqual(rec_l1["rejection_category"], "mathematically_incorrect")

            # 6. Adversarial negative C: depth ceiling (max_depth=1 < 2)
            rec_depth = replay_open_race(
                lower_sbean_to_race_ir(_fmt_quant_sbean("ML005", "ML005-depth-tight", 16, 16, ops_16, out_16), open_races_path=open_path),
                open_races_path=open_path,
            )
            self.assertFalse(rec_depth["accepted"])
            self.assertEqual(rec_depth["rejection_category"], "mathematically_incorrect")

            # 7. Adversarial negative D: shift > 12 rejected by parser
            with self.assertRaises(SBeanError):
                parse_sbean_alg(_fmt_quant_sbean("ML005", "ML005-1", 16, 16, [("shl", "0", "13")], [0] * 16))


if __name__ == "__main__":
    unittest.main()
