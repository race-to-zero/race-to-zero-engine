#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Milestone 5 ML Frontier generator (100-family roadmap + 12 Wave A packages / 36 cases).

Emits:
  - challenges/ml_frontier/roadmap.json (schema_version: "rtz-ml-frontier-roadmap-v1", ML001-ML100)
  - 12 Wave A live packages under challenges/MLxxx/v1/:
      BilinearTensor (3):      ML001, ML002, ML014
      QuantizedLinear (4):     ML005, ML006, ML007, ML034
      CertifiedPolyApprox (2): ML061, ML062
      MemorySchedule (3):      ML016, ML047, ML055

Guardrails:
  - Pure deterministic seeded generation with canonical SHA-256 generator_digest.
  - Maintainer-only activation guard: NEVER auto-activates untrusted proposals or mutates
    challenges/open_races.json without explicit maintainer invocation.
  - Zero edits to challenges/registry/problems.json (144-family invariant preserved).
  - Pure-core Lean 4.14.0 replay (< 8s / 8 GiB RLIMIT_AS) for every baseline & reference .sbean.

Usage:
    python3 -m tools.ml_frontier_generator --write
    python3 -m tools.ml_frontier_generator --write --only ML016,ML047,ML055
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random
import shutil
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.memory_schedule import MemNodeSpec, MemoryScheduleCase, MemoryScheduleChecker
from tools.generate_milestone2_challenges import _is_pure_ascii, _simulate_order_schedule
from tools.ml_frontier_roadmap_data import (
    ROADMAP_SCHEMA_VERSION,
    WAVE_A_OPEN_IDS,
    build_roadmap_document,
)

GENERATOR_ID = "ml_frontier_generator"
GENERATOR_VERSION = "1.0.0"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"


def _canonical_digest(payload: dict[str, Any]) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _fmt_hdr(race_id: str, spec_ver: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_ver}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


# =============================================================================
# 1. BilinearTensor builders (ML001, ML002, ML014)
# =============================================================================

def _matmul_entries(m: int, k: int, n: int) -> list[list[int]]:
    out: list[list[int]] = []
    for i in range(m):
        for p in range(k):
            for j in range(n):
                out.append([i * k + p, p * n + j, i * n + j, 1])
    return out


def _naive_bilinear_terms(entries: list[list[int]]) -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    return [([(a, 1)], [(b, 1)], [(c, coeff)]) for a, b, c, coeff in entries]


def _verify_bilinear_terms(
    n_a: int,
    n_b: int,
    n_c: int,
    entries: list[list[int]],
    terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
    denom: int = 1,
) -> int:
    acc: dict[tuple[int, int, int], int] = {}
    fanin = [0] * n_c
    add_ops = 0
    for u, v, w in terms:
        assert u and v and w, "Empty sparse factor list"
        add_ops += max(0, len(u) - 1) + max(0, len(v) - 1)
        for idx, _ in w:
            fanin[idx] += 1
        for a, ca in u:
            assert 0 <= a < n_a and ca != 0
            for b, cb in v:
                assert 0 <= b < n_b and cb != 0
                for c, cc in w:
                    assert 0 <= c < n_c and cc != 0
                    acc[(a, b, c)] = acc.get((a, b, c), 0) + ca * cb * cc
    add_ops += sum(max(0, f - 1) for f in fanin)
    acc = {k: val for k, val in acc.items() if val != 0}
    exp = {(a, b, c): coeff * denom for a, b, c, coeff in entries}
    assert acc == exp, f"Bilinear tensor mismatch: {len(acc)} vs {len(exp)}"
    return add_ops


def _render_bilin_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    block_name: str,
    n_a: int,
    n_b: int,
    n_c: int,
    denom: int,
    terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
) -> str:
    def _fmt_vec(vec: list[tuple[int, int]]) -> str:
        return "[" + ", ".join(f"({idx}, {coeff})" for idx, coeff in vec) + "]"

    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append(f"alg {race_id.lower()}_{case_id.split('-')[1]} {{")
    lines.append(f"  bilin_tensor {block_name}(n_a: {n_a}, n_b: {n_b}, n_c: {n_c}, denom: {denom}) {{")
    for u, v, w in terms:
        lines.append(f"    term({_fmt_vec(u)}, {_fmt_vec(v)}, {_fmt_vec(w)});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _parse_mat_expr(expr: str, cols: int) -> list[tuple[int, int]]:
    d: dict[int, int] = {}
    s = expr.replace(" ", "").replace("-", "+-")
    for tok in s.split("+"):
        if not tok:
            continue
        sgn = -1 if tok.startswith("-") else 1
        if tok.startswith("-"):
            tok = tok[1:]
        r, c = int(tok[1]) - 1, int(tok[2]) - 1
        idx = r * cols + c
        d[idx] = d.get(idx, 0) + sgn
    return sorted((k, v) for k, v in d.items() if v != 0)


def _strassen_222_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    raw = [
        ("a11+a22", "b11+b22", "c11+c22"),
        ("a21+a22", "b11", "c21-c22"),
        ("a11", "b12-b22", "c12+c22"),
        ("a22", "b21-b11", "c11+c21"),
        ("a11+a12", "b22", "-c11+c12"),
        ("a21-a11", "b11+b12", "c22"),
        ("a12-a22", "b21+b22", "c11"),
    ]
    return [(_parse_mat_expr(u, 2), _parse_mat_expr(v, 2), _parse_mat_expr(w, 2)) for u, v, w in raw]


def _hopcroft_kerr_233_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Exact 15-multiplication {-1,0,+1} bilinear decomposition of <2,3,3>."""
    return [
        ([(1, 1), (2, 1), (5, -1)], [(3, 1), (7, -1)], [(0, 1), (3, 1), (4, 1)]),
        ([(1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(1, 1)], [(1, -1), (2, 1), (3, -1), (4, -1)]),
        ([(1, -1), (2, -1)], [(7, -1)], [(0, 1), (1, 1), (3, 1), (4, 1)]),
        ([(0, -1), (2, 1)], [(8, 1)], [(2, 1), (5, 1)]),
        ([(2, 1), (5, -1)], [(0, 1), (1, -1), (2, -1), (3, -1), (6, 1), (8, -1)], [(0, 1)]),
        ([(4, -1)], [(3, 1), (4, -1)], [(4, 1)]),
        ([(0, -1), (2, 1), (3, 1), (4, -1), (5, -1)], [(5, 1)], [(1, 1), (2, -1), (5, -1)]),
        ([(0, -1)], [(1, 1), (2, 1), (8, 1)], [(0, -1), (2, -1)]),
        ([(0, 1), (2, -1), (5, 1)], [(0, -1), (1, 1), (2, 1), (8, 1)], [(0, -1), (5, 1)]),
        ([(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(1, -1), (5, -1)], [(1, -1), (2, 1)]),
        ([(1, -1), (2, -1), (4, 1), (5, 1)], [(1, 1), (3, 1)], [(3, 1), (4, 1)]),
        ([(3, -1)], [(0, -1), (1, 1)], [(3, 1), (5, 1)]),
        ([(1, -1)], [(4, -1), (5, -1), (7, 1)], [(1, 1)]),
        ([(0, 1), (2, -1), (3, -1), (5, 1)], [(0, -1), (1, 1), (2, 1), (5, 1)], [(5, -1)]),
        ([(5, 1)], [(6, -1), (7, 1)], [(0, -1), (3, -1)]),
    ]


def _laderman_333_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Exact Laderman (1976) 23-multiplication decomposition of <3,3,3>."""
    m_uv = [
        ("a11+a12+a13-a21-a22-a32-a33", "b22"),
        ("a11-a21", "-b12+b22"),
        ("a22", "-b11+b12+b21-b22-b23-b31+b33"),
        ("-a11+a21+a22", "b11-b12+b22"),
        ("a21+a22", "-b11+b12"),
        ("a11", "b11"),
        ("-a11+a31+a32", "b11-b13+b23"),
        ("-a11+a31", "b13-b23"),
        ("a31+a32", "-b11+b13"),
        ("a11+a12+a13-a22-a23-a31-a32", "b23"),
        ("a32", "-b11+b13+b21-b22-b23-b31+b32"),
        ("-a13+a32+a33", "b22+b31-b32"),
        ("a13-a33", "b22-b32"),
        ("a13", "b31"),
        ("a32+a33", "-b31+b32"),
        ("-a13+a22+a23", "b23+b31-b33"),
        ("a13-a23", "b23-b33"),
        ("a22+a23", "-b31+b33"),
        ("a12", "b21"),
        ("a23", "b32"),
        ("a21", "b13"),
        ("a31", "b12"),
        ("a33", "b33"),
    ]
    c_defs = {
        "c11": [6, 14, 19],
        "c12": [1, 4, 5, 6, 12, 14, 15],
        "c13": [6, 7, 9, 10, 14, 16, 18],
        "c21": [2, 3, 4, 6, 14, 16, 17],
        "c22": [2, 4, 5, 6, 20],
        "c23": [14, 16, 17, 18, 21],
        "c31": [6, 7, 8, 11, 12, 13, 14],
        "c32": [12, 13, 14, 15, 22],
        "c33": [6, 7, 8, 9, 23],
    }
    w_by_m: list[list[tuple[int, int]]] = [[] for _ in range(23)]
    for cname, mlist in c_defs.items():
        cidx = (int(cname[1]) - 1) * 3 + (int(cname[2]) - 1)
        for m1 in mlist:
            w_by_m[m1 - 1].append((cidx, 1))
    return [
        (_parse_mat_expr(ue, 3), _parse_mat_expr(ve, 3), sorted(w_by_m[r]))
        for r, (ue, ve) in enumerate(m_uv)
    ]


def _embed_terms(
    terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
    map_a: Any,
    map_b: Any,
    map_c: Any,
) -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    out = []
    for u, v, w in terms:
        out.append((
            sorted((map_a(i), c) for i, c in u),
            sorted((map_b(i), c) for i, c in v),
            sorted((map_c(i), c) for i, c in w),
        ))
    return out


def _cyclic_permute_terms(
    terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
    m: int,
    k: int,
    n: int,
) -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Convert <m,k,n> decomposition to <k,n,m> via Tr(A B C^T) = Tr(B C^T A)."""
    # Old: A (m x k, i*k+p), B (k x n, p*n+j), C (m x n, i*n+j)
    # New: A' = B (k x n, p*n+j), B' = C^T (n x m, j*m+i), C' = A^T (k x m, p*m+i)
    out = []
    for u, v, w in terms:
        u2 = sorted(v)
        v2 = sorted(((idx % n) * m + (idx // n), c) for idx, c in w)
        w2 = sorted(((idx % k) * m + (idx // k), c) for idx, c in u)
        out.append((u2, v2, w2))
    return out


def _transpose_terms(
    terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
    m: int,
    k: int,
    n: int,
) -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Convert <m,k,n> decomposition to <n,k,m> via (AB)^T = B^T A^T."""
    out = []
    for u, v, w in terms:
        # New A' = B^T (n x k, j*k+p) from old B (k x n, p*n+j)
        # New B' = A^T (k x m, p*m+i) from old A (m x k, i*k+p)
        # New C' = C^T (n x m, j*m+i) from old C (m x n, i*n+j)
        u2 = sorted(((idx % n) * k + (idx // n), c) for idx, c in v)
        v2 = sorted(((idx % k) * m + (idx // k), c) for idx, c in u)
        w2 = sorted(((idx % n) * m + (idx // n), c) for idx, c in w)
        out.append((u2, v2, w2))
    return out


# Published (non-Lean) literature facts about exact tensor rank, surfaced honestly in cases.json.
# None of these are formally verified in this repository; they only inform bot targeting and
# contributor expectations. A case is PROVEN_OPTIMAL only after a pure-core Lean lower bound lands.
_LITERATURE_RANK_NOTES: dict[str, dict[str, Any]] = {
    "ML001-1": {
        "literature_rank_lower_bound": 7,
        "source": "Winograd (1971); Hopcroft & Kerr (1971): rank of <2,2,2> is exactly 7.",
        "expected_headroom": "none (calibration case; shipped Strassen reference meets the published lower bound)",
        "lean_lower_bound": None,
        "recommended_bot_eligible": False,
    },
    "ML002-1": {
        "literature_rank_lower_bound": 11,
        "source": "Alekseyev (1985): rank of <2,2,3> (cyclically equivalent to <2,3,2>) is exactly 11.",
        "expected_headroom": "none (calibration case; shipped reference meets the published lower bound)",
        "lean_lower_bound": None,
        "recommended_bot_eligible": False,
    },
    "ML001-3": {
        "literature_rank_lower_bound": 19,
        "source": "Blaser (2003): rank of <3,3,3> is at least 19; best known integer upper bound is 23 (Laderman 1976).",
        "expected_headroom": "open (19..23)",
        "lean_lower_bound": None,
        "recommended_bot_eligible": True,
    },
}


def _build_ml001() -> dict[str, Any]:
    s222 = _strassen_222_terms()
    hk233 = _hopcroft_kerr_233_terms()
    lad333 = _laderman_333_terms()
    cases_cfg = [
        ("ML001-1", "matmul_2x2x2", 2, 2, 2, s222, "Tier 2"),
        ("ML001-2", "matmul_2x3x3", 2, 3, 3, hk233, "Tier 4"),
        ("ML001-3", "matmul_3x3x3", 3, 3, 3, lad333, "Frontier"),
    ]
    cases_out = []
    for cid, bname, m, k, n, ref_terms, tier in cases_cfg:
        entries = _matmul_entries(m, k, n)
        na, nb, nc = m * k, k * n, m * n
        base_terms = _naive_bilinear_terms(entries)
        add_b = _verify_bilinear_terms(na, nb, nc, entries, base_terms, 1)
        add_r = _verify_bilinear_terms(na, nb, nc, entries, ref_terms, 1)
        bc, rc = len(base_terms), len(ref_terms)
        assert rc < bc
        max_add = max(add_b, add_r) + 128
        inv_terms = ref_terms[:-1]  # Missing 1 rank-1 term -> fails bilinear tensor equality!
        lit = _LITERATURE_RANK_NOTES.get(cid)
        cases_out.append({
            "case_id": cid,
            **({"literature_note": lit} if lit else {}),
            "difficulty_tier": tier,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "verifier_family": "BilinearTensor",
                "alg_block": "bilin_tensor",
                "n_a": na,
                "n_b": nb,
                "n_c": nc,
                "entries": entries,
                "max_rank": bc,
                "max_add_ops": max_add,
                "max_coeff_abs": 1000,
                "max_denom": 1000,
            },
            "baseline_sbean": _render_bilin_sbean("ML001", cid, "none", bname, na, nb, nc, 1, base_terms),
            "reference_sbean": _render_bilin_sbean("ML001", cid, "baseline", bname, na, nb, nc, 1, ref_terms),
            "invalid_sbean": _render_bilin_sbean("ML001", cid, "baseline", bname, na, nb, nc, 1, inv_terms),
        })
    return {
        "race_id": "ML001",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact non-commutative integer bilinear tensor decompositions for dense GEMM "
            "<2,2,2> (naive 8 -> Strassen 7), <2,3,3> (naive 18 -> Hopcroft-Kerr 15), and "
            "<3,3,3> (naive 27 -> Laderman 23; open integer rank 19..23). Bounded add_ops prevents linear bloat."
        ),
        "scope_disclaimer": None,
        "work_unit": "Bilinear multiplications (tensor rank R)",
        "cases": cases_out,
    }


def _build_ml002() -> dict[str, Any]:
    s222 = _strassen_222_terms()
    # <2,3,2>: split k=0..1 (Strassen <2,2,2>, 7) + k=2 (outer product <2,1,2>, 4) = 11
    t232 = _embed_terms(
        s222,
        lambda i: (i // 2) * 3 + (i % 2),
        lambda i: (i // 2) * 2 + (i % 2),
        lambda i: i,
    ) + [([(i * 3 + 2, 1)], [(2 * 2 + j, 1)], [(i * 2 + j, 1)]) for i in range(2) for j in range(2)]

    # <2,2,4>: two <2,2,2> blocks over col halves j in {0,1} and {2,3} = 14
    t224 = _embed_terms(
        s222,
        lambda i: i,
        lambda i: (i // 2) * 4 + (i % 2),
        lambda i: (i // 2) * 4 + (i % 2),
    ) + _embed_terms(
        s222,
        lambda i: i,
        lambda i: (i // 2) * 4 + 2 + (i % 2),
        lambda i: (i // 2) * 4 + 2 + (i % 2),
    )

    # <2,4,4>: four <2,2,2> Strassen blocks = 28 (strictly < 32 naive; open coupled rank <= 26!)
    t244 = []
    for kb in (0, 2):
        for nb_off in (0, 2):
            t244.extend(
                _embed_terms(
                    s222,
                    lambda i, kb=kb: (i // 2) * 4 + kb + (i % 2),
                    lambda i, kb=kb, no=nb_off: (kb + (i // 2)) * 4 + no + (i % 2),
                    lambda i, no=nb_off: (i // 2) * 4 + no + (i % 2),
                )
            )

    cases_cfg = [
        ("ML002-1", "matmul_2x3x2", 2, 3, 2, t232, "Tier 2"),
        ("ML002-2", "matmul_2x2x4", 2, 2, 4, t224, "Tier 3"),
        ("ML002-3", "matmul_2x4x4", 2, 4, 4, t244, "Tier 4"),
    ]
    cases_out = []
    for cid, bname, m, k, n, ref_terms, tier in cases_cfg:
        entries = _matmul_entries(m, k, n)
        na, nb, nc = m * k, k * n, m * n
        base_terms = _naive_bilinear_terms(entries)
        add_b = _verify_bilinear_terms(na, nb, nc, entries, base_terms, 1)
        add_r = _verify_bilinear_terms(na, nb, nc, entries, ref_terms, 1)
        bc, rc = len(base_terms), len(ref_terms)
        assert rc < bc
        max_add = max(add_b, add_r) + 128
        inv_terms = ref_terms[:-1]
        lit = _LITERATURE_RANK_NOTES.get(cid)
        cases_out.append({
            "case_id": cid,
            **({"literature_note": lit} if lit else {}),
            "difficulty_tier": tier,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "verifier_family": "BilinearTensor",
                "alg_block": "bilin_tensor",
                "n_a": na,
                "n_b": nb,
                "n_c": nc,
                "entries": entries,
                "max_rank": bc,
                "max_add_ops": max_add,
                "max_coeff_abs": 1000,
                "max_denom": 1000,
            },
            "baseline_sbean": _render_bilin_sbean("ML002", cid, "none", bname, na, nb, nc, 1, base_terms),
            "reference_sbean": _render_bilin_sbean("ML002", cid, "baseline", bname, na, nb, nc, 1, ref_terms),
            "invalid_sbean": _render_bilin_sbean("ML002", cid, "baseline", bname, na, nb, nc, 1, inv_terms),
        })
    return {
        "race_id": "ML002",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact non-commutative integer bilinear tensor decompositions for rectangular GEMM "
            "<2,3,2> (12 -> 11), <2,2,4> (16 -> 14), and <2,4,4> (32 -> 28 block-Strassen reference; "
            "coupled rank <= 26). Bounded add_ops prevents linear bloat."
        ),
        "scope_disclaimer": None,
        "work_unit": "Bilinear multiplications (tensor rank R)",
        "cases": cases_out,
    }


def _build_ml014() -> dict[str, Any]:
    """Joint forward+backward linear-layer bilinear tensor (Y=XW, dX=dY W^T, dW=X^T dY).

    Input packing:
      A = [X (B x I), dY_left (B x O)]            -> n_a = B*I + B*O
      B_vec = [W (I x O), dY_right (B x O)]       -> n_b = I*O + B*O
      C = [Y (B x O), dX (B x I), dW (I x O)]     -> n_c = B*O + B*I + I*O
    Forward Y and backward dX share W; forward Y and backward dW share X.
    """
    s222 = _strassen_222_terms()
    hk233 = _hopcroft_kerr_233_terms()
    # Build <2,3,2> (11), <2,2,3> (11), <3,2,2> (11) from Strassen + outer product
    t232 = _embed_terms(
        s222,
        lambda i: (i // 2) * 3 + (i % 2),
        lambda i: (i // 2) * 2 + (i % 2),
        lambda i: i,
    ) + [([(i * 3 + 2, 1)], [(2 * 2 + j, 1)], [(i * 2 + j, 1)]) for i in range(2) for j in range(2)]
    t223 = _cyclic_permute_terms(t232, 2, 3, 2)  # <2,3,2> -> <3,2,2>
    t322 = t223
    t223_exact = _transpose_terms(t322, 3, 2, 2)  # <3,2,2> -> <2,2,3>
    hk323 = _cyclic_permute_terms(_cyclic_permute_terms(hk233, 2, 3, 3), 3, 3, 2)  # <2,3,3> -> <3,3,2> -> <3,2,3>

    def _make_joint(B: int, I: int, O: int, t_y: Any, t_dx: Any, t_dw: Any) -> tuple[int, int, int, list[list[int]], list[Any]]:
        na = B * I + B * O
        nb = I * O + B * O
        nc = B * O + B * I + I * O
        off_dyl = B * I
        off_dyr = I * O
        off_dx = B * O
        off_dw = B * O + B * I

        entries: list[list[int]] = []
        # 1. Y[b,o] = sum_i X[b,i] * W[i,o]
        for b in range(B):
            for i in range(I):
                for o in range(O):
                    entries.append([b * I + i, i * O + o, b * O + o, 1])
        # 2. dX[b,i] = sum_o dY_left[b,o] * W[i,o]  (= dY * W^T, shape <B,O,I>)
        for b in range(B):
            for o in range(O):
                for i in range(I):
                    entries.append([off_dyl + b * O + o, i * O + o, off_dx + b * I + i, 1])
        # 3. dW[i,o] = sum_b X[b,i] * dY_right[b,o] (= X^T * dY, shape <I,B,O>)
        for i in range(I):
            for b in range(B):
                for o in range(O):
                    entries.append([b * I + i, off_dyr + b * O + o, off_dw + i * O + o, 1])

        ref_terms = []
        # Embed Y: <B,I,O>
        ref_terms.extend(_embed_terms(t_y, lambda idx: idx, lambda idx: idx, lambda idx: idx))
        # Embed dX: <B,O,I> where right matrix is W^T (o*I+i -> W[i,o] = i*O+o)
        ref_terms.extend(
            _embed_terms(
                t_dx,
                lambda idx: off_dyl + idx,
                lambda idx: (idx % I) * O + (idx // I),
                lambda idx: off_dx + idx,
            )
        )
        # Embed dW: <I,B,O> where left matrix is X^T (i*B+b -> X[b,i] = b*I+i)
        ref_terms.extend(
            _embed_terms(
                t_dw,
                lambda idx: (idx % B) * I + (idx // B),
                lambda idx: off_dyr + idx,
                lambda idx: off_dw + idx,
            )
        )
        return na, nb, nc, entries, ref_terms

    cases_cfg = [
        ("ML014-1", "fwdbwd_2x2x2", 2, 2, 2, s222, s222, s222, "Tier 3"),
        ("ML014-2", "fwdbwd_2x3x2", 2, 3, 2, t232, t223_exact, t322, "Tier 4"),
        ("ML014-3", "fwdbwd_2x3x3", 2, 3, 3, hk233, hk233, hk323, "Frontier"),
    ]
    cases_out = []
    for cid, bname, B, I, O, ty, tdx, tdw, tier in cases_cfg:
        na, nb, nc, entries, ref_terms = _make_joint(B, I, O, ty, tdx, tdw)
        base_terms = _naive_bilinear_terms(entries)
        add_b = _verify_bilinear_terms(na, nb, nc, entries, base_terms, 1)
        add_r = _verify_bilinear_terms(na, nb, nc, entries, ref_terms, 1)
        bc, rc = len(base_terms), len(ref_terms)
        assert rc < bc
        max_add = max(add_b, add_r) + 192
        inv_terms = ref_terms[:-1]
        cases_out.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "verifier_family": "BilinearTensor",
                "alg_block": "bilin_tensor",
                "n_a": na,
                "n_b": nb,
                "n_c": nc,
                "entries": entries,
                "max_rank": bc,
                "max_add_ops": max_add,
                "max_coeff_abs": 1000,
                "max_denom": 1000,
            },
            "baseline_sbean": _render_bilin_sbean("ML014", cid, "none", bname, na, nb, nc, 1, base_terms),
            "reference_sbean": _render_bilin_sbean("ML014", cid, "baseline", bname, na, nb, nc, 1, ref_terms),
            "invalid_sbean": _render_bilin_sbean("ML014", cid, "baseline", bname, na, nb, nc, 1, inv_terms),
        })
    return {
        "race_id": "ML014",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact joint forward+backward linear-layer bilinear tensor (Y=XW, dX=dY W^T, dW=X^T dY) "
            "over Z for (B,I,O) in {(2,2,2), (2,3,2), (2,3,3)} (naive 24/36/54 -> 3x-fast reference 21/33/45). "
            "Forward and backward share X and W inputs; covers exact integer multilinearity, not FP rounding."
        ),
        "scope_disclaimer": "Exact integer bilinear forward+backward linear-layer tensor only; does not verify floating-point rounding.",
        "work_unit": "Joint fwd+bwd bilinear multiplications (tensor rank R)",
        "cases": cases_out,
    }


# =============================================================================
# 2. QuantizedLinear builders (ML005, ML006, ML007, ML034)
# =============================================================================

def _eval_ql_dag(n_in: int, ops: list[list[Any]], out: list[int]) -> tuple[list[list[list[int]]], int, int, int]:
    vecs: list[dict[int, int]] = [{i: 1} for i in range(n_in)]
    depths = [0] * n_in
    l1s = [1] * n_in
    for op in ops:
        k = op[0]
        if k == "add":
            a, b = op[1], op[2]
            d = dict(vecs[a])
            for c, v in vecs[b].items():
                nv = d.get(c, 0) + v
                if nv == 0:
                    d.pop(c, None)
                else:
                    d[c] = nv
            vecs.append(d)
            depths.append(max(depths[a], depths[b]) + 1)
            l1s.append(sum(abs(v) for v in d.values()))
        elif k == "sub":
            a, b = op[1], op[2]
            d = dict(vecs[a])
            for c, v in vecs[b].items():
                nv = d.get(c, 0) - v
                if nv == 0:
                    d.pop(c, None)
                else:
                    d[c] = nv
            vecs.append(d)
            depths.append(max(depths[a], depths[b]) + 1)
            l1s.append(sum(abs(v) for v in d.values()))
        elif k == "neg":
            a = op[1]
            d = {c: -v for c, v in vecs[a].items()}
            vecs.append(d)
            depths.append(depths[a] + 1)
            l1s.append(l1s[a])
        elif k == "shl":
            a, s = op[1], op[2]
            d = {c: v << s for c, v in vecs[a].items()}
            vecs.append(d)
            depths.append(depths[a] + 1)
            l1s.append(l1s[a] << s)
        else:
            raise ValueError(f"Unknown quant_linear op {k}")
    out_rows = [[[c, v] for c, v in sorted(vecs[r].items())] for r in out]
    return out_rows, len(ops), max((depths[r] for r in out), default=0), max(l1s, default=1)


def _render_ql_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    block_name: str,
    n_in: int,
    n_out: int,
    ops: list[list[Any]],
    out: list[int],
) -> str:
    def _ref(r: int) -> str:
        return f"x{r}" if r < n_in else f"t{r - n_in}"

    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append(f"alg {race_id.lower()}_{case_id.split('-')[1]} {{")
    lines.append(f"  quant_linear {block_name}(inputs: {n_in}, outputs: {n_out}) {{")
    for idx, op in enumerate(ops):
        k = op[0]
        if k in ("add", "sub"):
            lines.append(f"    t{idx} = {k}({_ref(op[1])}, {_ref(op[2])});")
        elif k == "neg":
            lines.append(f"    t{idx} = neg({_ref(op[1])});")
        elif k == "shl":
            lines.append(f"    t{idx} = shl({_ref(op[1])}, {op[2]});")
        else:
            raise ValueError(k)
    for oi, reg in enumerate(out):
        lines.append(f"    out[{oi}] = {_ref(reg)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _synth_direct_ql(n_in: int, target_rows: list[list[list[int]]]) -> tuple[list[list[Any]], list[int]]:
    ops: list[list[Any]] = []
    shift_cache: dict[Any, int] = {}

    def get_scaled(col: int, coeff: int) -> tuple[int, int]:
        ac = abs(coeff)
        sgn = 1 if coeff > 0 else -1
        if ac == 1:
            return col, sgn
        if ac in (2, 4, 8):
            k = {2: 1, 4: 2, 8: 3}[ac]
            key = (col, k)
            if key not in shift_cache:
                shift_cache[key] = n_in + len(ops)
                ops.append(["shl", col, k])
            return shift_cache[key], sgn
        key = ("val", col, ac)
        if key not in shift_cache:
            if ac == 3:
                r2, _ = get_scaled(col, 2)
                idx = n_in + len(ops)
                ops.append(["add", r2, col])
            elif ac == 5:
                r4, _ = get_scaled(col, 4)
                idx = n_in + len(ops)
                ops.append(["add", r4, col])
            elif ac == 6:
                r4, _ = get_scaled(col, 4)
                r2, _ = get_scaled(col, 2)
                idx = n_in + len(ops)
                ops.append(["add", r4, r2])
            elif ac == 7:
                r8, _ = get_scaled(col, 8)
                idx = n_in + len(ops)
                ops.append(["sub", r8, col])
            else:
                raise ValueError(f"Unsupported coeff {ac}")
            shift_cache[key] = idx
        return shift_cache[key], sgn

    outs: list[int] = []
    for row in target_rows:
        terms = [get_scaled(col, c) for col, c in row]
        pos = [t for t in terms if t[1] > 0]
        neg = [t for t in terms if t[1] < 0]
        if pos:
            acc = pos[0][0]
            for r, _ in pos[1:]:
                idx = n_in + len(ops)
                ops.append(["add", acc, r])
                acc = idx
            for r, _ in neg:
                idx = n_in + len(ops)
                ops.append(["sub", acc, r])
                acc = idx
        else:
            acc = n_in + len(ops)
            ops.append(["neg", neg[0][0]])
            for r, _ in neg[1:]:
                idx = n_in + len(ops)
                ops.append(["sub", acc, r])
                acc = idx
        outs.append(acc)
    return ops, outs


def _synth_greedy_cse_ql(
    n_in: int,
    target_rows: list[list[list[int]]],
    *,
    max_rounds: int = 400,
    bitplane: bool = False,
) -> tuple[list[list[Any]], list[int]]:
    if bitplane:
        csd = {
            1: [(0, 1)],
            2: [(1, 1)],
            3: [(2, 1), (0, -1)],
            4: [(2, 1)],
            5: [(2, 1), (0, 1)],
            6: [(3, 1), (1, -1)],
            7: [(3, 1), (0, -1)],
            8: [(3, 1)],
        }
        flat_items: list[tuple[int, int, dict[int, int]]] = []
        for oi, row in enumerate(target_rows):
            per_p: dict[int, dict[int, int]] = {0: {}, 1: {}, 2: {}, 3: {}}
            for col, c in row:
                sgn = 1 if c > 0 else -1
                for p, ps in csd[abs(c)]:
                    per_p[p][col] = sgn * ps
            for p in range(4):
                if per_p[p]:
                    flat_items.append((oi, p, per_p[p]))
        sub_targets = [[[c, v] for c, v in sorted(d.items())] for _, _, d in flat_items]
        sub_ops, sub_outs = _synth_greedy_cse_ql(n_in, sub_targets, max_rounds=max_rounds, bitplane=False)
        ops = list(sub_ops)
        by_oi: dict[int, list[int]] = {oi: [] for oi in range(len(target_rows))}
        for (oi, p, _), reg in zip(flat_items, sub_outs):
            if p == 0:
                by_oi[oi].append(reg)
            else:
                sh_reg = n_in + len(ops)
                ops.append(["shl", reg, p])
                by_oi[oi].append(sh_reg)
        outs: list[int] = []
        for oi in range(len(target_rows)):
            regs = by_oi[oi]
            acc = regs[0]
            for r in regs[1:]:
                idx = n_in + len(ops)
                ops.append(["add", acc, r])
                acc = idx
            outs.append(acc)
        return ops, outs

    ops = []
    rows = [{col: c for col, c in row} for row in target_rows]
    for _ in range(max_rounds):
        pair_counts: dict[tuple[int, int, int], int] = {}
        for r in rows:
            keys = sorted(r.keys())
            m = len(keys)
            if m < 2:
                continue
            for i in range(m):
                ki = keys[i]
                si = r[ki]
                for j in range(i + 1, m):
                    kj = keys[j]
                    sj = r[kj]
                    rel = 1 if si == sj else -1
                    pair_counts[(ki, kj, rel)] = pair_counts.get((ki, kj, rel), 0) + 1
        if not pair_counts:
            break
        best_pair, best_cnt = max(pair_counts.items(), key=lambda kv: (kv[1], -kv[0][0], -kv[0][1]))
        if best_cnt < 2:
            break
        a, b, rel = best_pair
        new_reg = n_in + len(ops)
        ops.append(["add" if rel == 1 else "sub", a, b])
        for r in rows:
            if a in r and b in r and (1 if r[a] == r[b] else -1) == rel:
                sa = r.pop(a)
                r.pop(b)
                r[new_reg] = sa

    outs = []
    for r in rows:
        pos = sorted(k for k, v in r.items() if v > 0)
        neg = sorted(k for k, v in r.items() if v < 0)
        if pos:
            acc = pos[0]
            for k in pos[1:]:
                idx = n_in + len(ops)
                ops.append(["add", acc, k])
                acc = idx
            for k in neg:
                idx = n_in + len(ops)
                ops.append(["sub", acc, k])
                acc = idx
        else:
            acc = n_in + len(ops)
            ops.append(["neg", neg[0]])
            for k in neg[1:]:
                idx = n_in + len(ops)
                ops.append(["sub", acc, k])
                acc = idx
        outs.append(acc)
    return ops, outs


def _synth_mailman_binary(n_in: int, target_rows: list[list[list[int]]], group_size: int) -> tuple[list[list[Any]], list[int]]:
    assert n_in % group_size == 0
    ops: list[list[Any]] = []
    lut: dict[tuple[int, tuple[int, ...]], int] = {}
    n_groups = n_in // group_size
    for g in range(n_groups):
        base_c = g * group_size
        cur: dict[tuple[int, ...], int] = {(1,): base_c}
        for step in range(1, group_size):
            col = base_c + step
            nxt: dict[tuple[int, ...], int] = {}
            for pat, reg in cur.items():
                r_add = n_in + len(ops)
                ops.append(["add", reg, col])
                nxt[pat + (1,)] = r_add
                r_sub = n_in + len(ops)
                ops.append(["sub", reg, col])
                nxt[pat + (-1,)] = r_sub
            cur = nxt
        for pat, reg in cur.items():
            lut[(g, pat)] = reg
    outs: list[int] = []
    for row in target_rows:
        rd = {c: v for c, v in row}
        pos: list[int] = []
        neg: list[int] = []
        for g in range(n_groups):
            base_c = g * group_size
            raw_pat = tuple(rd[base_c + j] for j in range(group_size))
            if raw_pat[0] == 1:
                pos.append(lut[(g, raw_pat)])
            else:
                neg.append(lut[(g, tuple(-x for x in raw_pat))])
        if pos:
            acc = pos[0]
            for r in pos[1:]:
                idx = n_in + len(ops)
                ops.append(["add", acc, r])
                acc = idx
            for r in neg:
                idx = n_in + len(ops)
                ops.append(["sub", acc, r])
                acc = idx
        else:
            acc = n_in + len(ops)
            ops.append(["neg", neg[0]])
            for r in neg[1:]:
                idx = n_in + len(ops)
                ops.append(["sub", acc, r])
                acc = idx
        outs.append(acc)
    return ops, outs


def _make_ternary_rows(m: int, n: int, density: float, seed: int, structured: bool) -> list[list[list[int]]]:
    rng = random.Random(seed)
    rows: list[list[list[int]]] = []
    if structured:
        n_proto = max(4, m // 4)
        protos = []
        for _ in range(n_proto):
            p = {j: rng.choice([-1, 1]) for j in range(n) if rng.random() < density}
            protos.append(p)
        for i in range(m):
            d = dict(protos[i % n_proto])
            if rng.random() < 0.5:
                d = {k: -v for k, v in d.items()}
            for _ in range(4):
                j = rng.randrange(n)
                if rng.random() < 0.5:
                    d[j] = rng.choice([-1, 1])
                else:
                    d.pop(j, None)
            if not d:
                d[i % n] = 1
            rows.append([[c, v] for c, v in sorted(d.items())])
    else:
        for i in range(m):
            d = {j: rng.choice([-1, 1]) for j in range(n) if rng.random() < density}
            if not d:
                d[i % n] = 1
            rows.append([[c, v] for c, v in sorted(d.items())])
    return rows


def _make_binary_rows(m: int, n: int, seed: int) -> list[list[list[int]]]:
    rng = random.Random(seed)
    return [[[j, rng.choice([-1, 1])] for j in range(n)] for _ in range(m)]


def _make_block_binary_rows(m: int, n: int, active_per_row: int, seed: int) -> list[list[list[int]]]:
    """Structured multi-head / banded binary-weight ({-1,+1}) linear matrix with exact {-1,+1} weights."""
    rng = random.Random(seed)
    n_proto = max(4, m // 4)
    protos = []
    for p in range(n_proto):
        start = (p * (n // n_proto)) % n
        cols = sorted({(start + k) % n for k in range(active_per_row - 2)} | {rng.randrange(n), rng.randrange(n)})
        while len(cols) < active_per_row:
            cols = sorted(set(cols) | {rng.randrange(n)})
        protos.append({c: rng.choice([-1, 1]) for c in cols})
    rows: list[list[list[int]]] = []
    for i in range(m):
        d = dict(protos[i % n_proto])
        if rng.random() < 0.5:
            d = {k: -v for k, v in d.items()}
        for k in rng.sample(list(d.keys()), min(2, len(d))):
            d[k] = -d[k]
        rows.append([[c, v] for c, v in sorted(d.items())])
    return rows


def _make_structured_int4_rows(m: int, n: int, density: float, seed: int) -> list[list[list[int]]]:
    """Correlated signed INT4 ([-8..7]\\{0}) weight matrix with shared sub-row patterns."""
    rng = random.Random(seed)
    vals = [v for v in range(-8, 8) if v != 0]
    n_proto = max(3, m // 3)
    protos = [{j: rng.choice(vals) for j in range(n) if rng.random() < density} for _ in range(n_proto)]
    rows: list[list[list[int]]] = []
    for i in range(m):
        d = dict(protos[i % n_proto])
        if rng.random() < 0.5:
            d = {k: (-v if v != -8 else 7) for k, v in d.items()}
        for _ in range(3):
            j = rng.randrange(n)
            if rng.random() < 0.6:
                d[j] = rng.choice(vals)
            else:
                d.pop(j, None)
        if not d:
            d[i % n] = 3
        rows.append([[c, v] for c, v in sorted(d.items())])
    return rows


def _pack_ql_case(
    rid: str,
    cid: str,
    bname: str,
    tier: str,
    n_in: int,
    rows: list[list[list[int]]],
    base_pair: tuple[list[list[Any]], list[int]],
    ref_pair: tuple[list[list[Any]], list[int]],
    wit_pair: tuple[list[list[Any]], list[int]],
    max_shift: int = 4,
) -> dict[str, Any]:
    n_out = len(rows)
    ops_b, out_b = base_pair
    ops_r, out_r = ref_pair
    ops_w, out_w = wit_pair
    ev_b, cb, db, lb = _eval_ql_dag(n_in, ops_b, out_b)
    ev_r, cr, dr, lr = _eval_ql_dag(n_in, ops_r, out_r)
    ev_w, cw, dw, lw = _eval_ql_dag(n_in, ops_w, out_w)
    assert ev_b == rows and ev_r == rows and ev_w == rows, f"{cid}: eval mismatch"
    assert cw < cr < cb, f"{cid}: expected wit {cw} < ref {cr} < base {cb}"
    assert cb <= 1024, f"{cid}: base ops {cb} > 1024"
    # Adversarial negative: negate out[0]
    inv_ops = list(ops_r) + [["neg", out_r[0]]]
    inv_out = [n_in + len(ops_r)] + list(out_r[1:])
    return {
        "case_id": cid,
        "difficulty_tier": tier,
        "baseline_cost": cb,
        "reference_cost": cr,
        "witness_cost": cw,
        "witness_plan": {"case_id": cid, "inputs": n_in, "outputs": n_out, "ops": ops_w, "out": out_w},
        "spec_data": {
            "verifier_family": "QuantizedLinear",
            "alg_block": "quant_linear",
            "n_in": n_in,
            "n_out": n_out,
            "target_rows": rows,
            "max_ops": min(1024, max(cb + 32, cb)),
            "max_depth": max(db, dr, dw) + 12,
            "max_l1_norm": max(lb, lr, lw) * 2 + 16,
            "max_shift": max_shift,
        },
        "baseline_sbean": _render_ql_sbean(rid, cid, "none", bname, n_in, n_out, ops_b, out_b),
        "reference_sbean": _render_ql_sbean(rid, cid, "baseline", bname, n_in, n_out, ops_r, out_r),
        "invalid_sbean": _render_ql_sbean(rid, cid, "baseline", bname, n_in, n_out, inv_ops, inv_out),
    }


def _build_ml005() -> dict[str, Any]:
    cases_out = []
    for cid, bname, m, n, dens, struct, seed, r_lim, tier in [
        ("ML005-1", "ternary_16x16", 16, 16, 0.55, False, 501, 10, "Tier 2"),
        ("ML005-2", "ternary_32x32", 32, 32, 0.28, True, 502, 22, "Tier 3"),
        ("ML005-3", "ternary_64x64", 64, 64, 0.05, True, 503, 16, "Tier 4"),
    ]:
        rows = _make_ternary_rows(m, n, dens, seed, struct)
        cases_out.append(_pack_ql_case(
            "ML005", cid, bname, tier, n, rows,
            _synth_direct_ql(n, rows),
            _synth_greedy_cse_ql(n, rows, max_rounds=r_lim),
            _synth_greedy_cse_ql(n, rows, max_rounds=400),
            max_shift=4,
        ))
    return {
        "race_id": "ML005",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact shift-add linear circuits for ternary ({-1,0,+1}) GEMV: 16x16 random, "
            "32x32 structured, and 64x64 correlated sparse block-ternary weight matrices over Z^N. "
            "Minimizes exact add/sub/shl/neg ops subject to bounded depth and intermediate L1 norm."
        ),
        "scope_disclaimer": None,
        "work_unit": "Exact shift-add DAG operations (add/sub/shl/neg)",
        "cases": cases_out,
    }


def _build_ml006() -> dict[str, Any]:
    cases_out = []
    for cid, bname, m, n, dens, seed, r_lim, tier in [
        ("ML006-1", "ternary_gemm_32x16", 32, 16, 0.45, 601, 16, "Tier 3"),
        ("ML006-2", "ternary_gemm_48x24", 48, 24, 0.24, 602, 18, "Tier 4"),
        ("ML006-3", "ternary_gemm_64x32", 64, 32, 0.13, 603, 20, "Tier 4"),
    ]:
        rows = _make_ternary_rows(m, n, dens, seed, True)
        cases_out.append(_pack_ql_case(
            "ML006", cid, bname, tier, n, rows,
            _synth_direct_ql(n, rows),
            _synth_greedy_cse_ql(n, rows, max_rounds=r_lim),
            _synth_greedy_cse_ql(n, rows, max_rounds=400),
            max_shift=4,
        ))
    return {
        "race_id": "ML006",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact multi-head / multi-column fused ternary ({-1,0,+1}) GEMM circuits sharing input "
            "activations across stacked projection heads (32x16, 48x24, 64x32). Minimizes shift-add "
            "DAG operations under bounded depth and intermediate L1 norm."
        ),
        "scope_disclaimer": None,
        "work_unit": "Exact shift-add DAG operations (add/sub/shl/neg)",
        "cases": cases_out,
    }


def _build_ml007() -> dict[str, Any]:
    cases_out = []
    # Case 1: 16x16 dense binary {-1,+1} (direct 240 -> g=2 Mailman 128 -> full CSE 87)
    r16 = _make_binary_rows(16, 16, 701)
    cases_out.append(_pack_ql_case(
        "ML007", "ML007-1", "binary_16x16", "Tier 2", 16, r16,
        _synth_direct_ql(16, r16),
        _synth_mailman_binary(16, r16, 2),
        _synth_greedy_cse_ql(16, r16, max_rounds=400),
        max_shift=4,
    ))
    # Case 2: 32x32 structured block-binary {-1,+1} (9 active binary weights/row, 256 -> 177 -> 127 ops, < 6s Lean)
    r32 = _make_block_binary_rows(32, 32, 9, 702)
    cases_out.append(_pack_ql_case(
        "ML007", "ML007-2", "binary_32x32", "Tier 3", 32, r32,
        _synth_direct_ql(32, r32),
        _synth_greedy_cse_ql(32, r32, max_rounds=20),
        _synth_greedy_cse_ql(32, r32, max_rounds=400),
        max_shift=4,
    ))
    # Case 3: 48x48 structured block-binary {-1,+1} (7 active binary weights/row, 288 -> 209 -> 155 ops, < 7s Lean)
    r48 = _make_block_binary_rows(48, 48, 7, 703)
    cases_out.append(_pack_ql_case(
        "ML007", "ML007-3", "binary_48x48", "Tier 4", 48, r48,
        _synth_direct_ql(48, r48),
        _synth_greedy_cse_ql(48, r48, max_rounds=25),
        _synth_greedy_cse_ql(48, r48, max_rounds=400),
        max_shift=4,
    ))
    return {
        "race_id": "ML007",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact shift-add linear circuits for binary-weight ({-1,+1}) matrix multiplication: "
            "16x16 dense binary, 32x32 structured block-binary (9 {-1,+1} weights/row), and 48x48 "
            "structured block-binary (7 {-1,+1} weights/row). Minimizes exact add/sub/shl/neg ops "
            "under bounded depth and L1 norm."
        ),
        "scope_disclaimer": None,
        "work_unit": "Exact shift-add DAG operations (add/sub/shl/neg)",
        "cases": cases_out,
    }


def _build_ml034() -> dict[str, Any]:
    cases_out = []
    for cid, bname, m, n, dens, seed, r_lim, tier in [
        ("ML034-1", "int4_12x12", 12, 12, 0.72, 3401, 6, "Tier 3"),
        ("ML034-2", "int4_16x16", 16, 16, 0.55, 3402, 8, "Tier 4"),
        ("ML034-3", "int4_24x24", 24, 24, 0.25, 3403, 10, "Tier 4"),
    ]:
        rows = _make_structured_int4_rows(m, n, dens, seed)
        base_pair = _synth_direct_ql(n, rows)
        ref_pair = _synth_greedy_cse_ql(n, rows, max_rounds=r_lim, bitplane=True)
        wit_pair = _synth_greedy_cse_ql(n, rows, max_rounds=400, bitplane=True)
        # Ensure strict ordering wit < ref < base even if CSD bit-plane expansion needs fewer/more rounds
        _, cb, _, _ = _eval_ql_dag(n, base_pair[0], base_pair[1])
        _, cr, _, _ = _eval_ql_dag(n, ref_pair[0], ref_pair[1])
        _, cw, _, _ = _eval_ql_dag(n, wit_pair[0], wit_pair[1])
        if not (cw < cr < cb):
            # Use conservative bitplane (max_rounds=0) -> limited CSE -> full CSE
            base_pair = _synth_greedy_cse_ql(n, rows, max_rounds=0, bitplane=True)
            ref_pair = _synth_greedy_cse_ql(n, rows, max_rounds=r_lim, bitplane=True)
            wit_pair = _synth_greedy_cse_ql(n, rows, max_rounds=400, bitplane=True)
        cases_out.append(_pack_ql_case(
            "ML034", cid, bname, tier, n, rows, base_pair, ref_pair, wit_pair, max_shift=6,
        ))
    return {
        "race_id": "ML034",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact shift-add linear multiplication circuits for signed INT4 ([-8..7]) structured weight "
            "matrices (12x12, 16x16, 24x24) using add/sub/shl/neg with bit-plane CSE sharing. "
            "Bounded depth and intermediate L1 norm prevent overflow and serial latency blowup."
        ),
        "scope_disclaimer": None,
        "work_unit": "Exact shift-add DAG operations (add/sub/shl/neg)",
        "cases": cases_out,
    }


# =============================================================================
# 3. CertifiedPolyApprox builders (ML061, ML062)
# =============================================================================

def _poly_odd_matmuls(steps: list[list[int]]) -> int:
    total = 0
    for c in steps:
        deg = len(c) - 1
        assert deg % 2 == 1 and all(c[k] == 0 for k in range(0, len(c), 2)) and c[-1] != 0
        total += 0 if deg <= 1 else (deg + 1) // 2
    return total


def _render_poly_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    block_name: str,
    scale: int,
    steps: list[list[int]],
) -> str:
    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append(f"alg {race_id.lower()}_{case_id.split('-')[1]} {{")
    lines.append(f"  poly_approx {block_name}(scale: {scale}) {{")
    for st in steps:
        lines.append("    step(" + ", ".join(str(x) for x in st) + ");")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml061() -> dict[str, Any]:
    scale = 10000
    cubic_ns = [0, 15000, 0, -5000]
    gentle_q1 = [0, 25000, 0, -23000, 0, 8000]
    gentle_q2 = [0, 22000, 0, -17500, 0, 5500]
    muon_q = [0, 34445, 0, -47750, 0, 20315]
    # Adversarial negative: single cubic NS step (far too loose on [sigma_min, 1])
    bad_step = [cubic_ns]

    cfg = [
        ("ML061-1", "muon_ns_c1", 2500, 10000, 1, 20, [cubic_ns] * 5, [gentle_q1, gentle_q1, cubic_ns], [muon_q, gentle_q2], "Tier 3"),
        ("ML061-2", "muon_ns_c2", 1500, 10000, 2, 25, [cubic_ns] * 6, [gentle_q1, gentle_q1, gentle_q2, cubic_ns], [muon_q, gentle_q1, cubic_ns], "Tier 4"),
        ("ML061-3", "muon_ns_c3", 800, 10000, 1, 10, [cubic_ns] * 7, [gentle_q1] * 4, [muon_q, muon_q, gentle_q2], "Frontier"),
    ]
    cases_out = []
    for cid, bname, dom_lo, dom_hi, eps_num, eps_den, base_s, ref_s, wit_s, tier in cfg:
        bc = _poly_odd_matmuls(base_s)
        rc = _poly_odd_matmuls(ref_s)
        wc = _poly_odd_matmuls(wit_s)
        assert wc < rc < bc, f"{cid}: {wc} < {rc} < {bc}"
        cases_out.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": bc,
            "reference_cost": rc,
            "witness_cost": wc,
            "witness_plan": {"case_id": cid, "scale": scale, "steps": wit_s},
            "spec_data": {
                "verifier_family": "CertifiedPolyApprox",
                "alg_block": "poly_approx",
                "domain_scale": scale,
                "domain_lo": dom_lo,
                "domain_hi": dom_hi,
                "target_scale": 1,
                "target_coeffs": [1],
                "eps_num": eps_num,
                "eps_den": eps_den,
                "odd_only": True,
                "max_steps": 16,
                "max_degree": 9,
                "max_matmuls": bc + 6,
                "max_coeff_abs": 1_000_000_000_000,
                "work_scale": 100_000_000,
                "max_intervals": 256,
            },
            "baseline_sbean": _render_poly_sbean("ML061", cid, "none", bname, scale, base_s),
            "reference_sbean": _render_poly_sbean("ML061", cid, "baseline", bname, scale, ref_s),
            "invalid_sbean": _render_poly_sbean("ML061", cid, "baseline", bname, scale, bad_step),
        })
    return {
        "race_id": "ML061",
        "checker_family": "CertifiedPolyApprox",
        "lean_module": "RaceToZero.Families.CertifiedPolyApprox",
        "lean_theorem": "RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound",
        "alg_block": "poly_approx",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact continuous-domain odd-polynomial composition schedules F = p_T o ... o p_1 for Muon "
            "matrix orthogonalization proving forall s in [sigma_min, 1], |F(s) - 1| <= eps_max "
            "(cases: [0.25,1] eps=0.05; [0.15,1] eps=0.08; [0.08,1] eps=0.10). Minimizes exact matmul cost "
            "sum_t (deg(p_t)+1)/2; does not verify BF16/FP16 hardware rounding."
        ),
        "scope_disclaimer": "Exact rational continuous-domain scalar singular-value polynomial bound; does not verify BF16/FP16 rounding.",
        "work_unit": "Exact matrix multiplications (sum_t (deg(p_t)+1)/2)",
        "cases": cases_out,
    }


def _build_ml062() -> dict[str, Any]:
    scale = 10000
    cubic_ns = [0, 15000, 0, -5000]
    gentle_q1 = [0, 25000, 0, -23000, 0, 8000]
    gentle_q2 = [0, 22000, 0, -17500, 0, 5500]
    muon_q = [0, 34445, 0, -47750, 0, 20315]
    bad_step = [cubic_ns, cubic_ns]

    cfg = [
        ("ML062-1", "ns_tight_c1", 2000, 10000, 1, 50, [cubic_ns] * 6, [gentle_q1, gentle_q1, cubic_ns, cubic_ns], [muon_q, gentle_q2, cubic_ns], "Tier 4"),
        ("ML062-2", "ns_tight_c2", 1200, 10000, 1, 50, [cubic_ns] * 7, [gentle_q1] * 3 + [cubic_ns], [muon_q, gentle_q1, cubic_ns, cubic_ns], "Tier 5"),
        ("ML062-3", "ns_tight_c3", 600, 10000, 1, 20, [cubic_ns] * 9, [gentle_q1] * 4 + [cubic_ns], [muon_q, muon_q, gentle_q2, cubic_ns], "Frontier"),
    ]
    cases_out = []
    for cid, bname, dom_lo, dom_hi, eps_num, eps_den, base_s, ref_s, wit_s, tier in cfg:
        bc = _poly_odd_matmuls(base_s)
        rc = _poly_odd_matmuls(ref_s)
        wc = _poly_odd_matmuls(wit_s)
        assert wc < rc < bc, f"{cid}: {wc} < {rc} < {bc}"
        cases_out.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": bc,
            "reference_cost": rc,
            "witness_cost": wc,
            "witness_plan": {"case_id": cid, "scale": scale, "steps": wit_s},
            "spec_data": {
                "verifier_family": "CertifiedPolyApprox",
                "alg_block": "poly_approx",
                "domain_scale": scale,
                "domain_lo": dom_lo,
                "domain_hi": dom_hi,
                "target_scale": 1,
                "target_coeffs": [1],
                "eps_num": eps_num,
                "eps_den": eps_den,
                "odd_only": True,
                "max_steps": 16,
                "max_degree": 9,
                "max_matmuls": bc + 6,
                "max_coeff_abs": 1_000_000_000_000,
                "work_scale": 100_000_000,
                "max_intervals": 256,
            },
            "baseline_sbean": _render_poly_sbean("ML062", cid, "none", bname, scale, base_s),
            "reference_sbean": _render_poly_sbean("ML062", cid, "baseline", bname, scale, ref_s),
            "invalid_sbean": _render_poly_sbean("ML062", cid, "baseline", bname, scale, bad_step),
        })
    return {
        "race_id": "ML062",
        "checker_family": "CertifiedPolyApprox",
        "lean_module": "RaceToZero.Families.CertifiedPolyApprox",
        "lean_theorem": "RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound",
        "alg_block": "poly_approx",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Non-stationary Newton-Schulz odd-polynomial discovery under tight spectral intervals "
            "and sharp supremum tolerances ([0.20,1] eps=0.02; [0.12,1] eps=0.02; [0.06,1] eps=0.05). "
            "Minimizes exact matrix multiplications; does not verify floating-point rounding."
        ),
        "scope_disclaimer": "Exact rational continuous-domain scalar singular-value polynomial bound; does not verify floating-point rounding.",
        "work_unit": "Exact matrix multiplications (sum_t (deg(p_t)+1)/2)",
        "cases": cases_out,
    }


# =============================================================================
# 4. MemorySchedule builders (ML016, ML047, ML055)
# =============================================================================

def _render_memsched_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    cap: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    ar_s = "true" if allow_recompute else "false"
    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  memsched plan(capacity: {cap}, allow_recompute: {ar_s}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_ml016_sdpa_fwd_dag(n_q: int, n_kv: int) -> list[dict[str, Any]]:
    """FlashAttention-style tiled online-softmax SDPA forward DAG (39/50/61 nodes)."""
    nodes: list[dict[str, Any]] = []
    n_in = n_q + 2 * n_kv
    for i in range(n_in):
        nodes.append({"id": i, "deps": [], "is_input": True, "is_output": False})
    nid = n_in
    for qi in range(n_q):
        prev_stat: int | None = None
        prev_acc: int | None = None
        for kj in range(n_kv):
            s_id = nid
            nid += 1
            nodes.append({"id": s_id, "deps": sorted({qi, n_q + kj}), "is_input": False, "is_output": False})
            p_id = nid
            nid += 1
            p_deps = [s_id] if prev_stat is None else [s_id, prev_stat]
            nodes.append({"id": p_id, "deps": sorted(set(p_deps)), "is_input": False, "is_output": False})
            o_id = nid
            nid += 1
            o_deps = [p_id, n_q + n_kv + kj] if prev_acc is None else [p_id, n_q + n_kv + kj, prev_acc]
            nodes.append({"id": o_id, "deps": sorted(set(o_deps)), "is_input": False, "is_output": False})
            prev_stat = p_id
            prev_acc = o_id
        out_id = nid
        nid += 1
        assert prev_stat is not None and prev_acc is not None
        nodes.append({"id": out_id, "deps": sorted({prev_stat, prev_acc}), "is_input": False, "is_output": True})
    return nodes


def _make_ml047_cce_dag(n_chunks: int) -> list[dict[str, Any]]:
    """Cut Cross-Entropy chunked projection + online LSE + backward dH/dW DAG (40/52/58 nodes)."""
    nodes: list[dict[str, Any]] = []
    n_in = n_chunks + 2
    for i in range(n_in):
        nodes.append({"id": i, "deps": [], "is_input": True, "is_output": False})
    nid = n_in
    logits: list[int] = []
    prev_lse: int | None = None
    for c in range(n_chunks):
        l_id = nid
        nid += 1
        nodes.append({"id": l_id, "deps": sorted({0, 2 + c}), "is_input": False, "is_output": False})
        logits.append(l_id)
        lse_id = nid
        nid += 1
        lse_deps = [l_id] if prev_lse is None else [l_id, prev_lse]
        nodes.append({"id": lse_id, "deps": sorted(set(lse_deps)), "is_input": False, "is_output": False})
        prev_lse = lse_id
    t_id = nid
    nid += 1
    nodes.append({"id": t_id, "deps": [0, 1], "is_input": False, "is_output": False})
    loss_id = nid
    nid += 1
    assert prev_lse is not None
    nodes.append({"id": loss_id, "deps": sorted({t_id, prev_lse}), "is_input": False, "is_output": True})
    prev_dh: int | None = None
    for c in reversed(range(n_chunks)):
        dl_id = nid
        nid += 1
        nodes.append({"id": dl_id, "deps": sorted({loss_id, logits[c], prev_lse}), "is_input": False, "is_output": False})
        dh_id = nid
        nid += 1
        dh_deps = [dl_id, 2 + c] if prev_dh is None else [dl_id, 2 + c, prev_dh]
        nodes.append({"id": dh_id, "deps": sorted(set(dh_deps)), "is_input": False, "is_output": (c == 0)})
        dw_id = nid
        nid += 1
        nodes.append({"id": dw_id, "deps": sorted({dl_id, 0}), "is_input": False, "is_output": True})
        prev_dh = dh_id
    return nodes


def _make_ml055_transformer_dag(fwd_n: int) -> list[dict[str, Any]]:
    """Full transformer block fwd+bwd DAG (RMSNorm+QKV+Attn+O+Res+RMSNorm+SwiGLU+Res + mirrored bwd)."""
    n_in = 6
    nodes: list[dict[str, Any]] = [{"id": i, "deps": [], "is_input": True, "is_output": False} for i in range(n_in)]
    fwd_end = n_in + fwd_n
    for nid in range(n_in, fwd_end):
        step = nid - n_in
        stage = step % 7
        if stage == 0:
            deps = [nid - 1 if step > 0 else 0]
        elif stage == 1:
            deps = [nid - 1, 1]
        elif stage == 2:
            deps = [nid - 1, max(n_in, nid - 2)]
        elif stage == 3:
            deps = [nid - 1, 2, max(0, nid - 3)]
        elif stage == 4:
            deps = [nid - 1]
        elif stage == 5:
            deps = [nid - 1, 3, 4]
        else:
            deps = [nid - 1, 5, max(n_in, nid - 3)]
        nodes.append({"id": nid, "deps": sorted(set(deps))[:3], "is_input": False, "is_output": False})
    for nid in range(fwd_end, fwd_end + fwd_n):
        bstep = nid - fwd_end
        mirror = max(n_in, fwd_end - 1 - bstep)
        deps = [nid - 1, mirror]
        if bstep % 3 == 1 and mirror > n_in:
            deps.append(mirror - 1)
        nodes.append({"id": nid, "deps": sorted(set(deps))[:3], "is_input": False, "is_output": (nid >= fwd_end + fwd_n - 3)})
    return nodes


def _pack_memsched_family(
    rid: str,
    case_specs: list[tuple[str, list[dict[str, Any]], int, str]],
    scope_note: str,
    disclaimer: str,
) -> dict[str, Any]:
    lc, sc, rc = 6, 5, 1
    cases_out = []
    for cid, nodes, cap, tier in case_specs:
        nn = len(nodes)
        topo = [nd["id"] for nd in nodes if not nd["is_input"]]
        bel_r, cr = _simulate_order_schedule(nodes, cap, True, lc, sc, rc, topo, eager_spill=False, prefer_recompute=True)
        bel_s, cs = _simulate_order_schedule(nodes, cap, True, lc, sc, rc, topo, eager_spill=False, prefer_recompute=False)
        opt_ins, opt_c = (bel_r, cr) if cr <= cs else (bel_s, cs)
        ref_ins, ref_c = (bel_s, cs) if cr <= cs else (bel_r, cr)
        mcase = MemoryScheduleCase(
            race_id=rid,
            case_id=cid,
            num_nodes=nn,
            capacity=cap,
            allow_recompute=True,
            max_instrs=512,
            load_cost=lc,
            store_cost=sc,
            recompute_cost=rc,
            nodes=tuple(MemNodeSpec(n["id"], tuple(n["deps"]), n["is_input"], n["is_output"]) for n in nodes),
        )
        if opt_c >= ref_c:
            ckpts = {topo[len(topo) // 4], topo[len(topo) // 2], topo[(3 * len(topo)) // 4]}
            patched: list[tuple[str, int]] = []
            st: set[int] = set()
            for op, nid in opt_ins:
                patched.append((op, nid))
                if op == "store":
                    st.add(nid)
                elif op == "compute" and nid in ckpts and not nodes[nid]["is_output"] and nid not in st:
                    patched.append(("store", nid))
                    st.add(nid)
            res_p = MemoryScheduleChecker().verify_case(
                mcase, {"capacity": cap, "allow_recompute": True, "instrs": [[o, i] for o, i in patched]}
            )
            assert res_p.valid and res_p.cost is not None
            ref_ins, ref_c = patched, int(res_p.cost)

        base_ckpts = {nid for pos, nid in enumerate(topo) if pos % 2 == 0 and not nodes[nid]["is_output"]}
        base_ins: list[tuple[str, int]] = []
        st_b: set[int] = set()
        for op, nid in ref_ins:
            base_ins.append((op, nid))
            if op == "store":
                st_b.add(nid)
            elif op == "compute" and nid in base_ckpts and nid not in st_b:
                base_ins.append(("store", nid))
                st_b.add(nid)
        res_b = MemoryScheduleChecker().verify_case(
            mcase, {"capacity": cap, "allow_recompute": True, "instrs": [[o, i] for o, i in base_ins]}
        )
        assert res_b.valid and res_b.cost is not None
        bc = int(res_b.cost)
        assert opt_c < ref_c < bc, f"{cid}: expected opt {opt_c} < ref {ref_c} < base {bc}"
        # Adversarial negative: omit final output store
        last_out = max(n["id"] for n in nodes if n["is_output"])
        inv_ins = [ins for ins in ref_ins if not (ins[0] == "store" and ins[1] == last_out)]
        cases_out.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": bc,
            "reference_cost": ref_c,
            "witness_cost": opt_c,
            "witness_plan": {
                "case_id": cid,
                "capacity": cap,
                "allow_recompute": True,
                "instrs": [[o, i] for o, i in opt_ins],
            },
            "spec_data": {
                "num_nodes": nn,
                "capacity": cap,
                "allow_recompute": True,
                "max_instrs": min(512, max(224, len(base_ins) + 48)),
                "load_cost": lc,
                "store_cost": sc,
                "recompute_cost": rc,
                "nodes": nodes,
            },
            "baseline_sbean": _render_memsched_sbean(rid, cid, "none", cap, True, base_ins),
            "reference_sbean": _render_memsched_sbean(rid, cid, "baseline", cap, True, ref_ins),
            "invalid_sbean": _render_memsched_sbean(rid, cid, "baseline", cap, True, inv_ins),
        })
    return {
        "race_id": rid,
        "checker_family": "MemorySchedule",
        "lean_module": "RaceToZero.Families.MemorySchedule",
        "lean_theorem": "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        "alg_block": "memsched",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": disclaimer,
        "work_unit": "Modeled fast-memory transfer & rematerialization cost",
        "cases": cases_out,
    }


def _build_ml016() -> dict[str, Any]:
    return _pack_memsched_family(
        "ML016",
        [
            ("ML016-1", _make_ml016_sdpa_fwd_dag(3, 3), 7, "Tier 3"),
            ("ML016-2", _make_ml016_sdpa_fwd_dag(3, 4), 8, "Tier 4"),
            ("ML016-3", _make_ml016_sdpa_fwd_dag(3, 5), 9, "Tier 4"),
        ],
        (
            "Discrete SDPA forward tiled online-softmax HBM IO minimization schedule "
            "(39/50/61 DAG nodes modeling 3x3, 3x4, 3x5 QxKV score/online-softmax/accumulator tiles, "
            "SRAM capacity 7/8/9). Contrasts materialized S/P HBM stores against FlashAttention-style SRAM tiling; "
            "does not verify floating-point softmax arithmetic."
        ),
        "Discrete SDPA forward tiled HBM-IO schedule abstraction only; does not verify floating-point kernel arithmetic.",
    )


def _build_ml047() -> dict[str, Any]:
    return _pack_memsched_family(
        "ML047",
        [
            ("ML047-1", _make_ml047_cce_dag(6), 7, "Tier 3"),
            ("ML047-2", _make_ml047_cce_dag(8), 8, "Tier 4"),
            ("ML047-3", _make_ml047_cce_dag(9), 9, "Tier 4"),
        ],
        (
            "Discrete forward+backward Cut Cross-Entropy vocabulary-chunked projection & rematerialization "
            "DAG schedule (40/52/58 nodes modeling 6/8/9 vocab chunks, online LSE, and backward dH/dW, "
            "SRAM capacity 7/8/9). Contrasts materialized logits against chunked SRAM recomputation; "
            "does not verify floating-point loss or autograd derivatives."
        ),
        "Discrete fwd+bwd Cut Cross-Entropy memory schedule abstraction only; does not verify floating-point autograd.",
    )


def _build_ml055() -> dict[str, Any]:
    return _pack_memsched_family(
        "ML055",
        [
            ("ML055-1", _make_ml055_transformer_dag(21), 7, "Tier 4"),
            ("ML055-2", _make_ml055_transformer_dag(25), 8, "Tier 4"),
            ("ML055-3", _make_ml055_transformer_dag(28), 8, "Tier 5"),
        ],
        (
            "Discrete whole-transformer-block forward+backward fusion DAG schedule (48/56/62 nodes covering "
            "RMSNorm, QKV, attention, O-proj, residual, second RMSNorm, SwiGLU, and mirrored backward pass, "
            "SRAM capacity 7/8/8). Contrasts unfused eager checkpoints against cross-sublayer SRAM fusion; "
            "does not verify floating-point kernel arithmetic or autograd."
        ),
        "Discrete whole-transformer-block fwd+bwd memory schedule abstraction only; does not verify floating-point kernels.",
    )


WAVE_A_BUILDERS: dict[str, Any] = {
    "ML001": _build_ml001,
    "ML002": _build_ml002,
    "ML005": _build_ml005,
    "ML006": _build_ml006,
    "ML007": _build_ml007,
    "ML014": _build_ml014,
    "ML016": _build_ml016,
    "ML034": _build_ml034,
    "ML047": _build_ml047,
    "ML055": _build_ml055,
    "ML061": _build_ml061,
    "ML062": _build_ml062,
}


def get_ml_frontier_witness_plan(race_id: str, case_id: str) -> tuple[dict[str, Any] | None, str | None]:
    """Return a deterministic strictly-better headroom witness plan for a Wave A ML Frontier case, if available."""
    builder = WAVE_A_BUILDERS.get(race_id)
    if builder is None:
        return None, None
    built = builder()
    for c in built["cases"]:
        if c["case_id"] == case_id:
            wp = c.get("witness_plan")
            if wp is None:
                return None, None
            fam = built["checker_family"]
            if fam == "QuantizedLinear":
                return wp, "Full greedy pair-CSE / bit-plane shift-add factorization strictly beating shipped reference."
            if fam == "CertifiedPolyApprox":
                return wp, "Non-stationary Muon quintic/cubic polynomial composition strictly reducing certified matmul cost."
            if fam == "MemorySchedule":
                return wp, "Belady farthest-next-use pebbling + selective rematerialization strictly beating shipped reference."
            return wp, "Strict improvement witness verified against frozen Wave A contract."
    return None, None


# =============================================================================
# Package writer (rtz-challenge-package-v1 / rtz-challenge-cases-v1)
# =============================================================================

def write_ml_frontier_package(
    built: dict[str, Any],
    roadmap_entry: dict[str, Any],
    *,
    allow_maintainer_write: bool = False,
) -> dict[str, Any]:
    """Emit a deterministic ML Frontier package under challenges/<MLxxx>/v1/.

    Maintainer-only activation guard: refuses to write unless allow_maintainer_write=True.
    Never auto-modifies challenges/open_races.json or challenges/registry/problems.json.
    """
    if not allow_maintainer_write:
        raise PermissionError(
            "Maintainer-only activation guard: pass allow_maintainer_write=True explicitly to write challenge packages."
        )
    rid = built["race_id"]
    ver_str = "v1"
    spec_ver = 1
    pkg_dir = REPO_ROOT / "challenges" / rid / ver_str
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
    (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
    (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

    cases = built["cases"]
    title = roadmap_entry["title"]
    work_unit = built["work_unit"]

    for c in cases:
        cid = c["case_id"]
        (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(c["baseline_sbean"], encoding="utf-8")
        (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(c["reference_sbean"], encoding="utf-8")

    (pkg_dir / "baseline.sbean").write_text(cases[0]["baseline_sbean"], encoding="utf-8")
    (pkg_dir / "reference.sbean").write_text(cases[0]["reference_sbean"], encoding="utf-8")
    (pkg_dir / "tests" / "invalid_case1.sbean").write_text(cases[0]["invalid_sbean"], encoding="utf-8")
    (pkg_dir / "tests" / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": "rtz-negative-tests-v1",
                "race_id": rid,
                "version": ver_str,
                "tests": [
                    {
                        "id": f"{rid.lower()}_{ver_str}_invalid_case1",
                        "file": "tests/invalid_case1.sbean",
                        "case_id": cases[0]["case_id"],
                        "expected_valid": False,
                        "reason": "Adversarial invalid artifact must be rejected by pure-core Lean 4.14.0 verifier.",
                    }
                ],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    cases_payload = [
        {
            "case_id": c["case_id"],
            **({"literature_note": c["literature_note"]} if c.get("literature_note") else {}),
            "difficulty_tier": c["difficulty_tier"],
            "baseline_cost": c["baseline_cost"],
            "reference_cost": c["reference_cost"],
            "search_space_status": "open",
            "spec_data": c["spec_data"],
        }
        for c in cases
    ]
    gen_digest = _canonical_digest({
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "race_id": rid,
        "spec_version": spec_ver,
        "cases": cases_payload,
    })

    cases_json: dict[str, Any] = {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": rid,
        "version": ver_str,
        "spec_version": spec_ver,
        "activation_status": "open",
        "lifecycle_state": "open",
        "checker_family": built["checker_family"],
        "lean_module": built["lean_module"],
        "lean_theorem": built["lean_theorem"],
        "alg_block": built["alg_block"],
        "alg_submode": built["alg_submode"],
        "contract_classification": built["contract_classification"],
        "executable_scope_note": built["executable_scope_note"],
        "scope_disclaimer": built["scope_disclaimer"],
        "ml_frontier": {
            "ml_id": rid,
            "priority": roadmap_entry["priority"],
            "wave": roadmap_entry["wave"],
            "domain_key": roadmap_entry["domain_key"],
            "impact_area": roadmap_entry["impact_area"],
            "difficulty_tiers": roadmap_entry["difficulty_tiers"],
            "discovery_levels": roadmap_entry["discovery_levels"],
            "multi_objective_metrics": roadmap_entry["multi_objective_metrics"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        },
        "cases": cases_payload,
    }
    (pkg_dir / "cases.json").write_text(json.dumps(cases_json, indent=2) + "\n", encoding="utf-8")

    sem_status = "tile_plan_only" if built["checker_family"] == "MemorySchedule" else "implemented"
    unproved = [
        "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model."
    ]
    if built["scope_disclaimer"]:
        unproved.insert(0, built["scope_disclaimer"])

    def _esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    req_bwd = rid in ("ML014", "ML047", "ML055")
    req_grads = ["dX", "dW"] if rid == "ML014" else (["dH", "dW"] if rid == "ML047" else (["dX", "dW_block"] if rid == "ML055" else []))

    toml_lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f'race_id = "{rid}"',
        f'version = "{ver_str}"',
        f'title = "{_esc(title)}"',
        'domain = "ml"',
        f'family = "{_esc(roadmap_entry["domain_key"])}"',
        'activation_status = "open"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 4",
        'maturity_label = "COMPETITION_READY"',
        "target_maturity_level = 4",
        "blockers = []",
        "",
        "[spec]",
        f'task = "{_esc(roadmap_entry["why_it_matters"])}"',
        f'required_result = "Exact Lean 4.14.0 verified {built["checker_family"]} artifact for {_esc(title)}."',
        f'contract_ref = "challenges/ml_frontier/roadmap.json#{rid}"',
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f'contract_classification = "{built["contract_classification"]}"',
        f'executable_scope_note = "{_esc(built["executable_scope_note"])}"',
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        f"requires_backward = {'true' if req_bwd else 'false'}",
        "required_gradients = [" + ", ".join(f'"{g}"' for g in req_grads) + "]",
        f'notes = "Clean-room Apache-2.0 ML Frontier Wave A specification verified in {built["lean_module"]}."',
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
        "max_sbean_lines = 1200",
        "max_nesting_depth = 16",
        "max_ast_nodes = 8192",
        "max_capsule_stages = 16",
        "max_expanded_ops = 1000000",
        "max_tensor_elements = 67108864",
        "max_intermediate_bytes = 268435456",
        "max_loop_trip_count = 65536",
        "max_emitted_code_bytes = 262144",
        "max_exec_seconds = 30",
        "",
        "[submission]",
        'accepted_kinds = ["alg"]',
        f'rationale = "Native Safe Bean v2 (#@kind alg, #@spec_version 1, block={built["alg_block"]}) verified in pure core Lean 4.14.0 ({built["lean_module"]})."',
        "",
        "[cost_metric]",
        f'unit = "{_esc(work_unit)}"',
        'direction = "minimize"',
        "timing_only = false",
        f'description = "Exact proved work cost in {_esc(work_unit)} verified by {built["lean_theorem"]}."',
        "",
        "[verification]",
        f'semantic_verifier_status = "{sem_status}"',
        f'lean_checker_module = "{built["lean_module"]}"',
        "unproved_obligations = [" + ", ".join(f'"{_esc(u)}"' for u in unproved) + "]",
        "",
        "[benchmark]",
        "required_for_record = false",
        "required_for_reproduced_gain = true",
        "timing_only = false",
        'protocol = "paired-v1"',
        "requires_fresh_confirmation = true",
        "requires_independent_replication = true",
        "",
        "[artifacts]",
        'reference_spec = "reference.sbean"',
        'baseline_spec = "baseline.sbean"',
        'incumbent_ref = "reference.sbean"',
        'contract_lean = ""',
        'checker_lean = ""',
        'tests_manifest = "tests/manifest.json"',
        "",
    ]
    (pkg_dir / "challenge.toml").write_text("\n".join(toml_lines), encoding="utf-8")

    safe_title = title.encode("ascii", "replace").decode("ascii")
    safe_scope = built["executable_scope_note"].encode("ascii", "replace").decode("ascii")
    agent_lines = [
        f"RACE TO ZERO -- {rid} v1 ({safe_title})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"ML Frontier Impact Area: {roadmap_entry['impact_area']} (Priority {roadmap_entry['priority']}, Wave A)",
        f"Contract classification: {built['contract_classification']}",
        f"Executable scope: {safe_scope}",
        f"Verifier family: {built['checker_family']} (alg block: {built['alg_block']})",
        f"Lean 4.14.0 theorem: {built['lean_theorem']}",
        f"Work unit (minimize): {work_unit}",
        "spec_version: 1",
        f"requires_backward: {'true' if req_bwd else 'false'}",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for c in cases:
        agent_lines.append(
            f"  - {c['case_id']} ({c['difficulty_tier']}): baseline={c['baseline_cost']}, shipped_reference={c['reference_cost']} (0 pts)"
        )
    agent_lines.extend([
        "",
        "SUBMISSION FORMAT:",
        "  Submit a single Safe Bean v2 (#@kind alg, #@spec_version 1) file as candidate.sbean",
        "  via pull request to https://github.com/race-to-zero/open-algorithm-agents",
        f"  Local check: python3 -m checkers.bean.sbean check challenges/{rid}/v1/reference.sbean",
        f"  Lean replay: python3 -m checkers.replay --input challenges/{rid}/v1/reference.sbean",
        "",
        "Participation is unpaid. Points have no monetary value.",
        "",
    ])
    agent_txt = "\n".join(agent_lines)
    assert _is_pure_ascii(agent_txt), f"{rid} agent.txt non-ASCII"
    (pkg_dir / "agent.txt").write_text(agent_txt, encoding="utf-8")

    readme_lines = [
        f"# {rid} (v1) — {title}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **ML Frontier domain / impact:** `{roadmap_entry['domain_key']}` / `{roadmap_entry['impact_area']}` (Priority `{roadmap_entry['priority']}`, Wave `A`)",
        f"- **Contract classification:** `{built['contract_classification']}`",
        f"- **Executable scope:** {built['executable_scope_note']}",
        f"- **Verifier theorem:** `{built['lean_theorem']}` (pure-core Lean `4.14.0`, standard axioms only)",
        f"- **Generator digest (SHA-256):** `{gen_digest}`",
        "",
        "## Frozen Executable Cases",
        "",
        f"| Case | Tier | Baseline (`{work_unit}`) | Shipped Reference (`0` pts) |",
        "|---|---|---:|---:|",
    ]
    for c in cases:
        readme_lines.append(f"| `{c['case_id']}` | `{c['difficulty_tier']}` | `{c['baseline_cost']}` | `{c['reference_cost']}` |")
    readme_lines.extend([
        "",
        "## Local Check & Lean Replay",
        "",
        "```bash",
        f"python3 -m checkers.bean.sbean check challenges/{rid}/v1/reference.sbean",
        f"python3 -m checkers.replay --input challenges/{rid}/v1/reference.sbean",
        "```",
        "",
    ])
    (pkg_dir / "README.md").write_text("\n".join(readme_lines), encoding="utf-8")

    return {
        "race_id": rid,
        "checker_family": built["checker_family"],
        "generator_digest": gen_digest,
        "cases": [
            {
                "case_id": c["case_id"],
                "tier": c["difficulty_tier"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "witness_cost": c.get("witness_cost"),
            }
            for c in cases
        ],
    }


def generate_all(
    *,
    write: bool = False,
    only: set[str] | None = None,
) -> dict[str, Any]:
    roadmap = build_roadmap_document()
    by_id = {e["ml_id"]: e for e in roadmap["families"]}
    targets = [rid for rid in WAVE_A_OPEN_IDS if only is None or rid in only]

    if write:
        ROADMAP_PATH.parent.mkdir(parents=True, exist_ok=True)
        ROADMAP_PATH.write_text(json.dumps(roadmap, indent=2) + "\n", encoding="utf-8")

    summaries = []
    for rid in targets:
        built = WAVE_A_BUILDERS[rid]()
        if write:
            summaries.append(write_ml_frontier_package(built, by_id[rid], allow_maintainer_write=True))
        else:
            summaries.append({
                "race_id": rid,
                "checker_family": built["checker_family"],
                "cases": [
                    {
                        "case_id": c["case_id"],
                        "baseline_cost": c["baseline_cost"],
                        "reference_cost": c["reference_cost"],
                        "witness_cost": c.get("witness_cost"),
                    }
                    for c in built["cases"]
                ],
            })
    return {
        "schema_version": ROADMAP_SCHEMA_VERSION,
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "roadmap_families": roadmap["total_families"],
        "generated_packages": len(summaries),
        "auto_activated": False,
        "packages": summaries,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate ML Frontier 100-family roadmap and 12 Wave A packages.")
    parser.add_argument("--write", action="store_true", help="Write roadmap.json and Wave A packages (maintainer-only).")
    parser.add_argument("--only", type=str, default=None, help="Comma-separated subset of Wave A IDs (e.g. ML016,ML047,ML055).")
    args = parser.parse_args(argv)
    only_set = {s.strip().upper() for s in args.only.split(",") if s.strip()} if args.only else None
    report = generate_all(write=args.write, only=only_set)
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
