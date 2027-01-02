#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Kauers-Moosbauer Flip-Graph Search + Exact Lean-Verified Lower-Bound &
Optimality Prover for `BilinearTensor` (42 live catalogue cases).

Pure Python stdlib (no numpy/scipy required). Emits Lean 4.14.0 certificates
matching `RaceToZero.Families.BilinearLowerBound` (`checkBilinearMinorCert`,
`checkBilinearSubstitutionCert`, `checkBilinearQuotientRankCert`) and verifies
both lower-bound certificates and discovered upper-bound decompositions live
via `lake env lean` against `RaceToZero.Families.BilinearTensor`.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import json
import math
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"

# Canonical 8 nonzero entries of <2, 2, 2> matching `matMul222Target` in Lean.
MATMUL222_ENTRIES: frozenset[tuple[int, int, int]] = frozenset({
    (0, 0, 0), (1, 2, 0),
    (0, 1, 1), (1, 3, 1),
    (2, 0, 2), (3, 2, 2),
    (2, 1, 3), (3, 3, 3),
})

SparseDict = dict[int, int]
Term = tuple[SparseDict, SparseDict, SparseDict]


# ============================================================================
# Spec / Tensor Utilities & Exact Bilinear Verifier (matching BilinearTensor.lean)
# ============================================================================


def build_target_map(spec_data: dict[str, Any]) -> dict[tuple[int, int, int], int]:
    tmap: dict[tuple[int, int, int], int] = defaultdict(int)
    for a, b, c, coeff in spec_data["entries"]:
        tmap[(int(a), int(b), int(c))] += int(coeff)
    return {k: v for k, v in tmap.items() if v != 0}


def clean_sparse(d: SparseDict) -> SparseDict:
    return {int(k): int(v) for k, v in d.items() if int(v) != 0}


def canonical_vec_key(d: SparseDict) -> tuple[tuple[int, int], ...]:
    """Sign-normalized primitive key for collinearity detection."""
    items = sorted((k, v) for k, v in d.items() if v != 0)
    if not items:
        return ()
    g = 0
    for _, v in items:
        g = math.gcd(g, abs(v))
    sign = -1 if items[0][1] < 0 else 1
    return tuple((k, sign * (v // g)) for k, v in items)


def compute_add_ops(n_c: int, terms: list[Term]) -> int:
    in_adds = sum(max(0, len(u) - 1) + max(0, len(v) - 1) for u, v, _ in terms)
    fanin = [0] * n_c
    for _, _, w in terms:
        for c, val in w.items():
            if val != 0 and 0 <= c < n_c:
                fanin[c] += 1
    out_adds = sum(max(0, f - 1) for f in fanin)
    return in_adds + out_adds


def max_abs_coeff(terms: list[Term]) -> int:
    m = 0
    for u, v, w in terms:
        for vec in (u, v, w):
            for val in vec.values():
                av = abs(val)
                if av > m:
                    m = av
    return m


def verify_bilinear_terms(
    spec_data: dict[str, Any],
    denom: int,
    terms: list[Term],
    *,
    check_bounds: bool = True,
) -> tuple[bool, str, int]:
    """Exact Python mirror of `RaceToZero.Families.BilinearTensor.checkBilinearTensor`."""
    n_a = int(spec_data["n_a"])
    n_b = int(spec_data["n_b"])
    n_c = int(spec_data["n_c"])
    max_rank = int(spec_data["max_rank"])
    max_add_ops = int(spec_data["max_add_ops"])
    max_coeff_abs = int(spec_data["max_coeff_abs"])
    max_denom = int(spec_data["max_denom"])

    if denom < 1 or (check_bounds and denom > max_denom):
        return False, f"denom {denom} out of [1, {max_denom}]", 0
    if not terms or (check_bounds and len(terms) > max_rank):
        return False, f"rank {len(terms)} out of [1, {max_rank}]", 0

    for idx, (u, v, w) in enumerate(terms):
        for vec, dim, name in ((u, n_a, "u"), (v, n_b, "v"), (w, n_c, "w")):
            if not vec:
                return False, f"term {idx} empty {name}", 0
            for k, val in vec.items():
                if not (0 <= k < dim) or val == 0:
                    return False, f"term {idx} invalid {name}[{k}]={val}", 0
                if check_bounds and abs(val) > max_coeff_abs:
                    return False, f"term {idx} |{val}| > {max_coeff_abs}", 0

    add_ops = compute_add_ops(n_c, terms)
    if check_bounds and add_ops > max_add_ops:
        return False, f"add_ops {add_ops} > {max_add_ops}", add_ops

    acc: dict[tuple[int, int, int], int] = defaultdict(int)
    for u, v, w in terms:
        for a, ua in u.items():
            for b, vb in v.items():
                uv = ua * vb
                for c, wc in w.items():
                    acc[(a, b, c)] += uv * wc
    target = build_target_map(spec_data)
    all_keys = set(acc.keys()) | set(target.keys())
    for k in all_keys:
        if acc.get(k, 0) != denom * target.get(k, 0):
            return (
                False,
                f"mismatch at {k}: got {acc.get(k, 0)} != {denom}*{target.get(k, 0)}",
                add_ops,
            )
    return True, "ok", add_ops


_PAIR_RE = re.compile(r"\(\s*(\d+)\s*,\s*(-?\d+)\s*\)")
_TERM_RE = re.compile(r"term\s*\(\s*\[([^\]]*)\]\s*,\s*\[([^\]]*)\]\s*,\s*\[([^\]]*)\]\s*\)")
_DENOM_RE = re.compile(r"denom\s*:\s*(\d+)")


def parse_bilinear_sbean(text: str) -> tuple[int, list[Term]]:
    m = _DENOM_RE.search(text)
    denom = int(m.group(1)) if m else 1
    terms: list[Term] = []
    for tm in _TERM_RE.finditer(text):
        vecs: list[SparseDict] = []
        for g in (tm.group(1), tm.group(2), tm.group(3)):
            d: SparseDict = {}
            for pm in _PAIR_RE.finditer(g):
                k, val = int(pm.group(1)), int(pm.group(2))
                d[k] = d.get(k, 0) + val
            vecs.append(clean_sparse(d))
        terms.append((vecs[0], vecs[1], vecs[2]))
    return denom, terms


def naive_terms_from_spec(spec_data: dict[str, Any]) -> list[Term]:
    tmap = build_target_map(spec_data)
    return [({a: coeff}, {b: 1}, {c: 1}) for (a, b, c), coeff in sorted(tmap.items())]


# ============================================================================
# Exact Integer Matrix Minor & Left-Inverse (Bareiss / Fraction LCM)
# ============================================================================


def exact_left_inverse_minor(
    matrix: list[list[int]],
) -> tuple[list[int], list[int], list[list[int]], list[list[int]], int]:
    """Find a maximum-rank r×r nonsingular minor of integer matrix `matrix`,
    returning `(row_idxs, col_idxs, submatrix, left_inv, det_scale)` such that
    `left_inv * submatrix == det_scale * I_r` and `det_scale > 0`.
    """
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    if m == 0 or n == 0:
        return [], [], [], [], 1

    # Greedy exact Gaussian elimination over Fraction to pick independent rows & cols.
    aug = [[Fraction(val) for val in row] for row in matrix]
    piv_rows: list[int] = []
    piv_cols: list[int] = []
    row_perm = list(range(m))
    cur_r = 0
    for c in range(n):
        if cur_r >= m:
            break
        piv = -1
        for r in range(cur_r, m):
            if aug[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        aug[cur_r], aug[piv] = aug[piv], aug[cur_r]
        row_perm[cur_r], row_perm[piv] = row_perm[piv], row_perm[cur_r]
        piv_rows.append(row_perm[cur_r])
        piv_cols.append(c)
        pv = aug[cur_r][c]
        for r in range(cur_r + 1, m):
            if aug[r][c] != 0:
                factor = aug[r][c] / pv
                for j in range(c, n):
                    aug[r][j] -= factor * aug[cur_r][j]
        cur_r += 1

    r = len(piv_rows)
    if r == 0:
        return [], [], [], [], 1

    sub = [[matrix[ri][cj] for cj in piv_cols] for ri in piv_rows]
    # Gauss-Jordan invert `sub` over Fraction
    gj = [
        [Fraction(sub[i][j]) for j in range(r)]
        + [Fraction(1 if i == j else 0) for j in range(r)]
        for i in range(r)
    ]
    for col in range(r):
        piv = next(i for i in range(col, r) if gj[i][col] != 0)
        gj[col], gj[piv] = gj[piv], gj[col]
        pv = gj[col][col]
        gj[col] = [x / pv for x in gj[col]]
        for i in range(r):
            if i != col and gj[i][col] != 0:
                fac = gj[i][col]
                gj[i] = [gj[i][j] - fac * gj[col][j] for j in range(2 * r)]

    inv_frac = [row[r:] for row in gj]
    # Scale by LCM of all denominators so `left_inv` is exact integer and `det_scale > 0`.
    det_scale = 1
    for row in inv_frac:
        for val in row:
            det_scale = math.lcm(det_scale, val.denominator)
    left_inv = [[int(val * det_scale) for val in row] for row in inv_frac]

    # Self-verify exact integer identity `left_inv * sub == det_scale * I_r`
    for i in range(r):
        for j in range(r):
            s = sum(left_inv[i][u] * sub[u][j] for u in range(r))
            assert s == (det_scale if i == j else 0), "left_inv verification failed"

    return piv_rows, piv_cols, sub, left_inv, det_scale


def best_flat_minor_in_box(
    tmap: dict[tuple[int, int, int], int],
    box_a: list[int],
    box_b: list[int],
    box_c: list[int],
) -> tuple[int, dict[str, Any]]:
    """Compute strongest 1-mode flattening minor across modes A, B, C inside a box."""
    best_r = 0
    best_cert: dict[str, Any] = {}
    set_a, set_b, set_c = set(box_a), set(box_b), set(box_c)
    active = [
        (a, b, c, val)
        for (a, b, c), val in tmap.items()
        if a in set_a and b in set_b and c in set_c
    ]
    if not active:
        return 0, {}

    for mode in ("modeA", "modeB", "modeC"):
        if mode == "modeA":
            rows = sorted({a for a, _, _, _ in active})
            cols = sorted({(b, c) for _, b, c, _ in active})
            rmap = {v: i for i, v in enumerate(rows)}
            cmap = {v: j for j, v in enumerate(cols)}
            mat = [[0] * len(cols) for _ in range(len(rows))]
            for a, b, c, val in active:
                mat[rmap[a]][cmap[(b, c)]] = val
        elif mode == "modeB":
            rows = sorted({b for _, b, _, _ in active})
            cols = sorted({(a, c) for a, _, c, _ in active})
            rmap = {v: i for i, v in enumerate(rows)}
            cmap = {v: j for j, v in enumerate(cols)}
            mat = [[0] * len(cols) for _ in range(len(rows))]
            for a, b, c, val in active:
                mat[rmap[b]][cmap[(a, c)]] = val
        else:
            rows = sorted({c for _, _, c, _ in active})
            cols = sorted({(a, b) for a, b, _, _ in active})
            rmap = {v: i for i, v in enumerate(rows)}
            cmap = {v: j for j, v in enumerate(cols)}
            mat = [[0] * len(cols) for _ in range(len(rows))]
            for a, b, c, val in active:
                mat[rmap[c]][cmap[(a, b)]] = val

        pr, pc, sub, linv, dscale = exact_left_inverse_minor(mat)
        if len(pr) > best_r:
            best_r = len(pr)
            best_cert = {
                "mode": mode,
                "row_indices": [rows[i] for i in pr],
                "col_indices": [list(cols[j]) for j in pc],
                "submatrix": sub,
                "left_inv": linv,
                "det_scale": dscale,
            }
    return best_r, best_cert


# ============================================================================
# Embedded <2,2,2> Detector & Iterated Support-Disjoint Substitution Prover
# ============================================================================


def find_embedded_matmul222(
    tmap: dict[tuple[int, int, int], int],
    box_a: list[int],
    box_b: list[int],
    box_c: list[int],
) -> dict[str, Any] | None:
    """Find 4 indices each in (box_a, box_b, box_c) whose 4×4×4 restriction
    equals `scale * matMul222Target` for some nonzero integer `scale`.
    """
    set_a, set_b, set_c = set(box_a), set(box_b), set(box_c)
    by_a: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    by_bc: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
    for (a, b, c), val in tmap.items():
        if a in set_a and b in set_b and c in set_c:
            by_a[a].append((b, c, val))
            by_bc[(b, c)].append((a, val))

    # Candidate a00 must have at least two entries (b00, c00, s) and (b01, c01, s)
    # with the same scale s, b00 != b01, c00 != c01.
    for a00 in sorted(by_a.keys()):
        ents0 = by_a[a00]
        if len(ents0) < 2:
            continue
        for i in range(len(ents0)):
            b00, c00, s = ents0[i]
            for j in range(i + 1, len(ents0)):
                b01, c01, s2 = ents0[j]
                if s2 != s or b00 == b01 or c00 == c01:
                    continue
                # Find a10 having (b00, c10, s) and (b01, c11, s) with c10, c11 fresh
                for a10 in sorted(by_a.keys()):
                    if a10 == a00:
                        continue
                    c10_cands = [
                        c for b, c, val in by_a[a10]
                        if b == b00 and val == s and c not in (c00, c01)
                    ]
                    if not c10_cands:
                        continue
                    c11_cands = [
                        c for b, c, val in by_a[a10]
                        if b == b01 and val == s and c not in (c00, c01)
                    ]
                    if not c11_cands:
                        continue
                    for c10 in c10_cands:
                        for c11 in c11_cands:
                            if c10 == c11:
                                continue
                            # Now need a01 having (b10, c00, s) and (b11, c01, s)
                            # and a11 having (b10, c10, s) and (b11, c11, s)
                            for a01 in sorted(by_a.keys()):
                                if a01 in (a00, a10):
                                    continue
                                b10_cands = [
                                    b for b, c, val in by_a[a01]
                                    if c == c00 and val == s and b not in (b00, b01)
                                ]
                                b11_cands = [
                                    b for b, c, val in by_a[a01]
                                    if c == c01 and val == s and b not in (b00, b01)
                                ]
                                if not b10_cands or not b11_cands:
                                    continue
                                for b10 in b10_cands:
                                    for b11 in b11_cands:
                                        if b10 == b11:
                                            continue
                                        # Check a11 from by_bc[(b10, c10)]
                                        for a11, val11 in by_bc.get((b10, c10), []):
                                            if val11 != s or a11 in (a00, a01, a10):
                                                continue
                                            if tmap.get((a11, b11, c11), 0) != s:
                                                continue
                                            a_idx = [a00, a01, a10, a11]
                                            b_idx = [b00, b01, b10, b11]
                                            c_idx = [c00, c01, c10, c11]
                                            ok = True
                                            for ii, av in enumerate(a_idx):
                                                for jj, bv in enumerate(b_idx):
                                                    for kk, cv in enumerate(c_idx):
                                                        exp = s if (ii, jj, kk) in MATMUL222_ENTRIES else 0
                                                        if tmap.get((av, bv, cv), 0) != exp:
                                                            ok = False
                                                            break
                                                    if not ok:
                                                        break
                                                if not ok:
                                                    break
                                            if ok:
                                                return {
                                                    "a_idx": a_idx,
                                                    "b_idx": b_idx,
                                                    "c_idx": c_idx,
                                                    "scale": s,
                                                }
    return None


def _active_entries(
    tmap: dict[tuple[int, int, int], int],
    box_a: list[int],
    box_b: list[int],
    box_c: list[int],
) -> list[tuple[int, int, int, int]]:
    sa, sb, sc = set(box_a), set(box_b), set(box_c)
    return [(a, b, c, v) for (a, b, c), v in tmap.items() if a in sa and b in sb and c in sc]


def _build_elim_step(
    tmap: dict[tuple[int, int, int], int],
    cur_a: list[int],
    cur_b: list[int],
    cur_c: list[int],
    mode: str,
    next_a: list[int],
    next_b: list[int],
    next_c: list[int],
) -> dict[str, Any] | None:
    """Given a candidate reduced box `(next_a, next_b, next_c) ⊆ (cur_a, cur_b, cur_c)`,
    find ALL slices in `mode` that vanish identically on the reduced complementary box
    and compute their maximum-rank certified elimination minor!
    """
    active = _active_entries(tmap, cur_a, cur_b, cur_c)
    s_na, s_nb, s_nc = set(next_a), set(next_b), set(next_c)

    if mode == "modeA":
        bad = {a for a, b, c, _ in active if b in s_nb and c in s_nc}
        cand_rows = sorted({a for a, _, _, _ in active} - bad)
        if not cand_rows:
            return None
        cand_set = set(cand_rows)
        cols = sorted({(b, c) for a, b, c, _ in active if a in cand_set})
        rmap = {v: i for i, v in enumerate(cand_rows)}
        cmap = {v: j for j, v in enumerate(cols)}
        mat = [[0] * len(cols) for _ in range(len(cand_rows))]
        for a, b, c, val in active:
            if a in cand_set:
                mat[rmap[a]][cmap[(b, c)]] = val
    elif mode == "modeB":
        bad = {b for a, b, c, _ in active if a in s_na and c in s_nc}
        cand_rows = sorted({b for _, b, _, _ in active} - bad)
        if not cand_rows:
            return None
        cand_set = set(cand_rows)
        cols = sorted({(a, c) for a, b, c, _ in active if b in cand_set})
        rmap = {v: i for i, v in enumerate(cand_rows)}
        cmap = {v: j for j, v in enumerate(cols)}
        mat = [[0] * len(cols) for _ in range(len(cand_rows))]
        for a, b, c, val in active:
            if b in cand_set:
                mat[rmap[b]][cmap[(a, c)]] = val
    else:
        bad = {c for a, b, c, _ in active if a in s_na and b in s_nb}
        cand_rows = sorted({c for _, _, c, _ in active} - bad)
        if not cand_rows:
            return None
        cand_set = set(cand_rows)
        cols = sorted({(a, b) for a, b, c, _ in active if c in cand_set})
        rmap = {v: i for i, v in enumerate(cand_rows)}
        cmap = {v: j for j, v in enumerate(cols)}
        mat = [[0] * len(cols) for _ in range(len(cand_rows))]
        for a, b, c, val in active:
            if c in cand_set:
                mat[rmap[c]][cmap[(a, b)]] = val

    pr, pc, sub, linv, dscale = exact_left_inverse_minor(mat)
    if not pr:
        return None
    elim_rows = [cand_rows[i] for i in pr]
    elim_set = set(elim_rows)
    # Also prune eliminated rows from the surviving box on `mode`
    if mode == "modeA":
        next_a = [x for x in next_a if x not in elim_set]
    elif mode == "modeB":
        next_b = [x for x in next_b if x not in elim_set]
    else:
        next_c = [x for x in next_c if x not in elim_set]
    return {
        "mode": mode,
        "elim_rows": elim_rows,
        "witness_cols": [list(cols[j]) for j in pc],
        "submatrix": sub,
        "left_inv": linv,
        "det_scale": dscale,
        "next_a": next_a,
        "next_b": next_b,
        "next_c": next_c,
    }


def _candidate_elim_moves(
    tmap: dict[tuple[int, int, int], int],
    cur_a: list[int],
    cur_b: list[int],
    cur_c: list[int],
) -> list[dict[str, Any]]:
    """Generate high-leverage support-disjoint elimination steps from `(cur_a, cur_b, cur_c)`:
    For each mode `m`, look at the support of each slice in each of the other two modes;
    dropping that support from one complementary mode zeroes out all slices whose support
    is contained in it, eliminating a full block in a single step!
    """
    active = _active_entries(tmap, cur_a, cur_b, cur_c)
    if not active:
        return []

    seen_drops: set[tuple[str, tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = set()
    moves: list[dict[str, Any]] = []

    # Build per-slice supports on each complementary mode
    supp_ab: dict[int, set[int]] = defaultdict(set)
    supp_ac: dict[int, set[int]] = defaultdict(set)
    supp_ba: dict[int, set[int]] = defaultdict(set)
    supp_bc: dict[int, set[int]] = defaultdict(set)
    supp_ca: dict[int, set[int]] = defaultdict(set)
    supp_cb: dict[int, set[int]] = defaultdict(set)
    for a, b, c, _ in active:
        supp_ab[a].add(b)
        supp_ac[a].add(c)
        supp_ba[b].add(a)
        supp_bc[b].add(c)
        supp_ca[c].add(a)
        supp_cb[c].add(b)

    def try_move(mode: str, na: list[int], nb: list[int], nc: list[int]) -> None:
        key = (mode, tuple(na), tuple(nb), tuple(nc))
        if key in seen_drops:
            return
        seen_drops.add(key)
        step = _build_elim_step(tmap, cur_a, cur_b, cur_c, mode, na, nb, nc)
        if step is not None:
            moves.append(step)

    # 1. Mode A elimination by dropping supp_ac[a] from C or supp_ab[a] from B
    unique_ac = {frozenset(s) for s in supp_ac.values() if s}
    for drop in sorted(unique_ac, key=lambda s: (len(s), sorted(s))):
        if len(drop) < len(cur_c):
            try_move("modeA", cur_a, cur_b, [x for x in cur_c if x not in drop])
    unique_ab = {frozenset(s) for s in supp_ab.values() if s}
    for drop in sorted(unique_ab, key=lambda s: (len(s), sorted(s))):
        if len(drop) < len(cur_b):
            try_move("modeA", cur_a, [x for x in cur_b if x not in drop], cur_c)

    # 2. Mode B elimination by dropping supp_bc[b] from C or supp_ba[b] from A
    unique_bc = {frozenset(s) for s in supp_bc.values() if s}
    for drop in sorted(unique_bc, key=lambda s: (len(s), sorted(s))):
        if len(drop) < len(cur_c):
            try_move("modeB", cur_a, cur_b, [x for x in cur_c if x not in drop])
    unique_ba = {frozenset(s) for s in supp_ba.values() if s}
    for drop in sorted(unique_ba, key=lambda s: (len(s), sorted(s))):
        if len(drop) < len(cur_a):
            try_move("modeB", [x for x in cur_a if x not in drop], cur_b, cur_c)

    # 3. Mode C elimination by dropping supp_ca[c] from A or supp_cb[c] from B
    unique_ca = {frozenset(s) for s in supp_ca.values() if s}
    for drop in sorted(unique_ca, key=lambda s: (len(s), sorted(s))):
        if len(drop) < len(cur_a):
            try_move("modeC", [x for x in cur_a if x not in drop], cur_b, cur_c)
    unique_cb = {frozenset(s) for s in supp_cb.values() if s}
    for drop in sorted(unique_cb, key=lambda s: (len(s), sorted(s))):
        if len(drop) < len(cur_b):
            try_move("modeC", cur_a, [x for x in cur_b if x not in drop], cur_c)

    return moves


def synthesize_bilinear_lb_cert(
    spec_data: dict[str, Any],
    *,
    beam_width: int = 8,
    max_depth: int = 16,
) -> dict[str, Any]:
    """Synthesize the strongest Lean-verifiable lower-bound certificate among:
    - `flat_minor` (`checkBilinearMinorCert`),
    - `substitution` (`checkBilinearSubstitutionCert`), and
    - `quotient_rank` (`checkBilinearQuotientRankCert` with embedded `<2,2,2>` tail!).
    """
    n_a, n_b, n_c = int(spec_data["n_a"]), int(spec_data["n_b"]), int(spec_data["n_c"])
    tmap = build_target_map(spec_data)
    init_a, init_b, init_c = list(range(n_a)), list(range(n_b)), list(range(n_c))

    # Baseline 1-mode flattening minor
    flat_lb, flat_cert = best_flat_minor_in_box(tmap, init_a, init_b, init_c)

    best_lb = flat_lb
    best_kind = "flat_minor"
    best_cert: dict[str, Any] = {
        "kind": "flat_minor",
        "lb": flat_lb,
        "flat_lb": flat_lb,
        "cert": flat_cert,
    }

    def eval_tail(steps: list[dict[str, Any]], elim_sum: int, ba: list[int], bb: list[int], bc: list[int]) -> None:
        nonlocal best_lb, best_kind, best_cert
        # Check embedded <2,2,2> tail -> +7
        emb = find_embedded_matmul222(tmap, ba, bb, bc)
        if emb is not None and elim_sum + 7 > best_lb:
            best_lb = elim_sum + 7
            best_kind = "quotient_rank"
            best_cert = {
                "kind": "quotient_rank",
                "lb": best_lb,
                "flat_lb": flat_lb,
                "elim_total": elim_sum,
                "tail_lb": 7,
                "steps": steps,
                "tail": {"kind": "matMul222", **emb},
            }
        # Check flattening minor tail
        mr, mcert = best_flat_minor_in_box(tmap, ba, bb, bc)
        if elim_sum + mr > best_lb:
            best_lb = elim_sum + mr
            best_kind = "substitution" if steps else "flat_minor"
            best_cert = {
                "kind": best_kind,
                "lb": best_lb,
                "flat_lb": flat_lb,
                "elim_total": elim_sum,
                "tail_lb": mr,
                "steps": steps,
                "final_minor": mcert,
            }

    # Evaluate root (depth 0 — immediately proves <2,2,2> >= 7 on ML001-1 and ML012-1!)
    eval_tail([], 0, init_a, init_b, init_c)

    # Targeted <2,2,2>-preserving support-disjoint elimination search:
    # Finds embedded <2,2,2> cores in the full tensor and eliminates slices OUTSIDE
    # the core (prioritizing full-rank degree-1 / single-neighbor / half-block slices)
    # so the residual box preserves the <2,2,2> core (+7)!
    def _targeted_matmul222_search() -> None:
        nonlocal best_lb, best_kind, best_cert
        # Find up to 6 distinct embedded <2,2,2> cores (scale = ±1)
        by_a_sc: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
        for (a, b, c), val in tmap.items():
            if val in (1, -1):
                by_a_sc[a].append((b, c, val))
        bpair_map: dict[tuple[int, int, int], list[tuple[int, int, int]]] = defaultdict(list)
        for a, ents in by_a_sc.items():
            ents.sort()
            for i in range(len(ents)):
                b0, c0, s0 = ents[i]
                for j in range(i + 1, len(ents)):
                    b1, c1, s1 = ents[j]
                    if s0 == s1 and b0 != b1 and c0 != c1:
                        bpair_map[(b0, b1, s0)].append((a, c0, c1))
                        bpair_map[(b1, b0, s0)].append((a, c1, c0))
        cpair_map: dict[tuple[int, int, int], list[tuple[int, int, int]]] = defaultdict(list)
        for (b0, b1, s0), lst in bpair_map.items():
            for a, c0, c1 in lst:
                cpair_map[(c0, c1, s0)].append((a, b0, b1))

        cores: list[dict[str, Any]] = []
        seen_c: set[tuple[frozenset[int], frozenset[int], frozenset[int]]] = set()
        for (b0, b1, s0), lst1 in bpair_map.items():
            if b0 > b1 or len(lst1) < 2:
                continue
            for i1 in range(len(lst1)):
                a0, c0, c1 = lst1[i1]
                for i2 in range(i1 + 1, len(lst1)):
                    a2, c2, c3 = lst1[i2]
                    if a0 == a2 or len({c0, c1, c2, c3}) < 4:
                        continue
                    c01_by_b = {
                        (bb0, bb1): aa
                        for aa, bb0, bb1 in cpair_map.get((c0, c1, s0), [])
                        if bb0 not in (b0, b1) and bb1 not in (b0, b1)
                    }
                    for a3, b2, b3 in cpair_map.get((c2, c3, s0), []):
                        a1 = c01_by_b.get((b2, b3))
                        if a1 is not None and len({a0, a1, a2, a3}) == 4:
                            a_idx = [a0, a1, a2, a3]
                            b_idx = [b0, b1, b2, b3]
                            c_idx = [c0, c1, c2, c3]
                            as_, bs_, cs_ = set(a_idx), set(b_idx), set(c_idx)
                            exp = {
                                (a_idx[ii], b_idx[jj], c_idx[kk]): s0
                                for (ii, jj, kk) in MATMUL222_ENTRIES
                            }
                            got = {
                                (a, b, c): v
                                for (a, b, c), v in tmap.items()
                                if a in as_ and b in bs_ and c in cs_
                            }
                            if got == exp:
                                sig = (frozenset(as_), frozenset(bs_), frozenset(cs_))
                                if sig not in seen_c:
                                    seen_c.add(sig)
                                    cores.append({
                                        "a_idx": a_idx,
                                        "b_idx": b_idx,
                                        "c_idx": c_idx,
                                        "scale": s0,
                                    })
                                    if len(cores) >= 6:
                                        break
                    if len(cores) >= 6:
                        break
                if len(cores) >= 6:
                    break
            if len(cores) >= 6:
                break

        for core in cores:
            as_, bs_, cs_ = set(core["a_idx"]), set(core["b_idx"]), set(core["c_idx"])
            cur_a, cur_b, cur_c = list(init_a), list(init_b), list(init_c)
            steps_acc: list[dict[str, Any]] = []
            elim_acc = 0
            for _ in range(32):
                best_step: tuple[tuple[int, float, int], dict[str, Any]] | None = None
                sa_set, sb_set, sc_set = set(cur_a), set(cur_b), set(cur_c)
                act = [
                    (a, b, c, v)
                    for (a, b, c), v in tmap.items()
                    if a in sa_set and b in sb_set and c in sc_set
                ]
                for mode_idx, mode_name in enumerate(("modeA", "modeB", "modeC")):
                    core_set = (as_, bs_, cs_)[mode_idx]
                    row_map: dict[int, dict[tuple[int, int], int]] = defaultdict(dict)
                    for a, b, c, val in act:
                        rid = (a, b, c)[mode_idx]
                        if rid not in core_set:
                            col = ((b, c), (a, c), (a, b))[mode_idx]
                            row_map[rid][col] = val
                    if not row_map:
                        continue
                    cand_sets: list[list[int]] = [sorted(row_map.keys())]
                    deg1 = sorted(r for r, cols in row_map.items() if len(cols) == 1)
                    if deg1:
                        cand_sets.append(deg1)
                    by_o1: dict[int, list[int]] = defaultdict(list)
                    by_o2: dict[int, list[int]] = defaultdict(list)
                    by_pair1: dict[tuple[int, ...], list[int]] = defaultdict(list)
                    by_pair2: dict[tuple[int, ...], list[int]] = defaultdict(list)
                    for r, cols in row_map.items():
                        o1s = tuple(sorted({c0 for c0, _ in cols}))
                        o2s = tuple(sorted({c1 for _, c1 in cols}))
                        if len(o1s) == 1:
                            by_o1[o1s[0]].append(r)
                        if len(o2s) == 1:
                            by_o2[o2s[0]].append(r)
                        if 1 <= len(o1s) <= 2:
                            by_pair1[o1s].append(r)
                        if 1 <= len(o2s) <= 2:
                            by_pair2[o2s].append(r)
                    seen_s: set[tuple[int, ...]] = {tuple(s) for s in cand_sets}
                    for grp in (
                        list(by_o1.values())
                        + list(by_o2.values())
                        + list(by_pair1.values())
                        + list(by_pair2.values())
                    ):
                        sg = sorted(grp)
                        t_sg = tuple(sg)
                        if sg and t_sg not in seen_s:
                            seen_s.add(t_sg)
                            cand_sets.append(sg)

                    for s_rows in cand_sets:
                        cols_list = sorted({col for r in s_rows for col in row_map[r]})
                        cidx = {col: j for j, col in enumerate(cols_list)}
                        mat = [[0] * len(cols_list) for _ in range(len(s_rows))]
                        for i_r, r in enumerate(s_rows):
                            for col, val in row_map[r].items():
                                mat[i_r][cidx[col]] = val
                        pr, pc, sub, linv, dscale = exact_left_inverse_minor(mat)
                        rk = len(pr)
                        if rk == 0:
                            continue
                        elim_r = [s_rows[i] for i in pr]
                        elim_set = set(elim_r)
                        # Support-disjointness requirement of `checkSubstStep`:
                        # Every entry `(r, o1, o2)` with `r in elim_r` must vanish on `(next_o1, next_o2)`,
                        # i.e. either `o1 not in next_o1` or `o2 not in next_o2`, while preserving core!
                        o1_idx, o2_idx = ((1, 2), (0, 2), (0, 1))[mode_idx]
                        cur_doms = (cur_a, cur_b, cur_c)
                        core_sets = (as_, bs_, cs_)
                        core_o1 = core_sets[o1_idx]
                        core_o2 = core_sets[o2_idx]
                        touched_pairs = [(c0, c1) for r in elim_r for (c0, c1) in row_map[r]]
                        # Candidate shrink options for (drop_o1, drop_o2) preserving core_o1 and core_o2:
                        drop_opts: list[tuple[set[int], set[int]]] = []
                        bad_o1_all = {c0 for c0, _ in touched_pairs}
                        bad_o2_all = {c1 for _, c1 in touched_pairs}
                        if bad_o1_all.isdisjoint(core_o1):
                            drop_opts.append((bad_o1_all, set()))
                        if bad_o2_all.isdisjoint(core_o2):
                            drop_opts.append((set(), bad_o2_all))
                        # Hybrid: drop non-core o1, and drop o2 only for pairs where o1 is in core_o1
                        d1_h = bad_o1_all - core_o1
                        d2_h = {c1 for c0, c1 in touched_pairs if c0 in core_o1}
                        if d2_h.isdisjoint(core_o2):
                            drop_opts.append((d1_h, d2_h))
                        d2_h2 = bad_o2_all - core_o2
                        d1_h2 = {c0 for c0, c1 in touched_pairs if c1 in core_o2}
                        if d1_h2.isdisjoint(core_o1):
                            drop_opts.append((d1_h2, d2_h2))

                        for d_o1, d_o2 in drop_opts:
                            next_doms = [list(cur_a), list(cur_b), list(cur_c)]
                            next_doms[mode_idx] = [x for x in cur_doms[mode_idx] if x not in elim_set]
                            next_doms[o1_idx] = [x for x in cur_doms[o1_idx] if x not in d_o1]
                            next_doms[o2_idx] = [x for x in cur_doms[o2_idx] if x not in d_o2]
                            # Score: prefer full-rank steps that kill minimal non-eliminated entries
                            nnz_k = sum(len(row_map[r]) for r in elim_r) + len(d_o1) + len(d_o2)
                            score = (1 if rk == len(s_rows) else 0, rk / max(1, nnz_k), rk)
                            step_obj = {
                                "mode": mode_name,
                                "elim_rows": elim_r,
                                "witness_cols": [list(cols_list[j]) for j in pc],
                                "submatrix": sub,
                                "left_inv": linv,
                                "det_scale": dscale,
                                "next_a": next_doms[0],
                                "next_b": next_doms[1],
                                "next_c": next_doms[2],
                            }
                            if best_step is None or score > best_step[0]:
                                best_step = (score, step_obj)
                if best_step is None:
                    break
                st = best_step[1]
                steps_acc.append(st)
                elim_acc += len(st["elim_rows"])
                cur_a, cur_b, cur_c = st["next_a"], st["next_b"], st["next_c"]
                if elim_acc + 7 > best_lb:
                    best_lb = elim_acc + 7
                    best_kind = "quotient_rank"
                    best_cert = {
                        "kind": "quotient_rank",
                        "lb": best_lb,
                        "flat_lb": flat_lb,
                        "elim_total": elim_acc,
                        "tail_lb": 7,
                        "steps": list(steps_acc),
                        "tail": {"kind": "matMul222", **core},
                    }

    _targeted_matmul222_search()

    # Beam search over support-disjoint elimination chains
    # State: (elim_sum, steps, ba, bb, bc)
    beam: list[tuple[int, list[dict[str, Any]], list[int], list[int], list[int]]] = [
        (0, [], init_a, init_b, init_c)
    ]
    visited_boxes: dict[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], int] = {}

    for _depth in range(max_depth):
        next_cands: list[tuple[tuple[int, int, int], int, list[dict[str, Any]], list[int], list[int], list[int]]] = []
        for elim_sum, steps, ba, bb, bc in beam:
            moves = _candidate_elim_moves(tmap, ba, bb, bc)
            for st in moves:
                na, nb, nc = st["next_a"], st["next_b"], st["next_c"]
                new_elim = elim_sum + len(st["elim_rows"])
                # Prune boxes we've already reached with >= eliminated rank
                bkey = (tuple(na), tuple(nb), tuple(nc))
                if visited_boxes.get(bkey, -1) >= new_elim:
                    continue
                visited_boxes[bkey] = new_elim
                new_steps = steps + [st]
                eval_tail(new_steps, new_elim, na, nb, nc)
                # Score heuristic: eliminated + remaining active entries density / max active dim
                act_cnt = len(_active_entries(tmap, na, nb, nc))
                if act_cnt == 0:
                    continue
                # Estimate remaining flattening upper-ish potential: max active dim
                rem_a = len({a for a, _, _, _ in _active_entries(tmap, na, nb, nc)})
                rem_b = len({b for _, b, _, _ in _active_entries(tmap, na, nb, nc)})
                rem_c = len({c for _, _, c, _ in _active_entries(tmap, na, nb, nc)})
                score = (new_elim + max(rem_a, rem_b, rem_c), new_elim, act_cnt)
                next_cands.append((score, new_elim, new_steps, na, nb, nc))
        if not next_cands:
            break
        next_cands.sort(key=lambda x: x[0], reverse=True)
        beam = [(x[1], x[2], x[3], x[4], x[5]) for x in next_cands[:beam_width]]

    return best_cert


# ============================================================================
# Kauers-Moosbauer Flip-Graph Search over Z
# ============================================================================


def _vec_add(a: SparseDict, b: SparseDict, scale_b: int = 1) -> SparseDict:
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) + scale_b * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def _vec_scale(a: SparseDict, s: int) -> SparseDict:
    if s == 0:
        return {}
    if s == 1:
        return dict(a)
    return {k: v * s for k, v in a.items() if v != 0}


def _vec_max_abs(a: SparseDict) -> int:
    return max((abs(v) for v in a.values()), default=0)


def _are_proportional(a: SparseDict, b: SparseDict) -> tuple[bool, int, int]:
    """Return `(True, p, q)` if `p * a == q * b` with `gcd(|p|, |q|) = 1, p > 0`, else `(False, 0, 0)`."""
    if len(a) != len(b) or not a:
        return False, 0, 0
    if a.keys() != b.keys():
        return False, 0, 0
    it = iter(a.keys())
    k0 = next(it)
    va0, vb0 = a[k0], b[k0]
    g = math.gcd(abs(va0), abs(vb0))
    # p * a == q * b => p = |vb0|/g, q = sign(vb0) * va0 / g
    sign = -1 if vb0 < 0 else 1
    p = abs(vb0) // g
    q = sign * (va0 // g)
    for k in it:
        if p * a[k] != q * b[k]:
            return False, 0, 0
    return True, p, q


def _normalize_term(u: SparseDict, v: SparseDict, w: SparseDict) -> Term | None:
    u = clean_sparse(u)
    v = clean_sparse(v)
    w = clean_sparse(w)
    if not u or not v or not w:
        return None
    # Keep signs tidy: make first nonzero of u and v positive, push sign into w
    for vec_idx, vec in enumerate((u, v)):
        k0 = min(vec.keys())
        if vec[k0] < 0:
            if vec_idx == 0:
                u = {k: -val for k, val in u.items()}
            else:
                v = {k: -val for k, val in v.items()}
            w = {k: -val for k, val in w.items()}
    return (u, v, w)


def collapse_reductions(terms: list[Term], max_coeff: int) -> list[Term]:
    """Repeatedly remove zero terms and merge any two terms collinear in two modes."""
    cur = [t for t in (_normalize_term(*x) for x in terms) if t is not None]
    changed = True
    while changed:
        changed = False
        # Check all 3 pairs of modes for exact two-mode collinearity
        for free_mode in (2, 1, 0):
            m1, m2 = [m for m in (0, 1, 2) if m != free_mode]
            buckets: dict[tuple[tuple[tuple[int, int], ...], tuple[tuple[int, int], ...]], list[int]] = defaultdict(list)
            for idx, term in enumerate(cur):
                key = (canonical_vec_key(term[m1]), canonical_vec_key(term[m2]))
                buckets[key].append(idx)
            merged_any = False
            for idxs in buckets.values():
                if len(idxs) < 2:
                    continue
                # Try pairwise merge inside bucket (when ratios are exact integers!)
                i, j = idxs[0], idxs[1]
                ti, tj = cur[i], cur[j]
                ok1, p1, q1 = _are_proportional(ti[m1], tj[m1])
                ok2, p2, q2 = _are_proportional(ti[m2], tj[m2])
                if not (ok1 and ok2):
                    continue
                # tj[m1] = (p1/q1) * ti[m1], tj[m2] = (p2/q2) * ti[m2]
                # We need (p1*p2) / (q1*q2) to be an integer OR reciprocal integer!
                num = p1 * p2
                den = q1 * q2
                if den != 0 and num % den == 0:
                    ratio = num // den
                    new_free = _vec_add(ti[free_mode], tj[free_mode], ratio)
                    if _vec_max_abs(new_free) <= max_coeff:
                        new_t_list = list(ti)
                        new_t_list[free_mode] = new_free
                        nt = _normalize_term(new_t_list[0], new_t_list[1], new_t_list[2])
                        cur = [t for k, t in enumerate(cur) if k not in (i, j)]
                        if nt is not None:
                            cur.append(nt)
                        changed = True
                        merged_any = True
                        break
                elif num != 0 and den % num == 0:
                    ratio = den // num
                    new_free = _vec_add(tj[free_mode], ti[free_mode], ratio)
                    if _vec_max_abs(new_free) <= max_coeff:
                        new_t_list = list(tj)
                        new_t_list[free_mode] = new_free
                        nt = _normalize_term(new_t_list[0], new_t_list[1], new_t_list[2])
                        cur = [t for k, t in enumerate(cur) if k not in (i, j)]
                        if nt is not None:
                            cur.append(nt)
                        changed = True
                        merged_any = True
                        break
            if merged_any:
                break
    return cur


def _try_random_flip(
    terms: list[Term],
    rng: random.Random,
    max_coeff: int,
) -> list[Term] | None:
    """Perform one exact Kauers-Moosbauer flip move on two terms sharing a collinear
    factor in some mode `m`, keeping all integer coefficients within `[-max_coeff, max_coeff]`."""
    # Index terms by canonical vector in each mode
    candidates: list[tuple[int, int, int]] = []
    for mode in (0, 1, 2):
        buckets: dict[tuple[tuple[int, int], ...], list[int]] = defaultdict(list)
        for idx, term in enumerate(terms):
            buckets[canonical_vec_key(term[mode])].append(idx)
        for idxs in buckets.values():
            if len(idxs) >= 2:
                # Sample pairs from this bucket
                for a_i in range(len(idxs)):
                    for b_i in range(a_i + 1, len(idxs)):
                        candidates.append((mode, idxs[a_i], idxs[b_i]))
    if not candidates:
        return None
    rng.shuffle(candidates)
    for mode, i, j in candidates[:24]:
        ti, tj = terms[i], terms[j]
        ok, p, q = _are_proportional(ti[mode], tj[mode])
        if not ok:
            continue
        # Require integer ratio `alpha`: either tj[mode] = alpha * ti[mode] or ti[mode] = alpha * tj[mode]
        if q != 0 and p % q == 0:
            alpha = p // q  # tj[mode] = alpha * ti[mode]
            # Choose which of the other 2 modes gets added (`add_m`) and subtracted (`sub_m`)
            others = [m for m in (0, 1, 2) if m != mode]
            if rng.random() < 0.5:
                add_m, sub_m = others[0], others[1]
            else:
                add_m, sub_m = others[1], others[0]
            # ti[mode] ⊗ (ti[add] + alpha*tj[add]) ⊗ ti[sub]
            # + tj[mode] ⊗ tj[add] ⊗ (tj[sub] - ti[sub])
            # Check: ti[m]*ti[a]*ti[s] + alpha*ti[m]*tj[a]*ti[s] + tj[m]*tj[a]*tj[s] - tj[m]*tj[a]*ti[s]
            # Since tj[m] = alpha * ti[m], the cross terms cancel EXACTLY!
            new_ti_add = _vec_add(ti[add_m], tj[add_m], alpha)
            new_tj_sub = _vec_add(tj[sub_m], ti[sub_m], -1)
            if _vec_max_abs(new_ti_add) > max_coeff or _vec_max_abs(new_tj_sub) > max_coeff:
                continue
            nt1_l = list(ti)
            nt1_l[add_m] = new_ti_add
            nt2_l = list(tj)
            nt2_l[sub_m] = new_tj_sub
            res = [t for k, t in enumerate(terms) if k not in (i, j)]
            nt1 = _normalize_term(nt1_l[0], nt1_l[1], nt1_l[2])
            nt2 = _normalize_term(nt2_l[0], nt2_l[1], nt2_l[2])
            if nt1 is not None:
                res.append(nt1)
            if nt2 is not None:
                res.append(nt2)
            return res
        elif p != 0 and q % p == 0:
            alpha = q // p  # ti[mode] = alpha * tj[mode]
            others = [m for m in (0, 1, 2) if m != mode]
            if rng.random() < 0.5:
                add_m, sub_m = others[0], others[1]
            else:
                add_m, sub_m = others[1], others[0]
            new_tj_add = _vec_add(tj[add_m], ti[add_m], alpha)
            new_ti_sub = _vec_add(ti[sub_m], tj[sub_m], -1)
            if _vec_max_abs(new_tj_add) > max_coeff or _vec_max_abs(new_ti_sub) > max_coeff:
                continue
            nt1_l = list(ti)
            nt1_l[sub_m] = new_ti_sub
            nt2_l = list(tj)
            nt2_l[add_m] = new_tj_add
            res = [t for k, t in enumerate(terms) if k not in (i, j)]
            nt1 = _normalize_term(nt1_l[0], nt1_l[1], nt1_l[2])
            nt2 = _normalize_term(nt2_l[0], nt2_l[1], nt2_l[2])
            if nt1 is not None:
                res.append(nt1)
            if nt2 is not None:
                res.append(nt2)
            return res
    return None


def _try_plus_transition(terms: list[Term], rng: random.Random) -> list[Term] | None:
    """Kauers-Moosbauer plus-transition: split one multi-entry factor `v = v1 + v2`
    to escape local minima in the flip graph (`R -> R + 1`)."""
    splittable = [
        (idx, mode)
        for idx, t in enumerate(terms)
        for mode in (0, 1, 2)
        if len(t[mode]) >= 2
    ]
    if not splittable:
        return None
    idx, mode = rng.choice(splittable)
    t = terms[idx]
    items = list(t[mode].items())
    rng.shuffle(items)
    split_pt = rng.randint(1, len(items) - 1)
    v1 = dict(items[:split_pt])
    v2 = dict(items[split_pt:])
    t1_l = list(t)
    t2_l = list(t)
    t1_l[mode] = v1
    t2_l[mode] = v2
    res = [x for k, x in enumerate(terms) if k != idx]
    res.append((t1_l[0], t1_l[1], t1_l[2]))
    res.append((t2_l[0], t2_l[1], t2_l[2]))
    return res


def _bit_canon(p: int, n: int) -> tuple[int, int, int]:
    if p == 0 and n == 0:
        return 0, 0, 0
    return (p, n, 1) if p > n else (n, p, -1)


def _bit_add_strict(p1: int, n1: int, p2: int, n2: int) -> tuple[int, int] | None:
    if (p1 & p2) or (n1 & n2):
        return None
    return (p1 | p2) & ~(n1 | n2), (n1 | n2) & ~(p1 | p2)


def _terms_to_ternary_bit(terms: list[Term]) -> list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], int]] | None:
    out = []
    for u, v, w in terms:
        vecs = []
        sgn = 1
        for d in (u, v, w):
            p = n = 0
            for k, val in d.items():
                if val == 1:
                    p |= 1 << k
                elif val == -1:
                    n |= 1 << k
                elif val != 0:
                    return None
            cp, cn, s = _bit_canon(p, n)
            if s == 0:
                return None
            sgn *= s
            vecs.append((cp, cn))
        out.append((vecs[0], vecs[1], vecs[2], sgn))
    return out


def _ternary_bit_to_terms(
    bterms: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], int]],
) -> list[Term]:
    out: list[Term] = []
    for (up, un), (vp, vn), (wp, wn), sgn in bterms:
        def dec(p: int, n: int, mult: int = 1) -> SparseDict:
            d: SparseDict = {}
            x = p
            while x:
                lsb = x & -x
                d[lsb.bit_length() - 1] = mult
                x ^= lsb
            x = n
            while x:
                lsb = x & -x
                d[lsb.bit_length() - 1] = -mult
                x ^= lsb
            return d
        out.append((dec(up, un, 1), dec(vp, vn, 1), dec(wp, wn, sgn)))
    return out


def _ternary_bit_collapse(
    cur: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], int]],
) -> list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], int]]:
    changed = True
    while changed:
        changed = False
        for free_m in (2, 1, 0):
            m1, m2 = (0, 1) if free_m == 2 else ((0, 2) if free_m == 1 else (1, 2))
            seen: dict[tuple[tuple[int, int], tuple[int, int]], int] = {}
            merged = False
            for idx, t in enumerate(cur):
                key = (t[m1], t[m2])
                if key in seen:
                    i = seen[key]
                    ti = cur[i]
                    p1, n1 = ti[free_m]
                    p2, n2 = t[free_m]
                    res = (
                        _bit_add_strict(p1, n1, p2, n2)
                        if ti[3] == t[3]
                        else _bit_add_strict(p1, n1, n2, p2)
                    )
                    if res is not None:
                        cp, cn, s = _bit_canon(res[0], res[1])
                        cur.pop(idx)
                        cur.pop(i)
                        if s != 0:
                            nl = [ti[0], ti[1], ti[2], ti[3] * s]
                            nl[free_m] = (cp, cn)
                            cur.append((nl[0], nl[1], nl[2], nl[3]))
                        changed = True
                        merged = True
                        break
                else:
                    seen[key] = idx
            if merged:
                break
    return cur


def _ternary_bit_plus(
    cur: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], int]],
    rng: random.Random,
) -> list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], int]] | None:
    cands = [
        (idx, m)
        for idx, t in enumerate(cur)
        for m in (0, 1, 2)
        if (t[m][0] | t[m][1]).bit_count() >= 2
    ]
    if not cands:
        return None
    idx, m = rng.choice(cands)
    t = cur[idx]
    p, n = t[m]
    bits: list[tuple[int, int]] = []
    x = p
    while x:
        lsb = x & -x
        bits.append((lsb, 1))
        x ^= lsb
    x = n
    while x:
        lsb = x & -x
        bits.append((lsb, -1))
        x ^= lsb
    rng.shuffle(bits)
    sp = rng.randint(1, len(bits) - 1)
    p1 = n1 = p2 = n2 = 0
    for b, s in bits[:sp]:
        if s == 1:
            p1 |= b
        else:
            n1 |= b
    for b, s in bits[sp:]:
        if s == 1:
            p2 |= b
        else:
            n2 |= b
    c1p, c1n, s1 = _bit_canon(p1, n1)
    c2p, c2n, s2 = _bit_canon(p2, n2)
    nl1 = [t[0], t[1], t[2], t[3] * s1]
    nl1[m] = (c1p, c1n)
    nl2 = [t[0], t[1], t[2], t[3] * s2]
    nl2[m] = (c2p, c2n)
    nxt = [x for k, x in enumerate(cur) if k != idx]
    nxt.append((nl1[0], nl1[1], nl1[2], nl1[3]))
    nxt.append((nl2[0], nl2[1], nl2[2], nl2[3]))
    return nxt


def _gf2_collapse(cur: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    changed = True
    while changed:
        changed = False
        for free_m in (2, 1, 0):
            m1, m2 = (0, 1) if free_m == 2 else ((0, 2) if free_m == 1 else (1, 2))
            seen: dict[tuple[int, int], int] = {}
            merged = False
            for idx, t in enumerate(cur):
                key = (t[m1], t[m2])
                if key in seen:
                    i = seen[key]
                    ti = cur[i]
                    nv = ti[free_m] ^ t[free_m]
                    cur.pop(idx)
                    cur.pop(i)
                    if nv != 0:
                        nl = [ti[0], ti[1], ti[2]]
                        nl[free_m] = nv
                        cur.append((nl[0], nl[1], nl[2]))
                    changed = True
                    merged = True
                    break
                else:
                    seen[key] = idx
            if merged:
                break
    return cur


def _gf2_greedy_1step_reduce(cur: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    improved = True
    while improved:
        improved = False
        p01 = {(t[0], t[1]) for t in cur}
        p02 = {(t[0], t[2]) for t in cur}
        p12 = {(t[1], t[2]) for t in cur}
        pmap = {
            (0, 1): p01,
            (1, 0): {(b, a) for a, b in p01},
            (0, 2): p02,
            (2, 0): {(b, a) for a, b in p02},
            (1, 2): p12,
            (2, 1): {(b, a) for a, b in p12},
        }
        for mode in (0, 1, 2):
            bkt: dict[int, list[int]] = defaultdict(list)
            for idx, t in enumerate(cur):
                bkt[t[mode]].append(idx)
            for idxs in bkt.values():
                if len(idxs) < 2:
                    continue
                for a_i in range(len(idxs)):
                    i = idxs[a_i]
                    ti = cur[i]
                    for b_i in range(a_i + 1, len(idxs)):
                        j = idxs[b_i]
                        tj = cur[j]
                        others = [m for m in (0, 1, 2) if m != mode]
                        for add_m, sub_m in ((others[0], others[1]), (others[1], others[0])):
                            na = ti[add_m] ^ tj[add_m]
                            ns = tj[sub_m] ^ ti[sub_m]
                            if (
                                na == 0
                                or ns == 0
                                or (ti[mode], na) in pmap[(mode, add_m)]
                                or (na, ti[sub_m]) in pmap[(add_m, sub_m)]
                                or (ti[mode], ns) in pmap[(mode, sub_m)]
                                or (tj[add_m], ns) in pmap[(add_m, sub_m)]
                            ):
                                if i < j:
                                    cur.pop(j)
                                    cur.pop(i)
                                else:
                                    cur.pop(i)
                                    cur.pop(j)
                                if na != 0:
                                    nl = [ti[0], ti[1], ti[2]]
                                    nl[add_m] = na
                                    cur.append((nl[0], nl[1], nl[2]))
                                if ns != 0:
                                    nl = [tj[0], tj[1], tj[2]]
                                    nl[sub_m] = ns
                                    cur.append((nl[0], nl[1], nl[2]))
                                cur = _gf2_collapse(cur)
                                improved = True
                                break
                        if improved:
                            break
                    if improved:
                        break
                if improved:
                    break
            if improved:
                break
    return cur


def _bits_of(mask: int) -> list[int]:
    out: list[int] = []
    x = mask
    while x:
        lsb = x & -x
        out.append(lsb.bit_length() - 1)
        x ^= lsb
    return out


def lift_gf2_to_z(
    spec_data: dict[str, Any],
    gf2_terms: list[tuple[int, int, int]],
    max_flips: int = 2000,
) -> list[Term] | None:
    """Lift a GF(2) bilinear decomposition to an exact `{-1, 0, +1}` integer
    decomposition over `Z` using exact GF(2) Gaussian elimination + WalkSAT on
    the residual nullspace."""
    tmap = build_target_map(spec_data)
    if any(abs(v) != 1 for v in tmap.values()):
        return None
    R = len(gf2_terms)
    var_id: dict[tuple[int, int, int], int] = {}
    num_vars = 0
    u_bits = [_bits_of(t[0]) for t in gf2_terms]
    v_bits = [_bits_of(t[1]) for t in gf2_terms]
    w_bits = [_bits_of(t[2]) for t in gf2_terms]
    for r in range(R):
        for idx_i, a in enumerate(u_bits[r]):
            if idx_i > 0:
                var_id[(0, r, a)] = num_vars
                num_vars += 1
        for idx_i, b in enumerate(v_bits[r]):
            if idx_i > 0:
                var_id[(1, r, b)] = num_vars
                num_vars += 1
        for c in w_bits[r]:
            var_id[(2, r, c)] = num_vars
            num_vars += 1

    occ: dict[tuple[int, int, int], list[int]] = defaultdict(list)
    for r in range(R):
        for a in u_bits[r]:
            for b in v_bits[r]:
                for c in w_bits[r]:
                    occ[(a, b, c)].append(r)

    def tmask(r: int, a: int, b: int, c: int) -> int:
        m = 0
        for key in ((0, r, a), (1, r, b), (2, r, c)):
            vid = var_id.get(key)
            if vid is not None:
                m |= 1 << vid
        return m

    eqs: list[int] = []
    nonlinear: list[tuple[int, list[int]]] = []
    rhs_bit = 1 << num_vars
    for (a, b, c), rlist in occ.items():
        tgt = tmap.get((a, b, c), 0)
        k = len(rlist)
        if k == 1:
            if tgt == 0:
                return None
            m = tmask(rlist[0], a, b, c)
            if tgt == -1:
                m |= rhs_bit
            eqs.append(m)
        elif k == 2:
            if tgt != 0:
                return None
            eqs.append(tmask(rlist[0], a, b, c) ^ tmask(rlist[1], a, b, c) ^ rhs_bit)
        else:
            if (k % 2) != (abs(tgt) % 2):
                return None
            nonlinear.append((tgt, [tmask(r, a, b, c) for r in rlist]))

    pivots: dict[int, int] = {}
    for row in eqs:
        cur = row
        while cur & (rhs_bit - 1):
            msb = (cur & (rhs_bit - 1)).bit_length() - 1
            if msb in pivots:
                cur ^= pivots[msb]
            else:
                pivots[msb] = cur
                break
        if (cur & (rhs_bit - 1)) == 0 and (cur & rhs_bit):
            return None

    for col in sorted(pivots.keys()):
        prow = pivots[col]
        bit = 1 << col
        for oc in list(pivots.keys()):
            if oc > col and (pivots[oc] & bit):
                pivots[oc] ^= prow

    free_vars = [v for v in range(num_vars) if v not in pivots]
    x0 = 0
    for col, prow in pivots.items():
        if prow & rhs_bit:
            x0 |= 1 << col
    basis: list[int] = []
    for fv in free_vars:
        bv = 1 << fv
        fbit = 1 << fv
        for col, prow in pivots.items():
            if prow & fbit:
                bv |= 1 << col
        basis.append(bv)

    B = len(basis)
    proj_nl: list[tuple[int, list[tuple[int, int]]]] = []
    for tgt, masks in nonlinear:
        tps: list[tuple[int, int]] = []
        for m in masks:
            base_par = (x0 & m).bit_count() & 1
            bmask = 0
            for bi, bv in enumerate(basis):
                if (bv & m).bit_count() & 1:
                    bmask |= 1 << bi
            tps.append((base_par, bmask))
        proj_nl.append((tgt, tps))

    clause_vars: list[list[int]] = []
    var_clauses: list[list[int]] = [[] for _ in range(B)]
    for ci, (_, tps) in enumerate(proj_nl):
        um = 0
        for _, bm in tps:
            um |= bm
        vs = _bits_of(um)
        clause_vars.append(vs)
        for v in vs:
            var_clauses[v].append(ci)

    def eval_clause(ci: int, y: int) -> int:
        tgt, tps = proj_nl[ci]
        s = 0
        for bp, bm in tps:
            s += -1 if (bp ^ ((y & bm).bit_count() & 1)) else 1
        return abs(s - tgt)

    sol_y: int | None = None
    if all(eval_clause(ci, 0) == 0 for ci in range(len(proj_nl))):
        sol_y = 0
    elif B <= 10:
        for combo in range(1, 1 << B):
            if all(eval_clause(ci, combo) == 0 for ci in range(len(proj_nl))):
                sol_y = combo
                break
    else:
        rng = random.Random(13)
        for restart in range(4):
            y = 0 if restart == 0 else rng.getrandbits(B)
            errs = [eval_clause(ci, y) for ci in range(len(proj_nl))]
            tot_err = sum(errs)
            if tot_err == 0:
                sol_y = y
                break
            for _ in range(max_flips // 4):
                bad = [ci for ci, e in enumerate(errs) if e > 0]
                if not bad:
                    sol_y = y
                    break
                ci = rng.choice(bad)
                vs = clause_vars[ci]
                if not vs:
                    break
                if rng.random() < 0.25:
                    pick_v = rng.choice(vs)
                else:
                    best_d = 10**9
                    best_vs: list[int] = []
                    for v in vs:
                        ny = y ^ (1 << v)
                        d = 0
                        for cj in var_clauses[v]:
                            d += eval_clause(cj, ny) - errs[cj]
                        if d < best_d:
                            best_d = d
                            best_vs = [v]
                        elif d == best_d:
                            best_vs.append(v)
                    pick_v = rng.choice(best_vs)
                y ^= 1 << pick_v
                for cj in var_clauses[pick_v]:
                    ne = eval_clause(cj, y)
                    tot_err += ne - errs[cj]
                    errs[cj] = ne
                if tot_err == 0:
                    sol_y = y
                    break
            if sol_y is not None:
                break

    if sol_y is None:
        return None
    sol_x = x0
    for bi in _bits_of(sol_y):
        sol_x ^= basis[bi]
    terms: list[Term] = []
    for r in range(R):
        u_d = {
            a: (-1 if (var_id.get((0, r, a)) is not None and ((sol_x >> var_id[(0, r, a)]) & 1)) else 1)
            for a in u_bits[r]
        }
        v_d = {
            b: (-1 if (var_id.get((1, r, b)) is not None and ((sol_x >> var_id[(1, r, b)]) & 1)) else 1)
            for b in v_bits[r]
        }
        w_d = {c: (-1 if ((sol_x >> var_id[(2, r, c)]) & 1) else 1) for c in w_bits[r]}
        terms.append((u_d, v_d, w_d))
    ok, _, _ = verify_bilinear_terms(spec_data, 1, terms)
    return terms if ok else None


def flip_graph_search(
    spec_data: dict[str, Any],
    seed_terms: list[Term],
    *,
    denom: int = 1,
    target_rank: int | None = None,
    max_steps: int = 4000,
    restarts: int = 6,
    seed: int = 42,
    time_budget_s: float = 3.0,
    allow_plus: bool = True,
) -> tuple[list[Term], int]:
    """Run Kauers-Moosbauer flip-graph search over `Z` starting from `seed_terms`.

    Combines:
    1. Fast exact ternary `{-1, 0, +1}` bitmask flip-graph with both flip signs
       `±1` and `plus`-transitions (finds `<2,2,2> = 7` from naive `8` in <0.05s).
    2. 1-step reduction-aware GF(2) bitmask flip-graph + exact linear-system /
       WalkSAT `Z` sign-lifting for deeper rank reductions.

    Returns `(best_terms, best_rank)` verified exact against `spec_data`.
    """
    max_coeff_abs = min(int(spec_data["max_coeff_abs"]), 8)
    rng = random.Random(seed)
    t0 = time.monotonic()

    best_terms = collapse_reductions(seed_terms, max_coeff_abs)
    ok, _, _ = verify_bilinear_terms(spec_data, denom, best_terms)
    if not ok:
        best_terms = list(seed_terms)
    best_rank = len(best_terms)

    if target_rank is not None and best_rank <= target_rank:
        return best_terms, best_rank

    # Stage 1: Fast ternary `{-1, 0, +1}` bitmask flip-graph (60% of budget)
    b_init = _terms_to_ternary_bit(best_terms) if denom == 1 else None
    if b_init is not None:
        b_init = _ternary_bit_collapse(b_init)
        b_best = list(b_init)
        b_best_r = len(b_best)
        t_stage1 = t0 + time_budget_s * 0.6
        r_idx = 0
        while time.monotonic() < t_stage1:
            if target_rank is not None and best_rank <= target_rank:
                return best_terms, best_rank
            r_idx += 1
            cur = list(b_best) if r_idx % 3 != 0 else list(b_init)
            if allow_plus and r_idx > 2 and r_idx % 3 == 2:
                p = _ternary_bit_plus(cur, rng)
                if p is not None:
                    cur = p
            stag = 0
            max_stag = max(5000, b_best_r * 400)
            while time.monotonic() < t_stage1 and stag < max_stag:
                mode = rng.randrange(3)
                bkt: dict[tuple[int, int], list[int]] = {}
                multi: list[list[int]] = []
                for idx_t, t in enumerate(cur):
                    k = t[mode]
                    lst = bkt.get(k)
                    if lst is None:
                        bkt[k] = [idx_t]
                    else:
                        if len(lst) == 1:
                            multi.append(lst)
                        lst.append(idx_t)
                if not multi:
                    found_m = False
                    for m2 in (0, 1, 2):
                        if m2 == mode:
                            continue
                        bkt = {}
                        multi = []
                        for idx_t, t in enumerate(cur):
                            k = t[m2]
                            lst = bkt.get(k)
                            if lst is None:
                                bkt[k] = [idx_t]
                            else:
                                if len(lst) == 1:
                                    multi.append(lst)
                                lst.append(idx_t)
                        if multi:
                            mode = m2
                            found_m = True
                            break
                    if not found_m:
                        if allow_plus and len(cur) <= b_best_r + 1:
                            p = _ternary_bit_plus(cur, rng)
                            if p is not None:
                                cur = p
                                continue
                        break
                lst = rng.choice(multi)
                i = lst[rng.randrange(len(lst))]
                j = lst[rng.randrange(len(lst))]
                if i == j:
                    j = lst[(lst.index(i) + 1) % len(lst)]
                ti = cur[i]
                tj = cur[j]
                e = 1 if rng.random() < 0.5 else -1
                f_sgn = -ti[3] * tj[3] * e
                if mode == 0:
                    add_m, sub_m = (1, 2) if rng.random() < 0.5 else (2, 1)
                elif mode == 1:
                    add_m, sub_m = (0, 2) if rng.random() < 0.5 else (2, 0)
                else:
                    add_m, sub_m = (0, 1) if rng.random() < 0.5 else (1, 0)
                p1, n1 = ti[add_m]
                p2, n2 = tj[add_m]
                r_add = _bit_add_strict(p1, n1, p2, n2) if e == 1 else _bit_add_strict(p1, n1, n2, p2)
                if r_add is None:
                    stag += 1
                    continue
                q1, m1 = tj[sub_m]
                q2, m2 = ti[sub_m]
                r_sub = _bit_add_strict(q1, m1, q2, m2) if f_sgn == 1 else _bit_add_strict(q1, m1, m2, q2)
                if r_sub is None:
                    stag += 1
                    continue
                ca_p, ca_n, sa = _bit_canon(r_add[0], r_add[1])
                cs_p, cs_n, ss = _bit_canon(r_sub[0], r_sub[1])
                if sa == 0 or ss == 0:
                    if i < j:
                        cur.pop(j)
                        cur.pop(i)
                    else:
                        cur.pop(i)
                        cur.pop(j)
                    if sa != 0:
                        nl = [ti[0], ti[1], ti[2], ti[3] * sa]
                        nl[add_m] = (ca_p, ca_n)
                        cur.append((nl[0], nl[1], nl[2], nl[3]))
                    if ss != 0:
                        nl = [tj[0], tj[1], tj[2], tj[3] * ss]
                        nl[sub_m] = (cs_p, cs_n)
                        cur.append((nl[0], nl[1], nl[2], nl[3]))
                    cur = _ternary_bit_collapse(cur)
                else:
                    nl1 = [ti[0], ti[1], ti[2], ti[3] * sa]
                    nl1[add_m] = (ca_p, ca_n)
                    nl2 = [tj[0], tj[1], tj[2], tj[3] * ss]
                    nl2[sub_m] = (cs_p, cs_n)
                    cur[i] = (nl1[0], nl1[1], nl1[2], nl1[3])
                    cur[j] = (nl2[0], nl2[1], nl2[2], nl2[3])
                    reduced = False
                    for tidx in (i, j):
                        tt = cur[tidx]
                        u0, v0, w0 = tt[0], tt[1], tt[2]
                        for k, oth in enumerate(cur):
                            if k == tidx:
                                continue
                            if (
                                (oth[0] == u0 and oth[1] == v0)
                                or (oth[0] == u0 and oth[2] == w0)
                                or (oth[1] == v0 and oth[2] == w0)
                            ):
                                cur = _ternary_bit_collapse(cur)
                                reduced = True
                                break
                        if reduced:
                            break
                if len(cur) < best_rank:
                    raw = _ternary_bit_to_terms(cur)
                    ok_v, _, _ = verify_bilinear_terms(spec_data, 1, raw)
                    if ok_v:
                        best_terms = raw
                        best_rank = len(raw)
                        b_best = list(cur)
                        b_best_r = best_rank
                        stag = 0
                        if target_rank is not None and best_rank <= target_rank:
                            return best_terms, best_rank
                        continue
                stag += 1

    # Stage 2: 1-step reduction-aware GF(2) flip-graph + exact Z sign-lifting (remaining budget)
    if denom == 1 and time.monotonic() - t0 < time_budget_s:
        tmap = build_target_map(spec_data)
        if all(abs(v) == 1 for v in tmap.values()):
            naive_g = [(1 << a, 1 << b, 1 << c) for (a, b, c) in sorted(tmap.keys())]
            best_g_r = len(naive_g)
            pool: list[list[tuple[int, int, int]]] = [naive_g]
            g_steps = 0
            g_restarts = 0
            while time.monotonic() - t0 < time_budget_s:
                if target_rank is not None and best_rank <= target_rank:
                    break
                g_restarts += 1
                cur_g = list(naive_g) if (g_restarts % 4 == 1) else list(rng.choice(pool))
                stag = 0
                while time.monotonic() - t0 < time_budget_s and stag < 2000:
                    g_steps += 1
                    if g_steps % 25 == 0:
                        cur_g = _gf2_greedy_1step_reduce(cur_g)
                        if len(cur_g) < best_g_r:
                            best_g_r = len(cur_g)
                            pool = [list(cur_g)]
                            stag = 0
                        elif len(cur_g) == best_g_r and len(pool) < 16 and g_steps % 100 == 0:
                            pool.append(list(cur_g))
                        if len(cur_g) < best_rank:
                            lifted = lift_gf2_to_z(spec_data, cur_g, max_flips=1600)
                            if lifted is not None and len(lifted) < best_rank:
                                best_terms = lifted
                                best_rank = len(lifted)
                                if target_rank is not None and best_rank <= target_rank:
                                    return best_terms, best_rank
                    mode = rng.randrange(3)
                    bkt_g: dict[int, list[int]] = {}
                    multi_g: list[list[int]] = []
                    for idx_t, t in enumerate(cur_g):
                        k = t[mode]
                        lst = bkt_g.get(k)
                        if lst is None:
                            bkt_g[k] = [idx_t]
                        else:
                            if len(lst) == 1:
                                multi_g.append(lst)
                            lst.append(idx_t)
                    if not multi_g:
                        found = False
                        for m2 in (0, 1, 2):
                            if m2 == mode:
                                continue
                            bkt_g = {}
                            multi_g = []
                            for idx_t, t in enumerate(cur_g):
                                k = t[m2]
                                lst = bkt_g.get(k)
                                if lst is None:
                                    bkt_g[k] = [idx_t]
                                else:
                                    if len(lst) == 1:
                                        multi_g.append(lst)
                                    lst.append(idx_t)
                            if multi_g:
                                mode = m2
                                found = True
                                break
                        if not found:
                            break
                    lst = rng.choice(multi_g)
                    i = lst[rng.randrange(len(lst))]
                    j = lst[rng.randrange(len(lst))]
                    if i == j:
                        j = lst[(lst.index(i) + 1) % len(lst)]
                    ti = cur_g[i]
                    tj = cur_g[j]
                    if mode == 0:
                        add_m, sub_m = (1, 2) if rng.random() < 0.5 else (2, 1)
                    elif mode == 1:
                        add_m, sub_m = (0, 2) if rng.random() < 0.5 else (2, 0)
                    else:
                        add_m, sub_m = (0, 1) if rng.random() < 0.5 else (1, 0)
                    na = ti[add_m] ^ tj[add_m]
                    ns = tj[sub_m] ^ ti[sub_m]
                    if na == 0 or ns == 0:
                        if i < j:
                            cur_g.pop(j)
                            cur_g.pop(i)
                        else:
                            cur_g.pop(i)
                            cur_g.pop(j)
                        if na != 0:
                            nl = [ti[0], ti[1], ti[2]]
                            nl[add_m] = na
                            cur_g.append((nl[0], nl[1], nl[2]))
                        if ns != 0:
                            nl = [tj[0], tj[1], tj[2]]
                            nl[sub_m] = ns
                            cur_g.append((nl[0], nl[1], nl[2]))
                        cur_g = _gf2_collapse(cur_g)
                        if len(cur_g) < best_g_r:
                            best_g_r = len(cur_g)
                            pool = [list(cur_g)]
                            stag = 0
                    else:
                        nl1 = [ti[0], ti[1], ti[2]]
                        nl1[add_m] = na
                        nl2 = [tj[0], tj[1], tj[2]]
                        nl2[sub_m] = ns
                        cur_g[i] = (nl1[0], nl1[1], nl1[2])
                        cur_g[j] = (nl2[0], nl2[1], nl2[2])
                    stag += 1

    return best_terms, best_rank


# ============================================================================
# Lean 4.14.0 Code Emission & Live Verification
# ============================================================================


def lean_int(v: int) -> str:
    return f"({v} : Int)" if v < 0 else str(v)


def lean_list_int(xs: list[int]) -> str:
    return "[" + ", ".join(lean_int(x) for x in xs) + "]"


def lean_mat_int(mat: list[list[int]]) -> str:
    return "[" + ", ".join(lean_list_int(row) for row in mat) + "]"


def lean_spec_expr(spec_data: dict[str, Any]) -> str:
    ents = ", ".join(
        f"{{ a := {a}, b := {b}, c := {c}, coeff := {lean_int(val)} }}"
        for a, b, c, val in spec_data["entries"]
    )
    return (
        f"{{ nA := {spec_data['n_a']}, nB := {spec_data['n_b']}, nC := {spec_data['n_c']}, "
        f"entries := [{ents}], maxRank := {spec_data['max_rank']}, "
        f"maxAddOps := {spec_data['max_add_ops']}, maxCoeffAbs := {spec_data['max_coeff_abs']}, "
        f"maxDenom := {spec_data['max_denom']} }}"
    )


def lean_terms_expr(terms: list[Term]) -> str:
    def sp(d: SparseDict) -> str:
        return "[" + ", ".join(f"({k}, {lean_int(v)})" for k, v in sorted(d.items())) + "]"

    return "[" + ", ".join(f"{{ u := {sp(u)}, v := {sp(v)}, w := {sp(w)} }}" for u, v, w in terms) + "]"


def lean_flat_minor_expr(cert: dict[str, Any]) -> str:
    cols = "[" + ", ".join(f"({c[0]}, {c[1]})" for c in cert["col_indices"]) + "]"
    return (
        f"{{ mode := .{cert['mode']}, rowIndices := {cert['row_indices']}, "
        f"colIndices := {cols}, submatrix := {lean_mat_int(cert['submatrix'])}, "
        f"leftInv := {lean_mat_int(cert['left_inv'])}, detScale := {lean_int(cert['det_scale'])} }}"
    )


def lean_subst_step_expr(st: dict[str, Any]) -> str:
    cols = "[" + ", ".join(f"({c[0]}, {c[1]})" for c in st["witness_cols"]) + "]"
    return (
        f"{{ mode := .{st['mode']}, elimRows := {st['elim_rows']}, "
        f"witnessCols := {cols}, submatrix := {lean_mat_int(st['submatrix'])}, "
        f"leftInv := {lean_mat_int(st['left_inv'])}, detScale := {lean_int(st['det_scale'])}, "
        f"nextA := {st['next_a']}, nextB := {st['next_b']}, nextC := {st['next_c']} }}"
    )


def lean_lb_cert_check_expr(spec_ident: str, lb_cert: dict[str, Any]) -> tuple[str, str]:
    """Return `(check_expr, soundness_theorem_name)` for `lb_cert`."""
    kind = lb_cert["kind"]
    lb = lb_cert["lb"]
    if kind == "flat_minor":
        return (
            f"checkBilinearMinorCert {spec_ident} ({lean_flat_minor_expr(lb_cert['cert'])}) {lb}",
            "RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_sound",
        )
    if kind == "substitution":
        steps_s = "[" + ", ".join(lean_subst_step_expr(s) for s in lb_cert["steps"]) + "]"
        cert_s = (
            f"{{ steps := {steps_s}, finalMinor := {lean_flat_minor_expr(lb_cert['final_minor'])}, "
            f"finalRank := {lb_cert['tail_lb']} }}"
        )
        return (
            f"checkBilinearSubstitutionCert {spec_ident} ({cert_s}) {lb}",
            "RaceToZero.Families.BilinearLowerBound.checkBilinearSubstitutionCert_sound",
        )
    if kind == "quotient_rank":
        steps_s = "[" + ", ".join(lean_subst_step_expr(s) for s in lb_cert["steps"]) + "]"
        tail = lb_cert["tail"]
        tail_s = (
            f".matMul222 {tail['a_idx']} {tail['b_idx']} {tail['c_idx']} {lean_int(tail['scale'])}"
        )
        cert_s = f"{{ steps := {steps_s}, tail := {tail_s} }}"
        return (
            f"checkBilinearQuotientRankCert {spec_ident} ({cert_s}) {lb}",
            "RaceToZero.Families.BilinearLowerBound.checkBilinearQuotientRankCert_sound",
        )
    raise ValueError(f"Unknown lb_cert kind: {kind}")


def run_lean_check(lean_code: str, timeout_s: int = 120) -> tuple[bool, str]:
    """Run `lake env lean` on a temporary Lean file inside `checkers/lean`."""
    import os
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=str(LEAN_DIR), delete=False, encoding="utf-8"
    ) as tf:
        tf.write(lean_code)
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode == 0:
            return True, proc.stdout.strip()
        return False, (proc.stdout + "\n" + proc.stderr).strip()
    finally:
        tmp_path.unlink(missing_ok=True)


# ============================================================================
# Full 42-Case Catalogue Runner
# ============================================================================


def load_live_incumbents() -> dict[str, int]:
    inc: dict[str, int] = {}
    try:
        raw = subprocess.check_output(
            ["git", "show", "origin/competition-data:snapshots/public/snapshot.json"],
            cwd=str(REPO_ROOT),
            stderr=subprocess.DEVNULL,
        ).decode("utf-8")
        snap = json.loads(raw)
        for t in (snap.get("task_index") or {}).get("tasks", []):
            cid = t.get("case_id")
            val = t.get("incumbent_cost")
            if cid and isinstance(val, int):
                inc[cid] = min(inc[cid], val) if cid in inc else val
        for e in snap.get("entries", []):
            if e.get("decision") == "accepted_record" and not e.get("withdrawn_reason"):
                for cid, val in (e.get("case_costs") or {}).items():
                    if isinstance(val, int):
                        inc[cid] = min(inc[cid], val) if cid in inc else val
                cid = e.get("case_id")
                cost = e.get("cost", e.get("work_cost"))
                if cid and isinstance(cost, int):
                    inc[cid] = min(inc[cid], cost) if cid in inc else cost
    except Exception:
        pass
    return inc


def load_bilinear_cases() -> list[dict[str, Any]]:
    open_races = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text())
    live_inc = load_live_incumbents()
    out: list[dict[str, Any]] = []
    for r in open_races["races"]:
        if r.get("checker_family") != "BilinearTensor":
            continue
        pkg = REPO_ROOT / r["package_path"]
        cd = json.loads((pkg / "cases.json").read_text())
        for c in cd["cases"]:
            cid = c["case_id"]
            ref_path = pkg / "examples" / f"reference_{cid}.sbean"
            if not ref_path.exists():
                ref_path = pkg / "reference.sbean"
            inc = min(x for x in (int(c["reference_cost"]), live_inc.get(cid)) if x is not None)
            out.append({
                "race_id": r["race_id"],
                "case_id": cid,
                "package_path": str(pkg),
                "baseline_cost": int(c["baseline_cost"]),
                "reference_cost": int(c["reference_cost"]),
                "live_incumbent": inc,
                "ref_sbean_path": str(ref_path) if ref_path.exists() else None,
                "spec_data": c["spec_data"],
            })
    return out


def run_campaign(
    case_filter: set[str] | None = None,
    *,
    verify_lean: bool = True,
    search_budget_s: float = 2.5,
    output_path: Path | None = None,
) -> dict[str, Any]:
    cases = load_bilinear_cases()
    if case_filter:
        cases = [c for c in cases if c["case_id"] in case_filter]

    results: list[dict[str, Any]] = []
    lean_lb_blocks: list[str] = []
    lean_ub_blocks: list[str] = []
    proven_optimal: list[dict[str, Any]] = []
    improved_ub: list[dict[str, Any]] = []

    for idx, c in enumerate(cases):
        cid = c["case_id"]
        sd = c["spec_data"]
        inc = c["live_incumbent"]

        # 1. Exact lower bound synthesis
        lb_cert = synthesize_bilinear_lb_cert(sd)
        lb = int(lb_cert["lb"])
        flat_lb = int(lb_cert["flat_lb"])
        is_opt = lb == inc

        # 2. Kauers-Moosbauer flip-graph search (skip if already proven optimal!)
        best_rank = c["reference_cost"]
        best_denom = 1
        best_terms: list[Term] = []
        if c["ref_sbean_path"] and Path(c["ref_sbean_path"]).exists():
            best_denom, best_terms = parse_bilinear_sbean(Path(c["ref_sbean_path"]).read_text())
            ok_ref, _, _ = verify_bilinear_terms(sd, best_denom, best_terms)
            if ok_ref:
                best_rank = len(best_terms)
            else:
                best_denom, best_terms = 1, naive_terms_from_spec(sd)
                best_rank = len(best_terms)
        else:
            best_terms = naive_terms_from_spec(sd)
            best_rank = len(best_terms)

        search_found_terms = best_terms
        search_found_rank = best_rank
        if not is_opt and search_budget_s > 0:
            # Try flip-graph from shipped reference (and from naive on small cases)
            cand_t, cand_r = flip_graph_search(
                sd,
                best_terms,
                denom=best_denom,
                target_rank=inc - 1,
                max_steps=4500,
                restarts=6,
                seed=100 + idx,
                time_budget_s=search_budget_s,
            )
            if cand_r < search_found_rank:
                search_found_terms, search_found_rank = cand_t, cand_r

        strict_ub_improvement = search_found_rank < inc
        if lb == min(inc, search_found_rank):
            is_opt = True

        ident = re.sub(r"[^a-zA-Z0-9_]", "_", cid).lower()
        chk_expr, thm_name = lean_lb_cert_check_expr(f"spec_{ident}", lb_cert)
        lean_lb_blocks.append(
            f"def spec_{ident} : BilinSpec := {lean_spec_expr(sd)}\n"
            f"theorem lb_{ident} : {chk_expr} = true := by decide\n"
        )
        if strict_ub_improvement:
            add_ops = compute_add_ops(int(sd["n_c"]), search_found_terms)
            lean_ub_blocks.append(
                f"theorem ub_{ident} : checkBilinearTensor spec_{ident} {best_denom} "
                f"({lean_terms_expr(search_found_terms)}) {search_found_rank} {add_ops} = true := by decide\n"
            )

        entry: dict[str, Any] = {
            "race_id": c["race_id"],
            "case_id": cid,
            "shape": [sd["n_a"], sd["n_b"], sd["n_c"]],
            "baseline_cost": c["baseline_cost"],
            "reference_cost": c["reference_cost"],
            "live_incumbent": inc,
            "flattening_lb": flat_lb,
            "certified_lb": lb,
            "lb_gain_over_flattening": lb - flat_lb,
            "lb_method": lb_cert["kind"],
            "lb_theorem": thm_name,
            "proven_optimal": is_opt,
            "search_best_rank": search_found_rank,
            "strict_ub_improvement": strict_ub_improvement,
            "lean_lb_verified": False,
            "lean_ub_verified": False,
            "lb_cert": lb_cert,
        }
        if strict_ub_improvement:
            entry["improved_denom"] = best_denom
            entry["improved_add_ops"] = compute_add_ops(int(sd["n_c"]), search_found_terms)
            entry["improved_terms"] = [
                [sorted(u.items()), sorted(v.items()), sorted(w.items())]
                for u, v, w in search_found_terms
            ]
            improved_ub.append(entry)
        if is_opt:
            proven_optimal.append(entry)
        results.append(entry)

    # Batch-verify ALL generated Lean LB certificates and UB improvements LIVE in Lean 4.14.0!
    lean_verified_ok = False
    lean_log = ""
    if verify_lean and lean_lb_blocks:
        from concurrent.futures import ThreadPoolExecutor

        header = (
            "import RaceToZero.Families.BilinearTensor\n"
            "import RaceToZero.Families.BilinearLowerBound\n"
            "open RaceToZero.Families.BilinearTensor\n"
            "open RaceToZero.Families.BilinearLowerBound\n"
            "set_option maxHeartbeats 8000000\n"
            "set_option maxRecDepth 16384\n\n"
        )
        # Verify per-case in parallel (up to 6 workers) so large minors never stall a batch!
        all_ok = True
        logs: list[str] = []

        def _verify_one(i: int) -> tuple[int, bool, str]:
            code = header + lean_lb_blocks[i] + "\n"
            try:
                ok_c, out_c = run_lean_check(code, timeout_s=180)
                return i, ok_c, out_c
            except subprocess.TimeoutExpired:
                return i, False, "timeout after 180s"

        with ThreadPoolExecutor(max_workers=6) as ex:
            for i, ok_c, out_c in ex.map(_verify_one, range(len(lean_lb_blocks))):
                if ok_c:
                    results[i]["lean_lb_verified"] = True
                else:
                    all_ok = False
                    logs.append(f"LB {results[i]['case_id']}: {out_c[:400]}")

        if lean_ub_blocks:
            ub_defs = []
            for e in improved_ub:
                ident = re.sub(r"[^a-zA-Z0-9_]", "_", e["case_id"]).lower()
                sd = next(c["spec_data"] for c in cases if c["case_id"] == e["case_id"])
                ub_defs.append(f"def spec_{ident} : BilinSpec := {lean_spec_expr(sd)}\n")
            code = header + "\n".join(ub_defs) + "\n".join(lean_ub_blocks) + "\n"
            ok_u, out_u = run_lean_check(code, timeout_s=180)
            if ok_u:
                for e in improved_ub:
                    e["lean_ub_verified"] = True
            else:
                all_ok = False
                logs.append(f"UB check: {out_u[:500]}")
        lean_verified_ok = all_ok
        lean_log = "\n".join(logs)

    report = {
        "schema_version": "rtz-bilinear-search-bounds-v1",
        "total_cases": len(results),
        "strengthened_lb_count": sum(1 for e in results if e["certified_lb"] > e["flattening_lb"]),
        "proven_optimal_count": len(proven_optimal),
        "proven_optimal_case_ids": [e["case_id"] for e in proven_optimal],
        "improved_ub_count": len(improved_ub),
        "improved_ub_cases": [
            {
                "case_id": e["case_id"],
                "old_incumbent": e["live_incumbent"],
                "new_rank": e["search_best_rank"],
                "lean_ub_verified": e["lean_ub_verified"],
            }
            for e in improved_ub
        ],
        "all_lean_verified": lean_verified_ok,
        "lean_log": lean_log,
        "cases": results,
    }
    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main() -> None:
    ap = argparse.ArgumentParser(description="BilinearTensor flip-graph search & Lean lower-bound prover")
    ap.add_argument("--case", action="append", help="Specific case_id(s) to run (default: all 42)")
    ap.add_argument("--no-lean", action="store_true", help="Skip live Lean verification")
    ap.add_argument("--budget", type=float, default=2.5, help="Per-case flip-graph search seconds")
    ap.add_argument(
        "--out",
        type=Path,
        default=REPO_ROOT / "challenges" / "bilinear_search_and_bounds_report.json",
    )
    args = ap.parse_args()
    cfilter = set(args.case) if args.case else None
    rep = run_campaign(
        cfilter,
        verify_lean=not args.no_lean,
        search_budget_s=args.budget,
        output_path=args.out,
    )
    print(
        f"BilinearTensor campaign complete: {rep['total_cases']} cases, "
        f"{rep['strengthened_lb_count']} strengthened LBs, "
        f"{rep['proven_optimal_count']} PROVEN_OPTIMAL ({rep['proven_optimal_case_ids']}), "
        f"{rep['improved_ub_count']} improved UBs ({rep['improved_ub_cases']}), "
        f"all_lean_verified={rep['all_lean_verified']}"
    )
    if rep["lean_log"]:
        print("LEAN LOG:", rep["lean_log"])


if __name__ == "__main__":
    main()
