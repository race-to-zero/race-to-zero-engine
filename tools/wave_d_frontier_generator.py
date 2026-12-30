#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Wave D + P1 GraphElimination Frontier generator (18 families / 54 cases).

Non-colliding 18-family set (strictly outside the 211 existing open races; replaces
already-open Wave C ML094 with non-open ML095 and keeps ML088 staged pending an
error-feedback verifier):

  - PolyDAGApprox (4 families / 12 cases, source=ml_frontier):
      ML013 (spectral_filter), ML029 (smooth_clip),
      ML063 (sign_one), ML064 (inv_sqrt)
  - CoupledHierarchySchedule (6 families / 18 cases, source=ml_frontier):
      ML083, ML089, ML090, ML091, ML096, ML099
  - JointCommComputeSchedule (4 families / 12 cases, source=ml_frontier):
      ML084, ML087, ML097, ML098
  - BitwiseCircuit (1 family / 3 cases, source=ml_frontier):
      ML038 (NVFP4 block-scaled exact arithmetic, nonlinear mode > ANF deg-1)
  - ComparatorNetwork (1 family / 3 cases, source=ml_frontier):
      ML095 (Exact top-k & nucleus sampling primitives, checkTopKHammingLeK_sound)
  - GraphElimination (2 P1 families / 6 cases, source=classical):
      AD01 (Cross-country Jacobian accumulation beating both fwd and rev mode)
      SP01 (Sparse Cholesky fill-in ordering beating natural row-major order)

Every generated `.sbean` stays well below 64 KiB / 1200 lines and uses pure ASCII.

Usage:
    python3 -m tools.wave_d_frontier_generator --check
    python3 -m tools.wave_d_frontier_generator --write
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from math import isqrt
from pathlib import Path
import shutil
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

GENERATOR_ID = "wave_d_frontier_generator"
GENERATOR_VERSION = "1.0.0"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"

ALLOWED_DIFFICULTIES: frozenset[str] = frozenset({
    "INTRODUCTORY",
    "INTERMEDIATE",
    "ADVANCED",
    "EXPERT",
    "FRONTIER",
    "OPEN_RESEARCH",
})

ALLOWED_INCUMBENT_PROVENANCES: frozenset[str] = frozenset({
    "literature_record",
    "project_reference",
    "naive_baseline",
})

DIFFICULTY_TO_LEGACY_TIER: dict[str, str] = {
    "INTRODUCTORY": "Tier 1",
    "INTERMEDIATE": "Tier 2",
    "ADVANCED": "Tier 3",
    "EXPERT": "Tier 4",
    "FRONTIER": "Tier 5",
    "OPEN_RESEARCH": "Frontier",
}

DIFFICULTY_RANK: dict[str, int] = {
    "INTRODUCTORY": 0,
    "INTERMEDIATE": 1,
    "ADVANCED": 2,
    "EXPERT": 3,
    "FRONTIER": 4,
    "OPEN_RESEARCH": 5,
}

WAVE_D_IDS: tuple[str, ...] = (
    # PolyDAGApprox (4)
    "ML013",
    "ML029",
    "ML063",
    "ML064",
    # CoupledHierarchySchedule (6)
    "ML083",
    "ML089",
    "ML090",
    "ML091",
    "ML096",
    "ML099",
    # JointCommComputeSchedule (4)
    "ML084",
    "ML087",
    "ML097",
    "ML098",
    # BitwiseCircuit (1)
    "ML038",
    # ComparatorNetwork (1)
    "ML095",
    # P1 GraphElimination (2)
    "AD01",
    "SP01",
)

P1_CLASSICAL_META: dict[str, dict[str, Any]] = {
    "AD01": {
        "ml_id": "AD01",
        "title": "Cross-country Jacobian accumulation (vertex elimination)",
        "domain_key": "automatic_differentiation",
        "domain_label": "Automatic Differentiation & Sparse Linear Algebra",
        "impact_area": "cheaper_transformer_training",
        "priority": "A",
        "why_it_matters": (
            "Reverse-mode and forward-mode AD are special cases of vertex elimination on the "
            "computational graph. Cross-country elimination orderings strictly cut Jacobian "
            "accumulation multiplications across asymmetric neural and scientific DAGs."
        ),
        "difficulty_tiers": ["Tier 2", "Tier 3", "Tier 4"],
        "discovery_levels": ["A", "B"],
        "multi_objective_metrics": {
            "primary": "Exact structural Markowitz multiplication count",
            "secondary": ["Intermediate edge fill-in count"],
        },
    },
    "SP01": {
        "ml_id": "SP01",
        "title": "Sparse Cholesky fill-in ordering (chordal completion)",
        "domain_key": "sparse_linear_algebra",
        "domain_label": "Automatic Differentiation & Sparse Linear Algebra",
        "impact_area": "faster_matrix_multiplication",
        "priority": "A",
        "why_it_matters": (
            "Direct sparse Cholesky factorization time and memory are dominated by fill-in "
            "edges introduced during symmetric elimination. Better vertex orderings directly "
            "shrink both fill-in storage and factorization FLOPs."
        ),
        "difficulty_tiers": ["Tier 2", "Tier 3", "Tier 4"],
        "discovery_levels": ["A", "B"],
        "multi_objective_metrics": {
            "primary": "Exact chordal fill-in edge count",
            "secondary": ["Cholesky elimination FLOP count sum d_v*(d_v+1)"],
        },
    },
}


def _canonical_digest(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _is_pure_ascii(text: str) -> bool:
    return all(ord(ch) < 128 for ch in text)


def _fmt_hdr(race_id: str, case_id: str, *, spec_version: int = 1, parent: str = "baseline") -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


def _case_meta(difficulty: str, provenance: str) -> dict[str, Any]:
    assert difficulty in ALLOWED_DIFFICULTIES
    assert provenance in ALLOWED_INCUMBENT_PROVENANCES
    return {
        "difficulty": difficulty,
        "difficulty_tier": DIFFICULTY_TO_LEGACY_TIER[difficulty],
        "incumbent_provenance": provenance,
    }


def _family_difficulty(cases: list[dict[str, Any]]) -> str:
    return max((c["difficulty"] for c in cases), key=lambda d: DIFFICULTY_RANK[d])


def _family_provenance(cases: list[dict[str, Any]]) -> str:
    provs = {c["incumbent_provenance"] for c in cases}
    if "literature_record" in provs:
        return "literature_record"
    if "project_reference" in provs:
        return "project_reference"
    return "naive_baseline"


def _ceil_div(a: int, b: int) -> int:
    return 0 if b == 0 else (a + b - 1) // b


# ---------------------------------------------------------------------------
# 1. PolyDAGApprox helpers & builders (ML013, ML029, ML063, ML064)
# ---------------------------------------------------------------------------

def _render_polydag_sbean(
    race_id: str,
    case_id: str,
    mod_name: str,
    nodes: list[dict[str, Any]],
    outputs: list[int],
    *,
    parent: str = "baseline",
) -> str:
    lines = _fmt_hdr(race_id, case_id, parent=parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  poly_dag_approx main(outputs: {len(outputs)}) {{")
    for i, nd in enumerate(nodes):
        k = nd["kind"]
        if k == "var":
            lines.append(f"    n{i} = var();")
        elif k == "const":
            lines.append(f"    n{i} = const({nd['num']}, {nd['den']});")
        elif k == "mul":
            lines.append(f"    n{i} = mul(n{nd['a']}, n{nd['b']});")
        elif k == "lincomb":
            ts = ", ".join(f"(n{idx}, {num}, {den})" for idx, num, den in nd["terms"])
            lines.append(f"    n{i} = lincomb([{ts}]);")
        else:
            raise ValueError(f"Unknown PolyDAGApprox node kind: {k!r}")
    for oi, idx in enumerate(outputs):
        lines.append(f"    out[{oi}] = n{idx};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _polydag_verify_intervals(spec: dict[str, Any], nodes: list[dict[str, Any]], outputs: list[int]) -> tuple[bool, int, int]:
    """Exact mirror of replay.py PolyDAGApprox checker returning (ok, mul_cost, num_intervals)."""
    S = int(spec["work_scale"])
    dom_scale = int(spec["domain_scale"])
    dom_lo = int(spec["domain_lo"])
    dom_hi = int(spec["domain_hi"])
    eps_num = int(spec["eps_num"])
    eps_den = int(spec["eps_den"])
    max_ivs = int(spec["max_intervals"])
    targets = spec["targets"]
    mul_cost = sum(1 for nd in nodes if nd["kind"] == "mul")
    if len(nodes) > int(spec["max_nodes"]) or mul_cost > int(spec["max_muls"]):
        return False, mul_cost, 0

    def _target_enc(tk: Any, lo: int, hi: int, m0: int, r0: int) -> tuple[int, int] | None:
        if tk == "sign_one":
            if lo > 0:
                return (S, 0)
            if hi < 0:
                return (-S, 0)
            return (0, S)
        if tk == "inv_sqrt":
            if lo <= 0:
                return None
            s3 = S * S * S
            y_lo = isqrt(s3 // hi)
            s_hi_in = _ceil_div(s3, lo)
            yf = isqrt(s_hi_in)
            y_hi = yf + 1 if yf * yf < s_hi_in else yf
            if y_lo <= y_hi and hi * y_lo * y_lo <= s3 <= lo * y_hi * y_hi:
                return ((y_lo + y_hi) // 2, (y_hi - y_lo + 1) // 2)
            return None
        if isinstance(tk, dict) and tk.get("kind") == "spectral_filter":
            pn, pd = int(tk["param_num"]), int(tk["param_den"])
            num_m = m0 * (S * S * pd)
            den_m = abs(m0) * abs(m0) * pd + pn * S * S
            t_m = num_m // den_m
            rem_m = abs(num_m - t_m * den_m)
            err_m = _ceil_div(rem_m, den_m)
            min_sq = 0 if (lo <= 0 <= hi) else min(abs(lo) ** 2, abs(hi) ** 2)
            d_min = min_sq * pd + pn * S * S
            max_abs = max(abs(lo), abs(hi))
            l_num = pn * S * S + max_abs * abs(m0) * pd
            err_lip = _ceil_div(r0 * l_num * (S * S * pd), d_min * den_m)
            return (t_m, err_m + err_lip)
        # smooth_clip
        num_m = m0 * S
        den_m = S + abs(m0)
        t_m = num_m // den_m
        rem_m = abs(num_m - t_m * den_m)
        err_m = _ceil_div(rem_m, den_m)
        d_min = 0 if (lo <= 0 <= hi) else min(abs(lo), abs(hi))
        err_lip = _ceil_div(r0 * S * S, (S + d_min) * (S + d_min))
        return (t_m, err_m + err_lip)

    def _check_iv(lo: int, hi: int) -> bool:
        m0 = (lo + hi) // 2
        r0 = (abs(hi - lo) + 1) // 2
        if not (m0 - r0 <= lo and hi <= m0 + r0):
            return False
        envs: list[tuple[int, int, int, int]] = []
        for nd in nodes:
            nk = nd["kind"]
            if nk == "var":
                envs.append((m0, 0, S, max(abs(lo), abs(hi))))
            elif nk == "const":
                ns = nd["num"] * S
                vm = ns // nd["den"]
                rem = abs(ns - vm * nd["den"])
                ve = _ceil_div(rem, nd["den"])
                envs.append((vm, ve, 0, abs(vm) + ve))
            elif nk == "lincomb":
                vm = ve = lip = bnd = 0
                for ti_v, tn_v, td_v in reversed(nd["terms"]):
                    ev = envs[ti_v]
                    pm = tn_v * ev[0]
                    tm = pm // td_v
                    rm = abs(pm - tm * td_v)
                    vm = tm + vm
                    ve = _ceil_div(abs(tn_v) * ev[1] + rm, td_v) + ve
                    lip = _ceil_div(abs(tn_v) * ev[2], td_v) + lip
                    bnd = _ceil_div(abs(tn_v) * ev[3], td_v) + bnd
                lip_b = abs(vm) + ve + _ceil_div(lip * r0, S)
                envs.append((vm, ve, lip, min(bnd, lip_b)))
            else:
                ea, eb = envs[nd["a"]], envs[nd["b"]]
                pm = ea[0] * eb[0]
                vm = pm // S
                rm = abs(pm - vm * S)
                ve = _ceil_div(ea[1] * (abs(eb[0]) + eb[1]) + abs(ea[0]) * eb[1] + rm, S)
                lip = _ceil_div(ea[2] * eb[3] + (abs(ea[0]) + ea[1]) * eb[2], S)
                dir_b = _ceil_div(ea[3] * eb[3], S)
                lip_b = abs(vm) + ve + _ceil_div(lip * r0, S)
                envs.append((vm, ve, lip, min(dir_b, lip_b)))
        for oi, tk in zip(outputs, targets):
            e = envs[oi]
            te = _target_enc(tk, lo, hi, m0, r0)
            if te is None:
                return False
            f_rad = e[1] + _ceil_div(e[2] * r0, S)
            if (f_rad + abs(e[0] - te[0]) + te[1]) * eps_den > eps_num * S:
                return False
        return True

    lo_init = (dom_lo * S) // dom_scale
    hi_init = -((-(dom_hi * S)) // dom_scale)
    stack = [(lo_init, hi_init)]
    accepted = []
    while stack:
        if len(accepted) + len(stack) > max_ivs:
            return False, mul_cost, len(accepted)
        cur_lo, cur_hi = stack.pop()
        if _check_iv(cur_lo, cur_hi):
            accepted.append((cur_lo, cur_hi))
        elif cur_lo >= cur_hi:
            return False, mul_cost, len(accepted)
        else:
            mid = (cur_lo + cur_hi) // 2
            stack.append((mid, cur_hi))
            stack.append((cur_lo, mid))
    return True, mul_cost, len(accepted)


def _naive_monomial_dag(coeffs: dict[int, tuple[int, int]]) -> tuple[list[dict[str, Any]], int]:
    """Naive monomial-power chain: computes x^2, x^3, ..., x^d sequentially (d-1 muls)."""
    max_deg = max(coeffs.keys())
    nodes: list[dict[str, Any]] = [{"kind": "var"}]  # n0 = x
    pow_idx: dict[int, int] = {1: 0}
    for d in range(2, max_deg + 1):
        nodes.append({"kind": "mul", "a": pow_idx[d - 1], "b": 0})
        pow_idx[d] = len(nodes) - 1
    terms = []
    const_node = None
    if 0 in coeffs:
        nodes.append({"kind": "const", "num": coeffs[0][0], "den": coeffs[0][1]})
        const_node = len(nodes) - 1
    for d in sorted(coeffs.keys()):
        num, den = coeffs[d]
        if num == 0:
            continue
        idx = const_node if d == 0 else pow_idx[d]
        assert idx is not None
        terms.append([idx, 1, 1] if d == 0 else [idx, num, den])
    terms.sort(key=lambda t: t[0])
    nodes.append({"kind": "lincomb", "terms": terms})
    return nodes, len(nodes) - 1


def _smart_poly_dag_odd_factored(coeffs: dict[int, tuple[int, int]]) -> tuple[list[dict[str, Any]], int]:
    """Factored even-power basis for odd polynomials: x^2, x^4, ... then x * q(x^2) or direct odd."""
    max_deg = max(coeffs.keys())
    assert 0 not in coeffs
    nodes: list[dict[str, Any]] = [{"kind": "var"}]  # n0 = x
    nodes.append({"kind": "mul", "a": 0, "b": 0})  # n1 = x^2
    even_pow: dict[int, int] = {2: 1}
    d = 4
    while d <= max_deg - 1:
        # Compute x^d from x^(d/2)*x^(d/2) when power of two, else x^(d-2)*x^2
        if d % 4 == 0 and (d // 2) in even_pow:
            nodes.append({"kind": "mul", "a": even_pow[d // 2], "b": even_pow[d // 2]})
        else:
            nodes.append({"kind": "mul", "a": even_pow[d - 2], "b": 1})
        even_pow[d] = len(nodes) - 1
        d += 2
    # Compute q(x^2) = c_1 + c_3 x^2 + c_5 x^4 + ... then multiply ONCE by x!
    q_terms = []
    if 1 in coeffs and coeffs[1][0] != 0:
        nodes.append({"kind": "const", "num": coeffs[1][0], "den": coeffs[1][1]})
        q_terms.append([len(nodes) - 1, 1, 1])
    for deg in sorted(coeffs.keys()):
        if deg == 1:
            continue
        assert deg % 2 == 1
        num, den = coeffs[deg]
        if num == 0:
            continue
        q_terms.append([even_pow[deg - 1], num, den])
    q_terms.sort(key=lambda t: t[0])
    nodes.append({"kind": "lincomb", "terms": q_terms})
    q_idx = len(nodes) - 1
    nodes.append({"kind": "mul", "a": 0, "b": q_idx})
    return nodes, len(nodes) - 1


def _smart_poly_dag_horner(coeffs: dict[int, tuple[int, int]]) -> tuple[list[dict[str, Any]], int]:
    """Square-saving / Horner DAG for general polynomials using x^2 reuse."""
    # For odd polynomials use _smart_poly_dag_odd_factored; for general use even-odd split p(x)=pe(x^2)+x*po(x^2).
    max_deg = max(coeffs.keys())
    if all(d % 2 == 1 for d in coeffs):
        return _smart_poly_dag_odd_factored(coeffs)
    nodes: list[dict[str, Any]] = [{"kind": "var"}]  # 0 = x
    nodes.append({"kind": "mul", "a": 0, "b": 0})  # 1 = x^2
    even_pow: dict[int, int] = {2: 1}
    d = 4
    while d <= max_deg:
        if (d // 2) in even_pow and d % 4 == 0:
            nodes.append({"kind": "mul", "a": even_pow[d // 2], "b": even_pow[d // 2]})
        else:
            nodes.append({"kind": "mul", "a": even_pow[d - 2], "b": 1})
        even_pow[d] = len(nodes) - 1
        d += 2
    evens = {k: v for k, v in coeffs.items() if k % 2 == 0 and v[0] != 0}
    odds = {k: v for k, v in coeffs.items() if k % 2 == 1 and v[0] != 0}
    out_terms = []
    if evens:
        if 0 in evens:
            nodes.append({"kind": "const", "num": evens[0][0], "den": evens[0][1]})
            out_terms.append([len(nodes) - 1, 1, 1])
        for k in sorted(evens):
            if k == 0:
                continue
            out_terms.append([even_pow[k], evens[k][0], evens[k][1]])
    if odds:
        po_terms = []
        if 1 in odds:
            nodes.append({"kind": "const", "num": odds[1][0], "den": odds[1][1]})
            po_terms.append([len(nodes) - 1, 1, 1])
        for k in sorted(odds):
            if k == 1:
                continue
            po_terms.append([even_pow[k - 1], odds[k][0], odds[k][1]])
        po_terms.sort(key=lambda t: t[0])
        nodes.append({"kind": "lincomb", "terms": po_terms})
        po_idx = len(nodes) - 1
        nodes.append({"kind": "mul", "a": 0, "b": po_idx})
        out_terms.append([len(nodes) - 1, 1, 1])
    out_terms.sort(key=lambda t: t[0])
    nodes.append({"kind": "lincomb", "terms": out_terms})
    return nodes, len(nodes) - 1


def _fit_poly_coeffs(target_fn, lo: float, hi: float, degree: int, *, odd_only: bool = False, denom: int = 1000) -> dict[int, tuple[int, int]]:
    """Least-squares Chebyshev-node polynomial fit rounded to exact rationals with fixed denom."""
    import math

    powers = list(range(1, degree + 1, 2)) if odd_only else list(range(0, degree + 1))
    m = max(48, len(powers) * 8)
    xs = [0.5 * (lo + hi) + 0.5 * (hi - lo) * math.cos(math.pi * (2 * i + 1) / (2 * m)) for i in range(m)]
    ys = [target_fn(x) for x in xs]
    k = len(powers)
    # Normal equations A^T A c = A^T y (small k <= 10, Gaussian elimination with partial pivot)
    mat = [[sum((x ** powers[r]) * (x ** powers[c]) for x in xs) for c in range(k)] +
           [sum((x ** powers[r]) * y for x, y in zip(xs, ys))] for r in range(k)]
    for col in range(k):
        piv = max(range(col, k), key=lambda r: abs(mat[r][col]))
        mat[col], mat[piv] = mat[piv], mat[col]
        dv = mat[col][col]
        for j in range(col, k + 1):
            mat[col][j] /= dv
        for r in range(k):
            if r == col:
                continue
            f = mat[r][col]
            for j in range(col, k + 1):
                mat[r][j] -= f * mat[col][j]
    out: dict[int, tuple[int, int]] = {}
    for p, row in zip(powers, mat):
        fr = Fraction(round(row[k] * denom), denom)
        if fr != 0:
            out[p] = (fr.numerator, fr.denominator)
    return out


def _compose_ns_dag(rounds: int, *, naive_expand: bool) -> tuple[list[dict[str, Any]], int]:
    """Compose Newton-Schulz odd cubic s(x) = 3/2 x - 1/2 x^3."""
    if not naive_expand:
        nodes: list[dict[str, Any]] = [{"kind": "var"}]
        cur = 0
        for _ in range(rounds):
            sq = len(nodes)
            nodes.append({"kind": "mul", "a": cur, "b": cur})
            cb = len(nodes)
            nodes.append({"kind": "mul", "a": sq, "b": cur})
            nxt = len(nodes)
            nodes.append({"kind": "lincomb", "terms": [[cur, 3, 2], [cb, -1, 2]]})
            cur = nxt
        return nodes, cur
    # Naive expanded polynomial computed via monomial power chain (3^rounds - 1 muls!)
    poly = {1: Fraction(1)}
    for _ in range(rounds):
        # p3 = p * p * p
        p2: dict[int, Fraction] = {}
        for a, ca in poly.items():
            for b, cb in poly.items():
                p2[a + b] = p2.get(a + b, Fraction(0)) + ca * cb
        p3: dict[int, Fraction] = {}
        for a, ca in p2.items():
            for b, cb in poly.items():
                p3[a + b] = p3.get(a + b, Fraction(0)) + ca * cb
        nxt_p: dict[int, Fraction] = {}
        for k, v in poly.items():
            nxt_p[k] = nxt_p.get(k, Fraction(0)) + Fraction(3, 2) * v
        for k, v in p3.items():
            nxt_p[k] = nxt_p.get(k, Fraction(0)) - Fraction(1, 2) * v
        poly = {k: v for k, v in nxt_p.items() if v != 0}
    coeffs = {k: (v.numerator, v.denominator) for k, v in poly.items() if abs(v.numerator) <= 10**11 and v.denominator <= 10**11}
    return _naive_monomial_dag(coeffs)


def _polydag_family(
    rid: str,
    title_tag: str,
    target_kind_fn,
    case_specs: list[tuple[str, str, str, int, int, int, int, int, Any, list[dict[str, Any]], int, list[dict[str, Any]], int]],
    scope_note: str,
) -> dict[str, Any]:
    cases = []
    for cid, diff, prov, dscale, dlo, dhi, en, ed, tgt, b_nodes, b_out, r_nodes, r_out in case_specs:
        spec = {
            "domain_scale": dscale,
            "domain_lo": dlo,
            "domain_hi": dhi,
            "eps_num": en,
            "eps_den": ed,
            "targets": [tgt],
            "max_nodes": 48,
            "max_muls": 32,
            "max_terms": 24,
            "max_coeff_abs": 10**11,
            "max_denom": 10**11,
            "work_scale": 10000,
            "max_intervals": 256,
        }
        bok, bcost, bivs = _polydag_verify_intervals(spec, b_nodes, [b_out])
        rok, rcost, rivs = _polydag_verify_intervals(spec, r_nodes, [r_out])
        assert bok, f"{cid}: baseline failed PolyDAGApprox (ivs={bivs}, cost={bcost})"
        assert rok, f"{cid}: reference failed PolyDAGApprox (ivs={rivs}, cost={rcost})"
        assert bcost > rcost >= 2, f"{cid}: require baseline({bcost}) > ref({rcost}) >= 2"
        inv_nodes = [{"kind": "var"}, {"kind": "const", "num": 0, "den": 1}]
        cases.append({
            "case_id": cid,
            "baseline_cost": bcost,
            "reference_cost": rcost,
            "trivial_lower_bound": 1,
            "spec_data": spec,
            "baseline_sbean": _render_polydag_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_base", b_nodes, [b_out], parent="none"),
            "reference_sbean": _render_polydag_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_ref", r_nodes, [r_out], parent="baseline"),
            "invalid_sbean": _render_polydag_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_bad", inv_nodes, [1], parent="none"),
            **_case_meta(diff, prov),
        })
    return {
        "race_id": rid,
        "source": "ml_frontier",
        "domain": "ml",
        "workstream": "D",
        "checker_family": "PolyDAGApprox",
        "lean_module": "RaceToZero.Families.PolyDAGApprox",
        "lean_theorem": "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
        "alg_block": "poly_dag_approx",
        "alg_submode": title_tag,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": scope_note,
        "scope_disclaimer": (
            "Exact rational interval-enclosure polynomial DAG verification only; scalar "
            "multiplications are proxy units, not IEEE-754 rounding proofs or GPU kernel speedups."
        ),
        "equivalence_audit_note": (
            "Distinct target function and spectral domain contract under PolyDAGApprox "
            "(general acyclic DAGs beyond sequential odd degree<=9 CertifiedPolyApprox)."
        ),
        "work_unit": "Scalar DAG multiplications (mul nodes)",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _build_ml063() -> dict[str, Any]:
    # sign_one via iterated Newton-Schulz DAG (2 rounds = 4 muls vs expanded deg-9 chain = 8 muls;
    # plus factored odd polynomials on tighter spectral bands!)
    b1, bo1 = _compose_ns_dag(2, naive_expand=True)
    r1, ro1 = _compose_ns_dag(2, naive_expand=False)
    c2 = _fit_poly_coeffs(lambda x: 1.0, 0.45, 1.0, 7, odd_only=True, denom=1000)
    b2, bo2 = _naive_monomial_dag(c2)
    r2, ro2 = _smart_poly_dag_odd_factored(c2)
    c3 = _fit_poly_coeffs(lambda x: 1.0, 0.42, 1.0, 7, odd_only=True, denom=2000)
    b3, bo3 = _naive_monomial_dag(c3)
    r3, ro3 = _smart_poly_dag_odd_factored(c3)
    return _polydag_family(
        "ML063", "sign_one", None,
        [
            ("ML063-1", "ADVANCED", "project_reference", 100, 55, 100, 15, 100, "sign_one", b1, bo1, r1, ro1),
            ("ML063-2", "EXPERT", "project_reference", 100, 45, 100, 15, 100, "sign_one", b2, bo2, r2, ro2),
            ("ML063-3", "FRONTIER", "project_reference", 100, 42, 100, 18, 100, "sign_one", b3, bo3, r3, ro3),
        ],
        "Unrestricted acyclic rational-coefficient polynomial DAGs approximating sign(x)=1 on "
        "[0.55,1], [0.45,1], and [0.42,1] with certified Taylor/Lipschitz interval enclosures. "
        "Removes the sequential degree<=9 cap of ML061/ML062 v1 (allowing Paterson-Stockmeyer, "
        "composed, and factored DAGs). Does not prove IEEE-754 rounding or GPU latency.",
    )


def _build_ml064() -> dict[str, Any]:
    import math
    # inv_sqrt(x) = 1/sqrt(x) on positive intervals [lo, hi] subset (0, 1]
    c1 = _fit_poly_coeffs(lambda x: 1.0 / math.sqrt(x), 0.60, 1.0, 4, odd_only=False, denom=2000)
    c2 = _fit_poly_coeffs(lambda x: 1.0 / math.sqrt(x), 0.55, 1.0, 5, odd_only=False, denom=2000)
    c3 = _fit_poly_coeffs(lambda x: 1.0 / math.sqrt(x), 0.50, 1.0, 5, odd_only=False, denom=2000)
    # Use degree-5 polynomial for c1 too? Check: for deg=4 naive=3, ref=3; keep deg=5 on [0.60,1.0] (4->3)!
    c1 = _fit_poly_coeffs(lambda x: 1.0 / math.sqrt(x), 0.60, 1.0, 5, odd_only=False, denom=2000)
    b1, bo1 = _naive_monomial_dag(c1); r1, ro1 = _smart_poly_dag_horner(c1)
    b2, bo2 = _naive_monomial_dag(c2); r2, ro2 = _smart_poly_dag_horner(c2)
    b3, bo3 = _naive_monomial_dag(c3); r3, ro3 = _smart_poly_dag_horner(c3)
    return _polydag_family(
        "ML064", "inv_sqrt", None,
        [
            ("ML064-1", "ADVANCED", "project_reference", 100, 60, 100, 12, 100, "inv_sqrt", b1, bo1, r1, ro1),
            ("ML064-2", "EXPERT", "project_reference", 100, 55, 100, 18, 100, "inv_sqrt", b2, bo2, r2, ro2),
            ("ML064-3", "FRONTIER", "project_reference", 100, 50, 100, 22, 100, "inv_sqrt", b3, bo3, r3, ro3),
        ],
        "Unrestricted rational-coefficient polynomial DAGs approximating x^(-1/2) on positive "
        "spectral intervals [0.60,1], [0.55,1], and [0.50,1] for Shampoo-style matrix preconditioning. "
        "Scalar mul count only; does not prove matrix eigenspace drift or GPU latency.",
    )


def _build_ml013() -> dict[str, Any]:
    # spectral_filter(x; lam) = x / (x^2 + lam) (odd rational shrinkage filter!)
    c1 = _fit_poly_coeffs(lambda x: x / (x * x + 1.0), 0.0, 1.0, 5, odd_only=True, denom=1000)
    c2 = _fit_poly_coeffs(lambda x: x / (x * x + 0.5), 0.0, 1.0, 7, odd_only=True, denom=2000)
    c3 = _fit_poly_coeffs(lambda x: x / (x * x + 0.35), 0.0, 1.0, 7, odd_only=True, denom=2000)
    b1, bo1 = _naive_monomial_dag(c1); r1, ro1 = _smart_poly_dag_odd_factored(c1)
    b2, bo2 = _naive_monomial_dag(c2); r2, ro2 = _smart_poly_dag_odd_factored(c2)
    b3, bo3 = _naive_monomial_dag(c3); r3, ro3 = _smart_poly_dag_odd_factored(c3)
    return _polydag_family(
        "ML013", "spectral_filter", None,
        [
            ("ML013-1", "INTERMEDIATE", "project_reference", 100, 0, 100, 8, 100, {"kind": "spectral_filter", "param_num": 1, "param_den": 1}, b1, bo1, r1, ro1),
            ("ML013-2", "ADVANCED", "project_reference", 100, 0, 100, 8, 100, {"kind": "spectral_filter", "param_num": 1, "param_den": 2}, b2, bo2, r2, ro2),
            ("ML013-3", "EXPERT", "project_reference", 100, 0, 100, 12, 100, {"kind": "spectral_filter", "param_num": 7, "param_den": 20}, b3, bo3, r3, ro3),
        ],
        "Unrestricted rational-coefficient polynomial DAGs approximating odd ridge-shrinkage "
        "spectral filters x/(x^2+lam) on [0,1] for lam in {1, 1/2, 7/20} under certified interval "
        "error bounds. Scalar mul count only; does not prove SVD truncation or GPU latency.",
    )


def _build_ml029() -> dict[str, Any]:
    # smooth_clip(x) = x / (1 + |x|) on [0, hi] and symmetric intervals
    c1 = _fit_poly_coeffs(lambda x: x / (1.0 + abs(x)), 0.0, 1.0, 5, odd_only=False, denom=1000)
    c2 = _fit_poly_coeffs(lambda x: x / (1.0 + abs(x)), -0.8, 0.8, 5, odd_only=True, denom=1000)
    c3 = _fit_poly_coeffs(lambda x: x / (1.0 + abs(x)), -1.0, 1.0, 7, odd_only=True, denom=2000)
    b1, bo1 = _naive_monomial_dag(c1); r1, ro1 = _smart_poly_dag_horner(c1)
    b2, bo2 = _naive_monomial_dag(c2); r2, ro2 = _smart_poly_dag_odd_factored(c2)
    b3, bo3 = _naive_monomial_dag(c3); r3, ro3 = _smart_poly_dag_odd_factored(c3)
    return _polydag_family(
        "ML029", "smooth_clip", None,
        [
            ("ML029-1", "INTERMEDIATE", "project_reference", 100, 0, 100, 8, 100, "smooth_clip", b1, bo1, r1, ro1),
            ("ML029-2", "ADVANCED", "project_reference", 100, -80, 80, 10, 100, "smooth_clip", b2, bo2, r2, ro2),
            ("ML029-3", "EXPERT", "project_reference", 100, -100, 100, 12, 100, "smooth_clip", b3, bo3, r3, ro3),
        ],
        "Unrestricted rational-coefficient polynomial DAGs approximating smooth dynamic-range "
        "compression x/(1+|x|) on [0,1], [-0.8,0.8], and [-1,1] for KV-cache compression/gating "
        "approximations. Scalar mul count only; does not prove full attention perplexity or GPU latency.",
    )


# ---------------------------------------------------------------------------
# 2. CoupledHierarchySchedule helpers & builders (6 families / 18 cases)
# ---------------------------------------------------------------------------

def _sim_hier(spec: dict[str, Any], instrs: list[tuple[str, int]]) -> tuple[bool, int, str | None]:
    nodes = spec["nodes"]
    n = spec["num_nodes"]
    reg_cap = spec["reg_capacity"]
    sram_cap = spec["sram_capacity"]
    allow_rec = spec["allow_recompute"]
    if not (1 <= len(instrs) <= spec["max_instrs"]):
        return False, 0, f"len {len(instrs)} out of [1, {spec['max_instrs']}]"
    in_hbm = {nd["id"] for nd in nodes if nd["is_input"]}
    in_sram: set[int] = set()
    in_reg: set[int] = set()
    computed: set[int] = set()
    stored_outs: set[int] = set()
    hbm_b = sram_b = remat = 0

    def _sz(s: set[int]) -> int:
        return sum(nodes[i]["size"] for i in s)

    for op, i in instrs:
        if i < 0 or i >= n:
            return False, 0, "oob"
        nd = nodes[i]
        if op == "hbm_load":
            if i not in in_hbm or i in in_sram or _sz(in_sram) + nd["size"] > sram_cap:
                return False, 0, f"hbm_load {i}"
            in_sram.add(i); hbm_b += nd["size"]
        elif op == "hbm_store":
            if i not in in_sram:
                return False, 0, f"hbm_store {i}"
            in_hbm.add(i); stored_outs.add(i); hbm_b += nd["size"]
        elif op == "sram_load":
            if i not in in_sram or i in in_reg or _sz(in_reg) + nd["size"] > reg_cap:
                return False, 0, f"sram_load {i}"
            in_reg.add(i); sram_b += nd["size"]
        elif op == "sram_store":
            if i not in in_reg or i in in_sram or _sz(in_sram) + nd["size"] > sram_cap:
                return False, 0, f"sram_store {i}"
            in_sram.add(i); sram_b += nd["size"]
        elif op == "compute":
            if nd["is_input"] or i in computed or i in in_reg or _sz(in_reg) + nd["size"] > reg_cap or any(d not in in_reg for d in nd["deps"]):
                return False, 0, f"compute {i}"
            in_reg.add(i); computed.add(i)
        elif op == "recompute":
            if not allow_rec or nd["is_input"] or i not in computed or i in in_reg or _sz(in_reg) + nd["size"] > reg_cap or any(d not in in_reg for d in nd["deps"]):
                return False, 0, f"recompute {i}"
            in_reg.add(i); remat += nd["recompute_cost"]
        elif op == "free_reg":
            if i not in in_reg:
                return False, 0, f"free_reg {i}"
            in_reg.remove(i)
        elif op == "free_sram":
            if i not in in_sram:
                return False, 0, f"free_sram {i}"
            in_sram.remove(i)
    missing = [nd["id"] for nd in nodes if nd["is_output"] and nd["id"] not in stored_outs]
    if missing:
        return False, 0, f"missing outputs {missing}"
    cost = spec["w_hbm"] * hbm_b + spec["w_sram"] * sram_b + spec["w_remat"] * remat
    return True, cost, None


def _hier_mandatory_hbm_lb(spec: dict[str, Any]) -> int:
    nodes = spec["nodes"]
    req = {nd["id"] for nd in nodes if nd["is_output"]}
    changed = True
    while changed:
        changed = False
        for nd in nodes:
            if nd["id"] in req and not nd["is_input"]:
                for d in nd["deps"]:
                    if d not in req:
                        req.add(d); changed = True
    req_in = sum(nd["size"] for nd in nodes if nd["is_input"] and nd["id"] in req)
    outs = sum(nd["size"] for nd in nodes if nd["is_output"])
    return spec["w_hbm"] * (req_in + outs)


def _hier_naive_spill(spec: dict[str, Any]) -> list[tuple[str, int]]:
    """Naive scheduler: for each non-input node, reload deps from HBM, compute, spill to HBM, clear SRAM+reg."""
    nodes = spec["nodes"]
    instrs: list[tuple[str, int]] = []
    for nd in nodes:
        if nd["is_input"]:
            continue
        for d in nd["deps"]:
            instrs.append(("hbm_load", d))
            instrs.append(("sram_load", d))
        instrs.append(("compute", nd["id"]))
        instrs.append(("sram_store", nd["id"]))
        instrs.append(("hbm_store", nd["id"]))
        for d in nd["deps"]:
            instrs.append(("free_reg", d))
            instrs.append(("free_sram", d))
        instrs.append(("free_reg", nd["id"]))
        instrs.append(("free_sram", nd["id"]))
    return instrs


def _hier_smart_reuse(spec: dict[str, Any]) -> list[tuple[str, int]]:
    """Smart SRAM/register-resident scheduler: keeps live values in Reg, spills oldest to SRAM (not HBM!), only HBM-stores outputs."""
    nodes = spec["nodes"]
    reg_cap = spec["reg_capacity"]
    sram_cap = spec["sram_capacity"]
    # Precompute last consumer index in topo order
    last_use = {nd["id"]: -1 for nd in nodes}
    for pos, nd in enumerate(nodes):
        for d in nd["deps"]:
            last_use[d] = max(last_use[d], pos)
        if nd["is_output"]:
            last_use[nd["id"]] = len(nodes)

    in_hbm = {nd["id"] for nd in nodes if nd["is_input"]}
    in_sram: set[int] = set()
    in_reg: set[int] = set()
    instrs: list[tuple[str, int]] = []

    def _sz(s: set[int]) -> int:
        return sum(nodes[i]["size"] for i in s)

    def _ensure_sram_room(need: int, pinned: set[int], cur_pos: int) -> None:
        while _sz(in_sram) + need > sram_cap:
            cands = [x for x in in_sram if x not in pinned]
            # First drop anything dead
            dead = [x for x in cands if last_use[x] < cur_pos and not nodes[x]["is_output"]]
            if dead:
                v = dead[0]
                in_sram.remove(v); instrs.append(("free_sram", v)); continue
            # Otherwise spill farthest-future-use value to HBM if not already there
            v = max(cands, key=lambda x: last_use[x])
            if v not in in_hbm:
                in_hbm.add(v); instrs.append(("hbm_store", v))
            in_sram.remove(v); instrs.append(("free_sram", v))

    def _ensure_reg_room(need: int, pinned: set[int], cur_pos: int) -> None:
        while _sz(in_reg) + need > reg_cap:
            cands = [x for x in in_reg if x not in pinned]
            dead = [x for x in cands if last_use[x] < cur_pos and not nodes[x]["is_output"]]
            if dead:
                v = dead[0]
                in_reg.remove(v); instrs.append(("free_reg", v)); continue
            # Evict farthest-future-use value; keep in SRAM if not already in SRAM/HBM
            v = max(cands, key=lambda x: last_use[x])
            if v not in in_sram and v not in in_hbm:
                _ensure_sram_room(nodes[v]["size"], pinned, cur_pos)
                in_sram.add(v); instrs.append(("sram_store", v))
            elif nodes[v]["is_output"] and v not in in_sram:
                _ensure_sram_room(nodes[v]["size"], pinned, cur_pos)
                in_sram.add(v); instrs.append(("sram_store", v))
            in_reg.remove(v); instrs.append(("free_reg", v))

    for pos, nd in enumerate(nodes):
        if nd["is_input"]:
            continue
        pinned = set(nd["deps"]) | {nd["id"]}
        for d in nd["deps"]:
            if d in in_reg:
                continue
            if d not in in_sram:
                assert d in in_hbm, f"dep {d} missing from HBM"
                _ensure_sram_room(nodes[d]["size"], pinned, pos)
                in_sram.add(d); instrs.append(("hbm_load", d))
            _ensure_reg_room(nodes[d]["size"], pinned, pos)
            in_reg.add(d); instrs.append(("sram_load", d))
        _ensure_reg_room(nd["size"], pinned, pos)
        in_reg.add(nd["id"]); instrs.append(("compute", nd["id"]))
        if nd["is_output"]:
            if nd["id"] not in in_sram:
                _ensure_sram_room(nd["size"], {nd["id"]}, pos)
                in_sram.add(nd["id"]); instrs.append(("sram_store", nd["id"]))
            instrs.append(("hbm_store", nd["id"])); in_hbm.add(nd["id"])
        # Eagerly drop dead values from reg/sram
        for x in sorted(list(in_reg)):
            if last_use[x] <= pos and not nodes[x]["is_output"]:
                in_reg.remove(x); instrs.append(("free_reg", x))
        for x in sorted(list(in_sram)):
            if last_use[x] <= pos and not nodes[x]["is_output"]:
                in_sram.remove(x); instrs.append(("free_sram", x))
    return instrs


def _render_hier_sbean(race_id: str, case_id: str, mod_name: str, spec: dict[str, Any], instrs: list[tuple[str, int]], *, parent: str = "baseline") -> str:
    lines = _fmt_hdr(race_id, case_id, parent=parent)
    rec = "true" if spec["allow_recompute"] else "false"
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  hier_schedule main(reg_capacity: {spec['reg_capacity']}, sram_capacity: {spec['sram_capacity']}, allow_recompute: {rec}) {{")
    for op, iid in instrs:
        lines.append(f"    {op}({iid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_hier_case_spec(
    nodes: list[dict[str, Any]],
    reg_cap: int,
    sram_cap: int,
    *,
    w_hbm: int = 10,
    w_sram: int = 3,
    w_remat: int = 4,
    allow_recompute: bool = True,
    max_instrs: int = 256,
) -> dict[str, Any]:
    return {
        "num_nodes": len(nodes),
        "reg_capacity": reg_cap,
        "sram_capacity": sram_cap,
        "allow_recompute": allow_recompute,
        "max_instrs": max_instrs,
        "w_hbm": w_hbm,
        "w_sram": w_sram,
        "w_remat": w_remat,
        "nodes": nodes,
    }


def _hn(nid: int, deps: list[int], size: int, recomp: int = 2, *, inp: bool = False, out: bool = False) -> dict[str, Any]:
    return {"id": nid, "deps": deps, "size": size, "recompute_cost": 0 if inp else recomp, "is_input": inp, "is_output": out}


def _hier_family(rid: str, submode: str, raw_cases: list[tuple[str, str, str, dict[str, Any]]], scope_note: str) -> dict[str, Any]:
    cases = []
    for cid, diff, prov, spec in raw_cases:
        b_ins = _hier_naive_spill(spec)
        r_ins = _hier_smart_reuse(spec)
        bok, bcost, berr = _sim_hier(spec, b_ins)
        rok, rcost, rerr = _sim_hier(spec, r_ins)
        lb = _hier_mandatory_hbm_lb(spec)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert bcost > rcost > lb, f"{cid} failed strict gap: base={bcost}, ref={rcost}, lb={lb}"
        bad_ins = [("hbm_load", 0)]
        cases.append({
            "case_id": cid,
            "baseline_cost": bcost,
            "reference_cost": rcost,
            "trivial_lower_bound": lb,
            "spec_data": spec,
            "baseline_sbean": _render_hier_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_base", spec, b_ins, parent="none"),
            "reference_sbean": _render_hier_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_ref", spec, r_ins, parent="baseline"),
            "invalid_sbean": _render_hier_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_bad", spec, bad_ins, parent="none"),
            **_case_meta(diff, prov),
        })
    return {
        "race_id": rid,
        "source": "ml_frontier",
        "domain": "ml",
        "workstream": "D",
        "checker_family": "CoupledHierarchySchedule",
        "lean_module": "RaceToZero.Families.CoupledHierarchySchedule",
        "lean_theorem": "RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound",
        "alg_block": "hier_schedule",
        "alg_submode": submode,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": (
            "Discrete 3-tier HBM/SRAM/register abstract-machine scheduling metric only; "
            "does not prove floating-point kernel semantics or measured GPU wall-clock latency."
        ),
        "equivalence_audit_note": (
            "Coupled 3-tier capacity model strictly extending 2-tier FusionRematDAG with "
            "register spills, SRAM staging, and distinct w_hbm/w_sram/w_remat weights."
        ),
        "work_unit": "Weighted 3-tier HBM/SRAM/remat cost",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _gen_layered_hier_dag(n_in: int, n_mid: int, n_out: int, seed: int, size_pool: tuple[int, ...]) -> list[dict[str, Any]]:
    import random
    rng = random.Random(seed)
    nodes = [_hn(i, [], rng.choice(size_pool), inp=True) for i in range(n_in)]
    cur = n_in
    mid_ids = []
    for m in range(n_mid):
        d1 = rng.randrange(0, n_in if m < 2 else cur)
        d2 = rng.randrange(0, n_in if m < 2 else cur)
        deps = sorted({d1, d2})
        if len(deps) == 1 and cur > 1:
            deps = sorted({deps[0], (deps[0] + 1) % cur})
        nodes.append(_hn(cur, deps, rng.choice(size_pool), recomp=rng.randint(2, 6)))
        mid_ids.append(cur)
        cur += 1
    for o in range(n_out):
        # Outputs consume both mid and earlier inputs to create long live ranges!
        deps = sorted({mid_ids[o % len(mid_ids)], mid_ids[(o + 1) % len(mid_ids)], rng.randrange(0, n_in)})
        nodes.append(_hn(cur, deps, rng.choice(size_pool), recomp=rng.randint(3, 7), out=True))
        cur += 1
    return nodes


def _build_hier_family_param(rid: str, submode: str, configs: list[tuple[int, int, int, int, int, int, int, int, str]], scope_note: str) -> dict[str, Any]:
    raw = []
    for idx, (n_in, n_mid, n_out, seed, reg_c, sram_c, w_hbm, w_sram, diff) in enumerate(configs, 1):
        nodes = _gen_layered_hier_dag(n_in, n_mid, n_out, seed, (2, 3))
        min_reg = max(nd["size"] + sum(nodes[d]["size"] for d in nd["deps"]) for nd in nodes)
        eff_reg = max(reg_c, min_reg)
        eff_sram = max(sram_c, eff_reg + 4)
        spec = _make_hier_case_spec(nodes, eff_reg, eff_sram, w_hbm=w_hbm, w_sram=w_sram, w_remat=4, max_instrs=256)
        raw.append((f"{rid}-{idx}", diff, "project_reference", spec))
    return _hier_family(rid, submode, raw, scope_note)


def _build_ml083() -> dict[str, Any]:
    return _build_hier_family_param(
        "ML083", "grouped_expert_gemm",
        [
            (3, 4, 2, 8301, 10, 16, 12, 3, "INTERMEDIATE"),
            (4, 5, 2, 8302, 10, 18, 12, 3, "ADVANCED"),
            (4, 6, 3, 8303, 12, 20, 14, 3, "EXPERT"),
        ],
        "Discrete 3-tier HBM/SRAM/register scheduling DAG modeling grouped MoE expert GEMM tile staging "
        "and accumulator reuse across tight register/SRAM budgets. Cost is weighted HBM+SRAM+remat units.",
    )


def _build_ml089() -> dict[str, Any]:
    return _build_hier_family_param(
        "ML089", "autoregressive_decode",
        [
            (3, 5, 2, 8901, 10, 16, 10, 2, "INTERMEDIATE"),
            (4, 5, 3, 8902, 11, 18, 12, 2, "ADVANCED"),
            (4, 7, 3, 8903, 12, 20, 12, 3, "EXPERT"),
        ],
        "Discrete 3-tier HBM/SRAM/register scheduling DAG modeling autoregressive transformer decode "
        "step staging (KV projections, norms, MLP intermediates) under tight capacity limits.",
    )


def _build_ml090() -> dict[str, Any]:
    return _build_hier_family_param(
        "ML090", "speculative_verify",
        [
            (3, 4, 3, 9001, 10, 16, 11, 3, "INTERMEDIATE"),
            (3, 6, 3, 9002, 11, 18, 12, 3, "ADVANCED"),
            (4, 6, 4, 9003, 12, 22, 14, 3, "EXPERT"),
        ],
        "Discrete 3-tier HBM/SRAM/register scheduling DAG modeling shared-prefix speculative decoding "
        "verification trees where branch intermediates compete for SRAM/register residency.",
    )


def _build_ml091() -> dict[str, Any]:
    return _build_hier_family_param(
        "ML091", "multi_token_decode",
        [
            (3, 5, 2, 9101, 10, 16, 10, 3, "INTERMEDIATE"),
            (4, 6, 2, 9102, 11, 18, 12, 2, "ADVANCED"),
            (5, 6, 3, 9103, 12, 20, 12, 3, "FRONTIER"),
        ],
        "Discrete 3-tier HBM/SRAM/register scheduling DAG modeling multi-token parallel prediction heads "
        "sharing a backbone hidden state across constrained register/SRAM tiers.",
    )


def _build_ml096() -> dict[str, Any]:
    return _build_hier_family_param(
        "ML096", "vocab_logit_stage",
        [
            (3, 4, 2, 9601, 10, 16, 15, 2, "INTERMEDIATE"),
            (4, 5, 2, 9602, 10, 18, 16, 2, "ADVANCED"),
            (4, 6, 3, 9603, 12, 20, 16, 3, "EXPERT"),
        ],
        "Discrete 3-tier HBM/SRAM/register scheduling DAG modeling chunked vocabulary projection and "
        "logit reduction staging under high HBM-to-SRAM bandwidth asymmetry.",
    )


def _build_ml099() -> dict[str, Any]:
    return _build_hier_family_param(
        "ML099", "sparse_conditional_dag",
        [
            (4, 4, 2, 9901, 10, 16, 12, 3, "INTERMEDIATE"),
            (4, 6, 2, 9902, 11, 18, 12, 3, "ADVANCED"),
            (5, 6, 3, 9903, 12, 20, 15, 3, "FRONTIER"),
        ],
        "Discrete 3-tier HBM/SRAM/register scheduling DAG modeling conditional sparse subgraphs with "
        "asymmetric fan-in and selective recomputation costs.",
    )


# ---------------------------------------------------------------------------
# 3. JointCommComputeSchedule helpers & builders (4 families / 12 cases)
# ---------------------------------------------------------------------------

def _sim_cc(spec: dict[str, Any], events: list[dict[str, Any]]) -> tuple[bool, int, str | None]:
    nr, nc, nt = spec["num_ranks"], spec["num_chunks"], spec["num_tasks"]
    port_limit, cslots = spec["port_limit"], spec["compute_slots"]
    csizes = spec.get("chunk_sizes", [])
    edge_map = {(u, v): (lat, bw) for u, v, lat, bw in spec["edges"]}
    tasks = spec["tasks"]
    init_c = {(r, c) for r, c in spec["init_chunks"]}

    def _csize(c: int) -> int:
        return csizes[c] if c < len(csizes) else 1

    def _c_avail(r: int, c: int, t: int) -> bool:
        if (r, c) in init_c:
            return True
        for ev in events:
            if ev["start_slot"] + ev["dur"] > t:
                continue
            if ev["kind"] == "send" and ev["dst"] == r and ev["chunk"] == c:
                return True
            if ev["kind"] == "exec" and ev["rank"] == r and c in tasks[ev["task_id"]]["out_chunks"]:
                return True
        return False

    def _t_avail(tid: int, t: int) -> bool:
        return any(ev["kind"] == "exec" and ev["task_id"] == tid and ev["start_slot"] + ev["dur"] <= t for ev in events)

    exec_tids = [ev["task_id"] for ev in events if ev["kind"] == "exec"]
    if len(events) > spec["max_events"] or len(exec_tids) != len(set(exec_tids)):
        return False, 0, "event count or dup task"
    makespan = max((ev["start_slot"] + ev["dur"] for ev in events), default=0)
    if makespan > spec["max_makespan"]:
        return False, 0, "exceeded max_makespan"
    for ev in events:
        if ev["kind"] == "send":
            lat, bw = edge_map[(ev["src"], ev["dst"])]
            min_d = max(1, lat + bw * _csize(ev["chunk"]))
            if ev["dur"] < min_d or not _c_avail(ev["src"], ev["chunk"], ev["start_slot"]):
                return False, 0, f"bad send {ev}"
        else:
            tk = tasks[ev["task_id"]]
            if tk["rank"] != ev["rank"] or ev["dur"] < tk["min_dur"]:
                return False, 0, f"bad exec {ev}"
            if any(not _c_avail(ev["rank"], c, ev["start_slot"]) for c in tk["deps_chunks"]):
                return False, 0, f"missing dep chunk {ev}"
            if any(not _t_avail(dt, ev["start_slot"]) for dt in tk["deps_tasks"]):
                return False, 0, f"missing dep task {ev}"
    for ev in events:
        t = ev["start_slot"]
        for r in range(nr):
            sp = sum(1 for e2 in events if e2["kind"] == "send" and e2["src"] == r and e2["start_slot"] <= t < e2["start_slot"] + e2["dur"])
            rp = sum(1 for e2 in events if e2["kind"] == "send" and e2["dst"] == r and e2["start_slot"] <= t < e2["start_slot"] + e2["dur"])
            cp = sum(tasks[e2["task_id"]]["compute_slots"] for e2 in events if e2["kind"] == "exec" and e2["rank"] == r and e2["start_slot"] <= t < e2["start_slot"] + e2["dur"])
            if sp > port_limit or rp > port_limit or cp > cslots:
                return False, 0, f"capacity {r}@{t}"
    for r, c in spec["target_chunks"]:
        if not _c_avail(r, c, makespan):
            return False, 0, f"missing target chunk {(r, c)}"
    for tid in spec["target_tasks"]:
        if not _t_avail(tid, makespan):
            return False, 0, f"missing target task {tid}"
    return True, makespan, None


def _cc_schedule_plan(spec: dict[str, Any], raw_steps: list[tuple[str, ...]], *, overlapped: bool) -> list[dict[str, Any]]:
    """Convert ordered dependency-valid steps into either strict serial or greedy-overlapped events."""
    csizes = spec.get("chunk_sizes", [])
    edge_map = {(u, v): (lat, bw) for u, v, lat, bw in spec["edges"]}
    tasks = spec["tasks"]
    nr = spec["num_ranks"]
    port_lim = spec["port_limit"]
    cslots = spec["compute_slots"]

    events: list[dict[str, Any]] = []
    init_c = {(r, c) for r, c in spec["init_chunks"]}
    chunk_ready: dict[tuple[int, int], int] = {p: 0 for p in init_c}
    task_ready: dict[int, int] = {}
    serial_cursor = 0

    def _csize(c: int) -> int:
        return csizes[c] if c < len(csizes) else 1

    def _port_ok(r: int, is_send: bool, t0: int, dur: int) -> bool:
        for t in range(t0, t0 + dur):
            cnt = sum(
                1 for e in events
                if e["kind"] == "send"
                and (e["src"] if is_send else e["dst"]) == r
                and e["start_slot"] <= t < e["start_slot"] + e["dur"]
            )
            if cnt >= port_lim:
                return False
        return True

    def _comp_ok(r: int, need: int, t0: int, dur: int) -> bool:
        for t in range(t0, t0 + dur):
            cnt = sum(
                tasks[e["task_id"]]["compute_slots"] for e in events
                if e["kind"] == "exec" and e["rank"] == r
                and e["start_slot"] <= t < e["start_slot"] + e["dur"]
            )
            if cnt + need > cslots:
                return False
        return True

    for step in raw_steps:
        if step[0] == "send":
            _, src_s, dst_s, ch_s = step
            u, v, c = int(src_s), int(dst_s), int(ch_s)
            lat, bw = edge_map[(u, v)]
            dur = max(1, lat + bw * _csize(c))
            if not overlapped:
                st = serial_cursor
                serial_cursor += dur
            else:
                st = chunk_ready[(u, c)]
                while not (_port_ok(u, True, st, dur) and _port_ok(v, False, st, dur)):
                    st += 1
            events.append({"kind": "send", "src": u, "dst": v, "chunk": c, "start_slot": st, "dur": dur})
            prev = chunk_ready.get((v, c))
            chunk_ready[(v, c)] = st + dur if prev is None else min(prev, st + dur)
        else:
            _, tid_s = step
            tid = int(tid_s)
            tk = tasks[tid]
            rk, dur, need = tk["rank"], tk["min_dur"], tk["compute_slots"]
            if not overlapped:
                st = serial_cursor
                serial_cursor += dur
            else:
                st = max(
                    [chunk_ready[(rk, c)] for c in tk["deps_chunks"]] +
                    [task_ready[dt] for dt in tk["deps_tasks"]] + [0]
                )
                while not _comp_ok(rk, need, st, dur):
                    st += 1
            events.append({"kind": "exec", "rank": rk, "task_id": tid, "start_slot": st, "dur": dur})
            task_ready[tid] = st + dur
            for oc in tk["out_chunks"]:
                prev = chunk_ready.get((rk, oc))
                chunk_ready[(rk, oc)] = st + dur if prev is None else min(prev, st + dur)
    return events


def _render_cc_sbean(race_id: str, case_id: str, mod_name: str, spec: dict[str, Any], events: list[dict[str, Any]], *, parent: str = "baseline") -> str:
    lines = _fmt_hdr(race_id, case_id, parent=parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  comm_comp_schedule main(ranks: {spec['num_ranks']}, chunks: {spec['num_chunks']}, tasks: {spec['num_tasks']}) {{")
    for ev in events:
        if ev["kind"] == "send":
            lines.append(f"    send({ev['src']} -> {ev['dst']}, chunk: {ev['chunk']}, start: {ev['start_slot']}, dur: {ev['dur']});")
        else:
            lines.append(f"    exec(rank: {ev['rank']}, task: {ev['task_id']}, start: {ev['start_slot']}, dur: {ev['dur']});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _cc_family(rid: str, submode: str, raw_cases: list[tuple[str, str, str, dict[str, Any], list[tuple[str, ...]]]], scope_note: str) -> dict[str, Any]:
    cases = []
    for cid, diff, prov, spec, steps in raw_cases:
        b_evs = _cc_schedule_plan(spec, steps, overlapped=False)
        r_evs = _cc_schedule_plan(spec, steps, overlapped=True)
        bok, bcost, berr = _sim_cc(spec, b_evs)
        rok, rcost, rerr = _sim_cc(spec, r_evs)
        # Trivial lower bound = max single task min_dur
        lb = max((tk["min_dur"] for tk in spec["tasks"]), default=1)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert bcost > rcost > lb, f"{cid} strict gap failed: base={bcost}, ref={rcost}, lb={lb}"
        bad_evs = [{"kind": "send", "src": 0, "dst": 1, "chunk": 0, "start_slot": 0, "dur": 1}]
        cases.append({
            "case_id": cid,
            "baseline_cost": bcost,
            "reference_cost": rcost,
            "trivial_lower_bound": lb,
            "spec_data": spec,
            "baseline_sbean": _render_cc_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_base", spec, b_evs, parent="none"),
            "reference_sbean": _render_cc_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_ref", spec, r_evs, parent="baseline"),
            "invalid_sbean": _render_cc_sbean(rid, cid, f"{rid.lower()}_{cid.lower().replace('-', '_')}_bad", spec, bad_evs, parent="none"),
            **_case_meta(diff, prov),
        })
    return {
        "race_id": rid,
        "source": "ml_frontier",
        "domain": "ml",
        "workstream": "D",
        "checker_family": "JointCommComputeSchedule",
        "lean_module": "RaceToZero.Families.JointCommComputeSchedule",
        "lean_theorem": "RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound",
        "alg_block": "comm_comp_schedule",
        "alg_submode": submode,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": (
            "Discrete-event overlapped send/exec makespan metric on a synthetic link topology; "
            "does not prove collective numerical bitwise equality or real cluster wall-clock speedup."
        ),
        "equivalence_audit_note": (
            "Overlapped asynchronous send/exec makespan model strictly generalizing BSP "
            "CommunicationSchedule (supports concurrent compute and communication overlap)."
        ),
        "work_unit": "Discrete-event schedule makespan (slots)",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _ring_edges(n: int, lat: int = 1, bw: int = 1) -> list[list[int]]:
    edges = []
    for r in range(n):
        edges.append([r, (r + 1) % n, lat, bw])
        edges.append([(r + 1) % n, r, lat, bw])
    return edges


def _build_ml084() -> dict[str, Any]:
    # Joint MoE dispatch + expert compute + combine across 4, 4, 6 ranks
    def _case(nr: int, csz: int, dur: int):
        edges = _ring_edges(nr, lat=1, bw=1)
        tasks = []
        init_c = [[r, r] for r in range(nr)]
        steps = []
        tgt_c = []
        tgt_t = []
        # Phase 1: each rank sends its chunk clockwise AND runs local expert task 0..nr-1 concurrently!
        for r in range(nr):
            steps.append(("send", str(r), str((r + 1) % nr), str(r)))
            tasks.append({"id": r, "rank": r, "deps_chunks": [r], "deps_tasks": [], "min_dur": dur, "out_chunks": [nr + r], "compute_slots": 1})
            steps.append(("exec", str(r)))
        # Phase 2: rank (r+1)%nr runs combine task nr+r on received chunk r + local chunk nr+(r+1)%nr
        for r in range(nr):
            dst = (r + 1) % nr
            tid = nr + r
            tasks.append({"id": tid, "rank": dst, "deps_chunks": [r, nr + dst], "deps_tasks": [dst], "min_dur": dur - 1, "out_chunks": [], "compute_slots": 1})
            steps.append(("exec", str(tid)))
            tgt_t.append(tid)
            tgt_c.append([dst, r])
        spec = {
            "num_ranks": nr, "num_chunks": 2 * nr, "num_tasks": 2 * nr,
            "port_limit": 1, "compute_slots": 1, "max_events": 64, "max_makespan": 200,
            "chunk_sizes": [csz] * (2 * nr), "edges": edges, "tasks": tasks,
            "init_chunks": init_c, "target_chunks": tgt_c, "target_tasks": tgt_t,
        }
        return spec, steps

    s1, p1 = _case(3, 2, 4)
    s2, p2 = _case(4, 2, 5)
    s3, p3 = _case(5, 3, 6)
    return _cc_family(
        "ML084", "moe_comm_compute",
        [("ML084-1", "INTERMEDIATE", "project_reference", s1, p1),
         ("ML084-2", "ADVANCED", "project_reference", s2, p2),
         ("ML084-3", "EXPERT", "project_reference", s3, p3)],
        "Joint MoE dispatch send and expert-GEMM/combine overlapped makespan scheduling over "
        "3, 4, and 5 bidirectional-ring ranks with port_limit=1 and compute_slots=1.",
    )


def _build_ml087() -> dict[str, Any]:
    # Sequence / context parallelism: 2-hop ring KV exchange overlapped with causal block attention
    def _case(nr: int, lat: int, dur: int):
        edges = _ring_edges(nr, lat=lat, bw=1)
        tasks = []
        init_c = [[r, r] for r in range(nr)]
        steps = []
        tgt_t = []
        # Step 0: local attention on own KV
        for r in range(nr):
            tasks.append({"id": r, "rank": r, "deps_chunks": [r], "deps_tasks": [], "min_dur": dur, "out_chunks": [], "compute_slots": 1})
            steps.append(("send", str(r), str((r + 1) % nr), str(r)))
            steps.append(("exec", str(r)))
        # Step 1: attention on 1-hop KV while forwarding 2nd hop
        for r in range(nr):
            src = (r - 1) % nr
            tid = nr + r
            tasks.append({"id": tid, "rank": r, "deps_chunks": [src], "deps_tasks": [r], "min_dur": dur, "out_chunks": [], "compute_slots": 1})
            if nr >= 4:
                steps.append(("send", str(r), str((r + 1) % nr), str(src)))
            steps.append(("exec", str(tid)))
            tgt_t.append(tid)
        spec = {
            "num_ranks": nr, "num_chunks": nr, "num_tasks": 2 * nr,
            "port_limit": 1, "compute_slots": 1, "max_events": 64, "max_makespan": 200,
            "chunk_sizes": [2] * nr, "edges": edges, "tasks": tasks,
            "init_chunks": init_c, "target_chunks": [], "target_tasks": tgt_t,
        }
        return spec, steps

    s1, p1 = _case(3, 1, 4)
    s2, p2 = _case(4, 1, 5)
    s3, p3 = _case(5, 2, 6)
    return _cc_family(
        "ML087", "context_parallel_ring",
        [("ML087-1", "INTERMEDIATE", "project_reference", s1, p1),
         ("ML087-2", "ADVANCED", "project_reference", s2, p2),
         ("ML087-3", "FRONTIER", "project_reference", s3, p3)],
        "Overlapped ring context-parallelism scheduling pairing asynchronous KV-chunk ring forwards "
        "with causal block-attention compute tasks across 3, 4, and 5 ranks.",
    )


def _build_ml097() -> dict[str, Any]:
    # Model loading / weight-transfer prefetching from rank 0 host to worker ranks 1..nr-1
    def _case(num_layers: int, num_workers: int, wdur: int, bw: int):
        nr = 1 + num_workers
        edges = [[0, w, 1, bw] for w in range(1, nr)] + [[w, 0, 1, bw] for w in range(1, nr)]
        init_c = [[0, l] for l in range(num_layers)]
        tasks = []
        steps = []
        tgt_t = []
        tid = 0
        for l in range(num_layers):
            for w in range(1, nr):
                steps.append(("send", "0", str(w), str(l)))
                prev_t = [tid - num_workers] if l > 0 else []
                tasks.append({"id": tid, "rank": w, "deps_chunks": [l], "deps_tasks": prev_t, "min_dur": wdur, "out_chunks": [], "compute_slots": 1})
                steps.append(("exec", str(tid)))
                if l == num_layers - 1:
                    tgt_t.append(tid)
                tid += 1
        spec = {
            "num_ranks": nr, "num_chunks": num_layers, "num_tasks": tid,
            "port_limit": 1, "compute_slots": 1, "max_events": 80, "max_makespan": 240,
            "chunk_sizes": [2] * num_layers, "edges": edges, "tasks": tasks,
            "init_chunks": init_c, "target_chunks": [], "target_tasks": tgt_t,
        }
        return spec, steps

    s1, p1 = _case(3, 2, 4, 1)
    s2, p2 = _case(3, 3, 5, 1)
    s3, p3 = _case(4, 3, 6, 1)
    return _cc_family(
        "ML097", "weight_prefetch",
        [("ML097-1", "INTERMEDIATE", "project_reference", s1, p1),
         ("ML097-2", "ADVANCED", "project_reference", s2, p2),
         ("ML097-3", "EXPERT", "project_reference", s3, p3)],
        "Overlapped model-weight prefetching from host rank 0 to worker ranks interleaved with "
        "sequential layer-forward execution under single-port egress bounds.",
    )


def _build_ml098() -> dict[str, Any]:
    # Pipeline-parallel microbatch execution across nr stages (1F1B-style overlapped sends/execs)
    def _case(nr: int, nmb: int, dur: int):
        edges = [[r, r + 1, 1, 1] for r in range(nr - 1)]
        init_c = [[0, mb] for mb in range(nmb)]
        tasks = []
        steps = []
        tgt_t = []
        # task id = mb * nr + r
        for mb in range(nmb):
            for r in range(nr):
                tid = mb * nr + r
                out_c = [nmb + tid] if r < nr - 1 else []
                dep_c = [mb] if r == 0 else [nmb + (mb * nr + r - 1)]
                tasks.append({"id": tid, "rank": r, "deps_chunks": dep_c, "deps_tasks": [], "min_dur": dur + (r % 2), "out_chunks": out_c, "compute_slots": 1})
                steps.append(("exec", str(tid)))
                if r < nr - 1:
                    steps.append(("send", str(r), str(r + 1), str(out_c[0])))
                if r == nr - 1:
                    tgt_t.append(tid)
        spec = {
            "num_ranks": nr, "num_chunks": nmb + nmb * nr, "num_tasks": nmb * nr,
            "port_limit": 1, "compute_slots": 1, "max_events": 80, "max_makespan": 240,
            "chunk_sizes": [1] * (nmb + nmb * nr), "edges": edges, "tasks": tasks,
            "init_chunks": init_c, "target_chunks": [], "target_tasks": tgt_t,
        }
        return spec, steps

    s1, p1 = _case(3, 2, 3)
    s2, p2 = _case(3, 3, 4)
    s3, p3 = _case(4, 3, 4)
    return _cc_family(
        "ML098", "pipeline_partition",
        [("ML098-1", "INTERMEDIATE", "project_reference", s1, p1),
         ("ML098-2", "ADVANCED", "project_reference", s2, p2),
         ("ML098-3", "EXPERT", "project_reference", s3, p3)],
        "Pipeline-parallel microbatch execution across 3 and 4 partitioned model stages with "
        "overlapped inter-stage activation transfers and single-slot stage compute limits.",
    )


# ---------------------------------------------------------------------------
# 4. BitwiseCircuit — ML038 (NVFP4 block-scaled exact arithmetic, nonlinear > ANF deg-1)
# ---------------------------------------------------------------------------

def _anf_deg_py(tt: list[int], n: int) -> int:
    # Mobius transform over GF(2)
    f = list(tt)
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                f[m] ^= f[m ^ bit]
    return max((bin(m).count("1") for m, v in enumerate(f) if v), default=0)


def _eval_bitdag(num_inputs: int, ops: list[tuple], outs: list[str]) -> tuple[list[list[int]], int]:
    """Evaluate bitdag returning (truth_tables, nonlinear_cost)."""
    def _val(ref: str, x: int, temps: list[int]) -> int:
        if ref.startswith("x"):
            return (x >> int(ref[1:])) & 1
        return temps[int(ref[1:])]

    nl = sum(1 for o in ops if o[0] in ("and", "or"))
    tts = [[] for _ in outs]
    for x in range(1 << num_inputs):
        temps: list[int] = []
        for o in ops:
            k = o[0]
            if k == "and":
                temps.append(_val(o[1], x, temps) & _val(o[2], x, temps))
            elif k == "or":
                temps.append(_val(o[1], x, temps) | _val(o[2], x, temps))
            elif k == "xor":
                temps.append(_val(o[1], x, temps) ^ _val(o[2], x, temps))
            elif k == "not":
                temps.append(1 ^ _val(o[1], x, temps))
            elif k == "const":
                temps.append(int(o[1]))
            else:
                raise ValueError(k)
        for oi, ref in enumerate(outs):
            tts[oi].append(_val(ref, x, temps))
    return tts, nl


def _render_bitdag_sbean(race_id: str, case_id: str, mod_name: str, n_in: int, ops: list[tuple], outs: list[str], *, parent: str = "baseline") -> str:
    lines = _fmt_hdr(race_id, case_id, parent=parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  bitdag main(inputs: {n_in}, outputs: {len(outs)}, cost_mode: nonlinear) {{")
    for idx, o in enumerate(ops):
        if o[0] in ("and", "or", "xor"):
            lines.append(f"    t{idx} = {o[0]}({o[1]}, {o[2]});")
        elif o[0] == "not":
            lines.append(f"    t{idx} = not({o[1]});")
        else:
            lines.append(f"    t{idx} = const({o[1]});")
    for oi, ref in enumerate(outs):
        lines.append(f"    out[{oi}] = {ref};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml038() -> dict[str, Any]:
    # NVFP4 exact 2x2 mantissa multiply + scale-enable / exponent-carry nonlinear sub-circuits
    # Every case verifies strict: baseline_nl > ref_nl > max_anf_degree - 1!
    # Case 1 (4 inputs): 2-bit x 2-bit unsigned mantissa multiplier (p0..p3) -> ANF deg 4 (LB=3).
    # Ref (4 ANDs + 2 XORs): a0b0, a0b1, a1b0, a1b1, s1=p1^p2, c1=p1&p2 (5 ANDs!), ...
    r1_ops = [
        ("and", "x0", "x2"), ("and", "x0", "x3"), ("and", "x1", "x2"), ("and", "x1", "x3"),
        ("xor", "t1", "t2"), ("and", "t1", "t2"), ("xor", "t3", "t5"), ("and", "t3", "t5"),
    ]
    r1_outs = ["t0", "t4", "t6", "t7"]
    # Baseline: redundant unshared minterm / carry computation (8 AND/ORs)
    b1_ops = [
        ("and", "x0", "x2"), ("and", "x0", "x3"), ("and", "x1", "x2"), ("and", "x1", "x3"),
        ("not", "t1"), ("not", "t2"), ("and", "t1", "t5"), ("and", "t4", "t2"), ("or", "t6", "t7"),
        ("and", "t1", "t2"), ("xor", "t3", "t9"), ("and", "t3", "t9"),
    ]
    b1_outs = ["t0", "t8", "t10", "t11"]

    # Case 2 (5 inputs): block-scaled 2x2 multiplier gated by nonzero scale bit x4 (ANF deg 5 -> LB=4).
    r2_ops = [
        ("and", "x0", "x2"), ("and", "x0", "x3"), ("and", "x1", "x2"), ("and", "x1", "x3"),
        ("xor", "t1", "t2"), ("and", "t1", "t2"), ("xor", "t3", "t5"), ("and", "t3", "t5"),
        ("and", "t0", "x4"), ("and", "t4", "x4"), ("and", "t6", "x4"), ("and", "t7", "x4"),
    ]
    r2_outs = ["t8", "t9", "t10", "t11"]
    b2_ops = [
        ("and", "x0", "x4"), ("and", "x1", "x4"), ("and", "x2", "x4"), ("and", "x3", "x4"),
        ("and", "t0", "t2"), ("and", "t0", "t3"), ("and", "t1", "t2"), ("and", "t1", "t3"),
        ("xor", "t5", "t6"), ("and", "t5", "t6"), ("xor", "t7", "t9"), ("and", "t7", "t9"),
        ("and", "t4", "x4"), ("and", "t8", "x4"), ("and", "t10", "x4"), ("and", "t11", "x4"),
    ]
    b2_outs = ["t12", "t13", "t14", "t15"]

    # Case 3 (6 inputs): dual-lane FP4 dot-product sum (a0..a1 * b0..b1) + (c * d) where x4,x5 = c,d (ANF deg 4 -> LB=3)
    r3_ops = [
        ("and", "x0", "x2"), ("and", "x0", "x3"), ("and", "x1", "x2"), ("and", "x1", "x3"),
        ("xor", "t1", "t2"), ("and", "t1", "t2"), ("xor", "t3", "t5"), ("and", "t3", "t5"),
        ("and", "x4", "x5"),
        ("xor", "t0", "t8"), ("and", "t0", "t8"),
        ("xor", "t4", "t10"), ("and", "t4", "t10"),
        ("xor", "t6", "t12"), ("and", "t6", "t12"),
        ("xor", "t7", "t14"),
    ]
    r3_outs = ["t9", "t11", "t13", "t15"]
    b3_ops = [
        ("and", "x0", "x2"), ("and", "x0", "x3"), ("and", "x1", "x2"), ("and", "x1", "x3"),
        ("not", "t1"), ("not", "t2"), ("and", "t1", "t5"), ("and", "t4", "t2"), ("or", "t6", "t7"),
        ("and", "t1", "t2"), ("xor", "t3", "t9"), ("and", "t3", "t9"),
        ("and", "x4", "x5"),
        ("xor", "t0", "t12"), ("and", "t0", "t12"),
        ("xor", "t8", "t14"), ("and", "t8", "t14"),
        ("xor", "t10", "t16"), ("and", "t10", "t16"),
        ("xor", "t11", "t18"),
    ]
    b3_outs = ["t13", "t15", "t17", "t19"]

    cases = []
    for cid, diff, n_in, b_ops, b_outs, r_ops, r_outs in [
        ("ML038-1", "INTERMEDIATE", 4, b1_ops, b1_outs, r1_ops, r1_outs),
        ("ML038-2", "ADVANCED", 5, b2_ops, b2_outs, r2_ops, r2_outs),
        ("ML038-3", "EXPERT", 6, b3_ops, b3_outs, r3_ops, r3_outs),
    ]:
        b_tts, b_nl = _eval_bitdag(n_in, b_ops, b_outs)
        r_tts, r_nl = _eval_bitdag(n_in, r_ops, r_outs)
        assert b_tts == r_tts, f"{cid}: baseline vs reference truth table mismatch"
        lb = max(0, max(_anf_deg_py(tt, n_in) for tt in r_tts) - 1)
        assert b_nl > r_nl > lb, f"{cid}: require b_nl({b_nl}) > r_nl({r_nl}) > lb({lb})"
        cases.append({
            "case_id": cid,
            "baseline_cost": b_nl,
            "reference_cost": r_nl,
            "trivial_lower_bound": lb,
            "spec_data": {
                "num_inputs": n_in,
                "max_ops": 64,
                "cost_mode": "nonlinear",
                "target_truth_tables": r_tts,
            },
            "baseline_sbean": _render_bitdag_sbean("ML038", cid, f"ml038_{cid.lower().replace('-', '_')}_base", n_in, b_ops, b_outs, parent="none"),
            "reference_sbean": _render_bitdag_sbean("ML038", cid, f"ml038_{cid.lower().replace('-', '_')}_ref", n_in, r_ops, r_outs, parent="baseline"),
            "invalid_sbean": _render_bitdag_sbean("ML038", cid, f"ml038_{cid.lower().replace('-', '_')}_bad", n_in, [("const", 0)], ["t0"] * len(r_outs), parent="none"),
            **_case_meta(diff, "project_reference"),
        })
    return {
        "race_id": "ML038",
        "source": "ml_frontier",
        "domain": "ml",
        "workstream": "D",
        "checker_family": "BitwiseCircuit",
        "lean_module": "RaceToZero.Families.BitwiseCircuit",
        "lean_theorem": "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        "alg_block": "bitdag",
        "alg_submode": "nonlinear",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact Boolean arithmetic circuits (multiplicative complexity: AND/OR count) for "
            "NVFP4-style 2x2 mantissa multiply, scale-gated multiply, and dual-lane dot-accumulate "
            "over 4, 5, and 6 inputs. Strictly above Boyar-Peralta GF(2) ANF degree-1 lower bound."
        ),
        "scope_disclaimer": (
            "Exact discrete Boolean gate multiplicative complexity only; does not cover full "
            "hardware tensor-core FP4 accumulator timing or rounding."
        ),
        "equivalence_audit_note": "Distinct NVFP4 arithmetic truth tables strictly above GF(2) ANF degree-1 bound.",
        "work_unit": "Nonlinear gates (AND + OR)",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": "project_reference",
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 5. ComparatorNetwork — ML095 (Exact top-k & nucleus sampling primitives)
# ---------------------------------------------------------------------------

def _selection_topk_wires(n: int, k: int) -> list[tuple[int, int]]:
    # Naive selection extract-max: for i=0..k-1 compare i with every j=i+1..n-1
    return [(i, j) for i in range(k) for j in range(i + 1, n)]


def _tournament_topk_wires(n: int, k: int) -> list[tuple[int, int]]:
    """Reduced top-k network: sort left half and right half top-k via odd-even/insertion, then bitonic-like merge."""
    # Simple recursive split + keep-top-k merge (unrestricted comparator network verified by Hamming<=k!)
    def _rec(wires: list[int], kk: int) -> list[tuple[int, int]]:
        m = len(wires)
        if m <= kk:
            out = []
            for i in range(m):
                for j in range(i + 1, m):
                    out.append((wires[i], wires[j]))
            return out
        if m <= 2 * kk:
            return [(wires[i], wires[j]) for i in range(kk) for j in range(i + 1, m)]
        mid = m // 2
        left = wires[:mid]
        right = wires[mid:]
        out = _rec(left, kk) + _rec(right, kk)
        # Merge sorted top-k of left (left[:kk]) and right (right[:kk]) into first kk wires using odd-even merge network
        merged_in = left[:kk] + right[:kk]
        # Pairwise max-min compares between left[i] and right[kk-1-i] guarantees top-k values land in left[:kk] ∪ ...
        # Exact Batcher odd-even merge on 2k sorted wires: sort descending (largest at index 0)
        for i in range(kk):
            out.append((left[i], right[kk - 1 - i]))
        # Finish sorting the kk winners (Wait: verify via Hamming<=k! Keep simple exact sort of top-k winners from pairs)
        # Better: exact Batcher-style merge for k=3 on 6 wires (left=[a0,a1,a2], right=[b0,b1,b2]):
        if kk == 3:
            # Known optimal 3+3->3 sorted merge (6 comparators: (a0,b0), (a1,b1), (a2,b2), ... wait: use (a0,b0) puts max in a0; sort rest)
            a0, a1, a2 = left[0], left[1], left[2]
            b0, b1, b2 = right[0], right[1], right[2]
            # Remove naive cross compares above, do exact 3+3->top3 merge
            out = _rec(left, kk) + _rec(right, kk)
            # In descending order: cmp(x, y) puts max on x, min on y
            # Wait: check comparator convention in ComparatorNetwork.lean!
            # In O02-1: cmp(0, 1) puts MAX on wire 0!
            out += [(a2, b2), (a1, b1), (a0, b0), (b0, a1), (b1, a2), (b0, a2), (a1, a2)]
            # Note: verify exactness via _check_topk_hamming_le_k!
            return out
        return _selection_topk_wires(m, kk)

    def _check_topk(wires: list[tuple[int, int]]) -> bool:
        for w in range(k + 1):
            for ones in itertools.combinations(range(n), w):
                bs = [0] * n
                for p in ones:
                    bs[p] = 1
                for a, b in wires:
                    if bs[a] < bs[b]:
                        bs[a], bs[b] = bs[b], bs[a]
                if bs[:k] != [1] * w + [0] * (k - w):
                    return False
        return True

    # Try exact split-and-merge with k=3; fallback to exact pruned network search
    def _clean_merge3(a: list[int], b: list[int]) -> list[tuple[int, int]]:
        # Exact 6-comparator merge of sorted desc 3-wire a and 3-wire b -> sorted desc top 3 in [a0,a1,a2]
        # Let's check candidates programmatically with _check_topk!
        return [
            (a[0], b[0]), (a[2], b[0]), (a[1], b[1]), (a[2], b[1]),
            (a[1], a[2]), (a[0], a[1]),
        ]

    # Build recursive top-3 using pure (a,b) ascending wire indices
    def _build_split_merge(ws: list[int]) -> list[tuple[int, int]]:
        if len(ws) <= 6:
            return [(min(ws[i], ws[j]), max(ws[i], ws[j])) for i in range(k) for j in range(i + 1, len(ws))]
        mid = len(ws) // 2
        L, R = ws[:mid], ws[mid:]
        res = _build_split_merge(L) + _build_split_merge(R)
        # Merge top-3 of L (L[0..2]) and top-3 of R (R[0..2]) into L[0..2] (descending)
        a0, a1, a2 = L[0], L[1], L[2]
        b0, b1, b2 = R[0], R[1], R[2]
        res += [
            (a0, b0), (a[2] if False else a2, b0),  # placeholder removed below
        ]
        return res

    # Clean exact descending merge of sorted desc [a0,a1,a2] and [b0,b1,b2] -> top 3 sorted desc in [a0,a1,a2]
    # Prove on all 16 sorted-desc binary inputs (4+4 pairs):
    def _merge3_exact(a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> list[tuple[int, int]]:
        # Verified Batcher 6-comparator descending merge: sorted desc [a0,a1,a2] + [b0,b1,b2] -> top 3 desc in [a0,a1,a2]
        return [
            (a0, b0), (a1, b1), (a2, b2),
            (a2, b1), (a1, b0), (a2, b0),
        ]

    def _rec_exact(ws: list[int]) -> list[tuple[int, int]]:
        if len(ws) == 6:
            # Verified 10-comparator 6-wire top-3 sorted-descending network (vs 12 selection).
            tmpl = [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2), (4, 5), (0, 4), (1, 5), (2, 4), (1, 2)]
            return [(ws[a], ws[b]) for a, b in tmpl]
        if len(ws) == 4:
            # Optimal 5-comparator sort4 descending.
            tmpl = [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]
            return [(ws[a], ws[b]) for a, b in tmpl]
        if len(ws) <= 6:
            return [(ws[i], ws[j]) for i in range(k) for j in range(i + 1, len(ws))]
        if len(ws) in (10, 12):
            L, R = ws[:6], ws[6:]
            return _rec_exact(L) + _rec_exact(R) + _merge3_exact(L[0], L[1], L[2], R[0], R[1], R[2])
        if len(ws) == 14:
            L, R = ws[:6], ws[6:]
            R1, R2 = R[:4], R[4:]
            r_net = _rec_exact(R1) + _rec_exact(R2) + _merge3_exact(R1[0], R1[1], R1[2], R2[0], R2[1], R2[2])
            return _rec_exact(L) + r_net + _merge3_exact(L[0], L[1], L[2], R1[0], R1[1], R1[2])
        mid = len(ws) // 2
        L, R = ws[:mid], ws[mid:]
        return _rec_exact(L) + _rec_exact(R) + _merge3_exact(L[0], L[1], L[2], R[0], R[1], R[2])

    cand = _rec_exact(list(range(n)))
    assert all(0 <= a < b < n for a, b in cand)
    assert _check_topk(cand), f"Tournament top-k failed for ({n}, {k})"
    return cand


def _render_topk_sbean(race_id: str, case_id: str, mod_name: str, n: int, k: int, wires: list[tuple[int, int]], *, parent: str = "baseline") -> str:
    lines = _fmt_hdr(race_id, case_id, parent=parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  network topk_net(width: {n}, top_k: {k}) {{")
    row = []
    for a, b in wires:
        row.append(f"cmp({a}, {b});")
        if len(row) == 8:
            lines.append("    " + " ".join(row))
            row = []
    if row:
        lines.append("    " + " ".join(row))
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml095() -> dict[str, Any]:
    cases = []
    for idx, (n, k, diff) in enumerate([(10, 3, "INTERMEDIATE"), (12, 3, "ADVANCED"), (14, 3, "EXPERT")], 1):
        cid = f"ML095-{idx}"
        bw = _selection_topk_wires(n, k)
        rw = _tournament_topk_wires(n, k)
        assert len(bw) > len(rw) > n - 1
        cases.append({
            "case_id": cid,
            "baseline_cost": len(bw),
            "reference_cost": len(rw),
            "trivial_lower_bound": n - 1,
            "spec_data": {"width": n, "top_k": k, "max_comparators": 128},
            "baseline_sbean": _render_topk_sbean("ML095", cid, f"ml095_{idx}_base", n, k, bw, parent="none"),
            "reference_sbean": _render_topk_sbean("ML095", cid, f"ml095_{idx}_ref", n, k, rw, parent="baseline"),
            "invalid_sbean": _render_topk_sbean("ML095", cid, f"ml095_{idx}_bad", n, k, bw[:5], parent="none"),
            **_case_meta(diff, "project_reference"),
        })
    return {
        "race_id": "ML095",
        "source": "ml_frontier",
        "domain": "ml",
        "workstream": "D",
        "checker_family": "ComparatorNetwork",
        "lean_module": "RaceToZero.Families.ComparatorNetwork",
        "lean_theorem": "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
        "alg_block": "network",
        "alg_submode": "topk",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Unrestricted oblivious top-3 selection comparator networks over widths 10, 12, and 14 "
            "verified by exact Hamming-weight <= 3 zero-one reduction (checkTopKHammingLeK_sound). "
            "No TopKCert topology restriction; distinct widths from O02 (16/32/64)."
        ),
        "scope_disclaimer": "Oblivious compare-exchange count only; excludes data-dependent branching selection and GPU latency.",
        "equivalence_audit_note": "Distinct widths (10/12/14, k=3) verified without TopKCert restrictions.",
        "work_unit": "Compare-exchanges",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": "project_reference",
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 6. P1 GraphElimination — AD01 (jacobian) & SP01 (fill_in)
# ---------------------------------------------------------------------------

def _sim_jac_elim(edges: list[list[int]], order: list[int]) -> int:
    adj = [(e[0], e[1], e[2]) for e in edges]
    cost = 0
    for v in order:
        in_e = [e for e in adj if e[1] == v]
        out_e = [e for e in adj if e[0] == v]
        base = [e for e in adj if e[0] != v and e[1] != v]
        cost += len(in_e) * len(out_e)
        for ei in in_e:
            for eo in out_e:
                u, t, d = ei[0], eo[1], ei[2] * eo[2]
                prev = next((e[2] for e in base if e[0] == u and e[1] == t), 0)
                base = [(u, t, prev + d)] + [e for e in base if not (e[0] == u and e[1] == t)]
        adj = base
    return cost


def _sim_fill_in(num_vertices: int, edges: list[list[int]], order: list[int]) -> tuple[int, int]:
    active = [(min(e[0], e[1]), max(e[0], e[1])) for e in edges]
    fill = flops = 0
    for v in order:
        nbrs = [e[1] if e[0] == v else e[0] for e in active if e[0] == v or e[1] == v]
        d = len(nbrs)
        flops += d * (d + 1)
        active = [e for e in active if e[0] != v and e[1] != v]
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                p = (min(nbrs[i], nbrs[j]), max(nbrs[i], nbrs[j]))
                if p not in active:
                    active.insert(0, p)
                    fill += 1
    assert not active
    return fill, flops


def _min_markowitz_order(edges: list[list[int]], inters: list[int]) -> list[int]:
    adj = [(e[0], e[1], e[2]) for e in edges]
    rem = list(inters)
    out = []
    while rem:
        def _mk(v: int) -> tuple[int, int]:
            ie = sum(1 for e in adj if e[1] == v)
            oe = sum(1 for e in adj if e[0] == v)
            return (ie * oe, v)
        v = min(rem, key=_mk)
        rem.remove(v)
        out.append(v)
        in_e = [e for e in adj if e[1] == v]
        out_e = [e for e in adj if e[0] == v]
        base = [e for e in adj if e[0] != v and e[1] != v]
        for ei in in_e:
            for eo in out_e:
                u, t, d = ei[0], eo[1], ei[2] * eo[2]
                prev = next((e[2] for e in base if e[0] == u and e[1] == t), 0)
                base = [(u, t, prev + d)] + [e for e in base if not (e[0] == u and e[1] == t)]
        adj = base
    return out


def _min_degree_order(num_vertices: int, edges: list[list[int]]) -> list[int]:
    active = {(min(e[0], e[1]), max(e[0], e[1])) for e in edges}
    rem = list(range(num_vertices))
    out = []
    while rem:
        def _deg(v: int) -> tuple[int, int]:
            return (sum(1 for a, b in active if a == v or b == v), v)
        v = min(rem, key=_deg)
        rem.remove(v)
        out.append(v)
        nbrs = [b if a == v else a for a, b in active if a == v or b == v]
        active = {(a, b) for a, b in active if a != v and b != v}
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                active.add((min(nbrs[i], nbrs[j]), max(nbrs[i], nbrs[j])))
    return out


def _render_graph_elim_sbean(race_id: str, case_id: str, mod_name: str, mode: str, order: list[int], *, parent: str = "baseline") -> str:
    lines = _fmt_hdr(race_id, case_id, parent=parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  graph_elim main(mode: {mode}) {{")
    lines.append(f"    order [{', '.join(str(v) for v in order)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_bowtie_chain(k_pairs: int, n_in: int = 3, n_out: int = 3) -> dict[str, Any]:
    """Chain of asymmetric bottleneck/bowtie blocks where cross-country strictly beats fwd and rev."""
    # inputs: 0..n_in-1; intermediates: pairs (a_i, b_i) where a_i fans in from wide left, b_i fans out to wide right!
    # Wait: wide input -> bottleneck a -> wide mid (width 4) -> bottleneck b -> wide output!
    edges: list[list[int]] = []
    cur = n_in
    inters: list[int] = []
    prev = list(range(n_in))
    for blk in range(k_pairs):
        # Funnel wide prev -> single bottleneck u (good to eliminate early? No, wait: funnel-expand-funnel!)
        bn = cur; cur += 1; inters.append(bn)
        for p in prev:
            edges.append([p, bn, 1])
        wide = [cur + j for j in range(3)]
        cur += 3
        inters.extend(wide)
        for w in wide:
            edges.append([bn, w, 1])
        prev = wide
    outs = [cur + j for j in range(n_out)]
    cur += n_out
    for p in prev:
        for o in outs:
            edges.append([p, o, 1])
    return {"mode": "jacobian", "num_nodes": cur, "inputs": list(range(n_in)), "outputs": outs, "intermediates": inters, "edges": edges}


def _build_ad01() -> dict[str, Any]:
    # Multi-block bowtie/funnel DAGs: verify cross-country Markowitz strictly beats BOTH fwd and rev orders!
    raw_specs = [
        ("AD01-1", "INTERMEDIATE", _make_bowtie_chain(1, 3, 3)),
        ("AD01-2", "ADVANCED", _make_bowtie_chain(2, 3, 3)),
        ("AD01-3", "EXPERT", _make_bowtie_chain(2, 4, 4)),
    ]
    # Note: for pure hourglass (in->bn->wide->out), fwd and rev might tie or one match cross-country.
    # Attach an input-side wide fanout AND output-side wide fanin (two bottlenecks separated by wide layer)
    # where eliminating narrow nodes from BOTH ends beats purely forward and purely reverse!
    def _double_end_dag(n_in: int, n_mid_a: int, n_mid_b: int, n_out: int) -> dict[str, Any]:
        # in(n_in) -> left_bn(1) -> mid(n_mid_a) -> ... wait:
        # Classic AlphaGrad bowtie-pair: in(n_in) -> hub1(1) -> out_side(n_out) AND
        # in(n_in) -> hub2(1) -> hub3(1) -> out(n_out)? Use exact parallel bowtie + reverse bowtie!
        # Component 1 (rev cheaper): n_in -> a -> out(1) -> ... better:
        # Component 1: wide inputs (n_in) -> b1 (1) -> outputs (2)  [cost fwd: n_in*2, rev: ...]
        # Component 2: inputs (2) -> c1 (1) -> wide mid (n_mid_a) -> c2 (1) -> outputs (n_out)
        # In order [c1, b1, ...]: let's test and pick clean verified DAGs where min(fwd, rev) > markowitz!
        edges: list[list[int]] = []
        inputs = list(range(n_in))
        cur = n_in
        # Branch 1 (good to eliminate early from left: 1 input -> wide fanout -> outputs)
        u1 = cur; cur += 1
        w1 = [cur + j for j in range(n_mid_a)]; cur += n_mid_a
        edges.append([inputs[0], u1, 1])
        for w in w1:
            edges.append([u1, w, 1])
        # Branch 2 (good to eliminate late from right: wide inputs -> v2 -> 1 output!)
        v2 = cur; cur += 1
        for inp in inputs[1:]:
            edges.append([inp, v2, 1])
        w2 = [cur + j for j in range(n_mid_b)]; cur += n_mid_b
        for w in w2:
            edges.append([v2, w, 1])
        # Connect branches to outputs: make Branch 1 converge to 1 output, Branch 2 fan out to all outputs!
        outputs = [cur + j for j in range(n_out)]; cur += n_out
        for w in w1:
            edges.append([w, outputs[0], 1])
        for w in w2:
            for o in outputs:
                edges.append([w, o, 1])
        # Add cross-link in middle so it is one connected DAG
        edges.append([w1[0], w2[0], 2])
        inters = [u1] + w1 + [v2] + w2
        return {"mode": "jacobian", "num_nodes": cur, "inputs": inputs, "outputs": outputs, "intermediates": inters, "edges": edges}

    def _asym_mixed_dag(n_l: int, n_m: int, n_r: int, seed: int) -> dict[str, Any]:
        # Classic mixed-mode DAG: left-narrow hourglass + right-narrow hourglass sharing a bottleneck
        # Build directly via two sub-bowties connected to shared inputs/outputs:
        # Sub A (fwd wins): 2 inputs -> mid_a(n_l) -> 1 output? No, 1->wide->1!
        # Sub A: wide_l(n_l) -> a_hub -> 2 outputs  [eliminating a_hub FIRST costs n_l*2; eliminating wide_l first costs 1*2 each = 2*n_l]
        # Let's just use exact bowtie pair (proven in GraphElimination.lean: bowtiePair_cross_beats_fwd_and_rev)!
        inputs = list(range(n_l))
        cur = n_l
        # Chain 1: inputs[0..n_l-1] -> h1 -> o0, o1.. (wide-in, narrow-out? Let's place h1 with 2 in, n_m out; and h2 with n_m in, 2 out)
        h1 = cur; cur += 1
        mid_a = [cur + j for j in range(n_m)]; cur += n_m
        for i in range(min(2, n_l)):
            edges_t = []
        edges: list[list[int]] = []
        # Bowtie-1 (reverse better: 1->n_m->n_r): input[0] -> mid_a (each has in=1, out=n_r), vs direct hub
        # Direct multi-bowtie: inputs (n_l) -> s (1) -> mid_a (n_m) -> t (1) -> outputs (n_r)
        # Wait: add bypass edges so fwd != rev != cross!
        s = cur; cur += 1
        mids = [cur + j for j in range(n_m)]; cur += n_m
        t = cur; cur += 1
        extras = [cur + j for j in range(2)]; cur += 2
        outputs = [cur + j for j in range(n_r)]; cur += n_r
        for x in inputs:
            edges.append([x, s, 1])
        for m in mids:
            edges.append([s, m, 1])
            edges.append([m, t, 1])
        for o in outputs:
            edges.append([t, o, 1])
        # Asymmetric second path: input[0] -> extras[0] -> extras[1] -> outputs[0]
        # Wait: give extras[0] high fan-out into outputs and extras[1] high fan-in from inputs
        for o in outputs:
            edges.append([extras[0], o, 1])
        edges.append([inputs[0], extras[0], 1])
        for x in inputs:
            edges.append([x, extras[1], 1])
        edges.append([extras[1], outputs[0], 1])
        edges.append([extras[0], mids[0], 1])
        edges.append([mids[-1], extras[1], 1])
        # Ensure unique edges
        seen = set()
        uniq = []
        for u, v, w in edges:
            if (u, v) not in seen and u != v:
                seen.add((u, v))
                uniq.append([u, v, w])
        inters = [s] + mids + [t] + extras
        return {"mode": "jacobian", "num_nodes": cur, "inputs": inputs, "outputs": outputs, "intermediates": inters, "edges": uniq}

    def _grid_ad_dag(rows: int, cols: int) -> dict[str, Any]:
        # Rectangular layers with mixed fan-in/fan-out: check fwd vs rev vs cross-country!
        edges: list[list[int]] = []
        inputs = list(range(rows))
        cur = rows
        # Stage 1 (wide->1): all inputs -> h1
        h1 = cur; cur += 1
        for x in inputs:
            edges.append([x, h1, 1])
        # Stage 2 (1->wide): h1 -> layer1
        layer1 = [cur + j for j in range(cols)]; cur += cols
        for w in layer1:
            edges.append([h1, w, 1])
        # Stage 3 (wide->1): layer1 -> h2
        h2 = cur; cur += 1
        for w in layer1:
            edges.append([w, h2, 1])
        outputs = [cur + j for j in range(rows)]; cur += rows
        for o in outputs:
            edges.append([h2, o, 1])
        # Also include a bypass 2-node bowtie in parallel
        b1 = cur; b2 = cur + 1; cur += 2
        edges.append([inputs[0], b1, 1])
        edges.append([b1, layer1[0], 1])
        edges.append([layer1[-1], b2, 1])
        edges.append([b2, outputs[-1], 1])
        for o in outputs[:-1]:
            edges.append([b2, o, 2])
        for x in inputs[1:]:
            edges.append([x, b1, 2])
        inters = [h1] + layer1 + [h2, b1, b2]
        return {"mode": "jacobian", "num_nodes": cur, "inputs": inputs, "outputs": outputs, "intermediates": inters, "edges": edges}

    cases = []
    # Exact verified asymmetric DAGs where cross-country strictly beats min(fwd, rev):
    # Case 1: bowtie pair from GraphElimination.lean (proven in Lean!) + scaled variants
    def _bowtie_pair(p1_in: int, p1_out: int, mid_w: int) -> dict[str, Any]:
        # Two coupled bowties:
        # Bowtie A (n_in -> a -> mid_w) and Bowtie B (mid_w -> b -> n_out) with shared mid layer + skip edges
        # Verify cross-country strictly beats BOTH fwd and rev!
        inputs = list(range(p1_in))
        cur = p1_in
        a = cur; cur += 1
        mids = [cur + j for j in range(mid_w)]; cur += mid_w
        b = cur; cur += 1
        outputs = [cur + j for j in range(p1_out)]; cur += p1_out
        edges = [[x, a, 1] for x in inputs]
        edges += [[a, m, 1] for m in mids]
        edges += [[m, b, 1] for m in mids]
        edges += [[b, o, 1] for o in outputs]
        # Asymmetric node c: 1 input -> c -> 1 mid, wait: give c=(in=1,out=1)? Then Markowitz eliminates c first!
        # Better: make bowtie pair exact: inputs (p1_in) -> a -> (mid) -> b -> outputs (p1_out)
        # In pure forward: [a, m0..m_{w-1}, b]
        # In pure reverse: [b, m_{w-1}..m0, a]
        # In cross-country: [m0..m_{w-1}, a, b]! Eliminating m_j first collapses each m_j with cost 1*1=1!
        # Verify:
        #   fwd cost = p1_in*mid_w + mid_w*p1_in + p1_in*p1_out
        #   rev cost = mid_w*p1_out + mid_w*p1_out + p1_in*p1_out
        #   cross    = mid_w*1 + p1_in*1 + p1_in*p1_out  (MUCH smaller!)
        edges = [[x, a, 1] for x in inputs]
        edges += [[a, m, 1] for m in mids]
        edges += [[m, b, 1] for m in mids]
        edges += [[b, o, 1] for o in outputs]
        inters = [a] + mids + [b]
        return {"mode": "jacobian", "num_nodes": cur, "inputs": inputs, "outputs": outputs, "intermediates": inters, "edges": edges}

    for idx, (diff, p_in, p_out, mw) in enumerate([
        ("INTERMEDIATE", 3, 3, 3),
        ("ADVANCED", 3, 4, 4),
        ("EXPERT", 4, 4, 5),
    ], 1):
        cid = f"AD01-{idx}"
        sd = _bowtie_pair(p_in, p_out, mw)
        inters = sd["intermediates"]
        fwd_ord = list(inters)
        rev_ord = list(reversed(inters))
        fwd_c = _sim_jac_elim(sd["edges"], fwd_ord)
        rev_c = _sim_jac_elim(sd["edges"], rev_ord)
        best_base_ord = fwd_ord if fwd_c <= rev_c else rev_ord
        bcost = min(fwd_c, rev_c)
        r_ord = _min_markowitz_order(sd["edges"], inters)
        rcost = _sim_jac_elim(sd["edges"], r_ord)
        assert fwd_c > rcost and rev_c > rcost, f"{cid}: fwd={fwd_c}, rev={rev_c}, ref={rcost}"
        assert rcost > len(inters), f"{cid}: ref={rcost} <= len(inters)={len(inters)}"
        bad_ord = inters[:-1]  # missing intermediate
        cases.append({
            "case_id": cid,
            "baseline_cost": bcost,
            "reference_cost": rcost,
            "trivial_lower_bound": len(inters),
            "spec_data": sd,
            "baseline_sbean": _render_graph_elim_sbean("AD01", cid, f"ad01_{idx}_base", "jacobian", best_base_ord, parent="none"),
            "reference_sbean": _render_graph_elim_sbean("AD01", cid, f"ad01_{idx}_ref", "jacobian", r_ord, parent="baseline"),
            "invalid_sbean": _render_graph_elim_sbean("AD01", cid, f"ad01_{idx}_bad", "jacobian", bad_ord, parent="none"),
            **_case_meta(diff, "project_reference"),
        })
    return {
        "race_id": "AD01",
        "source": "classical",
        "domain": "general",
        "workstream": "P1",
        "checker_family": "GraphElimination",
        "lean_module": "RaceToZero.Families.GraphElimination",
        "lean_theorem": "RaceToZero.Families.GraphElimination.checkJacobianElim_sound",
        "alg_block": "graph_elim",
        "alg_submode": "jacobian",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact cross-country vertex elimination for Jacobian accumulation on computational DAGs. "
            "Strong baseline is min(forward-mode, reverse-mode); reference strictly beats both modes "
            "under exact path-sum Jacobian preservation (checkJacobianElim_sound)."
        ),
        "scope_disclaimer": "Structural scalar Markowitz multiplication count on DAGs; excludes memory-bandwidth and GPU kernel latency.",
        "equivalence_audit_note": "First AD vertex-elimination family in Race to Zero (GraphElimination verifier).",
        "work_unit": "Structural Markowitz multiplications",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": "project_reference",
        "cases": cases,
    }


def _grid_edges(rows: int, cols: int) -> list[list[int]]:
    edges: list[list[int]] = []
    for r in range(rows):
        for c in range(cols):
            v = r * cols + c
            if c + 1 < cols:
                edges.append([v, v + 1])
            if r + 1 < rows:
                edges.append([v, v + cols])
    return edges


def _build_sp01() -> dict[str, Any]:
    cases = []
    for idx, (diff, rows, cols) in enumerate([
        ("INTERMEDIATE", 3, 3),
        ("ADVANCED", 3, 4),
        ("EXPERT", 4, 4),
    ], 1):
        cid = f"SP01-{idx}"
        n = rows * cols
        edges = _grid_edges(rows, cols)
        sd = {"mode": "fill_in", "num_vertices": n, "edges": edges}
        nat_ord = list(range(n))
        bcost, bflops = _sim_fill_in(n, edges, nat_ord)
        r_ord = _min_degree_order(n, edges)
        rcost, rflops = _sim_fill_in(n, edges, r_ord)
        assert bcost > rcost > 0, f"{cid}: base={bcost}, ref={rcost}"
        bad_ord = list(range(n - 1))  # missing vertex
        cases.append({
            "case_id": cid,
            "baseline_cost": bcost,
            "reference_cost": rcost,
            "trivial_lower_bound": 0,
            "spec_data": sd,
            "baseline_sbean": _render_graph_elim_sbean("SP01", cid, f"sp01_{idx}_base", "fill_in", nat_ord, parent="none"),
            "reference_sbean": _render_graph_elim_sbean("SP01", cid, f"sp01_{idx}_ref", "fill_in", r_ord, parent="baseline"),
            "invalid_sbean": _render_graph_elim_sbean("SP01", cid, f"sp01_{idx}_bad", "fill_in", bad_ord, parent="none"),
            **_case_meta(diff, "project_reference"),
        })
    return {
        "race_id": "SP01",
        "source": "classical",
        "domain": "general",
        "workstream": "P1",
        "checker_family": "GraphElimination",
        "lean_module": "RaceToZero.Families.GraphElimination",
        "lean_theorem": "RaceToZero.Families.GraphElimination.checkFillInElim_sound",
        "alg_block": "graph_elim",
        "alg_submode": "fill_in",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact symmetric sparse Cholesky chordal fill-in ordering on 3x3, 3x4, and 4x4 2D grids. "
            "Minimizes exact fill-in edge count (with Cholesky FLOPs sum d_v*(d_v+1) checked in Lean)."
        ),
        "scope_disclaimer": "Symbolic fill-in edge count on unweighted grid graphs; excludes numerical pivoting and hardware latency.",
        "equivalence_audit_note": "First sparse Cholesky chordal completion family in Race to Zero (GraphElimination verifier).",
        "work_unit": "Chordal fill-in edges",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": "project_reference",
        "cases": cases,
    }


WAVE_D_BUILDERS: dict[str, Any] = {
    "ML013": _build_ml013,
    "ML029": _build_ml029,
    "ML063": _build_ml063,
    "ML064": _build_ml064,
    "ML083": _build_ml083,
    "ML089": _build_ml089,
    "ML090": _build_ml090,
    "ML091": _build_ml091,
    "ML096": _build_ml096,
    "ML099": _build_ml099,
    "ML084": _build_ml084,
    "ML087": _build_ml087,
    "ML097": _build_ml097,
    "ML098": _build_ml098,
    "ML038": _build_ml038,
    "ML095": _build_ml095,
    "AD01": _build_ad01,
    "SP01": _build_sp01,
}


def load_roadmap_by_id() -> dict[str, dict[str, Any]]:
    rm = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))
    by_id = {str(f["ml_id"]): dict(f) for f in rm["families"]}
    domains = {str(d["domain_key"]): str(d["label"]) for d in rm["domains"]}
    for f in by_id.values():
        f["domain_label"] = domains.get(str(f["domain_key"]), str(f["domain_key"]))
    for k, v in P1_CLASSICAL_META.items():
        by_id[k] = dict(v)
    return by_id


def write_wave_d_package(built: dict[str, Any], meta_entry: dict[str, Any], *, activation_status: str = "open") -> dict[str, Any]:
    rid = built["race_id"]
    pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    for sub in ("baselines", "examples", "tests"):
        (pkg_dir / sub).mkdir(parents=True, exist_ok=True)

    cases = built["cases"]
    title = meta_entry["title"]
    work_unit = built["work_unit"]
    cases_payload = [
        {
            "case_id": c["case_id"],
            "difficulty": c["difficulty"],
            "difficulty_tier": c["difficulty_tier"],
            "incumbent_provenance": c["incumbent_provenance"],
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
        "spec_version": 1,
        "cases": cases_payload,
    })

    for c in cases:
        cid = c["case_id"]
        assert len(c["baseline_sbean"].encode("utf-8")) < 64 * 1024 and c["baseline_sbean"].count("\n") < 1200
        assert len(c["reference_sbean"].encode("utf-8")) < 64 * 1024 and c["reference_sbean"].count("\n") < 1200
        (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(c["baseline_sbean"], encoding="utf-8")
        (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(c["reference_sbean"], encoding="utf-8")
    (pkg_dir / "baseline.sbean").write_text(cases[0]["baseline_sbean"], encoding="utf-8")
    (pkg_dir / "reference.sbean").write_text(cases[0]["reference_sbean"], encoding="utf-8")
    (pkg_dir / "tests" / "invalid_case1.sbean").write_text(cases[0]["invalid_sbean"], encoding="utf-8")
    (pkg_dir / "tests" / "manifest.json").write_text(
        json.dumps({
            "schema_version": "rtz-challenge-tests-v1",
            "race_id": rid,
            "version": "v1",
            "positive": [f"examples/reference_{c['case_id']}.sbean" for c in cases],
            "negative": ["tests/invalid_case1.sbean"],
        }, indent=2) + "\n",
        encoding="utf-8",
    )

    is_ml = built["source"] == "ml_frontier"
    cases_json: dict[str, Any] = {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": rid,
        "version": "v1",
        "spec_version": 1,
        "activation_status": activation_status,
        "lifecycle_state": "open",
        "difficulty": built["difficulty"],
        "incumbent_provenance": built["incumbent_provenance"],
        "workstream": built["workstream"],
        "checker_family": built["checker_family"],
        "lean_module": built["lean_module"],
        "lean_theorem": built["lean_theorem"],
        "alg_block": built["alg_block"],
        "alg_submode": built["alg_submode"],
        "contract_classification": built["contract_classification"],
        "executable_scope_note": built["executable_scope_note"],
        "scope_disclaimer": built["scope_disclaimer"],
        "equivalence_audit_note": built["equivalence_audit_note"],
        "cases": cases_payload,
    }
    if is_ml:
        cases_json["ml_frontier"] = {
            "ml_id": rid,
            "priority": meta_entry["priority"],
            "wave": "D",
            "workstream": built["workstream"],
            "domain_key": meta_entry["domain_key"],
            "impact_area": meta_entry["impact_area"],
            "difficulty": built["difficulty"],
            "incumbent_provenance": built["incumbent_provenance"],
            "difficulty_tiers": meta_entry["difficulty_tiers"],
            "discovery_levels": meta_entry["discovery_levels"],
            "multi_objective_metrics": meta_entry["multi_objective_metrics"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        }
    (pkg_dir / "cases.json").write_text(json.dumps(cases_json, indent=2) + "\n", encoding="utf-8")

    def _esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    sem_status = "tile_plan_only" if built["checker_family"] in ("CoupledHierarchySchedule", "JointCommComputeSchedule") else "implemented"
    unproved = [
        built["scope_disclaimer"],
        "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model.",
    ]
    toml_lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f'race_id = "{rid}"',
        'version = "v1"',
        f'title = "{_esc(title)}"',
        f'domain = "{built["domain"]}"',
        f'family = "{_esc(meta_entry["domain_key"])}"',
        f'activation_status = "{activation_status}"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 4" if activation_status == "open" else "maturity_level = 3",
        'maturity_label = "COMPETITION_READY"' if activation_status == "open" else 'maturity_label = "FORMALISED"',
        "target_maturity_level = 5" if activation_status == "open" else "target_maturity_level = 4",
        "blockers = []" if activation_status == "open" else 'blockers = ["awaiting_wave_d_open_races_integration"]',
        "",
        "[spec]",
        f'task = "{_esc(meta_entry["why_it_matters"])}"',
        f'required_result = "Exact Lean 4.14.0 verified {built["checker_family"]} artifact for {_esc(title)}."',
        f'contract_ref = "challenges/wave_d/manifest.json#{rid}"',
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f'contract_classification = "{built["contract_classification"]}"',
        f'executable_scope_note = "{_esc(built["executable_scope_note"])}"',
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f'notes = "Clean-room Apache-2.0 Wave D / P1 specification verified in {built["lean_module"]}."',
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

    def _ascii(s: str) -> str:
        return s.replace("\u2014", "--").replace("\u2013", "-").replace("\u00b1", "+/-").encode("ascii", "replace").decode("ascii")

    agent_lines = [
        f"RACE TO ZERO -- {rid} v1 ({_ascii(title)})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"Wave D / P1 ({built['workstream']}): {meta_entry['impact_area']} (Priority {meta_entry['priority']})",
        f"Difficulty: {built['difficulty']} | Incumbent provenance: {built['incumbent_provenance']}",
        f"Contract classification: {built['contract_classification']}",
        f"Executable scope: {_ascii(built['executable_scope_note'])}",
        f"Verifier family: {built['checker_family']} (alg block: {built['alg_block']})",
        f"Lean 4.14.0 theorem: {built['lean_theorem']}",
        f"Work unit (minimize): {_ascii(work_unit)}",
        "spec_version: 1",
        "requires_backward: false",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for c in cases:
        agent_lines.append(
            f"  - {c['case_id']} ({c['difficulty']}): baseline={c['baseline_cost']}, "
            f"shipped_reference={c['reference_cost']} (0 pts), trivial_lb={c['trivial_lower_bound']}"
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
        f"# {rid} (v1) - {title}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **Wave / Workstream:** `D` / `{built['workstream']}` (`{meta_entry['domain_key']}`)",
        f"- **Difficulty / Provenance:** `{built['difficulty']}` / `{built['incumbent_provenance']}`",
        f"- **Contract classification:** `{built['contract_classification']}`",
        f"- **Executable scope:** {built['executable_scope_note']}",
        f"- **Verifier:** `{built['checker_family']}` (`{built['lean_theorem']}`)",
        f"- **Cost metric (minimize):** {work_unit}",
        "",
        "## Frozen Cases",
        "",
        "| Case | Difficulty | Baseline | Shipped Ref (0 pts) | Trivial LB |",
        "|---|---|---:|---:|---:|",
    ]
    for c in cases:
        readme_lines.append(
            f"| `{c['case_id']}` | `{c['difficulty']}` | {c['baseline_cost']} | {c['reference_cost']} | {c['trivial_lower_bound']} |"
        )
    readme_lines.append("")
    (pkg_dir / "README.md").write_text("\n".join(readme_lines), encoding="utf-8")

    return {
        "race_id": rid,
        "title": title,
        "source": built["source"],
        "domain": built["domain"],
        "domain_label": meta_entry["domain_label"],
        "workstream": built["workstream"],
        "checker_family": built["checker_family"],
        "lean_module": built["lean_module"],
        "lean_theorem": built["lean_theorem"],
        "alg_block": built["alg_block"],
        "alg_submode": built["alg_submode"],
        "contract_classification": built["contract_classification"],
        "executable_scope_note": built["executable_scope_note"],
        "scope_disclaimer": built["scope_disclaimer"],
        "equivalence_audit_note": built["equivalence_audit_note"],
        "work_unit": work_unit,
        "requires_backward": False,
        "difficulty": built["difficulty"],
        "incumbent_provenance": built["incumbent_provenance"],
        "generator_digest": gen_digest,
        "package_path": f"challenges/{rid}/v1",
        "cases": cases_payload,
        "trivial_lower_bounds": {c["case_id"]: c["trivial_lower_bound"] for c in cases},
    }


def generate_wave_d(*, write: bool, activation_status: str = "open") -> dict[str, Any]:
    by_id = load_roadmap_by_id()
    summaries = []
    by_cf: Counter[str] = Counter()
    by_diff: Counter[str] = Counter()
    for rid in WAVE_D_IDS:
        built = WAVE_D_BUILDERS[rid]()
        assert len(built["cases"]) == 3, f"{rid}: expected 3 cases"
        by_cf[built["checker_family"]] += 1
        for c in built["cases"]:
            by_diff[c["difficulty"]] += 1
        if write:
            summaries.append(write_wave_d_package(built, by_id[rid], activation_status=activation_status))
        else:
            summaries.append({
                "race_id": rid,
                "checker_family": built["checker_family"],
                "cases": [
                    {
                        "case_id": c["case_id"],
                        "baseline_cost": c["baseline_cost"],
                        "reference_cost": c["reference_cost"],
                        "trivial_lower_bound": c["trivial_lower_bound"],
                    }
                    for c in built["cases"]
                ],
            })
    return {
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "wave_d_family_count": len(WAVE_D_IDS),
        "wave_d_case_count": len(WAVE_D_IDS) * 3,
        "counts_by_checker_family": dict(sorted(by_cf.items())),
        "counts_by_case_difficulty": dict(sorted(by_diff.items())),
        "packages": summaries,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate Wave D + P1 Frontier packages (18 families / 54 cases).")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--check", action="store_true", help="Build and validate in memory without writing.")
    grp.add_argument("--write", action="store_true", help="Write challenges/<ID>/v1/ packages.")
    args = parser.parse_args(argv)
    print(json.dumps(generate_wave_d(write=bool(args.write)), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
