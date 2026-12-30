# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests and prototype checkers for staged v2 successor proposals.

Covers:
1. Determinism, schema, zero collisions vs open_races.json and wave_c/manifest.json,
   security invariants, and frozen v1 immutability for challenges/successors/proposals.json.
2. Exact-rational PolyDAGApprox prototype checker (3-sort type safety, Paterson-Stockmeyer
   and Knuth degree-9/15 reductions, rectangular gram_r vs gram_l asymmetry, peak live
   matrix buffer memory, bimodal spectra, derivative/norm bounds, and BF16 operator-norm
   perturbation model).
3. Exact-integer CausalJointBilinear prototype checker confirming that a synthetic
   dY-leaking decomposition ACCEPTED by ML014 v1's unrestricted BilinearTensor checker
   is strictly REJECTED by CausalJointBilinear (both phase1UsesNoDY and
   forwardUsesOnlyPhase1), while valid Phase-1/Phase-2 splits and legal Phase-1
   intermediate reuse are ACCEPTED.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import random
import re
import unittest

from checkers.families.bilinear_tensor import (
    BilinTensorEntry,
    BilinTerm,
    BilinearTensorCase,
    check_bilinear_tensor,
    compute_bilinear_add_ops,
)
from tools import generate_successors as gs

REPO_ROOT = Path(__file__).resolve().parent.parent


# ===========================================================================
# Prototype Checker 1: PolyDAGApprox (Exact Rational Taylor-1 + Derivative)
# ===========================================================================

@dataclass(frozen=True)
class PolyDAGNode:
    op: str
    sort: str  # "rect" | "gram_l" | "gram_r"
    coeff: Fraction = Fraction(0)
    terms: tuple[tuple[int, Fraction], ...] = ()
    args: tuple[int, ...] = ()


@dataclass(frozen=True)
class PolyDAGSpec:
    m: int
    n: int
    spectral_intervals: tuple[tuple[Fraction, Fraction], ...]
    eps_max: Fraction
    max_deriv: Fraction
    max_intermediate_norm: Fraction
    max_live_mem: int
    max_nodes: int = 48
    max_lin_ops: int = 128
    max_lin_terms_per_node: int = 16
    memory_weight: int = 0
    bf16_u: Fraction | None = None
    bf16_d_eff: int = 0


def _buf_size(sort: str, m: int, n: int) -> int:
    if sort == "rect":
        return m * n
    if sort == "gram_l":
        return m * m
    if sort == "gram_r":
        return n * n
    raise ValueError(f"unknown sort {sort!r}")


def _tm_add(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _tm_scale(
    a: tuple[Fraction, Fraction, Fraction],
    c: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    ac = abs(c)
    return (a[0] * c, a[1] * c, a[2] * ac)


def _tm_mul(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
    r0: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    """Exact 1st-order Taylor-model product on |delta| <= r0."""
    c0 = a[0] * b[0]
    c1 = a[0] * b[1] + a[1] * b[0]
    abs_a = abs(a[0]) + abs(a[1]) * r0
    abs_b = abs(b[0]) + abs(b[1]) * r0
    rem = abs(a[1] * b[1]) * (r0 * r0) + abs_a * b[2] + abs_b * a[2] + a[2] * b[2]
    return (c0, c1, rem)


def _tm_abs_upper(tm: tuple[Fraction, Fraction, Fraction], r0: Fraction) -> Fraction:
    return abs(tm[0]) + abs(tm[1]) * r0 + tm[2]


def _check_partition_covers_union(
    target_intervals: tuple[tuple[Fraction, Fraction], ...],
    cover: list[list[tuple[Fraction, Fraction]]],
) -> tuple[bool, str | None]:
    if len(cover) != len(target_intervals):
        return False, "cover group count must match spectral interval count"
    for idx, ((t_lo, t_hi), sub_ivs) in enumerate(zip(target_intervals, cover)):
        if not sub_ivs:
            return False, f"cover group {idx} is empty"
        if sub_ivs[0][0] > t_lo:
            return False, f"cover group {idx} does not cover lower endpoint {t_lo}"
        if sub_ivs[-1][1] < t_hi:
            return False, f"cover group {idx} does not cover upper endpoint {t_hi}"
        for j, (lo, hi) in enumerate(sub_ivs):
            if hi < lo:
                return False, f"cover group {idx} subinterval {j} inverted"
            if j > 0 and lo > sub_ivs[j - 1][1]:
                return False, f"cover group {idx} has uncovered gap before {lo}"
    return True, None


def eval_polydag_exact_poly(
    nodes: list[PolyDAGNode], out_idx: int, s: Fraction
) -> tuple[bool, Fraction | None, str | None]:
    """Pointwise exact evaluation for quick symbolic identity cross-checks."""
    vals: list[Fraction] = []
    for i, node in enumerate(nodes):
        if node.op == "input":
            if i != 0 or node.sort != "rect":
                return False, None, "input must be node 0 of sort rect"
            vals.append(s)
        elif node.op == "scale_id":
            if node.sort not in ("gram_l", "gram_r"):
                return False, None, "scale_id requires gram_l or gram_r"
            vals.append(node.coeff)
        elif node.op == "lin_comb":
            if not node.terms:
                return False, None, "empty lin_comb"
            acc = Fraction(0)
            for ref, c in node.terms:
                if ref < 0 or ref >= i or nodes[ref].sort != node.sort:
                    return False, None, "invalid lin_comb ref or sort mismatch"
                acc += c * vals[ref]
            vals.append(acc)
        elif node.op in ("gram_right", "gram_left"):
            (a,) = node.args
            if a >= i or nodes[a].sort != "rect":
                return False, None, f"{node.op} requires earlier rect node"
            expected = "gram_r" if node.op == "gram_right" else "gram_l"
            if node.sort != expected:
                return False, None, f"{node.op} sort mismatch"
            vals.append(vals[a] * vals[a])
        elif node.op in ("gram_right_ab", "gram_left_ab"):
            a, b = node.args
            if a >= i or b >= i or nodes[a].sort != "rect" or nodes[b].sort != "rect":
                return False, None, f"{node.op} requires earlier rect nodes"
            expected = "gram_r" if node.op == "gram_right_ab" else "gram_l"
            if node.sort != expected:
                return False, None, f"{node.op} sort mismatch"
            vals.append(vals[a] * vals[b])
        elif node.op == "mul_gg":
            a, b = node.args
            if a >= i or b >= i or nodes[a].sort != nodes[b].sort or nodes[a].sort not in ("gram_l", "gram_r"):
                return False, None, "mul_gg requires matching gram_l or gram_r args"
            if node.sort != nodes[a].sort:
                return False, None, "mul_gg output sort mismatch"
            vals.append(vals[a] * vals[b])
        elif node.op == "mul_gr":
            g, r = node.args
            if g >= i or r >= i or nodes[g].sort != "gram_l" or nodes[r].sort != "rect" or node.sort != "rect":
                return False, None, "mul_gr requires (gram_l, rect) -> rect"
            vals.append(vals[g] * vals[r])
        elif node.op == "mul_rg":
            r, g = node.args
            if r >= i or g >= i or nodes[r].sort != "rect" or nodes[g].sort != "gram_r" or node.sort != "rect":
                return False, None, "mul_rg requires (rect, gram_r) -> rect"
            vals.append(vals[r] * vals[g])
        else:
            return False, None, f"disallowed opcode {node.op!r}"
    if out_idx < 0 or out_idx >= len(nodes) or nodes[out_idx].sort != "rect":
        return False, None, "output node must be rect (odd parity)"
    return True, vals[out_idx], None


def check_poly_dag_approx(
    spec: PolyDAGSpec,
    nodes: list[PolyDAGNode],
    out_idx: int,
    cover: list[list[tuple[Fraction, Fraction]]],
) -> tuple[bool, dict[str, object], str | None]:
    """Prototype verifier for PolyDAGApprox (type safety, costs, memory, enclosures)."""
    if not nodes or len(nodes) > spec.max_nodes:
        return False, {}, f"node count {len(nodes)} out of [1, {spec.max_nodes}]"
    if nodes[0].op != "input" or nodes[0].sort != "rect":
        return False, {}, "node 0 must be input of sort rect"
    if out_idx < 0 or out_idx >= len(nodes) or nodes[out_idx].sort != "rect":
        return False, {}, "output node must have sort rect (enforces odd parity)"

    ok_cov, cov_err = _check_partition_covers_union(spec.spectral_intervals, cover)
    if not ok_cov:
        return False, {}, cov_err

    m, n = spec.m, spec.n
    total_flops = 0
    lin_ops = 0
    last_use = [0] * len(nodes)
    last_use[out_idx] = len(nodes) - 1

    # Static typing, acyclicity, and exact FLOP cost pass.
    for i, node in enumerate(nodes):
        if node.op == "input":
            if i != 0:
                return False, {}, "only node 0 may be input"
        elif node.op == "scale_id":
            if node.sort not in ("gram_l", "gram_r"):
                return False, {}, f"node {i}: scale_id requires gram_l or gram_r"
        elif node.op == "lin_comb":
            if not node.terms or len(node.terms) > spec.max_lin_terms_per_node:
                return False, {}, f"node {i}: lin_comb term count out of bounds"
            lin_ops += max(0, len(node.terms) - 1)
            for ref, _ in node.terms:
                if ref < 0 or ref >= i:
                    return False, {}, f"node {i}: non-causal or out-of-range ref {ref}"
                if nodes[ref].sort != node.sort:
                    return False, {}, f"node {i}: lin_comb sort mismatch on ref {ref}"
                last_use[ref] = max(last_use[ref], i)
        elif node.op == "gram_right":
            if len(node.args) != 1:
                return False, {}, f"node {i}: gram_right expects 1 arg"
            (a,) = node.args
            if a < 0 or a >= i or nodes[a].sort != "rect" or node.sort != "gram_r":
                return False, {}, f"node {i}: gram_right type/acyclic violation"
            total_flops += m * n * n
            last_use[a] = max(last_use[a], i)
        elif node.op == "gram_right_ab":
            if len(node.args) != 2:
                return False, {}, f"node {i}: gram_right_ab expects 2 args"
            a, b = node.args
            if a < 0 or b < 0 or a >= i or b >= i or nodes[a].sort != "rect" or nodes[b].sort != "rect" or node.sort != "gram_r":
                return False, {}, f"node {i}: gram_right_ab type/acyclic violation"
            total_flops += m * n * n
            last_use[a] = max(last_use[a], i)
            last_use[b] = max(last_use[b], i)
        elif node.op == "gram_left":
            if len(node.args) != 1:
                return False, {}, f"node {i}: gram_left expects 1 arg"
            (a,) = node.args
            if a < 0 or a >= i or nodes[a].sort != "rect" or node.sort != "gram_l":
                return False, {}, f"node {i}: gram_left type/acyclic violation"
            total_flops += m * m * n
            last_use[a] = max(last_use[a], i)
        elif node.op == "gram_left_ab":
            if len(node.args) != 2:
                return False, {}, f"node {i}: gram_left_ab expects 2 args"
            a, b = node.args
            if a < 0 or b < 0 or a >= i or b >= i or nodes[a].sort != "rect" or nodes[b].sort != "rect" or node.sort != "gram_l":
                return False, {}, f"node {i}: gram_left_ab type/acyclic violation"
            total_flops += m * m * n
            last_use[a] = max(last_use[a], i)
            last_use[b] = max(last_use[b], i)
        elif node.op == "mul_gg":
            if len(node.args) != 2:
                return False, {}, f"node {i}: mul_gg expects 2 args"
            a, b = node.args
            if a < 0 or b < 0 or a >= i or b >= i:
                return False, {}, f"node {i}: mul_gg non-causal ref"
            if nodes[a].sort != nodes[b].sort or nodes[a].sort not in ("gram_l", "gram_r") or node.sort != nodes[a].sort:
                return False, {}, f"node {i}: mul_gg sort mismatch"
            dim = m if node.sort == "gram_l" else n
            total_flops += dim * dim * dim
            last_use[a] = max(last_use[a], i)
            last_use[b] = max(last_use[b], i)
        elif node.op == "mul_gr":
            if len(node.args) != 2:
                return False, {}, f"node {i}: mul_gr expects 2 args"
            g, r = node.args
            if g < 0 or r < 0 or g >= i or r >= i or nodes[g].sort != "gram_l" or nodes[r].sort != "rect" or node.sort != "rect":
                return False, {}, f"node {i}: mul_gr type/acyclic violation"
            total_flops += m * m * n
            last_use[g] = max(last_use[g], i)
            last_use[r] = max(last_use[r], i)
        elif node.op == "mul_rg":
            if len(node.args) != 2:
                return False, {}, f"node {i}: mul_rg expects 2 args"
            r, g = node.args
            if r < 0 or g < 0 or r >= i or g >= i or nodes[r].sort != "rect" or nodes[g].sort != "gram_r" or node.sort != "rect":
                return False, {}, f"node {i}: mul_rg type/acyclic violation"
            total_flops += m * n * n
            last_use[r] = max(last_use[r], i)
            last_use[g] = max(last_use[g], i)
        else:
            return False, {}, f"node {i}: disallowed opcode {node.op!r}"

    if lin_ops > spec.max_lin_ops:
        return False, {}, f"lin_ops={lin_ops} exceeds max_lin_ops={spec.max_lin_ops}"

    # Deterministic liveness peak memory pass (free after final consumer).
    live: set[int] = set()
    peak_live_mem = 0
    for i, node in enumerate(nodes):
        if node.op == "scale_id":
            continue  # scalar multiple of identity needs no materialized matrix buffer
        live.add(i)
        cur_mem = sum(_buf_size(nodes[v].sort, m, n) for v in live)
        peak_live_mem = max(peak_live_mem, cur_mem)
        for v in list(live):
            if v != out_idx and last_use[v] <= i:
                live.remove(v)
    if peak_live_mem > spec.max_live_mem:
        return False, {"total_flops": total_flops, "peak_live_mem": peak_live_mem}, (
            f"peak_live_mem={peak_live_mem} exceeds max_live_mem={spec.max_live_mem}"
        )

    # BF16/FP16 operator-norm perturbation constant gamma_d.
    gamma_d = Fraction(0)
    if spec.bf16_u is not None and spec.bf16_d_eff > 0:
        du = spec.bf16_d_eff * spec.bf16_u
        if du >= 1:
            return False, {}, "bf16 d_eff * u >= 1 invalid perturbation regime"
        gamma_d = du / (1 - du)

    worst_sup_err = Fraction(0)
    worst_deriv = Fraction(0)
    worst_inter_norm = Fraction(0)
    worst_round_err = Fraction(0)

    for grp in cover:
        for lo, hi in grp:
            m0 = (lo + hi) / 2
            r0 = (hi - lo) / 2
            tms: list[tuple[Fraction, Fraction, Fraction]] = []
            dtms: list[tuple[Fraction, Fraction, Fraction]] = []
            errs: list[Fraction] = []
            for i, node in enumerate(nodes):
                if node.op == "input":
                    tm = (m0, Fraction(1), Fraction(0))
                    dtm = (Fraction(1), Fraction(0), Fraction(0))
                    err = Fraction(0)
                elif node.op == "scale_id":
                    tm = (node.coeff, Fraction(0), Fraction(0))
                    dtm = (Fraction(0), Fraction(0), Fraction(0))
                    err = Fraction(0)
                elif node.op == "lin_comb":
                    tm = (Fraction(0), Fraction(0), Fraction(0))
                    dtm = (Fraction(0), Fraction(0), Fraction(0))
                    err = Fraction(0)
                    for ref, c in node.terms:
                        tm = _tm_add(tm, _tm_scale(tms[ref], c))
                        dtm = _tm_add(dtm, _tm_scale(dtms[ref], c))
                        err += abs(c) * errs[ref]
                else:
                    if node.op in ("gram_right", "gram_left"):
                        a = b = node.args[0]
                    else:
                        a, b = node.args
                    tm = _tm_mul(tms[a], tms[b], r0)
                    dtm = _tm_add(
                        _tm_mul(dtms[a], tms[b], r0),
                        _tm_mul(tms[a], dtms[b], r0),
                    )
                    na = _tm_abs_upper(tms[a], r0)
                    nb = _tm_abs_upper(tms[b], r0)
                    ea, eb = errs[a], errs[b]
                    err = na * eb + nb * ea + ea * eb + gamma_d * (na + ea) * (nb + eb)
                tms.append(tm)
                dtms.append(dtm)
                errs.append(err)
                node_norm = _tm_abs_upper(tm, r0) + err
                worst_inter_norm = max(worst_inter_norm, node_norm)
                if node_norm > spec.max_intermediate_norm:
                    return False, {"node": i, "node_norm": float(node_norm)}, (
                        f"node {i} norm bound {node_norm} exceeds {spec.max_intermediate_norm}"
                    )

            err_tm = _tm_add(tms[out_idx], (Fraction(-1), Fraction(0), Fraction(0)))
            sup_err = _tm_abs_upper(err_tm, r0) + errs[out_idx]
            deriv_u = _tm_abs_upper(dtms[out_idx], r0)
            worst_sup_err = max(worst_sup_err, sup_err)
            worst_deriv = max(worst_deriv, deriv_u)
            worst_round_err = max(worst_round_err, errs[out_idx])
            if sup_err > spec.eps_max:
                return False, {"sup_err": sup_err, "interval": (lo, hi)}, (
                    f"sup_err={sup_err} on [{lo}, {hi}] exceeds eps_max={spec.eps_max}"
                )
            if deriv_u > spec.max_deriv:
                return False, {"max_deriv": deriv_u, "interval": (lo, hi)}, (
                    f"max_deriv={deriv_u} on [{lo}, {hi}] exceeds max_deriv={spec.max_deriv}"
                )

    metrics: dict[str, object] = {
        "total_flops": total_flops,
        "lin_ops": lin_ops,
        "peak_live_mem": peak_live_mem,
        "weighted_cost": total_flops + spec.memory_weight * peak_live_mem,
        "worst_sup_err": worst_sup_err,
        "worst_deriv": worst_deriv,
        "worst_intermediate_norm": worst_inter_norm,
        "worst_round_err": worst_round_err,
    }
    return True, metrics, None


# ===========================================================================
# Prototype Checker 2: CausalJointBilinear (ML014 v2)
# ===========================================================================

def build_ml014_entries(batch: int, in_dim: int, out_dim: int) -> tuple[int, int, int, tuple[BilinTensorEntry, ...]]:
    """Build exact ML014 (Y=XW, dX=dY W^T, dW=X^T dY) index layout matching v1."""
    x_len = batch * in_dim
    w_len = in_dim * out_dim
    dy_len = batch * out_dim
    n_a = x_len + dy_len
    n_b = w_len + dy_len
    n_c = dy_len + x_len + w_len
    entries: list[BilinTensorEntry] = []
    # Y[b, o] = sum_i X[b, i] * W[i, o]
    for b in range(batch):
        for o in range(out_dim):
            c = b * out_dim + o
            for i in range(in_dim):
                entries.append(BilinTensorEntry(b * in_dim + i, i * out_dim + o, c, 1))
    # dX[b, i] = sum_o dY[b, o] * W[i, o]
    for b in range(batch):
        for i in range(in_dim):
            c = dy_len + b * in_dim + i
            for o in range(out_dim):
                entries.append(BilinTensorEntry(x_len + b * out_dim + o, i * out_dim + o, c, 1))
    # dW[i, o] = sum_b X[b, i] * dY[b, o]
    for i in range(in_dim):
        for o in range(out_dim):
            c = dy_len + x_len + i * out_dim + o
            for b in range(batch):
                entries.append(BilinTensorEntry(b * in_dim + i, w_len + b * out_dim + o, c, 1))
    return n_a, n_b, n_c, tuple(entries)


def naive_causal_split(batch: int, in_dim: int, out_dim: int) -> tuple[list[BilinTerm], list[BilinTerm]]:
    x_len = batch * in_dim
    w_len = in_dim * out_dim
    dy_len = batch * out_dim
    p1: list[BilinTerm] = []
    p2: list[BilinTerm] = []
    for b in range(batch):
        for o in range(out_dim):
            c = b * out_dim + o
            for i in range(in_dim):
                p1.append(BilinTerm(((b * in_dim + i, 1),), ((i * out_dim + o, 1),), ((c, 1),)))
    for b in range(batch):
        for i in range(in_dim):
            c = dy_len + b * in_dim + i
            for o in range(out_dim):
                p2.append(BilinTerm(((x_len + b * out_dim + o, 1),), ((i * out_dim + o, 1),), ((c, 1),)))
    for i in range(in_dim):
        for o in range(out_dim):
            c = dy_len + x_len + i * out_dim + o
            for b in range(batch):
                p2.append(BilinTerm(((b * in_dim + i, 1),), ((w_len + b * out_dim + o, 1),), ((c, 1),)))
    return p1, p2


def parse_ml014_v1_terms(path: Path) -> list[BilinTerm]:
    """Read-only parser for frozen ML014 v1 .sbean term list."""
    text = path.read_text(encoding="utf-8")
    term_re = re.compile(r"term\((\[[^\]]*\]),\s*(\[[^\]]*\]),\s*(\[[^\]]*\])\);")
    pair_re = re.compile(r"\((\d+),\s*(-?\d+)\)")
    terms: list[BilinTerm] = []
    for u_s, v_s, w_s in term_re.findall(text):
        u = tuple((int(a), int(b)) for a, b in pair_re.findall(u_s))
        v = tuple((int(a), int(b)) for a, b in pair_re.findall(v_s))
        w = tuple((int(a), int(b)) for a, b in pair_re.findall(w_s))
        terms.append(BilinTerm(u, v, w))
    return terms


def _sparse_in_range(vec: tuple[tuple[int, int], ...], lo: int, hi: int) -> bool:
    return all(lo <= idx < hi for idx, _ in vec)


def _sparse_disjoint_range(vec: tuple[tuple[int, int], ...], lo: int, hi: int) -> bool:
    return all(idx < lo or idx >= hi for idx, _ in vec)


def eval_bilin_slice(terms: list[BilinTerm], x_a: list[int], x_b: list[int], c: int) -> int:
    acc = 0
    for t in terms:
        wc = sum(val for idx, val in t.w if idx == c)
        if wc == 0:
            continue
        ua = sum(val * x_a[idx] for idx, val in t.u)
        vb = sum(val * x_b[idx] for idx, val in t.v)
        acc += wc * ua * vb
    return acc


def check_causal_joint_bilinear(
    batch: int,
    in_dim: int,
    out_dim: int,
    denom: int,
    phase1: list[BilinTerm],
    phase2: list[BilinTerm],
    *,
    max_rank: int,
    max_add_ops: int,
    max_coeff_abs: int = 1000,
    max_denom: int = 1000,
    activation_penalty_weight: int = 0,
    max_saved_activation_slots: int = 128,
) -> tuple[bool, dict[str, int], str | None]:
    """Prototype verifier for CausalJointBilinear (ML014 v2)."""
    x_len = batch * in_dim
    w_len = in_dim * out_dim
    y_len = batch * out_dim
    n_a, n_b, n_c, entries = build_ml014_entries(batch, in_dim, out_dim)

    # Decidable predicate 1: phase1UsesNoDY
    for r, t in enumerate(phase1):
        if not _sparse_in_range(t.u, 0, x_len):
            return False, {}, f"phase1UsesNoDY violated: phase1[{r}].u touches dY index"
        if not _sparse_in_range(t.v, 0, w_len):
            return False, {}, f"phase1UsesNoDY violated: phase1[{r}].v touches dY index"

    # Decidable predicate 2: forwardUsesOnlyPhase1
    for r, t in enumerate(phase2):
        if not _sparse_disjoint_range(t.w, 0, y_len):
            return False, {}, f"forwardUsesOnlyPhase1 violated: phase2[{r}].w writes to forward output Y"

    # Exact algebraic tensor check reusing frozen BilinearTensor checker
    all_terms = phase1 + phase2
    case = BilinearTensorCase(
        race_id="ML014",
        case_id="ML014-v2-proto",
        n_a=n_a,
        n_b=n_b,
        n_c=n_c,
        entries=entries,
        max_rank=max_rank,
        max_add_ops=max_add_ops,
        max_coeff_abs=max_coeff_abs,
        max_denom=max_denom,
    )
    ok, rank, add_ops, err, _ = check_bilinear_tensor(case, denom, all_terms)
    if not ok:
        return False, {}, err

    # Exact activation storage accounting across Phase 1 -> Phase 2 boundary.
    saved_x = {idx for t in phase2 for idx, coeff in t.u if coeff != 0 and 0 <= idx < x_len}
    saved_w = {idx for t in phase2 for idx, coeff in t.v if coeff != 0 and 0 <= idx < w_len}
    saved_p1_prods = sum(
        1 for t in phase1 if any(coeff != 0 and idx >= y_len for idx, coeff in t.w)
    )
    saved_total = len(saved_x) + len(saved_w) + saved_p1_prods
    if saved_total > max_saved_activation_slots:
        return False, {}, f"saved_activation_slots={saved_total} exceeds cap {max_saved_activation_slots}"

    assert rank is not None and add_ops is not None
    metrics = {
        "phase1_rank": len(phase1),
        "phase2_rank": len(phase2),
        "causal_rank": rank,
        "add_ops": add_ops,
        "saved_x_slots": len(saved_x),
        "saved_w_slots": len(saved_w),
        "saved_p1_prod_slots": saved_p1_prods,
        "saved_activation_slots": saved_total,
        "total_cost": rank + activation_penalty_weight * saved_total,
    }
    return True, metrics, None


# ===========================================================================
# Test Suite
# ===========================================================================

def _uniform_partition(lo: Fraction, hi: Fraction, parts: int) -> list[tuple[Fraction, Fraction]]:
    step = (hi - lo) / parts
    return [(lo + step * k, lo + step * (k + 1)) for k in range(parts)]


def _build_muon_quintic_dag(steps: int, *, use_gram_left: bool = False) -> list[PolyDAGNode]:
    """Build exact Muon quintic p(s) = 3.4445 s - 4.7750 s^3 + 2.0315 s^5."""
    a = Fraction(34445, 10000)
    b = Fraction(-47750, 10000)
    c = Fraction(20315, 10000)
    nodes: list[PolyDAGNode] = [PolyDAGNode("input", "rect")]
    cur = 0
    gram_sort = "gram_l" if use_gram_left else "gram_r"
    gram_op = "gram_left" if use_gram_left else "gram_right"
    mul_op = "mul_gr" if use_gram_left else "mul_rg"
    for _ in range(steps):
        g_idx = len(nodes)
        nodes.append(PolyDAGNode(gram_op, gram_sort, args=(cur,)))
        g2_idx = len(nodes)
        nodes.append(PolyDAGNode("mul_gg", gram_sort, args=(g_idx, g_idx)))
        id_idx = len(nodes)
        nodes.append(PolyDAGNode("scale_id", gram_sort, coeff=Fraction(1)))
        poly_idx = len(nodes)
        nodes.append(
            PolyDAGNode(
                "lin_comb",
                gram_sort,
                terms=((id_idx, a), (g_idx, b), (g2_idx, c)),
            )
        )
        out_idx = len(nodes)
        if use_gram_left:
            nodes.append(PolyDAGNode(mul_op, "rect", args=(poly_idx, cur)))
        else:
            nodes.append(PolyDAGNode(mul_op, "rect", args=(cur, poly_idx)))
        cur = out_idx
    return nodes


class TestSuccessorProposalsManifest(unittest.TestCase):
    def test_proposals_json_exists_deterministic_and_valid(self) -> None:
        self.assertTrue(gs.OUTPUT_PATH.is_file())
        doc = gs.build_document()
        errors = gs.validate_document(doc)
        self.assertEqual(errors, [])
        on_disk = gs.OUTPUT_PATH.read_text(encoding="utf-8")
        self.assertEqual(on_disk, gs._render_json(doc))
        self.assertEqual(doc["status"], "staged_proposal")
        self.assertIs(doc["active"], False)
        self.assertIs(doc["auto_activate"], False)
        self.assertGreaterEqual(doc["proposal_count"], 3)

    def test_flagship_proposals_and_readiness(self) -> None:
        doc = json.loads(gs.OUTPUT_PATH.read_text(encoding="utf-8"))
        by_id = {p["proposal_id"]: p for p in doc["proposals"]}
        for pid in ("ML061-v2-polydag", "ML062-v2-polydag", "ML014-v2-causal-bilinear"):
            self.assertIn(pid, by_id)
            self.assertEqual(by_id[pid]["readiness_status"], "ready_for_lean_formalization")
            self.assertTrue(by_id[pid]["preserves_v1_immutable"])
            self.assertFalse(by_id[pid]["active"])
        for pid in (
            "ML042-v2-hadamard-conference",
            "ML005-v2-heldout-ternary",
            "ML034-v2-heldout-int4",
            "A01-v2-live-range-attn",
            "O02-v2-general-topk-cert",
            "H08-v2-scaled-pebbling",
        ):
            self.assertIn(pid, by_id)
            self.assertEqual(by_id[pid]["readiness_status"], "design_stage")

    def test_zero_collisions_with_open_and_wave_c(self) -> None:
        doc = json.loads(gs.OUTPUT_PATH.read_text(encoding="utf-8"))
        open_races = json.loads(gs.OPEN_RACES_PATH.read_text(encoding="utf-8"))
        wave_c = json.loads(gs.WAVE_C_MANIFEST_PATH.read_text(encoding="utf-8"))
        open_rv = {(r["race_id"], r["version"]) for r in open_races["races"]}
        open_cases = {c["case_id"] for r in open_races["races"] for c in r["cases"]}
        wc_versions = {(f["race_id"], "v1") for f in wave_c["families"]}
        wc_cases = {c["case_id"] for f in wave_c["families"] for c in f["cases"]}
        for p in doc["proposals"]:
            self.assertNotIn((p["race_id"], p["version"]), open_rv)
            self.assertNotIn((p["race_id"], p["version"]), wc_versions)
            for c in p["cases"]:
                self.assertNotIn(c["case_id"], open_cases)
                self.assertNotIn(c["case_id"], wc_cases)

    def test_frozen_v1_challenges_intact_and_open(self) -> None:
        doc = json.loads(gs.OUTPUT_PATH.read_text(encoding="utf-8"))
        open_races = json.loads(gs.OPEN_RACES_PATH.read_text(encoding="utf-8"))
        open_by_id = {r["race_id"]: r for r in open_races["races"]}
        for p in doc["proposals"]:
            rid = p["race_id"]
            v1_cases = REPO_ROOT / "challenges" / rid / "v1" / "cases.json"
            self.assertTrue(v1_cases.is_file())
            self.assertEqual(p["v1_snapshot"]["v1_cases_sha256"], gs._sha256_file(v1_cases))
            self.assertIn(rid, open_by_id)
            self.assertEqual(open_by_id[rid]["version"], "v1")
            self.assertEqual(open_by_id[rid]["spec_version"], 1)
            self.assertEqual(open_by_id[rid]["activation_status"], "open")

    def test_validator_rejects_security_and_collision_mutations(self) -> None:
        base = gs.build_document()
        # Mutation 1: flip active=True on a proposal
        m1 = copy.deepcopy(base)
        m1["proposals"][0]["active"] = True
        self.assertTrue(gs.validate_document(m1))
        # Mutation 2: allow arbitrary code execution
        m2 = copy.deepcopy(base)
        m2["proposals"][0]["security_invariants"]["arbitrary_code_execution"] = True
        self.assertTrue(gs.validate_document(m2))
        # Mutation 3: collide with open race ML061 v1
        m3 = copy.deepcopy(base)
        m3["proposals"][0]["version"] = "v1"
        m3["proposals"][0]["spec_version"] = 1
        self.assertTrue(gs.validate_document(m3))
        # Mutation 4: overlap with Wave C family ML003
        m4 = copy.deepcopy(base)
        m4["proposals"][0]["race_id"] = "ML003"
        self.assertTrue(gs.validate_document(m4))
        # Mutation 5: claim GPU speedup from proxy metric
        m5 = copy.deepcopy(base)
        m5["proposals"][1]["security_invariants"]["claims_gpu_speedup_from_proxy_metric"] = True
        self.assertTrue(gs.validate_document(m5))


class TestPolyDAGApproxPrototype(unittest.TestCase):
    def test_knuth_degree9_uses_4_matmuls_vs_v1_5(self) -> None:
        # P_4(t) = 1 + 2t + (t^2 + 3t) + (t^2 + 3t)*((t^2 + 3t) + 5 + 4t)
        #        = 1 + 2t + 6h + 4t*h + h^2, where h = t*(t+3), t = s^2
        # Expanded: 1 + 20t + 26t^2 + 10t^3 + t^4 -> degree 9 in s!
        # Uses ONLY 4 matmuls (gram_right, H=G*(G+3I), K=H*(H+5I+4G), X*P) vs v1's (9+1)/2 = 5!
        nodes = [
            PolyDAGNode("input", "rect"),                                         # 0: X
            PolyDAGNode("gram_right", "gram_r", args=(0,)),                       # 1: G = X^T X (m*n^2)
            PolyDAGNode("scale_id", "gram_r", coeff=Fraction(1)),                 # 2: I
            PolyDAGNode("lin_comb", "gram_r", terms=((1, Fraction(1)), (2, Fraction(3)))),  # 3: G + 3I
            PolyDAGNode("mul_gg", "gram_r", args=(1, 3)),                         # 4: H = G*(G+3I) (n^3)
            PolyDAGNode("lin_comb", "gram_r", terms=((4, Fraction(1)), (1, Fraction(4)), (2, Fraction(5)))),  # 5: H+4G+5I
            PolyDAGNode("mul_gg", "gram_r", args=(4, 5)),                         # 6: K = H*(H+4G+5I) (n^3)
            PolyDAGNode("lin_comb", "gram_r", terms=((2, Fraction(1)), (1, Fraction(2)), (4, Fraction(1)), (6, Fraction(1)))),  # 7: P
            PolyDAGNode("mul_rg", "rect", args=(0, 7)),                           # 8: X*P (m*n^2)
        ]
        for s in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(-1, 3)):
            ok, val, err = eval_polydag_exact_poly(nodes, 8, s)
            self.assertTrue(ok, err)
            t = s * s
            expected = s * (1 + 20 * t + 27 * t**2 + 10 * t**3 + t**4)
            self.assertEqual(val, expected)
        # Verify exact matmul cost = 4 (strictly below CertifiedPolyApprox v1's 5).
        spec = PolyDAGSpec(
            m=1,
            n=1,
            spectral_intervals=((Fraction(1, 2), Fraction(1, 2)),),
            eps_max=Fraction(100),
            max_deriv=Fraction(500),
            max_intermediate_norm=Fraction(100),
            max_live_mem=6,
        )
        ok, metrics, err = check_poly_dag_approx(spec, nodes, 8, [[(Fraction(1, 2), Fraction(1, 2))]])
        self.assertTrue(ok, err)
        self.assertEqual(metrics["total_flops"], 4)

    def test_paterson_stockmeyer_degree15_uses_6_matmuls_vs_naive_8(self) -> None:
        # P_7(G) = (1 + G + G^2 + G^3) + G^4 * (1 + G + G^2 + G^3) in 6 matmuls vs naive 8!
        nodes = [
            PolyDAGNode("input", "rect"),                                         # 0: X
            PolyDAGNode("gram_right", "gram_r", args=(0,)),                       # 1: G   (1)
            PolyDAGNode("mul_gg", "gram_r", args=(1, 1)),                         # 2: G^2 (2)
            PolyDAGNode("mul_gg", "gram_r", args=(1, 2)),                         # 3: G^3 (3)
            PolyDAGNode("mul_gg", "gram_r", args=(2, 2)),                         # 4: G^4 (4)
            PolyDAGNode("scale_id", "gram_r", coeff=Fraction(1)),                 # 5: I
            PolyDAGNode("lin_comb", "gram_r", terms=((5, Fraction(1)), (1, Fraction(1)), (2, Fraction(1)), (3, Fraction(1)))),  # 6: A
            PolyDAGNode("mul_gg", "gram_r", args=(4, 6)),                         # 7: G^4*A (5)
            PolyDAGNode("lin_comb", "gram_r", terms=((6, Fraction(1)), (7, Fraction(1)))),  # 8: P
            PolyDAGNode("mul_rg", "rect", args=(0, 8)),                           # 9: X*P (6)
        ]
        for s in (Fraction(1, 4), Fraction(1, 2), Fraction(-1, 2)):
            ok, val, err = eval_polydag_exact_poly(nodes, 9, s)
            self.assertTrue(ok, err)
            t = s * s
            expected = s * sum(t**k for k in range(8))
            self.assertEqual(val, expected)
        spec = PolyDAGSpec(
            m=1,
            n=1,
            spectral_intervals=((Fraction(1, 4), Fraction(1, 4)),),
            eps_max=Fraction(10),
            max_deriv=Fraction(50),
            max_intermediate_norm=Fraction(10),
            max_live_mem=6,
        )
        ok, metrics, err = check_poly_dag_approx(spec, nodes, 9, [[(Fraction(1, 4), Fraction(1, 4))]])
        self.assertTrue(ok, err)
        self.assertEqual(metrics["total_flops"], 6)

    def test_rectangular_gram_right_vs_left_asymmetry(self) -> None:
        # 1 quintic step on tall m=4, n=1 matrix.
        # gram_r: 4 + 1 + 4 = 9 FLOPs, peak live = 4 (X) + 1 (P) + 4 (Y) = 9 elems.
        # gram_l: 16 + 64 + 16 = 96 FLOPs, peak live = 4 (X) + 16 (G) + 16 (G^2) + 16 (P) = 52 elems.
        cover = [_uniform_partition(Fraction(1, 2), Fraction(1), 8)]
        nodes_r = _build_muon_quintic_dag(1, use_gram_left=False)
        spec_r = PolyDAGSpec(
            m=4,
            n=1,
            spectral_intervals=((Fraction(1, 2), Fraction(1)),),
            eps_max=Fraction(1, 2),
            max_deriv=Fraction(10),
            max_intermediate_norm=Fraction(4),
            max_live_mem=9,
        )
        ok_r, m_r, err_r = check_poly_dag_approx(spec_r, nodes_r, len(nodes_r) - 1, cover)
        self.assertTrue(ok_r, err_r)
        self.assertEqual(m_r["total_flops"], 9)
        self.assertEqual(m_r["peak_live_mem"], 9)

        nodes_l = _build_muon_quintic_dag(1, use_gram_left=True)
        spec_l = PolyDAGSpec(
            m=4,
            n=1,
            spectral_intervals=((Fraction(1, 2), Fraction(1)),),
            eps_max=Fraction(1, 2),
            max_deriv=Fraction(10),
            max_intermediate_norm=Fraction(4),
            max_live_mem=52,
        )
        ok_l, m_l, err_l = check_poly_dag_approx(spec_l, nodes_l, len(nodes_l) - 1, cover)
        self.assertTrue(ok_l, err_l)
        self.assertEqual(m_l["total_flops"], 96)
        self.assertEqual(m_l["peak_live_mem"], 52)
        self.assertGreater(m_l["total_flops"], 10 * m_r["total_flops"])

        # Tight memory cap rejects gram_l while accepting gram_r.
        ok_l_cap, _, err_l_cap = check_poly_dag_approx(spec_r, nodes_l, len(nodes_l) - 1, cover)
        self.assertFalse(ok_l_cap)
        self.assertIn("peak_live_mem", err_l_cap or "")

    def test_bimodal_spectrum_and_stability_and_bf16_checks(self) -> None:
        nodes = _build_muon_quintic_dag(2, use_gram_left=False)
        bimodal = ((Fraction(3, 10), Fraction(4, 10)), (Fraction(7, 10), Fraction(1)))
        good_cover = [
            _uniform_partition(Fraction(3, 10), Fraction(4, 10), 8),
            _uniform_partition(Fraction(7, 10), Fraction(1), 12),
        ]
        spec = PolyDAGSpec(
            m=1,
            n=1,
            spectral_intervals=bimodal,
            eps_max=Fraction(45, 100),
            max_deriv=Fraction(20),
            max_intermediate_norm=Fraction(4),
            max_live_mem=4,
        )
        ok, metrics, err = check_poly_dag_approx(spec, nodes, len(nodes) - 1, good_cover)
        self.assertTrue(ok, err)
        self.assertEqual(metrics["total_flops"], 6)

        # Reject gap in cover partition.
        bad_cover = [
            _uniform_partition(Fraction(3, 10), Fraction(4, 10), 8),
            [(Fraction(7, 10), Fraction(8, 10)), (Fraction(85, 100), Fraction(1))],
        ]
        ok_gap, _, err_gap = check_poly_dag_approx(spec, nodes, len(nodes) - 1, bad_cover)
        self.assertFalse(ok_gap)
        self.assertIn("gap", err_gap or "")

        # Reject derivative bound violation.
        tight_deriv = PolyDAGSpec(**{**spec.__dict__, "max_deriv": Fraction(1, 2)})
        ok_d, _, err_d = check_poly_dag_approx(tight_deriv, nodes, len(nodes) - 1, good_cover)
        self.assertFalse(ok_d)
        self.assertIn("max_deriv", err_d or "")

        # Reject intermediate norm overflow.
        tight_norm = PolyDAGSpec(**{**spec.__dict__, "max_intermediate_norm": Fraction(1)})
        ok_n, _, err_n = check_poly_dag_approx(tight_norm, nodes, len(nodes) - 1, good_cover)
        self.assertFalse(ok_n)
        self.assertIn("norm bound", err_n or "")

        # BF16 operator-norm perturbation bound: small d_eff passes, larger d_eff fails.
        bf16_ok = PolyDAGSpec(**{**spec.__dict__, "bf16_u": Fraction(1, 128), "bf16_d_eff": 1, "eps_max": Fraction(2), "max_intermediate_norm": Fraction(6)})
        ok_bf, m_bf, err_bf = check_poly_dag_approx(bf16_ok, nodes, len(nodes) - 1, good_cover)
        self.assertTrue(ok_bf, err_bf)
        self.assertGreater(m_bf["worst_round_err"], 0)

        bf16_fail = PolyDAGSpec(**{**spec.__dict__, "bf16_u": Fraction(1, 128), "bf16_d_eff": 16, "eps_max": Fraction(2), "max_intermediate_norm": Fraction(6)})
        ok_bff, _, _ = check_poly_dag_approx(bf16_fail, nodes, len(nodes) - 1, good_cover)
        self.assertFalse(ok_bff)

    def test_polydag_rejects_type_and_cycle_violations(self) -> None:
        cover = [[(Fraction(1, 2), Fraction(1))]]
        spec = PolyDAGSpec(
            m=1, n=1, spectral_intervals=((Fraction(1, 2), Fraction(1)),),
            eps_max=Fraction(10), max_deriv=Fraction(10), max_intermediate_norm=Fraction(10), max_live_mem=10,
        )
        # Returning gram_r (even parity!) as output must fail.
        even_out = [PolyDAGNode("input", "rect"), PolyDAGNode("gram_right", "gram_r", args=(0,))]
        ok_even, _, err_even = check_poly_dag_approx(spec, even_out, 1, cover)
        self.assertFalse(ok_even)
        self.assertIn("odd parity", err_even or "")

        # Mixing gram_l and gram_r in mul_gg must fail.
        bad_mix = [
            PolyDAGNode("input", "rect"),
            PolyDAGNode("gram_left", "gram_l", args=(0,)),
            PolyDAGNode("gram_right", "gram_r", args=(0,)),
            PolyDAGNode("mul_gg", "gram_r", args=(1, 2)),
            PolyDAGNode("mul_rg", "rect", args=(0, 3)),
        ]
        ok_mix, _, err_mix = check_poly_dag_approx(spec, bad_mix, 4, cover)
        self.assertFalse(ok_mix)
        self.assertIn("sort mismatch", err_mix or "")

        # Self/forward reference must fail.
        bad_cyc = [PolyDAGNode("input", "rect"), PolyDAGNode("gram_right", "gram_r", args=(1,)), PolyDAGNode("mul_rg", "rect", args=(0, 1))]
        ok_cyc, _, err_cyc = check_poly_dag_approx(spec, bad_cyc, 2, cover)
        self.assertFalse(ok_cyc)
        self.assertIn("type/acyclic", err_cyc or "")


class TestCausalJointBilinearPrototype(unittest.TestCase):
    def test_ml014_v1_strassen_reference_passes_causal_contract(self) -> None:
        v1_ref = REPO_ROOT / "challenges" / "ML014" / "v1" / "reference.sbean"
        terms = parse_ml014_v1_terms(v1_ref)
        self.assertEqual(len(terms), 21)
        p1, p2 = terms[:7], terms[7:]
        ok, metrics, err = check_causal_joint_bilinear(
            2, 2, 2, 1, p1, p2, max_rank=24, max_add_ops=246
        )
        self.assertTrue(ok, err)
        self.assertEqual(metrics["phase1_rank"], 7)
        self.assertEqual(metrics["phase2_rank"], 14)
        self.assertEqual(metrics["causal_rank"], 21)
        self.assertEqual(metrics["saved_x_slots"], 4)
        self.assertEqual(metrics["saved_w_slots"], 4)
        self.assertEqual(metrics["saved_p1_prod_slots"], 0)
        self.assertEqual(metrics["saved_activation_slots"], 8)

        # Verify causal forward invariance over random dY vectors.
        rng = random.Random(42)
        x = [rng.randint(-5, 5) for _ in range(4)]
        w = [rng.randint(-5, 5) for _ in range(4)]
        dy1 = [rng.randint(-5, 5) for _ in range(4)]
        dy2 = [rng.randint(-5, 5) for _ in range(4)]
        y1 = [eval_bilin_slice(p1, x + dy1, w + dy1, c) for c in range(4)]
        y2 = [eval_bilin_slice(p1, x + dy2, w + dy2, c) for c in range(4)]
        self.assertEqual(y1, y2)

    def test_naive_causal_splits_for_all_proposed_shapes(self) -> None:
        expected = [
            (2, 2, 2, 24, 246),
            (2, 3, 2, 36, 254),
            (2, 3, 3, 54, 408),
            (3, 2, 4, 72, 640),
        ]
        for b, i, o, max_rank, max_add_ops in expected:
            p1, p2 = naive_causal_split(b, i, o)
            ok, metrics, err = check_causal_joint_bilinear(
                b, i, o, 1, p1, p2, max_rank=max_rank, max_add_ops=max_add_ops
            )
            self.assertTrue(ok, f"({b},{i},{o}): {err}")
            self.assertEqual(metrics["causal_rank"], 3 * b * i * o)
            self.assertEqual(metrics["phase1_rank"], b * i * o)
            self.assertEqual(metrics["phase2_rank"], 2 * b * i * o)

    def test_synthetic_dy_leaking_term_accepted_by_v1_rejected_by_v2(self) -> None:
        # Start from ML014 v1's valid 21-term Strassen (2,2,2) split (7 fwd + 14 bwd = 21 <= 24).
        # Add a synthetic dY-leaking pair into Y_0 (c=0) that cancels identically at Y_0:
        #   leaked_term = (X_0 + dY_0) * W_0 -> +Y_0
        #   cancel_term = -dY_0 * W_0        -> -Y_0 (replaces X_0 * W_0 style flow)
        # Specifically: add +dY_0 * W_0 to Y_0 via leaked_term = (X_0 + dY_0) * W_0 -> Y_0,
        # and subtract dY_0 * W_0 via cancel_term = dY_0 * W_0 -> -Y_0, keeping total rank 23 <= 24.
        # Polynomial sums are IDENTICAL (Y_0 = X_0*W_0), yet dY_0 is required to compute leaked_term!
        v1_ref = REPO_ROOT / "challenges" / "ML014" / "v1" / "reference.sbean"
        terms = parse_ml014_v1_terms(v1_ref)
        p1, p2 = terms[:7], terms[7:]
        # Add leaked_term (+dY_0*W_0) and cancel_term (-dY_0*W_0) both writing to Y_0 (c=0)
        # and cross-cancelling in the stacked decomposition (total rank = 23 <= 24!).
        # To also leak across fwd->bwd, use p1_naive+p2_naive style on Y_0=X_0*W_0, dX_0=dY_0*W_0:
        leaked_term = BilinTerm(
            u=((0, 1), (4, 1)),  # X_0 + dY_0 (index 4 is dY_0!)
            v=((0, 1),),         # W_0
            w=((0, 1), (4, 1)),  # Y_0 (c=0) AND dX_0 (c=4)
        )
        cancel_y = BilinTerm(
            u=((4, 1),),         # dY_0
            v=((0, 1),),         # W_0
            w=((0, -1),),        # -Y_0 (cancels dY_0*W_0 leakage in Y_0)
        )
        cancel_dx = BilinTerm(
            u=((0, 1),),         # X_0
            v=((0, 1),),         # W_0
            w=((4, -1),),        # -dX_0 (cancels X_0*W_0 leakage in dX_0)
        )
        # Replace one copy of (X_0*W_0 -> Y_0) by adding (leaked_term + cancel_y + cancel_dx - X_0*W_0)
        # Actually simplest zero-residual construction of rank 23 <= 24:
        # start from 21-term Strassen, add leaked_pair (m_a = (X_0 + dY_0)*W_0 -> +Y_0, m_b = dY_0*W_0 -> -Y_0)
        # plus m_c = X_0*W_0 -> -Y_0 => net residual == 0 everywhere, rank = 24 <= 24!
        # Wait: even cleaner, m_a = (X_0 + dY_0)*W_0 -> (+Y_0, +dX_0), m_b = dY_0*W_0 -> -Y_0, m_c = X_0*W_0 -> (-Y_0, -dX_0):
        # net contribution to Y_0 = (X_0*W_0 + dY_0*W_0) - dY_0*W_0 - X_0*W_0 = 0!
        # net contribution to dX_0 = (X_0*W_0 + dY_0*W_0) - X_0*W_0 = dY_0*W_0? Better: make net 0 on BOTH Y_0 and dX_0!
        leaked_bundle = [
            leaked_term,
            cancel_y,
            cancel_dx,
            BilinTerm(u=((0, 1),), v=((0, 1),), w=((0, -1),)),
            # Subtract dY_0*W_0 from dX_0 so net contribution of leaked_bundle is strictly 0 on every slice.
            BilinTerm(u=((4, 1),), v=((0, 1),), w=((4, -1),)),
        ]
        # Total rank = 21 + 5 = 26 -> verify against a 26-rank v1 contract (same ML014-1 tensor!)
        # AND separately verify rank-23 (<= 24!) purely-in-Y leak using (X_0+dY_0)*W_0 - X_0*W_0 - dY_0*W_0:
        leaked_y_only = [
            BilinTerm(u=((0, 1), (4, 1)), v=((0, 1),), w=((0, 1),)),
            BilinTerm(u=((4, 1),), v=((0, 1),), w=((0, -1),)),
            BilinTerm(u=((0, 1),), v=((0, 1),), w=((0, -1),)),
        ]
        leaked_all_24 = leaked_y_only + p1 + p2
        self.assertEqual(len(leaked_all_24), 24)

        # 1) Unrestricted ML014 v1 BilinearTensor checker ACCEPTS the dY-leaking plan (rank 24 <= max_rank 24)!
        n_a, n_b, n_c, entries = build_ml014_entries(2, 2, 2)
        v1_case = BilinearTensorCase(
            race_id="ML014",
            case_id="ML014-1",
            n_a=n_a,
            n_b=n_b,
            n_c=n_c,
            entries=entries,
            max_rank=24,
            max_add_ops=246,
            max_coeff_abs=1000,
            max_denom=1000,
        )
        v1_ok, v1_rank, _, v1_err, _ = check_bilinear_tensor(v1_case, 1, leaked_all_24)
        self.assertTrue(v1_ok, f"Expected unrestricted v1 to accept synthetic leak: {v1_err}")
        self.assertEqual(v1_rank, 24)

        # Also check the cross-(Y, dX) leaking bundle is algebraically exact on v1 (max_rank=26).
        v1_case_26 = BilinearTensorCase(**{**v1_case.__dict__, "max_rank": 26})
        v1_ok_26, _, _, v1_err_26, _ = check_bilinear_tensor(v1_case_26, 1, leaked_bundle + p1 + p2)
        self.assertTrue(v1_ok_26, f"Expected unrestricted v1 to accept cross-(Y,dX) leak: {v1_err_26}")

        # 2) CausalJointBilinear REJECTS it if placed in phase1 (phase1UsesNoDY)!
        ok_p1, _, err_p1 = check_causal_joint_bilinear(
            2, 2, 2, 1,
            leaked_y_only + p1,
            p2,
            max_rank=24,
            max_add_ops=246,
        )
        self.assertFalse(ok_p1)
        self.assertIn("phase1UsesNoDY", err_p1 or "")

        # 3) CausalJointBilinear REJECTS it if placed in phase2 (forwardUsesOnlyPhase1)!
        ok_p2, _, err_p2 = check_causal_joint_bilinear(
            2, 2, 2, 1,
            p1,
            leaked_y_only + p2,
            max_rank=24,
            max_add_ops=246,
        )
        self.assertFalse(ok_p2)
        self.assertIn("forwardUsesOnlyPhase1", err_p2 or "")

        # 4) Cross-(Y, dX) leak rejected in BOTH phases too!
        ok_x1, _, err_x1 = check_causal_joint_bilinear(
            2, 2, 2, 1, leaked_bundle + p1, p2, max_rank=26, max_add_ops=246
        )
        self.assertFalse(ok_x1)
        self.assertIn("phase1UsesNoDY", err_x1 or "")
        ok_x2, _, err_x2 = check_causal_joint_bilinear(
            2, 2, 2, 1, p1, leaked_bundle + p2, max_rank=26, max_add_ops=246
        )
        self.assertFalse(ok_x2)
        self.assertIn("forwardUsesOnlyPhase1", err_x2 or "")

        # 5) Also reject dY leakage on the v (xB) side in phase1 (dy_b_range starts at 4).
        leaked_v = BilinTerm(u=((0, 1),), v=((0, 1), (4, 1)), w=((0, 1),))
        cancel_v = BilinTerm(u=((0, 1),), v=((4, 1),), w=((0, -1),))
        ok_v, _, err_v = check_causal_joint_bilinear(
            2, 2, 2, 1,
            [leaked_v, cancel_v] + p1,
            p2,
            max_rank=24,
            max_add_ops=260,
        )
        self.assertFalse(ok_v)
        self.assertIn("phase1UsesNoDY", err_v or "")

    def test_valid_phase1_intermediate_reuse_is_accepted_and_charged(self) -> None:
        # Valid causal reuse: p1[0] = X_0 * W_0 writes to BOTH Y_0 (c=0) AND dX_0 (c=4),
        # while p2 cancels X_0 * W_0 out of dX_0 (using only Phase-2-legal X_0, W_0).
        p1, p2 = naive_causal_split(2, 2, 2)
        p1_reuse = [BilinTerm(((0, 1),), ((0, 1),), ((0, 1), (4, 1)))] + p1[1:]
        p2_reuse = p2 + [BilinTerm(((0, 1),), ((0, 1),), ((4, -1),))]
        ok, metrics, err = check_causal_joint_bilinear(
            2, 2, 2, 1, p1_reuse, p2_reuse, max_rank=26, max_add_ops=260
        )
        self.assertTrue(ok, err)
        self.assertEqual(metrics["saved_p1_prod_slots"], 1)
        self.assertEqual(metrics["saved_activation_slots"], 9)

        # Exceeding max_saved_activation_slots rejects the submission.
        ok_cap, _, err_cap = check_causal_joint_bilinear(
            2, 2, 2, 1, p1_reuse, p2_reuse,
            max_rank=26, max_add_ops=260, max_saved_activation_slots=8
        )
        self.assertFalse(ok_cap)
        self.assertIn("saved_activation_slots", err_cap or "")

    def test_activation_penalty_variant_and_bad_residual_rejection(self) -> None:
        p1, p2 = naive_causal_split(2, 3, 3)
        ok, metrics, err = check_causal_joint_bilinear(
            2, 3, 3, 1, p1, p2,
            max_rank=54, max_add_ops=408,
            activation_penalty_weight=1, max_saved_activation_slots=24,
        )
        self.assertTrue(ok, err)
        self.assertEqual(metrics["saved_activation_slots"], 15)  # 6 (X) + 9 (W)
        self.assertEqual(metrics["total_cost"], 69)

        # Drop one term -> wrong algebraic residual must fail.
        ok_bad, _, _ = check_causal_joint_bilinear(
            2, 3, 3, 1, p1[:-1], p2, max_rank=54, max_add_ops=408
        )
        self.assertFalse(ok_bad)


if __name__ == "__main__":
    unittest.main()
