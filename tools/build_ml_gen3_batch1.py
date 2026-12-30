#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and Lean 4.14.0 verifier for ML Frontier Gen III Batch 1.

Generates 5 cleanly staged, non-duplicate families (15 cases: Intermediate / Advanced / Expert)
reusing existing pure-core Lean 4.14.0 checkers with ZERO Lean modifications and ZERO edits to
open_races.json, readiness_matrix.json, licence_provenance.json, headroom_report.json,
events/ledger.jsonl, or snapshot.json:

  - ML117 v1 (ArithmeticCircuit / dag, linear)       -- Winograd F(4,3) Bt, F(2x2,3x3) 2D Bt, F(6,3) Bt
  - ML120 v1 (ArithmeticCircuit / dag, linear)       -- Structured 2:4 sparse GEMM recombination circuits
  - ML122 v1 (FusionRematDAG / fusion_remat_dag)     -- Joint LoRA forward/backward checkpointing DAG
  - ML126 v1 (QuantizedLinear / quant_linear)        -- Asymmetric INT2 group-quantized GEMV w/ shared zero-point
  - ML113 v1 (MemorySchedule / memsched)             -- Multi-layer shared-prefix paged KV radix-tree schedule

Note: ML114 (DynamicMaskCover speculative decoding tree-verification mask cover) is DEFERRED
because DynamicMaskCover.lean cannot represent arbitrary depth>=2 branched draft-tree ancestor
masks without sibling leakage, and the closest expressible doc-id forest mask is already
shipped as ML105 v1.

Usage:
    python3 tools/build_ml_gen3_batch1.py --write
    python3 tools/build_ml_gen3_batch1.py --verify-lean
    python3 tools/build_ml_gen3_batch1.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd, lcm
import os
from pathlib import Path
import random
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    simulate_fusion_remat_dag,
)
from checkers.families.memory_schedule import (
    MemNodeSpec,
    MemoryScheduleCase,
    simulate_mem_schedule,
)
from checkers.families.quantized_linear import (
    MAX_QUANT_OPS,
    QuantizedLinearCase,
    simulate_quant_linear_dag,
)

GENERATOR_ID = "ml_gen3_batch1_builder"
GENERATOR_VERSION = "1.0.0"
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


# ---------------------------------------------------------------------------
# Generic helpers (pure ASCII output for linter compliance)
# ---------------------------------------------------------------------------

def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_text(json.dumps(obj, sort_keys=True, separators=(",", ":")))


def _write_json(path: Path, doc: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def _fmt_hdr(race_id: str, spec_version: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


def _toml_scalar(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        escaped = (
            value.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{escaped}"'
    if isinstance(value, list):
        return "[" + ", ".join(_toml_scalar(x) for x in value) + "]"
    raise ValueError(f"Unsupported TOML scalar: {value!r}")


def _render_challenge_toml(
    fam: dict[str, Any],
    *,
    maturity_level: int,
    maturity_label: str,
) -> str:
    ver = fam["version"]
    lines: list[str] = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_scalar(fam['race_id'])}",
        f"version = {_toml_scalar(ver)}",
        f"title = {_toml_scalar(fam['title'])}",
        'domain = "ml"',
        f"family = {_toml_scalar(fam['domain_key'])}",
        'activation_status = "review"',
        'lifecycle_state = "draft"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        f"maturity_level = {maturity_level}",
        f"maturity_label = {_toml_scalar(maturity_label)}",
        "target_maturity_level = 4",
        'blockers = ["Staged for maintainer review and atomic activation; not yet wired into open_races.json."]',
        "",
        "[spec]",
        f"task = {_toml_scalar(fam['summary'])}",
        f"required_result = {_toml_scalar('Exact Lean 4.14.0 verified ' + fam['checker_family'] + ' artifact for ' + fam['title'] + '.')}",
        f"contract_ref = {_toml_scalar(fam['contract_ref'])}",
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f"contract_classification = {_toml_scalar(fam['contract_classification'])}",
        f"executable_scope_note = {_toml_scalar(fam['executable_scope_note'])}",
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        f"requires_backward = {_toml_scalar(bool(fam.get('requires_backward', False)))}",
        f"required_gradients = {_toml_scalar(list(fam.get('required_gradients', [])))}",
        f"notes = {_toml_scalar('Clean-room Apache-2.0 ML Frontier Gen III Batch 1 specification verified in ' + fam['lean_module'] + '.')}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
        "max_sbean_lines = 1500",
        "max_nesting_depth = 16",
        "max_ast_nodes = 8192",
        "max_capsule_stages = 16",
        "max_expanded_ops = 1000000",
        "max_tensor_elements = 67108864",
        "max_intermediate_bytes = 268435456",
        "max_loop_trip_count = 65536",
        "max_emitted_code_bytes = 262144",
        "max_exec_seconds = 60",
        "",
        "[submission]",
        'accepted_kinds = ["alg"]',
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, #@spec_version ' + str(fam['spec_version']) + ', block=' + fam['alg_block'] + ') verified in pure core Lean 4.14.0 (' + fam['lean_module'] + ').')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_scalar(fam['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_scalar('Exact proved work cost in ' + fam['work_unit'] + ' verified by ' + fam['lean_theorem'] + '.')}",
        "",
        "[verification]",
        f"semantic_verifier_status = {_toml_scalar(fam['semantic_verifier_status'])}",
        f"lean_checker_module = {_toml_scalar(fam['lean_module'])}",
        f"unproved_obligations = {_toml_scalar(fam['unproved_obligations'])}",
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
    text = "\n".join(lines)
    tomllib.loads(text)
    return text


# ---------------------------------------------------------------------------
# Shared linear-DAG helpers (ArithmeticCircuit / dag, linear)
# ---------------------------------------------------------------------------

def _eval_linear_dag(
    n_in: int,
    ops: list[tuple[str, int, int]],
    outs: list[int],
) -> tuple[list[list[int]], int]:
    regs: list[list[int]] = [[1 if j == i else 0 for j in range(n_in)] for i in range(n_in)]
    max_l1 = 1
    for kind, a, b in ops:
        if kind == "add":
            row = [regs[a][j] + regs[b][j] for j in range(n_in)]
        else:
            row = [regs[a][j] - regs[b][j] for j in range(n_in)]
        regs.append(row)
        max_l1 = max(max_l1, sum(abs(v) for v in row))
    return [regs[o] for o in outs], max_l1


def _compile_row_naive_linear(
    W: list[list[int]],
    n_in: int,
) -> tuple[list[tuple[str, int, int]], list[int], int]:
    """Per-row binary doubling-chain compiler with zero cross-row sharing."""
    ops: list[tuple[str, int, int]] = []

    def add_op(kind: str, a: int, b: int) -> int:
        ops.append((kind, a, b))
        return n_in + len(ops) - 1

    outs: list[int] = []
    for row in W:
        local_mult: dict[tuple[int, int], int] = {}
        terms: list[tuple[int, int]] = []
        for j, c in enumerate(row):
            if c == 0:
                continue
            ac = abs(c)
            sgn = 1 if c > 0 else -1
            if ac == 1:
                r = j
            elif (j, ac) in local_mult:
                r = local_mult[(j, ac)]
            else:
                bits = bin(ac)[2:]
                cur = j
                for bit in bits[1:]:
                    cur = add_op("add", cur, cur)
                    if bit == "1":
                        cur = add_op("add", cur, j)
                local_mult[(j, ac)] = cur
                r = cur
            terms.append((r, sgn))
        pos = [r for r, s in terms if s > 0]
        neg = [r for r, s in terms if s < 0]
        if pos:
            cur = pos[0]
            for r in pos[1:]:
                cur = add_op("add", cur, r)
            for r in neg:
                cur = add_op("sub", cur, r)
        else:
            z = add_op("sub", neg[0], neg[0])
            cur = z
            for r in neg:
                cur = add_op("sub", cur, r)
        outs.append(cur)
    got, ml1 = _eval_linear_dag(n_in, ops, outs)
    assert got == W, "Naive linear DAG failed exact matrix check"
    return ops, outs, ml1


def _dce_linear(
    n_in: int,
    ops: list[tuple[str, int, int]],
    outs: list[int],
) -> tuple[list[tuple[str, int, int]], list[int]]:
    needed = set(outs)
    for i in range(len(ops) - 1, -1, -1):
        reg = n_in + i
        if reg in needed:
            _, a, b = ops[i]
            needed.add(a)
            needed.add(b)
    remap = {i: i for i in range(n_in)}
    new_ops: list[tuple[str, int, int]] = []
    for i, (k, a, b) in enumerate(ops):
        old_reg = n_in + i
        if old_reg in needed:
            remap[old_reg] = n_in + len(new_ops)
            new_ops.append((k, remap[a], remap[b]))
    return new_ops, [remap[o] for o in outs]


def _compile_naf_cse_linear(
    W: list[list[int]],
    n_in: int,
) -> tuple[list[tuple[str, int, int]], list[int], int]:
    """Global power-of-2 doubling + NAF signed-digit expansion + greedy pairwise CSE + DCE."""
    ops: list[tuple[str, int, int]] = []

    def add_op(kind: str, a: int, b: int) -> int:
        ops.append((kind, a, b))
        return n_in + len(ops) - 1

    mult_reg: dict[tuple[int, int], int] = {}

    def get_pow2(j: int, p: int) -> int:
        if p == 0:
            return j
        if (j, p) not in mult_reg:
            prev = get_pow2(j, p - 1)
            mult_reg[(j, p)] = add_op("add", prev, prev)
        return mult_reg[(j, p)]

    def naf(n: int) -> list[tuple[int, int]]:
        out: list[tuple[int, int]] = []
        i = 0
        while n > 0:
            if n & 1:
                z = 2 - (n & 3)
                out.append((i, z))
                n -= z
            n >>= 1
            i += 1
        return out

    rows_terms: list[list[tuple[int, int]]] = []
    for row in W:
        tl: list[tuple[int, int]] = []
        for j, c in enumerate(row):
            if c == 0:
                continue
            sgn = 1 if c > 0 else -1
            for sh, d in naf(abs(c)):
                tl.append((get_pow2(j, sh), sgn * d))
        rows_terms.append(tl)

    while True:
        counts: Counter[tuple[str, int, int]] = Counter()
        for tl in rows_terms:
            uniq: set[tuple[str, int, int]] = set()
            lt = len(tl)
            for i in range(lt):
                r1, s1 = tl[i]
                for j in range(i + 1, lt):
                    r2, s2 = tl[j]
                    if r1 == r2 and s1 != s2:
                        continue
                    if s1 == s2:
                        key = ("add", min(r1, r2), max(r1, r2))
                    elif s1 == 1:
                        key = ("sub", r1, r2)
                    else:
                        key = ("sub", r2, r1)
                    uniq.add(key)
            for key in uniq:
                counts[key] += 1
        if not counts:
            break
        best_k, best_c = min(counts.items(), key=lambda kv: (-kv[1], kv[0]))
        if best_c < 2:
            break
        opk, a, b = best_k
        nr = add_op(opk, a, b)
        new_rt: list[list[tuple[int, int]]] = []
        for tl in rows_terms:
            t = list(tl)
            changed = True
            while changed:
                changed = False
                if opk == "add":
                    if (a, 1) in t and (b, 1) in t and (a != b or t.count((a, 1)) >= 2):
                        t.remove((a, 1))
                        t.remove((b, 1))
                        t.append((nr, 1))
                        changed = True
                    elif (a, -1) in t and (b, -1) in t and (a != b or t.count((a, -1)) >= 2):
                        t.remove((a, -1))
                        t.remove((b, -1))
                        t.append((nr, -1))
                        changed = True
                else:
                    if (a, 1) in t and (b, -1) in t:
                        t.remove((a, 1))
                        t.remove((b, -1))
                        t.append((nr, 1))
                        changed = True
                    elif (a, -1) in t and (b, 1) in t:
                        t.remove((a, -1))
                        t.remove((b, 1))
                        t.append((nr, -1))
                        changed = True
            new_rt.append(t)
        rows_terms = new_rt

    outs: list[int] = []
    for tl in rows_terms:
        pos = [r for r, s in tl if s > 0]
        neg = [r for r, s in tl if s < 0]
        if pos:
            cur = pos[0]
            for r in pos[1:]:
                cur = add_op("add", cur, r)
            for r in neg:
                cur = add_op("sub", cur, r)
        else:
            z = add_op("sub", neg[0], neg[0])
            cur = z
            for r in neg:
                cur = add_op("sub", cur, r)
        outs.append(cur)

    new_ops, new_outs = _dce_linear(n_in, ops, outs)
    got, ml1 = _eval_linear_dag(n_in, new_ops, new_outs)
    assert got == W, "NAF+CSE linear DAG failed exact matrix check"
    return new_ops, new_outs, ml1


def _render_linear_dag_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, int, int]],
    outs: list[int],
) -> str:
    def ref(idx: int) -> str:
        return f"in[{idx}]" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{")
    for i, (k, a, b) in enumerate(ops):
        lines.append(f"    node t{i} = {k}({ref(a)}, {ref(b)});")
    lines.append(f"    out [{', '.join(ref(o) for o in outs)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 1. ML117 v1 -- Winograd minimal-addition transform circuits
# ---------------------------------------------------------------------------

def _kron(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [
        [A[i][j] * B[p][q] for j in range(len(A[0])) for q in range(len(B[0]))]
        for i in range(len(A))
        for p in range(len(B))
    ]


def _verify_winograd_1d_identity(
    name: str,
    Bt: list[list[int]],
    G: list[list[int]],
    At: list[list[int]],
    m: int,
    r: int,
    scale: int,
) -> None:
    n = m + r - 1
    for i in range(m):
        for j in range(r):
            for l in range(n):
                s = sum(Fraction(At[i][k]) * Fraction(G[k][j]) * Fraction(Bt[k][l]) for k in range(n))
                exp = Fraction(scale) if l == i + j else Fraction(0)
                assert s == exp, f"{name} identity mismatch at ({i},{j},{l}): {s} != {exp}"


def _solve_linear_frac(A: list[list[Fraction]], b: list[int]) -> list[Fraction]:
    nrows, ncols = len(A), len(A[0])
    M = [[Fraction(A[i][j]) for j in range(ncols)] + [Fraction(b[i])] for i in range(nrows)]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(ncols + 1)]
        r += 1
    return [M[i][ncols] for i in range(ncols)]


def _derive_f63_bt() -> tuple[list[list[int]], list[list[int]], list[list[int]], int]:
    """Exact integer Cook-Toom F(6,3) at {0, 1, -1, 2, -2, 1/2, -1/2, inf}."""
    m, r, n = 6, 3, 8
    pts = [Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(1, 2), Fraction(-1, 2)]
    At_f = [[pts[k] ** i for k in range(n - 1)] + [Fraction(0)] for i in range(m)]
    At_f[m - 1][n - 1] = Fraction(1)
    G_f = [[pts[k] ** j for j in range(r)] for k in range(n - 1)] + [[Fraction(0)] * (r - 1) + [Fraction(1)]]
    C = [[At_f[i][k] * G_f[k][j] for k in range(n)] for i in range(m) for j in range(r)]
    Bt_cols = [_solve_linear_frac(C, [1 if l == i + j else 0 for i in range(m) for j in range(r)]) for l in range(n)]
    Bt_f = [[Bt_cols[l][k] for l in range(n)] for k in range(n)]

    def norm_vec(v: list[Fraction]) -> tuple[list[int], Fraction]:
        den = 1
        for x in v:
            den = lcm(den, x.denominator)
        iv = [int(x * den) for x in v]
        g = 0
        for x in iv:
            g = gcd(g, abs(x))
        return [x // g for x in iv], Fraction(den, g)

    Bt_norm: list[list[int]] = []
    G_norm: list[list[int]] = []
    At_norm: list[list[int]] = []
    prod_scales: list[Fraction] = []
    for k in range(n):
        rb, sb = norm_vec(Bt_f[k])
        rg, sg = norm_vec(G_f[k])
        ca, sa = norm_vec([At_f[i][k] for i in range(m)])
        Bt_norm.append(rb)
        G_norm.append(rg)
        At_norm.append(ca)
        prod_scales.append(sb * sg * sa)

    common = Fraction(1)
    for s in prod_scales:
        common = Fraction(lcm(common.numerator, s.numerator), gcd(common.denominator, s.denominator))
    for k in range(n):
        mult = common / prod_scales[k]
        assert mult.denominator == 1
        G_norm[k] = [x * int(mult) for x in G_norm[k]]
    At_int = [[At_norm[k][i] for k in range(n)] for i in range(m)]
    assert common.denominator == 1
    _verify_winograd_1d_identity("F(6,3)", Bt_norm, G_norm, At_int, m, r, common.numerator)
    return Bt_norm, G_norm, At_int, common.numerator


def _compile_f43_bt_ref() -> tuple[list[tuple[str, int, int]], list[int], int]:
    """Lavin & Gray factored F(4,3) 1D input transform B^T_6 using pure add/sub."""
    ops: list[tuple[str, int, int]] = []

    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return 6 + len(ops) - 1

    def x2(r: int) -> int:
        return ao("add", r, r)

    def x4(r: int) -> int:
        t = x2(r)
        return ao("add", t, t)

    d0, d1, d2, d3, d4, d5 = range(6)
    t_d0_d2 = ao("sub", d0, d2)
    t_d4_d2 = ao("sub", d4, d2)
    r0 = ao("add", x4(t_d0_d2), t_d4_d2)
    t_d1_d3 = ao("sub", d1, d3)
    t_d5_d3 = ao("sub", d5, d3)
    r5 = ao("add", x4(t_d1_d3), t_d5_d3)
    u12 = ao("sub", d4, x4(d2))
    v12 = ao("sub", d3, x4(d1))
    r1 = ao("add", u12, v12)
    r2 = ao("sub", u12, v12)
    v34 = x2(t_d1_d3)
    r3 = ao("sub", t_d4_d2, v34)
    r4 = ao("add", t_d4_d2, v34)
    outs = [r0, r1, r2, r3, r4, r5]
    _, ml1 = _eval_linear_dag(6, ops, outs)
    return ops, outs, ml1


def _compile_f22_bt_2d_separable() -> tuple[list[tuple[str, int, int]], list[int], int]:
    """Separable 2D F(2x2,3x3) input transform B^T_4 (X) B_4 (32 pure add/sub ops)."""
    ops: list[tuple[str, int, int]] = []

    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return 16 + len(ops) - 1

    def bt1d(v: list[int]) -> list[int]:
        x0, x1, x2, x3 = v
        return [
            ao("sub", x0, x2),
            ao("add", x1, x2),
            ao("sub", x2, x1),
            ao("sub", x1, x3),
        ]

    mid = [bt1d([r * 4 + c for c in range(4)]) for r in range(4)]
    cols = [bt1d([mid[r][c] for r in range(4)]) for c in range(4)]
    outs = [cols[c][r] for r in range(4) for c in range(4)]
    _, ml1 = _eval_linear_dag(16, ops, outs)
    return ops, outs, ml1


def _build_ml117() -> dict[str, Any]:
    Bt_23 = [[1, 0, -1, 0], [0, 1, 1, 0], [0, -1, 1, 0], [0, 1, 0, -1]]
    G_23 = [[2, 0, 0], [1, 1, 1], [1, -1, 1], [0, 0, 2]]
    At_23 = [[1, 1, 1, 0], [0, 1, -1, -1]]
    _verify_winograd_1d_identity("F(2,3)", Bt_23, G_23, At_23, 2, 3, 2)

    Bt_43 = [
        [4, 0, -5, 0, 1, 0],
        [0, -4, -4, 1, 1, 0],
        [0, 4, -4, -1, 1, 0],
        [0, -2, -1, 2, 1, 0],
        [0, 2, -1, -2, 1, 0],
        [0, 4, 0, -5, 0, 1],
    ]
    G_43 = [
        [6, 0, 0],
        [-4, -4, -4],
        [-4, 4, -4],
        [1, 2, 4],
        [1, -2, 4],
        [0, 0, 24],
    ]
    At_43 = [
        [1, 1, 1, 1, 1, 0],
        [0, 1, -1, 2, -2, 0],
        [0, 1, 1, 4, 4, 0],
        [0, 1, -1, 8, -8, 1],
    ]
    _verify_winograd_1d_identity("F(4,3)", Bt_43, G_43, At_43, 4, 3, 24)

    Bt_63, _G_63, _At_63, _sc_63 = _derive_f63_bt()
    Bt_22_2d = _kron(Bt_23, Bt_23)

    # Case 1: F(4,3) 1D B^T_6
    b1, b1_out, ml1_b1 = _compile_row_naive_linear(Bt_43, 6)
    r1, r1_out, ml1_r1 = _compile_f43_bt_ref()
    got1, _ = _eval_linear_dag(6, r1, r1_out)
    assert got1 == Bt_43

    # Case 2: F(2x2,3x3) 2D B^T_4 (X) B^T_4 (strong flat CSE baseline vs separable 32)
    b2, b2_out, ml1_b2 = _compile_naf_cse_linear(Bt_22_2d, 16)
    r2, r2_out, ml1_r2 = _compile_f22_bt_2d_separable()
    got2, _ = _eval_linear_dag(16, r2, r2_out)
    assert got2 == Bt_22_2d

    # Case 3: F(6,3) 1D B^T_8 (per-row doubling baseline vs NAF+CSE)
    b3, b3_out, ml1_b3 = _compile_row_naive_linear(Bt_63, 8)
    r3, r3_out, ml1_r3 = _compile_naf_cse_linear(Bt_63, 8)

    raw_cases = [
        (
            "ML117-1", "INTERMEDIATE", "Tier 3", 6, Bt_43,
            b1, b1_out, ml1_b1,
            r1, r1_out, ml1_r1,
            f"Winograd F(4,3) 1D data transform B^T_6 (exact Lavin & Gray integer matrix, max|v|=5). "
            f"Baseline is per-row binary doubling chain ({len(b1)} ops); reference is factored Lavin & Gray ({len(r1)} ops).",
        ),
        (
            "ML117-2", "ADVANCED", "Tier 4", 16, Bt_22_2d,
            b2, b2_out, ml1_b2,
            r2, r2_out, ml1_r2,
            f"Winograd F(2x2,3x3) 2D data transform B^T_4 kron B^T_4 (16x16 in {{-1,0,1}}). "
            f"Strong baseline is global flat pairwise CSE ({len(b2)} ops, beating naive 48); "
            f"reference is separable 2D B^T_4(X)B_4 ({len(r2)} ops).",
        ),
        (
            "ML117-3", "EXPERT", "Frontier", 8, Bt_63,
            b3, b3_out, ml1_b3,
            r3, r3_out, ml1_r3,
            f"Winograd F(6,3) 1D data transform B^T_8 (exact Cook-Toom at {{0, +-1, +-2, +-1/2, inf}}, max|v|=21). "
            f"Baseline is per-row binary doubling chain ({len(b3)} ops); reference is global NAF + pairwise CSE ({len(r3)} ops).",
        ),
    ]

    cases: list[dict[str, Any]] = []
    for cid, diff, tier, n_in, W, b_ops, b_out, mlb, r_ops, r_out, mlr, desc in raw_cases:
        assert len(r_ops) < len(b_ops), f"{cid}: ref {len(r_ops)} >= base {len(b_ops)}"
        max_ops = len(b_ops) + 32
        max_l1 = max(mlb, mlr, max(sum(abs(v) for v in row) for row in W)) + 8
        spec = {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "max_l1": max_l1,
            "matrix_W": W,
        }
        bad_out = [r_out[1], r_out[0]] + r_out[2:]
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": len(b_ops),
            "reference_cost": len(r_ops),
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_inputs": n_in,
                "num_outputs": len(W),
                "max_ops": max_ops,
                "max_l1": max_l1,
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Trivial output-count floor is {len(W)} ops (each row has >=2 nonzeros). "
                "Neither a universal Lean lower bound nor a proved global minimum has been established."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_linear_dag_sbean("ML117", 1, cid, "none", n_in, len(W), b_ops, b_out),
            "reference_sbean": _render_linear_dag_sbean("ML117", 1, cid, "baseline", n_in, len(W), r_ops, r_out),
            "invalid_sbean": _render_linear_dag_sbean("ML117", 1, cid, "baseline", n_in, len(W), r_ops, bad_out),
            "invalid_reason": "Swapped output bindings out[0]/out[1]; exact matrix row mismatch must be rejected by Lean.",
        })

    return {
        "race_id": "ML117",
        "version": "v1",
        "spec_version": 1,
        "title": "Winograd F(4,3), F(2x2,3x3), and F(6,3) minimal-addition transform circuits",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_convolution_transforms",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "work_unit": "Exact additions and subtractions (add/sub DAG ops)",
        "semantic_verifier_status": "implemented",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML117",
        "executable_scope_note": (
            "Exact straight-line integer add/sub DAG synthesis for canonical Winograd/Cook-Toom "
            "data transforms verified over Z for every canonical basis vector: "
            "F(4,3) 1D B^T_6 (6->6, exact Lavin & Gray matrix), F(2x2,3x3) 2D B^T_4 kron B^T_4 (16->16), "
            "and F(6,3) 1D B^T_8 (8->8, exact Cook-Toom at {0, +-1, +-2, +-1/2, inf}). "
            "Constant doublings (2x, 4x, ...) are charged honestly as explicit add ops (zero free scaling)."
        ),
        "scope_disclaimer": (
            "Exact integer add/sub op count only; excludes downstream Hadamard elementwise products, "
            "rational rescaling denominators (1/24, 1/360), floating-point rounding, and GPU register pressure. "
            "Note: ML117-3 replays F(6,3) 1D (not 2D 64x64) to stay fast inside unmodified Lean 4.14.0."
        ),
        "equivalence_audit_note": (
            "Strictly distinct from bilinear GEMM tensor-rank races (ML001-ML004, ML101-ML104), "
            "Paley Hadamard (ML042), and Sylvester Hadamard + quantized proj (ML109): "
            "ML117 minimizes exact additions in canonical Winograd/Cook-Toom convolution transform stages."
        ),
        "summary": "Exact integer add/sub DAG minimization for Winograd F(4,3), F(2x2,3x3), and F(6,3) transforms.",
        "unproved_obligations": [
            "Excludes elementwise products, rational inverse scaling, floating-point error, and hardware timing.",
        ],
        "requires_backward": False,
        "required_gradients": [],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 2. ML120 v1 -- Structured 2:4 sparse GEMM exact linear recombination circuits
# ---------------------------------------------------------------------------

def _make_24_matrix(
    m: int,
    g: int,
    seed: int,
    vals: tuple[int, ...],
) -> list[list[int]]:
    rng = random.Random(seed)
    masks = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    pair_pool = [rng.sample(masks, 3) for _ in range(g)]
    W: list[list[int]] = []
    for _ in range(m):
        row = [0] * (4 * g)
        for grp in range(g):
            a, b = rng.choice(pair_pool[grp]) if rng.random() < 0.85 else rng.choice(masks)
            row[4 * grp + a] = rng.choice(vals)
            row[4 * grp + b] = rng.choice(vals)
        W.append(row)
    # Verify strict 2:4 structured sparsity on every row and every 4-column group
    for row in W:
        assert len(row) == 4 * g
        for grp in range(g):
            nnz = sum(1 for x in row[4 * grp : 4 * (grp + 1)] if x != 0)
            assert nnz == 2, f"Row violates 2:4 sparsity in group {grp}: {row[4 * grp : 4 * (grp + 1)]}"
    return W


def _build_ml120() -> dict[str, Any]:
    specs = [
        ("ML120-1", "INTERMEDIATE", "Tier 3", 12, 4, 1201, (-1, 1),
         "12x16 2:4 structured-sparse GEMM (G=4 groups, weights in {-1, +1})."),
        ("ML120-2", "ADVANCED", "Tier 4", 16, 5, 1202, (-2, -1, 1, 2),
         "16x20 2:4 structured-sparse GEMM (G=5 groups, weights in {-2, -1, +1, +2})."),
        ("ML120-3", "EXPERT", "Frontier", 16, 6, 1203, (-2, -1, 1, 2),
         "16x24 2:4 structured-sparse GEMM (G=6 groups, weights in {-2, -1, +1, +2})."),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, m, g, seed, vals, desc in specs:
        n_in = 4 * g
        W = _make_24_matrix(m, g, seed, vals)
        b_ops, b_out, mlb = _compile_row_naive_linear(W, n_in)
        r_ops, r_out, mlr = _compile_naf_cse_linear(W, n_in)
        assert len(r_ops) < len(b_ops), f"{cid}: ref {len(r_ops)} >= base {len(b_ops)}"
        max_ops = len(b_ops) + 32
        max_l1 = max(mlb, mlr, max(sum(abs(v) for v in row) for row in W)) + 8
        spec = {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "max_l1": max_l1,
            "matrix_W": W,
        }
        bad_out = [r_out[1], r_out[0]] + r_out[2:]
        nnz = sum(1 for row in W for x in row if x != 0)
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": len(b_ops),
            "reference_cost": len(r_ops),
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_inputs": n_in,
                "num_outputs": m,
                "groups_24": g,
                "nnz": nnz,
                "max_ops": max_ops,
                "max_l1": max_l1,
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Baseline is per-row doubling chain ({len(b_ops)} ops); "
                f"reference is global NAF + cross-row pair-recombination CSE ({len(r_ops)} ops). "
                f"Trivial output-count floor is {m}. Neither a universal Lean lower bound nor a proved global optimum exists."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_linear_dag_sbean("ML120", 1, cid, "none", n_in, m, b_ops, b_out),
            "reference_sbean": _render_linear_dag_sbean("ML120", 1, cid, "baseline", n_in, m, r_ops, r_out),
            "invalid_sbean": _render_linear_dag_sbean("ML120", 1, cid, "baseline", n_in, m, r_ops, bad_out),
            "invalid_reason": "Swapped output bindings out[0]/out[1]; exact 2:4 sparse matrix row mismatch must be rejected by Lean.",
        })

    return {
        "race_id": "ML120",
        "version": "v1",
        "spec_version": 1,
        "title": "Structured 2:4 sparse GEMM exact linear recombination circuits",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_sparse_inference",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "work_unit": "Exact additions and subtractions (add/sub DAG ops)",
        "semantic_verifier_status": "implemented",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML120",
        "executable_scope_note": (
            "Exact integer add/sub DAG synthesis for fixed Ampere-style 2:4 structured-sparse weight matrices "
            "(every row has exactly 2 nonzeros in every 4-column group, with correlated overlapping pair supports "
            "across output channels): 12x16 (G=4, {-1,+1}), 16x20 (G=5, {-2,-1,+1,+2}), and 16x24 (G=6, {-2,-1,+1,+2}). "
            "Minimizes exact additions/subtractions with bounded register L1 norm (overflow freedom)."
        ),
        "scope_disclaimer": (
            "Exact integer add/sub DAG cost for fixed 2:4 masks only; excludes sparse metadata decoding hardware, "
            "floating-point rounding, and GPU Tensor Core kernel throughput."
        ),
        "equivalence_audit_note": (
            "Strictly distinct from ML010 (unstructured ternary sparse GEMV on QuantizedLinear): "
            "ML120 enforces exact 2:4 structured sparsity per 4-column group with multi-bit signed integer weights "
            "and overlapping pair supports across output rows, checked on ArithmeticCircuit (pure add/sub, no free shifts)."
        ),
        "summary": "Exact linear recombination DAGs for 2:4 structured-sparse GEMM with overlapping pair supports.",
        "unproved_obligations": [
            "Fixed masks only (no mask-universal parametric rule); excludes hardware metadata decoding and timing.",
        ],
        "requires_backward": False,
        "required_gradients": [],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 3. ML122 v1 -- Joint LoRA forward/backward checkpointing DAG (FusionRematDAG)
# ---------------------------------------------------------------------------

def _build_lora_dag(
    num_layers: int,
    d_act: int = 4,
    d_w: int = 3,
    r_sz: int = 1,
    load_u: int = 2,
    store_u: int = 2,
    c_full: int = 5,
    c_lora: int = 2,
) -> dict[str, Any]:
    nodes: list[FusionNodeSpec] = []

    def add_node(deps: list[int], size: int, recomp: int, is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(FusionNodeSpec(nid, tuple(deps), size, recomp, is_in, is_out))
        return nid

    x0 = add_node([], d_act, 0, is_in=True)
    W = [add_node([], d_w, 0, is_in=True) for _ in range(num_layers)]
    A = [add_node([], r_sz, 0, is_in=True) for _ in range(num_layers)]
    B = [add_node([], r_sz, 0, is_in=True) for _ in range(num_layers)]
    dY_top = add_node([], d_act, 0, is_in=True)

    x_ids = [x0]
    yb_ids: list[int] = []
    h_ids: list[int] = []
    yl_ids: list[int] = []
    y_ids: list[int] = []
    for l in range(num_layers):
        xl = x_ids[-1]
        yb = add_node([xl, W[l]], d_act, c_full)
        h = add_node([xl, A[l]], r_sz, c_lora)
        yl = add_node([h, B[l]], d_act, c_lora)
        y = add_node([xl, yb, yl], d_act, 1, is_out=(l == num_layers - 1))
        yb_ids.append(yb)
        h_ids.append(h)
        yl_ids.append(yl)
        y_ids.append(y)
        x_ids.append(y)

    cur_dY = dY_top
    dB_ids: list[int] = []
    dH_ids: list[int] = []
    dA_ids: list[int] = []
    dX_ids: list[int] = []
    for l in range(num_layers - 1, -1, -1):
        xl = x_ids[l]
        hl = h_ids[l]
        dB = add_node([hl, cur_dY], r_sz, c_lora, is_out=True)
        dH = add_node([cur_dY, B[l]], r_sz, c_lora)
        dA = add_node([xl, dH], r_sz, c_lora, is_out=True)
        dX = add_node([cur_dY, W[l], dH, A[l]], d_act, c_full, is_out=(l == 0))
        dB_ids.append(dB)
        dH_ids.append(dH)
        dA_ids.append(dA)
        dX_ids.append(dX)
        cur_dY = dX

    return {
        "nodes": nodes,
        "x_ids": x_ids,
        "W": W,
        "A": A,
        "B": B,
        "dY_top": dY_top,
        "yb": yb_ids,
        "h": h_ids,
        "yl": yl_ids,
        "y": y_ids,
        "dB": dB_ids,
        "dH": dH_ids,
        "dA": dA_ids,
        "dX": dX_ids,
        "load_u": load_u,
        "store_u": store_u,
        "L": num_layers,
    }


def _schedule_lora(
    info: dict[str, Any],
    cap: int,
    mode: str,
) -> tuple[list[tuple[str, int]], int, dict[str, Any]]:
    nodes: list[FusionNodeSpec] = info["nodes"]
    L = info["L"]
    res: set[int] = set()
    in_slow: set[int] = {n.id for n in nodes if n.is_input}
    stored_out: set[int] = set()
    instrs: list[tuple[str, int]] = []

    def used() -> int:
        return sum(nodes[i].size for i in res)

    def do(op: str, nid: int) -> None:
        instrs.append((op, nid))
        if op in ("load", "compute"):
            res.add(nid)
        elif op == "store":
            in_slow.add(nid)
            stored_out.add(nid)
        elif op == "evict":
            res.remove(nid)

    plan_order: list[int] = []
    for l in range(L):
        plan_order.extend([info["yb"][l], info["h"][l], info["yl"][l], info["y"][l]])
    for idx in range(L):
        plan_order.extend([info["dB"][idx], info["dH"][idx], info["dA"][idx], info["dX"][idx]])

    def next_use(nid: int, cur_pos: int) -> int:
        for p in range(cur_pos, len(plan_order)):
            if nid in nodes[plan_order[p]].deps:
                return p
        return 10**9

    h_set = set(info["h"])
    xl_set = set(info["x_ids"][:L])
    ab_set = set(info["A"]) | set(info["B"])

    def ensure(need: int, protect: set[int], cur_pos: int) -> None:
        while used() + need > cap:
            cands = [i for i in res if i not in protect]
            assert cands, f"LoRA schedule deadlock: need={need}, used={used()}, cap={cap}"

            def key(i: int) -> tuple[int, int, int, int]:
                nu = next_use(i, cur_pos)
                if nu == 10**9:
                    return (2, 0, nu, nodes[i].size)
                if mode == "smart":
                    if i in h_set:
                        return (0, -20, nu, -nodes[i].size)
                    if i in ab_set:
                        return (0, -10, nu, -nodes[i].size)
                    return (1, 0, nu, nodes[i].size)
                return (1, 0, nu, nodes[i].size)

            vic = max(cands, key=key)
            nu = next_use(vic, cur_pos)
            if nu < 10**9 and vic not in in_slow:
                if (
                    mode == "baseline"
                    or vic in xl_set
                    or (info["store_u"] + info["load_u"]) * nodes[vic].size <= nodes[vic].recompute_cost
                ):
                    do("store", vic)
            do("evict", vic)

    def mat(nid: int, prot: set[int], cur_pos: int) -> None:
        if nid in res:
            return
        if nid in in_slow:
            ensure(nodes[nid].size, prot, cur_pos)
            do("load", nid)
            return
        n = nodes[nid]
        sp = set(prot)
        for d in n.deps:
            mat(d, sp, cur_pos)
            sp.add(d)
        ensure(n.size, sp, cur_pos)
        do("compute", nid)

    for pos, nid in enumerate(plan_order):
        n = nodes[nid]
        prot: set[int] = set()
        for d in n.deps:
            mat(d, prot, pos)
            prot.add(d)
        ensure(n.size, prot, pos)
        do("compute", nid)
        if n.is_output and nid not in stored_out:
            do("store", nid)
        if mode == "baseline" and (nid in xl_set or nid in h_set) and nid not in in_slow:
            do("store", nid)
        for i in list(res):
            if next_use(i, pos + 1) == 10**9:
                do("evict", i)

    case = FusionRematDAGCase(
        race_id="ML122",
        case_id="pilot",
        num_nodes=len(nodes),
        capacity=cap,
        allow_recompute=True,
        max_instrs=512,
        load_unit_cost=info["load_u"],
        store_unit_cost=info["store_u"],
        nodes=tuple(nodes),
    )
    ok, cost, err, det = simulate_fusion_remat_dag(case, instrs)
    assert ok and cost is not None, f"LoRA {mode} failed: {err}"
    return instrs, cost, det


def _render_fusion_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    capacity: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    ar = "true" if allow_recompute else "false"
    lines.append(f"  fusion_remat_dag plan(capacity: {capacity}, allow_recompute: {ar}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml122() -> dict[str, Any]:
    specs = [
        ("ML122-1", "INTERMEDIATE", "Tier 3", 2, 16, "2-layer residual LoRA fwd+bwd (d_act=4, d_w=3, r=1, SRAM cap=16)."),
        ("ML122-2", "ADVANCED", "Tier 4", 3, 18, "3-layer residual LoRA fwd+bwd (d_act=4, d_w=3, r=1, SRAM cap=18)."),
        ("ML122-3", "EXPERT", "Frontier", 4, 18, "4-layer residual LoRA fwd+bwd (d_act=4, d_w=3, r=1, SRAM cap=18)."),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, num_layers, cap, desc in specs:
        info = _build_lora_dag(num_layers, d_act=4, d_w=3, r_sz=1, load_u=2, store_u=2, c_full=5, c_lora=2)
        nodes: list[FusionNodeSpec] = info["nodes"]
        b_instrs, b_cost, b_det = _schedule_lora(info, cap, "baseline")
        r_instrs, r_cost, r_det = _schedule_lora(info, cap, "smart")
        assert r_cost < b_cost, f"{cid}: ref {r_cost} >= base {b_cost}"
        lb_io = sum(n.size for n in nodes if n.is_input) * 2 + sum(n.size for n in nodes if n.is_output) * 2
        max_instrs = max(len(b_instrs), len(r_instrs)) + 64
        spec = {
            "verifier_family": "FusionRematDAG",
            "alg_block": "fusion_remat_dag",
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_unit_cost": 2,
            "store_unit_cost": 2,
            "nodes": [
                {
                    "id": n.id,
                    "deps": list(n.deps),
                    "size": n.size,
                    "recompute_cost": n.recompute_cost,
                    "is_input": n.is_input,
                    "is_output": n.is_output,
                }
                for n in nodes
            ],
        }
        # Negative fixture: drop final output store
        bad_instrs = list(r_instrs)
        for idx in range(len(bad_instrs) - 1, -1, -1):
            if bad_instrs[idx][0] == "store":
                bad_instrs.pop(idx)
                break
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_layers": num_layers,
                "num_nodes": len(nodes),
                "capacity": cap,
                "allow_recompute": "true",
                "d_act_size": 4,
                "d_w_size": 3,
                "r_lora_size": 1,
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Trivial unique input-load + output-store IO floor is {lb_io}. "
                f"Baseline eager-checkpointing achieves {b_cost}; bottleneck-aware reference achieves {r_cost} "
                f"(recompute_cost_sum={r_det['recompute_cost_sum']}, gap_vs_floor={r_cost - lb_io}). "
                "Neither a universal Lean lower bound nor a proved global optimum has been established."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_fusion_sbean("ML122", 1, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_fusion_sbean("ML122", 1, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_fusion_sbean("ML122", 1, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Missing required output gradient store(); incomplete backward output must be rejected by Lean.",
        })

    return {
        "race_id": "ML122",
        "version": "v1",
        "spec_version": 1,
        "title": "Joint LoRA forward/backward activation checkpointing DAG",
        "domain_key": "training_megakernels",
        "impact_area": "cheaper_lora_finetuning",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": "default",
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "semantic_verifier_status": "implemented",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML122",
        "executable_scope_note": (
            "Discrete weighted-SRAM scheduling abstraction for multi-layer residual LoRA forward+backward DAGs "
            "(2, 3, and 4 layers; 24, 35, and 46 nodes). Models sharp tensor-size asymmetry between full-rank "
            "hidden states/weights (size 4/3, full recompute cost 5) and low-rank adapter bottlenecks "
            "H = X*A, dH = dY*B^T, A, B (size 1, recompute cost 2). Requires storing final forward output Y_L, "
            "input gradient dX_0, and every adapter gradient dA_l, dB_l under tight SRAM caps (16, 18, 18)."
        ),
        "scope_disclaimer": (
            "Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute cost model only; "
            "does not verify floating-point GEMM numerics or GPU kernel latency."
        ),
        "equivalence_audit_note": (
            "Strictly distinct from uniform activation checkpointing (ML058) and shared-prefix attention (ML027): "
            "ML122 introduces asymmetric low-rank adapter bypass DAGs (d_act=4 >> r_lora=1) where pinning tiny "
            "H_l/A_l/B_l tensors and selectively rematerializing adapter nodes outperforms eager checkpointing."
        ),
        "summary": "Weighted-SRAM checkpointing and rematerialization scheduling for joint LoRA fwd+bwd DAGs.",
        "unproved_obligations": [
            "Symbolic tensor-block DAG abstraction; floating-point math and hardware wall-clock timing are outside Lean 4.14.0.",
        ],
        "requires_backward": True,
        "required_gradients": ["dA", "dB", "dX"],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 4. ML126 v1 -- Asymmetric INT2 group-quantized GEMV w/ shared zero-point
# ---------------------------------------------------------------------------

def _make_group_quant_matrix(
    m: int,
    n_in: int,
    g_size: int,
    bits: int,
    seed: int,
    scales: tuple[int, ...],
) -> tuple[list[list[int]], list[int], list[int]]:
    rng = random.Random(seed)
    n_groups = n_in // g_size
    assert n_in % g_size == 0
    qmax = (1 << bits) - 1
    z_vec = [rng.randint(1, qmax - 1) for _ in range(n_groups)]
    s_vec = [rng.choice(scales) for _ in range(n_groups)]
    W: list[list[int]] = []
    for _ in range(m):
        row: list[int] = []
        for g in range(n_groups):
            for _ in range(g_size):
                q = rng.randint(0, qmax)
                row.append(s_vec[g] * (q - z_vec[g]))
        W.append(row)
    return W, z_vec, s_vec


def _compile_ql_naive(W: list[list[int]], n_in: int) -> tuple[list[tuple[str, int, int | None]], list[int]]:
    ops: list[tuple[str, int, int | None]] = []

    def ao(kind: str, a: int, b: int | None = None) -> int:
        ops.append((kind, a, b))
        return n_in + len(ops) - 1

    def emit_term(j: int, c: int) -> tuple[int, int]:
        ac = abs(c)
        if ac == 1:
            r = j
        elif (ac & (ac - 1)) == 0:
            r = ao("shl", j, ac.bit_length() - 1)
        else:
            bits = [sh for sh in range(ac.bit_length()) if (ac >> sh) & 1]
            r = j if bits[0] == 0 else ao("shl", j, bits[0])
            for sh in bits[1:]:
                r = ao("add", r, ao("shl", j, sh))
        return (r, 1 if c > 0 else -1)

    outs: list[int] = []
    for row in W:
        terms = [emit_term(j, c) for j, c in enumerate(row) if c != 0]
        pos = [r for r, s in terms if s > 0]
        neg = [r for r, s in terms if s < 0]
        if pos:
            cur = pos[0]
            for r in pos[1:]:
                cur = ao("add", cur, r)
            for r in neg:
                cur = ao("sub", cur, r)
        else:
            cur = ao("neg", neg[0])
            for r in neg[1:]:
                cur = ao("sub", cur, r)
        outs.append(cur)
    return ops, outs


def _compile_ql_group_zp_cse(
    W: list[list[int]],
    z_vec: list[int],
    s_vec: list[int],
    g_size: int,
    n_in: int,
) -> tuple[list[tuple[str, int, int | None]], list[int]]:
    """Exploits shared per-group zero-point correction sum_g (s_g * z_g * sum_{j in g} x_j) + bit-plane CSE."""
    ops: list[tuple[str, int, int | None]] = []

    def ao(kind: str, a: int, b: int | None = None) -> int:
        ops.append((kind, a, b))
        return n_in + len(ops) - 1

    def scale_reg(r: int, k: int) -> int:
        if k == 1:
            return r
        if k == 2:
            return ao("shl", r, 1)
        if k == 3:
            return ao("add", ao("shl", r, 1), r)
        if k == 4:
            return ao("shl", r, 2)
        if k == 6:
            return ao("add", ao("shl", r, 2), ao("shl", r, 1))
        bits = [sh for sh in range(k.bit_length()) if (k >> sh) & 1]
        cur = r if bits[0] == 0 else ao("shl", r, bits[0])
        for sh in bits[1:]:
            cur = ao("add", cur, ao("shl", r, sh))
        return cur

    n_groups = n_in // g_size
    group_sums: list[int] = []
    for g in range(n_groups):
        base = g * g_size
        cur = base
        for j in range(base + 1, base + g_size):
            cur = ao("add", cur, j)
        group_sums.append(cur)

    zp_terms = [scale_reg(group_sums[g], s_vec[g] * z_vec[g]) for g in range(n_groups)]
    zp_corr = zp_terms[0]
    for t in zp_terms[1:]:
        zp_corr = ao("add", zp_corr, t)

    shl_cache: dict[tuple[int, int], int] = {}

    def get_shl(j: int, sh: int) -> int:
        if sh == 0:
            return j
        if (j, sh) not in shl_cache:
            shl_cache[(j, sh)] = ao("shl", j, sh)
        return shl_cache[(j, sh)]

    rows_t: list[list[tuple[int, int]]] = []
    for row in W:
        tl: list[tuple[int, int]] = [(zp_corr, -1)]
        for g in range(n_groups):
            sg = s_vec[g]
            zg = z_vec[g]
            for c in range(g * g_size, (g + 1) * g_size):
                val = (row[c] // sg + zg) * sg
                for sh in range(val.bit_length()):
                    if (val >> sh) & 1:
                        tl.append((get_shl(c, sh), 1))
        rows_t.append(tl)

    while True:
        cnt: Counter[tuple[str, int, int]] = Counter()
        for tl in rows_t:
            u: set[tuple[str, int, int]] = set()
            lt = len(tl)
            for i in range(lt):
                r1, s1 = tl[i]
                for j in range(i + 1, lt):
                    r2, s2 = tl[j]
                    if r1 == r2 and s1 != s2:
                        continue
                    key = (
                        ("add", min(r1, r2), max(r1, r2))
                        if s1 == s2
                        else (("sub", r1, r2) if s1 == 1 else ("sub", r2, r1))
                    )
                    u.add(key)
            for key in u:
                cnt[key] += 1
        if not cnt:
            break
        bk, bc = min(cnt.items(), key=lambda kv: (-kv[1], kv[0]))
        if bc < 2:
            break
        opk, a, b = bk
        nr = ao(opk, a, b)
        new_rt: list[list[tuple[int, int]]] = []
        for tl in rows_t:
            t = list(tl)
            ch = True
            while ch:
                ch = False
                if opk == "add":
                    if (a, 1) in t and (b, 1) in t and (a != b or t.count((a, 1)) >= 2):
                        t.remove((a, 1))
                        t.remove((b, 1))
                        t.append((nr, 1))
                        ch = True
                    elif (a, -1) in t and (b, -1) in t and (a != b or t.count((a, -1)) >= 2):
                        t.remove((a, -1))
                        t.remove((b, -1))
                        t.append((nr, -1))
                        ch = True
                else:
                    if (a, 1) in t and (b, -1) in t:
                        t.remove((a, 1))
                        t.remove((b, -1))
                        t.append((nr, 1))
                        ch = True
                    elif (a, -1) in t and (b, 1) in t:
                        t.remove((a, -1))
                        t.remove((b, 1))
                        t.append((nr, -1))
                        ch = True
            new_rt.append(t)
        rows_t = new_rt

    outs: list[int] = []
    for tl in rows_t:
        pos = [r for r, s in tl if s > 0]
        neg = [r for r, s in tl if s < 0]
        if pos:
            cur = pos[0]
            for r in pos[1:]:
                cur = ao("add", cur, r)
            for r in neg:
                cur = ao("sub", cur, r)
        else:
            cur = ao("neg", neg[0])
            for r in neg[1:]:
                cur = ao("sub", cur, r)
        outs.append(cur)

    # DCE
    needed = set(outs)
    for i in range(len(ops) - 1, -1, -1):
        if n_in + i in needed:
            k, a, b = ops[i]
            needed.add(a)
            if k in ("add", "sub") and b is not None:
                needed.add(b)
    remap = {i: i for i in range(n_in)}
    nops: list[tuple[str, int, int | None]] = []
    for i, (k, a, b) in enumerate(ops):
        if n_in + i in needed:
            remap[n_in + i] = n_in + len(nops)
            nops.append((k, remap[a], remap[b] if (k in ("add", "sub") and b is not None) else b))
    return nops, [remap[o] for o in outs]


def _render_quant_linear_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, int, int | None]],
    outs: list[int],
) -> str:
    def ref(idx: int) -> str:
        return f"x{idx}" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {race_id.lower()}_{case_id.split('-')[-1]} {{")
    lines.append(f"  quant_linear group_zp_{n_out}x{n_in}(inputs: {n_in}, outputs: {n_out}) {{")
    for i, (k, a, b) in enumerate(ops):
        if k == "neg":
            lines.append(f"    t{i} = neg({ref(a)});")
        elif k == "shl":
            lines.append(f"    t{i} = shl({ref(a)}, {b});")
        else:
            assert b is not None
            lines.append(f"    t{i} = {k}({ref(a)}, {ref(b)});")
    for j, o in enumerate(outs):
        lines.append(f"    out[{j}] = {ref(o)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml126() -> dict[str, Any]:
    specs = [
        ("ML126-1", "INTERMEDIATE", "Tier 3", 12, 16, 4, 2, 1261, (1, 2),
         "12x16 unsigned INT2 group-quantized GEMV (group_size=4, scales in {1,2}, shared per-group zero-point)."),
        ("ML126-2", "ADVANCED", "Tier 4", 16, 24, 8, 2, 1262, (1, 2, 3),
         "16x24 unsigned INT2 group-quantized GEMV (group_size=8, scales in {1,2,3}, shared per-group zero-point)."),
        ("ML126-3", "EXPERT", "Frontier", 12, 32, 8, 2, 1263, (1, 2),
         "12x32 unsigned INT2 group-quantized GEMV (group_size=8, width=32, scales in {1,2}, shared per-group zero-point)."),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, m, n_in, gs, bits, seed, scales, desc in specs:
        W, z_vec, s_vec = _make_group_quant_matrix(m, n_in, gs, bits, seed, scales)
        trows = tuple(tuple((j, c) for j, c in enumerate(row) if c != 0) for row in W)
        b_ops, b_out = _compile_ql_naive(W, n_in)
        r_ops, r_out = _compile_ql_group_zp_cse(W, z_vec, s_vec, gs, n_in)
        assert len(b_ops) <= MAX_QUANT_OPS, f"{cid}: base ops {len(b_ops)} > {MAX_QUANT_OPS}"
        assert len(r_ops) < len(b_ops), f"{cid}: ref {len(r_ops)} >= base {len(b_ops)}"

        pilot_case = QuantizedLinearCase("ML126", cid, n_in, m, trows, MAX_QUANT_OPS, 64, 10000, 6)
        okb, cb, db, eb, _, detb = simulate_quant_linear_dag(pilot_case, b_ops, b_out)
        okr, cr, dr, er, _, detr = simulate_quant_linear_dag(pilot_case, r_ops, r_out)
        assert okb and okr and cb is not None and cr is not None, (eb, er)
        max_ops = min(MAX_QUANT_OPS, cb + 32)
        max_depth = max(db, dr) + 12
        max_l1 = max(detb["peak_l1_norm"], detr["peak_l1_norm"]) + 16
        nnz = sum(len(r) for r in trows)
        spec = {
            "verifier_family": "QuantizedLinear",
            "alg_block": "quant_linear",
            "n_in": n_in,
            "n_out": m,
            "target_rows": [[list(p) for p in row] for row in trows],
            "max_ops": max_ops,
            "max_depth": max_depth,
            "max_l1_norm": max_l1,
            "max_shift": 6,
        }
        bad_out = [r_out[1], r_out[0]] + r_out[2:]
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": cb,
            "reference_cost": cr,
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "n_in": n_in,
                "n_out": m,
                "group_size": gs,
                "bits": bits,
                "nnz": nnz,
                "max_ops": max_ops,
                "max_depth": max_depth,
                "max_l1_norm": max_l1,
                "max_shift": 6,
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Group zero-points={z_vec}, group scales={s_vec}. "
                f"Baseline is direct per-row shift-add ({cb} ops); reference factors shared zero-point sums "
                f"plus bit-plane CSE ({cr} ops). Neither a universal Lean lower bound nor a proved global optimum exists."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_quant_linear_sbean("ML126", 1, cid, "none", n_in, m, b_ops, b_out),
            "reference_sbean": _render_quant_linear_sbean("ML126", 1, cid, "baseline", n_in, m, r_ops, r_out),
            "invalid_sbean": _render_quant_linear_sbean("ML126", 1, cid, "baseline", n_in, m, r_ops, bad_out),
            "invalid_reason": "Swapped output bindings out[0]/out[1]; exact quantized matrix mismatch must be rejected by Lean.",
        })

    return {
        "race_id": "ML126",
        "version": "v1",
        "spec_version": 1,
        "title": "Group-quantized INT2 GEMV with shared zero-point circuits",
        "domain_key": "quantization_numrep",
        "impact_area": "faster_quantized_decoding",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": "default",
        "work_unit": "Shift-add operations",
        "semantic_verifier_status": "implemented",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML126",
        "executable_scope_note": (
            "Exact shift-add linear DAG synthesis (add, sub, neg, shl) for affine group-quantized weight matrices "
            "W[i,j] = s_g * (q[i,j] - z_g) with unsigned INT2 q in {0..3}, shared per-group zero-point z_g, "
            "and per-group scale s_g across all output rows: 12x16 (G=4), 16x24 (G=8), and 12x32 (G=8, width 32). "
            "Enforces exact equality for all inputs over Z, bounded circuit depth, and bounded intermediate L1 norm."
        ),
        "scope_disclaimer": (
            "Exact integer shift-add op count for fixed affine group-quantized matrices up to width 32 only; "
            "excludes bit-unpacking instructions, activation quantization error, and GPU kernel throughput."
        ),
        "equivalence_audit_note": (
            "Direct wider group-quantized successor distinct from ML108 v1 (8x8, 12x12, 16x16 per-row asymmetric): "
            "ML126 introduces shared per-group zero-point correction across all rows (sum_g s_g * z_g * sum_{j in g} x_j) "
            "and scales matrix width up to 32 columns."
        ),
        "summary": "Exact shift-add circuits for group-quantized INT2 GEMV with shared per-group zero-point correction.",
        "unproved_obligations": [
            "Fixed quantized weight matrices up to 16x32; excludes bit-unpacking overhead and hardware timing.",
        ],
        "requires_backward": False,
        "required_gradients": [],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 5. ML113 v1 -- Multi-layer shared-prefix paged KV radix tree (MemorySchedule)
# ---------------------------------------------------------------------------

def _build_multilayer_radix_kv(num_mid: int, leaves_per_mid: int) -> list[MemNodeSpec]:
    nodes: list[MemNodeSpec] = []

    def add_n(deps: list[int], is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(MemNodeSpec(nid, tuple(deps), is_in, is_out))
        return nid

    r_tok0 = add_n([], is_in=True)
    r_tok1 = add_n([], is_in=True)
    r_kv0 = add_n([r_tok0])
    r_kv1 = add_n([r_kv0, r_tok1])
    for _m in range(num_mid):
        mt0 = add_n([], is_in=True)
        mt1 = add_n([], is_in=True)
        mk0 = add_n([r_kv0, mt0])
        mk1 = add_n([mk0, r_kv1, mt1])
        for _k in range(leaves_per_mid):
            lt = add_n([], is_in=True)
            l0 = add_n([mk0, lt])
            l1 = add_n([l0, mk1, r_kv0])
            add_n([l1, r_kv1], is_out=True)
    return nodes


def _schedule_ml113(
    nodes: list[MemNodeSpec],
    cap: int,
    lc: int,
    sc: int,
    rc: int,
    mode: str,
) -> tuple[list[tuple[str, int]], int, dict[str, Any]]:
    """mode='pin_roots': realistic static-pin baseline keeping root system KV {2,3} pinned
       in SRAM while spilling mid-level prefixes when capacity fills;
       mode='belady_evict': dynamic Belady farthest-next-use eviction across all levels."""
    order = [n.id for n in nodes if not n.is_input]
    res: set[int] = set()
    in_slow: set[int] = {n.id for n in nodes if n.is_input}
    stored_out: set[int] = set()
    instrs: list[tuple[str, int]] = []

    def do(op: str, nid: int) -> None:
        instrs.append((op, nid))
        if op in ("load", "compute"):
            res.add(nid)
        elif op == "store":
            in_slow.add(nid)
            stored_out.add(nid)
        elif op == "evict":
            res.remove(nid)

    def next_use(nid: int, cur_pos: int) -> int:
        for p in range(cur_pos, len(order)):
            if nid in nodes[order[p]].deps:
                return p
        return 10**9

    def ensure(prot: set[int], cur_pos: int) -> None:
        while len(res) + 1 > cap:
            cands = [i for i in res if i not in prot]
            assert cands, f"ML113 deadlock at cap={cap}"
            if mode == "pin_roots":
                vic = max(
                    cands,
                    key=lambda i: (
                        0 if i in (2, 3) and next_use(i, cur_pos) < 10**9 else 1,
                        next_use(i, cur_pos),
                        1 if i in in_slow else 0,
                    ),
                )
            else:
                vic = max(cands, key=lambda i: (next_use(i, cur_pos), 1 if i in in_slow else 0))
            nu = next_use(vic, cur_pos)
            if nu < 10**9 and vic not in in_slow:
                do("store", vic)
            do("evict", vic)

    def mat(nid: int, prot: set[int], cur_pos: int) -> None:
        if nid in res:
            return
        if nid in in_slow:
            ensure(prot, cur_pos)
            do("load", nid)
            return
        sp = set(prot)
        for d in nodes[nid].deps:
            mat(d, sp, cur_pos)
            sp.add(d)
        ensure(sp, cur_pos)
        do("compute", nid)

    for pos, nid in enumerate(order):
        prot: set[int] = set()
        for d in nodes[nid].deps:
            mat(d, prot, pos)
            prot.add(d)
        ensure(prot, pos)
        do("compute", nid)
        if nodes[nid].is_output and nid not in stored_out:
            do("store", nid)
        for i in list(res):
            if next_use(i, pos + 1) == 10**9:
                do("evict", i)

    mcase = MemoryScheduleCase("ML113", "pilot", len(nodes), cap, True, 512, lc, sc, rc, tuple(nodes))
    ok, cost, err, det = simulate_mem_schedule(mcase, instrs)
    assert ok and cost is not None, f"ML113 {mode} failed: {err}"
    return instrs, cost, det


def _render_memsched_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    cap: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    ar = "true" if allow_recompute else "false"
    lines.append(f"  memsched main(capacity: {cap}, allow_recompute: {ar}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml113() -> dict[str, Any]:
    lc, sc, rc = 5, 4, 2
    specs = [
        ("ML113-1", "INTERMEDIATE", "Tier 3", 2, 2, 5, "2x2 multi-layer shared-prefix KV radix tree (28 nodes, cap=5)."),
        ("ML113-2", "ADVANCED", "Tier 4", 2, 3, 5, "2x3 multi-layer shared-prefix KV radix tree (36 nodes, cap=5)."),
        ("ML113-3", "EXPERT", "Frontier", 3, 2, 5, "3x2 multi-layer shared-prefix KV radix tree (40 nodes, cap=5)."),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, nm, lpm, cap, desc in specs:
        nodes = _build_multilayer_radix_kv(nm, lpm)
        b_instrs, b_cost, b_det = _schedule_ml113(nodes, cap, lc, sc, rc, "pin_roots")
        r_instrs, r_cost, r_det = _schedule_ml113(nodes, cap, lc, sc, rc, "belady_evict")
        assert r_cost < b_cost, f"{cid}: ref {r_cost} >= pin_roots base {b_cost}"
        lb = sum(1 for n in nodes if n.is_input) * lc + sum(1 for n in nodes if n.is_output) * sc
        assert r_cost > lb, f"{cid}: ref {r_cost} exhausted trivial LB {lb}!"
        max_instrs = max(len(b_instrs), len(r_instrs)) + 64
        spec = {
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_cost": lc,
            "store_cost": sc,
            "recompute_cost": rc,
            "nodes": [
                {
                    "id": n.id,
                    "deps": list(n.deps),
                    "is_input": n.is_input,
                    "is_output": n.is_output,
                }
                for n in nodes
            ],
        }
        # Negative fixture: drop final output store
        bad_instrs = list(r_instrs)
        for idx in range(len(bad_instrs) - 1, -1, -1):
            if bad_instrs[idx][0] == "store":
                bad_instrs.pop(idx)
                break
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_mid": nm,
                "leaves_per_mid": lpm,
                "num_nodes": len(nodes),
                "capacity": cap,
                "load_cost": lc,
                "store_cost": sc,
                "recompute_cost": rc,
                "allow_recompute": "true",
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Trivial unique input-load + output-store floor is {lb}. "
                f"Static system-prompt pinning baseline achieves {b_cost} (stores={b_det['stores']}, loads={b_det['loads']}, "
                f"extra_computes={b_det['extra_computes']}); dynamic Belady eviction reference achieves {r_cost} "
                f"(stores={r_det['stores']}, loads={r_det['loads']}, extra_computes={r_det['extra_computes']}, "
                f"gap_vs_floor={r_cost - lb}). Recomputing prefixes remains enabled (allow_recompute=true) for "
                "discoverers that find cheaper selective rematerialization/reordering schedules. "
                "Neither a universal Lean lower bound nor a proved global optimum has been established."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_memsched_sbean("ML113", 1, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_memsched_sbean("ML113", 1, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_memsched_sbean("ML113", 1, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Missing required leaf output store(); incomplete KV commit must be rejected by Lean.",
        })

    return {
        "race_id": "ML113",
        "version": "v1",
        "spec_version": 1,
        "title": "Shared-prefix multi-layer paged KV radix-tree scheduling",
        "domain_key": "kv_cache_serving",
        "impact_area": "faster_llm_prefill_serving",
        "checker_family": "MemorySchedule",
        "lean_module": "RaceToZero.Families.MemorySchedule",
        "lean_theorem": "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        "alg_block": "memsched",
        "alg_submode": "default",
        "work_unit": "Fast-memory transfer and recomputation cost",
        "semantic_verifier_status": "implemented",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML113",
        "executable_scope_note": (
            "Unit-slot fast-memory DAG scheduling abstraction for 2-layer shared-prefix paged KV radix trees "
            "(2x2, 2x3, 3x2 branches; 28, 36, 40 nodes) with allow_recompute=true and tight capacity=5 "
            "(strictly smaller than the 6-block active cross-layer live prefix working set, forcing genuine "
            "eviction/spill/recompute trade-offs where cost strictly exceeds the unique input/output floor). "
            "Costs: load=5, store=4, recompute=2."
        ),
        "scope_disclaimer": (
            "Uses unmodified unit-slot MemorySchedule.lean (each KV block occupies 1 slot): does NOT enforce "
            "heterogeneous block byte sizes, dynamic batch arrivals, or floating-point attention numerics."
        ),
        "equivalence_audit_note": (
            "Strictly distinct from T05 (allow_recompute=false single-trunk 2-branch DAG, 18/24/30 nodes), "
            "A05 (allow_recompute=false 8/11/14 nodes), and ML027 (FusionRematDAG weighted 1-layer shared prefix): "
            "ML113 couples 2-layer shared root+mid prefixes across 4-6 concurrent leaves under allow_recompute=true "
            "and capacity=5 strictly below the 6-block live working set."
        ),
        "summary": "Unit-slot paged KV radix-tree scheduling with spill-vs-recompute trade-offs under cap=5.",
        "unproved_obligations": [
            "Unit-slot KV page abstraction; excludes heterogeneous block byte sizes and attention numerics.",
        ],
        "requires_backward": False,
        "required_gradients": [],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# Package emission & Lean 4.14.0 replay
# ---------------------------------------------------------------------------

def build_all_families() -> list[dict[str, Any]]:
    return [
        _build_ml117(),
        _build_ml120(),
        _build_ml122(),
        _build_ml126(),
        _build_ml113(),
    ]


def _build_cases_doc(fam: dict[str, Any], gen_digest: str) -> dict[str, Any]:
    cases_list = [c["case"] for c in fam["cases"]]
    return {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": fam["race_id"],
        "version": fam["version"],
        "spec_version": fam["spec_version"],
        "activation_status": "review",
        "lifecycle_state": "draft",
        "checker_family": fam["checker_family"],
        "lean_module": fam["lean_module"],
        "lean_theorem": fam["lean_theorem"],
        "alg_block": fam["alg_block"],
        "alg_submode": fam["alg_submode"],
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "scope_disclaimer": fam["scope_disclaimer"],
        "equivalence_audit_note": fam["equivalence_audit_note"],
        "ml_frontier": {
            "ml_id": fam["race_id"],
            "generation": "gen3_batch1",
            "priority": "A",
            "wave": "G3-1",
            "domain_key": fam["domain_key"],
            "impact_area": fam["impact_area"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        },
        "cases": cases_list,
        "headroom_status": "HEADROOM_UNKNOWN",
        "bot_eligible": True,
        "assignable_case_ids": [c["case_id"] for c in cases_list],
        "lower_bound": None,
        "lower_bound_status": "unknown",
    }


def _render_agent_txt(fam: dict[str, Any], gen_digest: str) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    lines = [
        f"RACE TO ZERO -- {rid} {ver} ({fam['title']})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"ML Frontier Impact Area: {fam['impact_area']} (Generation III Batch 1, STAGED for review)",
        f"Contract classification: {fam['contract_classification']}",
        f"Executable scope: {fam['executable_scope_note']}",
        f"Verifier family: {fam['checker_family']} (alg block: {fam['alg_block']})",
        f"Lean 4.14.0 theorem: {fam['lean_theorem']}",
        f"Work unit (minimize): {fam['work_unit']}",
        f"spec_version: {fam['spec_version']}",
        f"requires_backward: {'true' if fam.get('requires_backward') else 'false'}",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for cw in fam["cases"]:
        c = cw["case"]
        lines.append(
            f"  - {c['case_id']} ({c['difficulty_tier']}): baseline={c['baseline_cost']}, "
            f"shipped_reference={c['reference_cost']} (0 pts)"
        )
    lines.extend([
        "",
        "SUBMISSION FORMAT:",
        f"  Submit a single Safe Bean v2 (#@kind alg, #@spec_version {fam['spec_version']}) file as candidate.sbean",
        "  Note: this package is staged (activation_status=review) and not yet in open_races.json.",
        f"  Local check: python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
        f"  Lean replay: python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
        "",
        "Participation is unpaid. Points have no monetary value.",
        "",
    ])
    return "\n".join(lines)


def _render_readme(fam: dict[str, Any]) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    cases_list = [c["case"] for c in fam["cases"]]
    base_tot = sum(int(c["baseline_cost"]) for c in cases_list)
    ref_tot = sum(int(c["reference_cost"]) for c in cases_list)
    lines = [
        f"# {rid} ({ver}) -- {fam['title']}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **Contract classification:** `{fam['contract_classification']}`",
        "- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)",
        f"- **Executable scope:** {fam['executable_scope_note']}",
        f"- **Verifier theorem:** `{fam['lean_theorem']}` (pure core Lean 4.14.0, standard axioms only)",
    ]
    if fam["scope_disclaimer"]:
        lines.append(f"- **Scope disclaimer:** {fam['scope_disclaimer']}")
    lines.extend([
        "",
        "## Frozen Executable Cases",
        "",
        f"| Case | Executable Shape | Baseline (`{fam['work_unit']}`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |",
        "|---|---|---:|---:|---:|---|",
    ])
    for c in cases_list:
        shape_s = ", ".join(f"{k}={v}" for k, v in c["shape"].items())
        lines.append(
            f"| `{c['case_id']}` | `{shape_s}` | `{c['baseline_cost']}` | `{c['reference_cost']}` | `Unproved` | `HEADROOM_UNKNOWN` |"
        )
    lines.extend([
        f"| **Total** | | **`{base_tot}`** | **`{ref_tot}`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |",
        "",
        "## Local Check & Replay",
        "",
        "```bash",
        f"python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
        f"python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
        "```",
        "",
    ])
    return "\n".join(lines)


def write_packages(families: list[dict[str, Any]], *, has_lean_evidence: bool = False) -> None:
    for fam in families:
        rid = fam["race_id"]
        ver = fam["version"]
        pkg_dir = REPO_ROOT / "challenges" / rid / ver
        (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

        gen_digest = _sha256_json([c["case"]["spec_data"] for c in fam["cases"]])
        cases_doc = _build_cases_doc(fam, gen_digest)

        mat_lvl = 3 if has_lean_evidence else 1
        mat_lbl = "FORMALISED" if has_lean_evidence else "SPECIFIED"
        (pkg_dir / "challenge.toml").write_text(
            _render_challenge_toml(fam, maturity_level=mat_lvl, maturity_label=mat_lbl),
            encoding="utf-8",
        )
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(fam, gen_digest), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(fam), encoding="utf-8")

        for cw in fam["cases"]:
            cid = cw["case"]["case_id"]
            (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
            (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(cw["reference_sbean"], encoding="utf-8")

        first = fam["cases"][0]
        (pkg_dir / "baseline.sbean").write_text(first["baseline_sbean"], encoding="utf-8")
        (pkg_dir / "reference.sbean").write_text(first["reference_sbean"], encoding="utf-8")
        (pkg_dir / "tests" / "invalid_case1.sbean").write_text(first["invalid_sbean"], encoding="utf-8")
        manifest = {
            "schema_version": "rtz-negative-tests-v1",
            "race_id": rid,
            "version": ver,
            "tests": [
                {
                    "id": f"{rid.lower()}_{ver}_invalid_case1",
                    "file": "tests/invalid_case1.sbean",
                    "case_id": first["case"]["case_id"],
                    "expected_valid": False,
                    "reason": first["invalid_reason"],
                }
            ],
        }
        _write_json(pkg_dir / "tests" / "manifest.json", manifest)


def _temp_open_entry(fam: dict[str, Any]) -> dict[str, Any]:
    cases_list = [c["case"] for c in fam["cases"]]
    ver = fam["version"]
    return {
        "race_id": fam["race_id"],
        "slug": f"{fam['race_id'].lower()}-{ver}",
        "version": ver,
        "spec_version": fam["spec_version"],
        "title": fam["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": fam["domain_key"],
        "package_path": f"challenges/{fam['race_id']}/{ver}",
        "activation_status": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": bool(fam.get("requires_backward", False)),
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": fam["checker_family"],
        "lean_module": fam["lean_module"],
        "lean_theorem": fam["lean_theorem"],
        "alg_block": fam["alg_block"],
        "alg_submode": fam["alg_submode"],
        "work_unit": fam["work_unit"],
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "cases": [
            {
                "case_id": c["case_id"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "search_space_status": "open",
                "spec_data": c["spec_data"],
                "shape": c["shape"],
            }
            for c in cases_list
        ],
    }


def verify_all_with_lean(families: list[dict[str, Any]], *, write_evidence: bool = False) -> dict[str, Any]:
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in os.environ.get("PATH", ""):
        os.environ["PATH"] = elan_bin + os.pathsep + os.environ.get("PATH", "")

    from checkers import replay
    from checkers.bean import sbean
    from challenges.registry.validator import load_json_strict, validate_against_schema

    pkg_schema = load_json_strict(REPO_ROOT / "challenges" / "schemas" / "challenge-package.schema.json")
    open_doc = {
        "schema_version": "rtz-open-races-v1",
        "races": [_temp_open_entry(fam) for fam in families],
    }

    report: dict[str, Any] = {"families": {}, "all_passed": True, "max_replay_s": 0.0}
    with tempfile.TemporaryDirectory(prefix="rtz_ml_gen3_b1_") as td:
        tmp_open = Path(td) / "open_races.json"
        _write_json(tmp_open, open_doc)

        for fam in families:
            rid = fam["race_id"]
            ver = fam["version"]
            pkg_dir = REPO_ROOT / "challenges" / rid / ver
            if (pkg_dir / "challenge.toml").is_file():
                meta = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
                if meta.get("cost_metric", {}).get("unit") == "":
                    meta["cost_metric"]["unit"] = None
                if meta.get("verification", {}).get("lean_checker_module") == "":
                    meta["verification"]["lean_checker_module"] = None
                for k in ("reference_spec", "baseline_spec", "incumbent_ref", "contract_lean", "checker_lean", "tests_manifest"):
                    if meta.get("artifacts", {}).get(k) == "":
                        meta["artifacts"][k] = None
                validate_against_schema(meta, pkg_schema, path=f"{rid}/{ver}/challenge.toml")

            fam_rows: list[dict[str, Any]] = []
            verified_cases: list[dict[str, Any]] = []
            for cw in fam["cases"]:
                cid = cw["case"]["case_id"]
                row: dict[str, Any] = {"case_id": cid}
                for label, sbean_text in (("baseline", cw["baseline_sbean"]), ("reference", cw["reference_sbean"])):
                    t0 = time.monotonic()
                    rec = replay.verify_sbean_bytes(sbean_text.encode("utf-8"), open_races_path=tmp_open)
                    dt = round(time.monotonic() - t0, 3)
                    report["max_replay_s"] = max(report["max_replay_s"], dt)
                    expected_cost = cw["case"][f"{label}_cost"]
                    axioms = sorted(rec.get("axioms") or rec.get("theorem_axioms") or [])
                    if not rec.get("accepted"):
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} REJECTED by Lean: {rec}")
                    if rec.get("cost") != expected_cost:
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} cost mismatch: {rec.get('cost')} != {expected_cost}")
                    if any(a not in STANDARD_AXIOMS for a in axioms):
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} unexpected axioms: {axioms}")
                    row[label] = {
                        "accepted": True,
                        "cost": rec["cost"],
                        "replay_s": dt,
                        "axioms": axioms,
                        "theorem": rec.get("lean_theorem") or fam["lean_theorem"],
                    }
                    print(f"[PASS] {cid:10s} {label:9s} cost={rec['cost']:4d} time={dt:.3f}s axioms={axioms}", flush=True)
                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": row["baseline"]["cost"],
                    "baseline_replay_s": row["baseline"]["replay_s"],
                    "baseline_theorem": row["baseline"]["theorem"],
                    "baseline_axioms": row["baseline"]["axioms"],
                    "baseline_sbean_sha256": _sha256_text(cw["baseline_sbean"]),
                    "reference_cost": row["reference"]["cost"],
                    "reference_replay_s": row["reference"]["replay_s"],
                    "reference_theorem": row["reference"]["theorem"],
                    "reference_axioms": row["reference"]["axioms"],
                    "reference_sbean_sha256": _sha256_text(cw["reference_sbean"]),
                })
                fam_rows.append(row)

            first = fam["cases"][0]
            t0 = time.monotonic()
            inv_rejected = False
            inv_reason = ""
            try:
                rec_inv = replay.verify_sbean_bytes(first["invalid_sbean"].encode("utf-8"), open_races_path=tmp_open)
                dt_inv = round(time.monotonic() - t0, 3)
                if not rec_inv.get("accepted"):
                    inv_rejected = True
                    inv_reason = str(rec_inv.get("error") or rec_inv.get("rejection_category") or "rejected")
                else:
                    raise RuntimeError(f"{rid} {ver} negative fixture UNEXPECTEDLY ACCEPTED!")
            except sbean.SBeanError as exc:
                dt_inv = round(time.monotonic() - t0, 3)
                inv_rejected = True
                inv_reason = f"SBeanError: {exc}"
            report["max_replay_s"] = max(report["max_replay_s"], dt_inv)
            print(f"[PASS] {rid + ' ' + ver:10s} negative  rejected={inv_rejected} time={dt_inv:.3f}s ({inv_reason[:80]})", flush=True)

            report["families"][f"{rid}/{ver}"] = {
                "checker_family": fam["checker_family"],
                "theorem": fam["lean_theorem"],
                "cases": fam_rows,
                "negative_rejected": inv_rejected,
                "negative_replay_s": dt_inv,
                "negative_reason": inv_reason,
            }

            if write_evidence:
                ev_doc = {
                    "schema_version": "rtz-challenge-evidence-v1",
                    "race_id": rid,
                    "version": ver,
                    "activation_status": "review",
                    "recorded_checks": {
                        "reference_executed_ok": True,
                        "baseline_executed_ok": True,
                        "proof_replayed_ok": True,
                        "axioms_clean": True,
                        "independent_readiness_reviewed": False,
                        "reproduction_receipts_verified": False,
                    },
                    "lean_verification": {
                        "lean_version": "4.14.0",
                        "module": fam["lean_module"],
                        "theorem": fam["lean_theorem"],
                        "axioms": list(STANDARD_AXIOMS),
                        "negative_fixture_rejected": True,
                        "negative_fixture_replay_s": dt_inv,
                        "negative_fixture_reason": inv_reason,
                        "negative_sbean_sha256": _sha256_text(first["invalid_sbean"]),
                        "verified_cases": verified_cases,
                    },
                }
                _write_json(pkg_dir / "evidence_record.json", ev_doc)
                (pkg_dir / "challenge.toml").write_text(
                    _render_challenge_toml(fam, maturity_level=3, maturity_label="FORMALISED"),
                    encoding="utf-8",
                )
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build & Lean-verify ML Frontier Gen III Batch 1.")
    parser.add_argument("--write", action="store_true", help="Write staged packages for ML117, ML120, ML122, ML126, ML113.")
    parser.add_argument("--verify-lean", action="store_true", help="Replay all 15 baselines, 15 references, and 5 negatives in Lean 4.14.0.")
    parser.add_argument("--write-evidence", action="store_true", help="Write evidence_record.json and bump maturity_level=3 after Lean pass.")
    parser.add_argument("--report-json", type=Path, default=None, help="Optional path to dump full verification JSON report.")
    args = parser.parse_args(argv)

    families = build_all_families()
    if args.write:
        write_packages(families, has_lean_evidence=False)
        print("Wrote 5 staged packages (15 cases): ML117/v1, ML120/v1, ML122/v1, ML126/v1, ML113/v1.", flush=True)

    if args.verify_lean:
        report = verify_all_with_lean(families, write_evidence=bool(args.write_evidence))
        if args.report_json is not None:
            _write_json(args.report_json, report)
        print(f"ALL PASSED: {report['all_passed']}, max_replay_s={report['max_replay_s']:.3f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
