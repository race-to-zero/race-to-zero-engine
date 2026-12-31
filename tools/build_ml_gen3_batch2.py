#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and Lean 4.14.0 verifier for ML Frontier Gen III Batch 2.

Generates 5 cleanly staged, non-duplicate families (15 cases) reusing existing
pure-core Lean 4.14.0 checkers with ZERO Lean modifications and ZERO edits to
open_races.json, readiness_matrix.json, licence_provenance.json,
headroom_report.json, events/ledger.jsonl, snapshot.json, or Gen III Batch 1
packages (ML113, ML117, ML120, ML122, ML126):

  - ML118 v1 (BilinearTensor / bilin_tensor)         -- Q/K/V shared-operand GEMM:
      (2,2,3)x3 = <2,2,9> (36->32), (2,3,2)x3 = <2,3,6> (36->30), (3,3,2)x3 = <3,3,6> (54->45)
  - ML123 v1 (MemorySchedule / memsched)             -- Multi-layer attention-sink + sliding-window KV compaction
  - ML124 v1 (CommunicationSchedule / commsched)     -- Contention-limited MoE dispatch over 2-tier relay-switch fat-tree
  - ML125 v1 (CommunicationSchedule / commsched)     -- Heterogeneous hybrid ZeRO-2/3 AR+RS with pre-reduced shards
  - ML127 v1 (BitwiseCircuit / bitdag, total)        -- Exact MXFP4 E2M1 / FP3 block-scale dequant + Hadamard butterfly

Honest skips / deferrals (NO duplicate or semantically mismatched packages emitted):
  - ML119 (BilinearTensor): R2 3-tensor relaxation already ships as open race ML014
      ((2,2,2) byte-identical n_a=8,n_b=8,n_c=12, 24->21; (2,3,2) 36->33; (2,3,3) 54->45);
      R1 (quadratic-form cancellation), R3 (causal two-phase training), and R4
      (memory-coupled training) require new Lean verifiers; (3,3,3) R2 (rank<=69)
      exceeds BilinearTensor.lean kernel scaling (~50).
  - ML115 (GraphElimination): GraphElimination.lean models only Jacobian vertex elimination
      (inDeg*outDeg over Z) and undirected sparse Cholesky fill-in (d*(d+1)). Neither models
      associative (m,l,O) online-softmax merge/rescale costs or heterogeneous edge penalties.
  - ML118 omitted shapes: (2,2,2)x3 = <2,2,6> duplicates ML004-2 (zero cross-QKV gain over
      3*7=21); (2,2,1)x3 = <2,2,3> is mode-permutation isomorphic to ML002-1 (<2,3,2>);
      (3,3,3)x3 = <3,3,9> (rank<=69) is deferred pending sparse/modular Lean scaling.

Usage:
    python3 tools/build_ml_gen3_batch2.py --write
    python3 tools/build_ml_gen3_batch2.py --verify-lean
    python3 tools/build_ml_gen3_batch2.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
import hashlib
import heapq
import json
from math import ceil
import os
from pathlib import Path
import re
import resource
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.bilinear_tensor import (
    BilinTensorEntry,
    BilinTerm,
    BilinearTensorCase,
    check_bilinear_tensor,
    compute_bilinear_add_ops,
)
from checkers.families.bitwise_circuit import (
    compute_input_truth_tables,
    evaluate_bit_dag,
)
from checkers.families.memory_schedule import (
    MemNodeSpec,
    MemoryScheduleCase,
    simulate_mem_schedule,
)
from tools.audit_headroom import compute_executable_shape

GENERATOR_ID = "ml_gen3_batch2_builder"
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


def _assert_pure_ascii(text: str, label: str) -> None:
    for idx, ch in enumerate(text):
        code = ord(ch)
        if code == 10:
            continue
        if code < 0x20 or code > 0x7E:
            raise ValueError(f"Non-ASCII character {ch!r} (U+{code:04X}) at index {idx} in {label}")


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
        "requires_backward = false",
        "required_gradients = []",
        f"notes = {_toml_scalar('Clean-room Apache-2.0 ML Frontier Gen III Batch 2 specification verified in ' + fam['lean_module'] + '.')}",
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
    _assert_pure_ascii(text, f"{fam['race_id']}/challenge.toml")
    tomllib.loads(text)
    return text


# ---------------------------------------------------------------------------
# Family 1: ML118 -- Q/K/V Shared-Operand GEMM Bilinear Rank (BilinearTensor)
# ---------------------------------------------------------------------------

def _matmul_entries(m: int, k: int, n: int) -> list[list[int]]:
    """Standard row-major matmul tensor <m, k, n>: C[i,j] = sum_p A[i,p] * B[p,j]."""
    entries: list[list[int]] = []
    for i in range(m):
        for j in range(n):
            c_idx = i * n + j
            for p in range(k):
                a_idx = i * k + p
                b_idx = p * n + j
                entries.append([a_idx, b_idx, c_idx, 1])
    entries.sort(key=lambda e: (e[0], e[1], e[2]))
    return entries


def _strassen_2x2x2_terms() -> list[BilinTerm]:
    """Exact rank-7 Strassen decomposition for <2,2,2> over Z."""
    raw = [
        # M1 = (a00 + a11)(b00 + b11)
        ([(0, 1), (3, 1)], [(0, 1), (3, 1)], [(0, 1), (3, 1)]),
        # M2 = (a10 + a11) b00
        ([(2, 1), (3, 1)], [(0, 1)], [(2, 1), (3, -1)]),
        # M3 = a00 (b01 - b11)
        ([(0, 1)], [(1, 1), (3, -1)], [(1, 1), (3, 1)]),
        # M4 = a11 (b10 - b00)
        ([(3, 1)], [(0, -1), (2, 1)], [(0, 1), (2, 1)]),
        # M5 = (a00 + a01) b11
        ([(0, 1), (1, 1)], [(3, 1)], [(0, -1), (1, 1)]),
        # M6 = (a10 - a00)(b00 + b01)
        ([(0, -1), (2, 1)], [(0, 1), (1, 1)], [(3, 1)]),
        # M7 = (a01 - a11)(b10 + b11)
        ([(1, 1), (3, -1)], [(2, 1), (3, 1)], [(0, 1)]),
    ]
    return [BilinTerm(tuple(sorted(u)), tuple(sorted(v)), tuple(sorted(w))) for u, v, w in raw]


def _load_3x2x3_15mul_terms() -> list[BilinTerm]:
    """Load clean-room Apache-2.0 15-mul <3,2,3> block from ML101-1 (terms 0..14).

    In ML101-1 (<3,4,3>), block 0 covers A rows 0..2, cols 0..1 (indices 0,1,4,5,8,9),
    B rows 0..1, cols 0..2 (indices 0..5), and C rows 0..2, cols 0..2 (indices 0..8).
    """
    src = REPO_ROOT / "challenges" / "ML101" / "v1" / "examples" / "reference_ML101-1.sbean"
    text = src.read_text(encoding="utf-8")
    a_map = {0: 0, 1: 1, 4: 2, 5: 3, 8: 4, 9: 5}
    raw_matches = re.findall(r"term\((\[.*?\]),\s*(\[.*?\]),\s*(\[.*?\])\);", text)
    assert len(raw_matches) >= 15, "ML101-1 reference missing expected 15-mul block"
    terms: list[BilinTerm] = []
    for u_s, v_s, w_s in raw_matches[:15]:
        u = tuple(sorted((a_map[i], c) for i, c in json.loads(u_s.replace("(", "[").replace(")", "]"))))
        v = tuple(sorted((j, c) for j, c in json.loads(v_s.replace("(", "[").replace(")", "]"))))
        w = tuple(sorted((k, c) for k, c in json.loads(w_s.replace("(", "[").replace(")", "]"))))
        terms.append(BilinTerm(u, v, w))
    # Verify exact <3,2,3> tensor equality before returning
    check_case = BilinearTensorCase(
        race_id="_CHECK",
        case_id="_3x2x3",
        n_a=6,
        n_b=6,
        n_c=9,
        entries=tuple(BilinTensorEntry(*e) for e in _matmul_entries(3, 2, 3)),
        max_rank=15,
        max_add_ops=512,
        max_coeff_abs=100,
        max_denom=10,
    )
    ok, rank, _, err, _ = check_bilinear_tensor(check_case, 1, terms)
    assert ok and rank == 15, f"Extracted <3,2,3> 15-mul block failed: ok={ok} rank={rank} err={err}"
    return terms


def _lift_matmul_block(
    terms: list[BilinTerm],
    m_sub: int,
    k_sub: int,
    n_sub: int,
    m_full: int,
    k_full: int,
    n_full: int,
    i0: int = 0,
    p0: int = 0,
    j0: int = 0,
    mode_perm: tuple[int, int, int] = (0, 1, 2),
) -> list[BilinTerm]:
    """Lift a <m_sub, k_sub, n_sub> decomposition into <m_full, k_full, n_full>.

    mode_perm is a permutation of (0,1,2) mapping target modes (A, B, C) from source
    modes (u, v, w) of the underlying matmul tensor:
      source 0 = A[i, p] (m_sub x k_sub)
      source 1 = B[p, j] (k_sub x n_sub)
      source 2 = C[i, j] (m_sub x n_sub)
    For standard matmul trace Tr(A B C^T):
      (0, 1, 2) -> <m, k, n>
      (1, 0, 2) -> <n, k, m> (transpose identity)
      (0, 2, 1) -> <m, n, k> (cyclic swap B <-> C)
      (2, 1, 0) -> <k, m, n> (swap A <-> C)
      (1, 2, 0) -> <k, n, m>
      (2, 0, 1) -> <n, m, k>
    """
    # Map each source index to (i, p, j) coordinates via mode_perm = None case first:
    # We handle the exact permutations we use explicitly so every index is crystal clear.
    def _remap_standard(u: tuple[tuple[int, int], ...], v: tuple[tuple[int, int], ...], w: tuple[tuple[int, int], ...]) -> BilinTerm:
        if mode_perm == (0, 1, 2):
            # <m_sub, k_sub, n_sub> into <m_full, k_full, n_full>
            nu = tuple(sorted(((i0 + idx // k_sub) * k_full + (p0 + idx % k_sub), c) for idx, c in u))
            nv = tuple(sorted(((p0 + idx // n_sub) * n_full + (j0 + idx % n_sub), c) for idx, c in v))
            nw = tuple(sorted(((i0 + idx // n_sub) * n_full + (j0 + idx % n_sub), c) for idx, c in w))
            return BilinTerm(nu, nv, nw)
        if mode_perm == (0, 2, 1):
            # Swap B and C: source <m_sub, k_sub, n_sub> computes Tr(A B C^T)
            # Re-interpreting source C as target B (indexed i,j), source B as target C (indexed p,j):
            # Target tensor is <m_sub, n_sub, k_sub> with A_t[i,j]=A[i,p]? Wait:
            # Exact identity: T_{A,B,C} = sum_{i,p,j} A[i,p] B[p,j] C[i,j].
            # Setting A_t[i,j]=C[i,j] (m_sub x n_sub), B_t[j,p]=B[p,j] (n_sub x k_sub), C_t[i,p]=A[i,p] (m_sub x k_sub)
            # yields <m_sub, n_sub, k_sub> directly!
            # Here we place source C->A_t, B->B_t, A->C_t (mode_perm (2, 1, 0)).
            raise ValueError("Use explicit mode_perm (2,1,0) or (1,2,0) or (0,1,2)")
        if mode_perm == (2, 1, 0):
            # A_t[i, j] = C_src[i, j] (shape m_sub x n_sub)
            # B_t[j, p] = B_src[p, j] (shape n_sub x k_sub)
            # C_t[i, p] = A_src[i, p] (shape m_sub x k_sub)
            # => target <m_sub, n_sub, k_sub> lifted with offsets (i0, j0, p0) into <m_full, k_full, n_full>
            na = tuple(sorted(((i0 + idx // n_sub) * k_full + (j0 + idx % n_sub), c) for idx, c in w))
            nb = tuple(sorted(((j0 + idx % n_sub) * n_full + (p0 + idx // n_sub), c) for idx, c in v))
            nc = tuple(sorted(((i0 + idx // k_sub) * n_full + (p0 + idx % k_sub), c) for idx, c in u))
            return BilinTerm(na, nb, nc)
        if mode_perm == (1, 0, 2):
            # A_t[j, p] = B_src[p, j] (shape n_sub x k_sub)
            # B_t[p, i] = A_src[i, p] (shape k_sub x m_sub)
            # C_t[j, i] = C_src[i, j] (shape n_sub x m_sub)
            # => target <n_sub, k_sub, m_sub>
            na = tuple(sorted(((i0 + idx % n_sub) * k_full + (p0 + idx // n_sub), c) for idx, c in v))
            nb = tuple(sorted(((p0 + idx % k_sub) * n_full + (j0 + idx // k_sub), c) for idx, c in u))
            nc = tuple(sorted(((i0 + idx % n_sub) * n_full + (j0 + idx // n_sub), c) for idx, c in w))
            return BilinTerm(na, nb, nc)
        if mode_perm == (1, 2, 0):
            # A_t[j, i] = C_src[i, j] (shape n_sub x m_sub)
            # B_t[i, p] = A_src[i, p] (shape m_sub x k_sub)
            # C_t[j, p] = B_src[p, j] (shape n_sub x k_sub)
            # => target <n_sub, m_sub, k_sub>
            na = tuple(sorted(((i0 + idx % n_sub) * k_full + (j0 + idx // n_sub), c) for idx, c in w))
            nb = tuple(sorted(((j0 + idx // k_sub) * n_full + (p0 + idx % k_sub), c) for idx, c in u))
            nc = tuple(sorted(((i0 + idx % n_sub) * n_full + (p0 + idx // n_sub), c) for idx, c in v))
            return BilinTerm(na, nb, nc)
        raise ValueError(f"Unsupported mode_perm={mode_perm}")

    return [_remap_standard(t.u, t.v, t.w) for t in terms]


def _naive_matmul_terms(m: int, k: int, n: int) -> list[BilinTerm]:
    terms: list[BilinTerm] = []
    for i in range(m):
        for p in range(k):
            for j in range(n):
                terms.append(BilinTerm(((i * k + p, 1),), ((p * n + j, 1),), ((i * n + j, 1),)))
    return terms


def _render_bilin_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    alg_name: str,
    label: str,
    n_a: int,
    n_b: int,
    n_c: int,
    denom: int,
    terms: list[BilinTerm],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {alg_name} {{")
    lines.append(f"  bilin_tensor {label}(n_a: {n_a}, n_b: {n_b}, n_c: {n_c}, denom: {denom}) {{")
    for t in terms:
        us = ", ".join(f"({i}, {c})" for i, c in t.u)
        vs = ", ".join(f"({i}, {c})" for i, c in t.v)
        ws = ", ".join(f"({i}, {c})" for i, c in t.w)
        lines.append(f"    term([{us}], [{vs}], [{ws}]);")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml118() -> dict[str, Any]:
    s7 = _strassen_2x2x2_terms()
    hk15 = _load_3x2x3_15mul_terms()

    # Case specs: strictly non-isomorphic Q/K/V stacked tensors <m, k, 3n>
    # ML118-1: (2,2,3)x3 = <2,2,9> (sorted dims 4,18,18): 4*7 + 1*4 = 32 (beats sep 33 & naive 36)
    terms_1 = []
    for blk in range(4):
        terms_1.extend(_lift_matmul_block(s7, 2, 2, 2, 2, 2, 9, i0=0, p0=0, j0=2 * blk, mode_perm=(0, 1, 2)))
    for i in range(2):
        for p in range(2):
            terms_1.append(BilinTerm(((i * 2 + p, 1),), ((p * 9 + 8, 1),), ((i * 9 + 8, 1),)))

    # ML118-2: (2,3,2)x3 = <2,3,6> (sorted dims 6,12,18): 2 * <3,2,3> rotated (1,2,0)? No:
    # From <m_s=3, k_s=2, n_s=3>, mode_perm (2,1,0) gives <m_s=3, n_s=3, k_s=2> = <3,3,2>.
    # To get <2,3,3>, we need k_s=2 -> m_t=2, m_s=3 -> k_t=3, n_s=3 -> n_t=3!
    # Check: T_{A,B,C} = sum_{i in 3, p in 2, j in 3} A_s[i,p] B_s[p,j] C_s[i,j].
    # Set A_t[p, i] = A_s[i, p] (2x3), B_t[i, j] = C_s[i, j] (3x3), C_t[p, j] = B_s[p, j] (2x3)!
    # That is literally <2, 3, 3>!
    terms_2_single_233 = [
        BilinTerm(
            tuple(sorted(((idx % 2) * 3 + (idx // 2), c) for idx, c in t.u)),
            tuple(sorted((idx, c) for idx, c in t.w)),
            tuple(sorted((idx, c) for idx, c in t.v)),
        )
        for t in hk15
    ]
    terms_2 = []
    for blk in range(2):
        terms_2.extend(_lift_matmul_block(terms_2_single_233, 2, 3, 3, 2, 3, 6, i0=0, p0=0, j0=3 * blk, mode_perm=(0, 1, 2)))

    # ML118-3: (3,3,2)x3 = <3,3,6> (sorted dims 9,18,18): 3 * <3,3,2> = 45
    # From <3,2,3> (A_s[i,p] 3x2, B_s[p,j] 2x3, C_s[i,j] 3x3):
    #   A_t[i, j] = C_s[i, j] (3x3)
    #   B_t[j, p] = B_s[p, j] (3x2)
    #   C_t[i, p] = A_s[i, p] (3x2)
    # Verify: sum_{i in 3, j in 3, p in 2} A_t[i,j] B_t[j,p] C_t[i,p] = Tr(A_s B_s C_s^T).
    terms_3_single_332 = [
        BilinTerm(
            tuple(sorted((idx, c) for idx, c in t.w)),
            tuple(sorted(((idx % 3) * 2 + (idx // 3), c) for idx, c in t.v)),
            tuple(sorted((idx, c) for idx, c in t.u)),
        )
        for t in hk15
    ]
    terms_3 = []
    for blk in range(3):
        terms_3.extend(_lift_matmul_block(terms_3_single_332, 3, 3, 2, 3, 3, 6, i0=0, p0=0, j0=2 * blk, mode_perm=(0, 1, 2)))

    configs = [
        (
            "ML118-1",
            "INTERMEDIATE",
            "Tier 4",
            2,
            2,
            9,
            terms_1,
            "qkv_2x2x3_x3",
            "Exact cross-QKV savings verified: 4x Strassen <2,2,2> + 1x <2,2,1> gives rank 32 over Z, strictly beating separate 3x11=33 and naive 36 (matches Hopcroft-Kerr ceil(7*9/2)=32).",
        ),
        (
            "ML118-2",
            "ADVANCED",
            "Tier 5",
            2,
            3,
            6,
            terms_2,
            "qkv_2x3x2_x3",
            "Exact cross-QKV savings verified: 2x rotated Hopcroft-Kerr <3,2,3> gives rank 30 over Z, strictly beating separate 3x11=33 and naive 36 (upgrades docs/GRAND_CHALLENGES_ML118_ML119.md literature upper bound to Lean-verified witness).",
        ),
        (
            "ML118-3",
            "EXPERT",
            "Frontier",
            3,
            3,
            6,
            terms_3,
            "qkv_3x3x2_x3",
            "Open Grand Challenge slice: 3x rotated <3,3,2> gives rank 45 over Z vs naive 54; published rank upper bounds for <3,3,6> reach <=40 (strict cross-QKV improvement headroom open below 45).",
        ),
    ]

    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, m, k, n, ref_terms, lbl, note in configs:
        n_a, n_b, n_c = m * k, k * n, m * n
        entries = _matmul_entries(m, k, n)
        base_terms = _naive_matmul_terms(m, k, n)
        base_cost = len(base_terms)
        ref_cost = len(ref_terms)
        ref_adds = compute_bilinear_add_ops(n_c, ref_terms)
        base_adds = compute_bilinear_add_ops(n_c, base_terms)
        max_add_ops = max(ref_adds + 48, base_adds + 24)
        spec_data = {
            "verifier_family": "BilinearTensor",
            "alg_block": "bilin_tensor",
            "n_a": n_a,
            "n_b": n_b,
            "n_c": n_c,
            "entries": entries,
            "max_rank": base_cost,
            "max_add_ops": max_add_ops,
            "max_coeff_abs": 1000,
            "max_denom": 1000,
        }
        bcase = BilinearTensorCase(
            race_id="ML118",
            case_id=cid,
            n_a=n_a,
            n_b=n_b,
            n_c=n_c,
            entries=tuple(BilinTensorEntry(*e) for e in entries),
            max_rank=base_cost,
            max_add_ops=max_add_ops,
            max_coeff_abs=1000,
            max_denom=1000,
        )
        ok_b, rb, _, eb, _ = check_bilinear_tensor(bcase, 1, base_terms)
        assert ok_b and rb == base_cost, f"{cid} base failed: {eb}"
        ok_r, rr, _, er, _ = check_bilinear_tensor(bcase, 1, ref_terms)
        assert ok_r and rr == ref_cost, f"{cid} ref failed: {er}"
        assert ref_cost < base_cost

        # Negative fixture: drop last term so exact tensor equality fails
        inv_terms = ref_terms[:-1]
        ok_i, _, _, _, _ = check_bilinear_tensor(bcase, 1, inv_terms)
        assert not ok_i, f"{cid} negative fixture unexpectedly passed!"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": note,
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
            "literature_note": {
                "isomorphic_tensor": f"<{m},{k},{n}>",
                "qkv_shape": f"({m},{k},{n // 3})x3",
                "flattening_lb": max(n_a, n_b, n_c),
                "ref_add_ops": ref_adds,
                "source": note,
            },
        }
        alg_stem = cid.lower().replace("-", "_")
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_bilin_sbean("ML118", 1, cid, "none", f"{alg_stem}_base", lbl, n_a, n_b, n_c, 1, base_terms),
            "reference_sbean": _render_bilin_sbean("ML118", 1, cid, "baseline", f"{alg_stem}_ref", lbl, n_a, n_b, n_c, 1, ref_terms),
            "invalid_sbean": _render_bilin_sbean("ML118", 1, cid, "baseline", f"{alg_stem}_bad", lbl, n_a, n_b, n_c, 1, inv_terms),
            "invalid_reason": f"Missing rank-1 term ({len(inv_terms)} terms) fails exact entrywise tensor identity over Z.",
        })

    return {
        "race_id": "ML118",
        "version": "v1",
        "spec_version": 1,
        "title": "Shared-operand Q/K/V fused GEMM bilinear rank (<2,2,9>, <2,3,6>, <3,3,6>)",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "work_unit": "Bilinear multiplications (tensor rank R)",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "docs/GRAND_CHALLENGES_ML118_ML119.md",
        "summary": "Minimize exact non-commutative integer bilinear rank of stacked Q/K/V projection tensors (X W_Q, X W_K, X W_V) = <m,k,3n> with bounded addition ops.",
        "executable_scope_note": "Exact non-commutative integer bilinear 3-tensor decompositions over Z/Q (denom>=1) for strictly non-isomorphic Q/K/V stacked tensors: (2,2,3)x3 = <2,2,9> (n_a=4,n_b=18,n_c=18, 36->32 vs sep 33), (2,3,2)x3 = <2,3,6> (n_a=6,n_b=18,n_c=12, 36->30 vs sep 33), and (3,3,2)x3 = <3,3,6> (n_a=9,n_b=18,n_c=18, 54->45, open below <=40). Sorted mode triples (4,18,18), (6,12,18), and (9,18,18) are unique across open_races.json; omits (2,2,2)x3 (ML004-2, zero cross-QKV gain) and (2,2,1)x3 (mode-swap of ML002-1). Forward-only bilinear rank; requires_backward=false -- does not certify training backward gradients (dX, dW_Q, dW_K, dW_V) or FP16/BF16 numerical stability.",
        "scope_disclaimer": "Exact integer/rational non-commutative forward Q/K/V projection rank only; does not cover backward gradients, addition latency, register pressure, or floating-point rounding.",
        "equivalence_audit_note": "Verified unique mode-sorted triples (4,18,18), (6,12,18), (9,18,18) vs all 13 open BilinearTensor races in open_races.json. (2,2,2)x3=ML004-2 and (2,2,1)x3=mode-swap(ML002-1) intentionally excluded. (3,3,3)x3=<3,3,9> deferred pending sparse/modular Lean scaling above rank ~50.",
        "semantic_verifier_status": "implemented",
        "unproved_obligations": ["Floating-point numerical stability, recombination addition cost beyond max_add_ops ceiling, backward gradients, and GPU kernel timing are outside this exact bilinear-rank contract."],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Family 2: ML123 -- Multi-layer KV-cache compaction & sink eviction (MemorySchedule)
# ---------------------------------------------------------------------------

def _build_kv_sink_compaction_dag(
    num_layers: int,
    window_len: int,
) -> tuple[list[MemNodeSpec], list[int], list[int]]:
    """Build a multi-layer attention-sink + sliding-window KV compaction DAG.

    Topology (distinct from A05 tiny no-recompute decode, T05 prefix branch, and
    ML113 radix tree):
      - Nodes 0, 1: pinned attention-sink KV blocks (live across ALL layers!)
      - Node 2: initial rolling KV summary state (persisted seed)
      - For each layer l in 0 .. num_layers - 1:
          - Fresh KV token inputs for the sliding window (window_len new tokens?
            No, keep inputs compact so working set exceeds capacity cleanly:
            1 layer-weight/page input `w_l` + 1 old-window block `old_l`!)
          - Step 1: `old_l` combines `(s0, old_summary)` -> old evicted KV chunk
          - Step 2: `comp_l` compacts `(s1, old_l, old_summary)` -> new summary
            (NOTE: `old_l` is ALSO consumed by `merge_l` at end of layer, forcing
             a genuine spill vs recompute vs keep trade-off against sinks `s0, s1`!)
          - Step 3: sliding-window chain `t_0 .. t_{window_len-1}` where each token
            attends to `s0` or `s1`, `comp_l`, and the previous window token!
          - Step 4: `merge_l` combines `(t_last, old_l, s0)` -> layer output summary
          - Output layer `num_layers - 1`: BOTH `comp_last` (persisted compacted KV
            state for next decode step) and `merge_last` (hidden output) are outputs!
    """
    nodes: list[MemNodeSpec] = []
    # 0, 1: pinned attention sinks; 2: initial compacted KV seed
    for nid in range(3):
        nodes.append(MemNodeSpec(id=nid, deps=(), is_input=True, is_output=False))
    sink0, sink1 = 0, 1
    prev_summary = 2

    def add_node(deps: list[int], *, is_input: bool = False, is_output: bool = False) -> int:
        nid = len(nodes)
        uniq = sorted(set(deps))
        nodes.append(MemNodeSpec(id=nid, deps=tuple(uniq), is_input=is_input, is_output=is_output))
        return nid

    out_ids: list[int] = []
    in_ids: list[int] = [0, 1, 2]
    for lyr in range(num_layers):
        kv_in = add_node([], is_input=True)
        in_ids.append(kv_in)
        # Old-window chunk derived from sink0, prev_summary, and layer KV page
        old_blk = add_node([sink0, prev_summary, kv_in])
        # Mid-context compaction summary (consumes sink1, old_blk, prev_summary)
        comp = add_node([sink1, old_blk, prev_summary])
        # Recent sliding window tokens attending to pinned sinks + comp + prev token
        cur = comp
        win_nodes: list[int] = []
        for wi in range(window_len):
            sink_ref = sink0 if (wi % 2 == 0) else sink1
            extra = [prev_summary] if wi == 0 else ([win_nodes[-2]] if wi >= 2 else [])
            cur = add_node([sink_ref, cur, *extra])
            win_nodes.append(cur)
        is_last = (lyr == num_layers - 1)
        # Layer merge reuses old_blk and sink0/sink1 (creates genuine live-set pressure!)
        merge_l = add_node([cur, old_blk, sink0 if (lyr % 2 == 0) else sink1], is_output=is_last)
        if is_last:
            # Mark final compaction state as output too (persisted for next decode step)
            nodes[comp] = MemNodeSpec(
                id=comp,
                deps=nodes[comp].deps,
                is_input=False,
                is_output=True,
            )
            out_ids.extend([comp, merge_l])
        prev_summary = merge_l
    return nodes, in_ids, out_ids


def _compile_naive_memsched(case: MemoryScheduleCase) -> list[tuple[str, int]]:
    """Naive spill-immediately greedy schedule (topological order, store every reusable node, evict freely)."""
    nodes = {n.id: n for n in case.nodes}
    cap = case.capacity
    resident: set[int] = set()
    stored: set[int] = {n.id for n in case.nodes if n.is_input}
    instrs: list[tuple[str, int]] = []

    def evict_one(protect: set[int]) -> None:
        cands = sorted(resident - protect)
        assert cands, "No evictable slot in naive memsched"
        victim = cands[0]
        if victim not in stored and not nodes[victim].is_input:
            instrs.append(("store", victim))
            stored.add(victim)
        instrs.append(("evict", victim))
        resident.remove(victim)

    for n in case.nodes:
        if n.is_input:
            continue
        deps = list(n.deps)
        protect = set(deps)
        for d in deps:
            if d not in resident:
                while len(resident) >= cap:
                    evict_one(protect)
                instrs.append(("load", d))
                resident.add(d)
        while len(resident) >= cap:
            evict_one(protect)
        instrs.append(("compute", n.id))
        resident.add(n.id)
        instrs.append(("store", n.id))
        stored.add(n.id)
        # Naive FIFO/eager eviction of computed node if non-sink
        if n.id >= 2 and not n.is_output:
            instrs.append(("evict", n.id))
            resident.remove(n.id)
    for out_id in sorted(n.id for n in case.nodes if n.is_output):
        if out_id not in stored:
            instrs.append(("store", out_id))
            stored.add(out_id)
    return instrs


def _compile_belady_remat_memsched(case: MemoryScheduleCase) -> list[tuple[str, int]]:
    """Sink-aware Belady farthest-next-use + selective rematerialization schedule."""
    nodes = {n.id: n for n in case.nodes}
    order = [n.id for n in case.nodes if not n.is_input]
    pos = {nid: i for i, nid in enumerate(order)}
    consumers: dict[int, list[int]] = defaultdict(list)
    for n in case.nodes:
        for d in n.deps:
            if d in pos:
                pass
            consumers[d].append(pos[n.id])
    for k in consumers:
        consumers[k].sort()

    cap = case.capacity
    resident: set[int] = set()
    stored: set[int] = {n.id for n in case.nodes if n.is_input}
    instrs: list[tuple[str, int]] = []

    def next_use(nid: int, cur_step: int) -> int:
        for p in consumers.get(nid, []):
            if p >= cur_step:
                return p
        return 10**9

    def evict_one(cur_step: int, protect: set[int]) -> None:
        # First drop dead nodes for free
        dead = [r for r in resident - protect if next_use(r, cur_step) >= 10**9]
        if dead:
            v = min(dead)
            instrs.append(("evict", v))
            resident.remove(v)
            return
        # Otherwise evict farthest-next-use; avoid storing cheap recomputable nodes if deps easy
        cands = list(resident - protect)
        assert cands, "No evictable slot in belady memsched"
        def score(r: int) -> tuple[int, int, int]:
            nu = next_use(r, cur_step)
            nd = nodes[r]
            can_remat_free = 1 if (
                case.allow_recompute
                and not nd.is_input
                and not nd.is_output
                and r not in stored
                and all(d in resident or d in stored for d in nd.deps)
                and len(nd.deps) <= 2
            ) else 0
            return (nu, can_remat_free, -r)
        victim = max(cands, key=score)
        nv = nodes[victim]
        if victim not in stored and not nv.is_input:
            # Store only if needed later and either recompute disabled or expensive/deep
            remat_cheap = (
                case.allow_recompute
                and not nv.is_output
                and all(d in resident for d in nv.deps)
                and len(nv.deps) <= 1
                and case.recompute_cost < case.store_cost + case.load_cost
            )
            if not remat_cheap:
                instrs.append(("store", victim))
                stored.add(victim)
        instrs.append(("evict", victim))
        resident.remove(victim)

    for step, nid in enumerate(order):
        n = nodes[nid]
        # Free dead non-output nodes before allocating
        for r in list(resident):
            if r not in n.deps and next_use(r, step) >= 10**9 and not (nodes[r].is_output and r not in stored):
                instrs.append(("evict", r))
                resident.remove(r)
        protect = set(n.deps)
        for d in n.deps:
            if d in resident:
                continue
            nd = nodes[d]
            if (
                case.allow_recompute
                and d not in stored
                and not nd.is_input
                and all(p in resident for p in nd.deps)
                and case.recompute_cost < case.load_cost
            ):
                while len(resident) >= cap:
                    evict_one(step, protect | set(nd.deps))
                instrs.append(("compute", d))
                resident.add(d)
            else:
                while len(resident) >= cap:
                    evict_one(step, protect)
                instrs.append(("load", d))
                resident.add(d)
        while len(resident) >= cap:
            evict_one(step, protect)
        instrs.append(("compute", nid))
        resident.add(nid)
        if n.is_output and nid not in stored:
            instrs.append(("store", nid))
            stored.add(nid)
    for r in sorted(list(resident)):
        if nodes[r].is_output and r not in stored:
            instrs.append(("store", r))
            stored.add(r)
        instrs.append(("evict", r))
        resident.remove(r)
    return instrs


def _render_memsched_sbean(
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
    allow_s = "true" if allow_recompute else "false"
    lines.append(f"  memsched main(capacity: {capacity}, allow_recompute: {allow_s}) {{")
    for op, arg in instrs:
        lines.append(f"    {op}({arg});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml123() -> dict[str, Any]:
    configs = [
        ("ML123-1", "INTERMEDIATE", "Tier 4", 2, 3, 4, 6, 5, 2),
        ("ML123-2", "ADVANCED", "Tier 5", 3, 3, 4, 6, 5, 2),
        ("ML123-3", "EXPERT", "Frontier", 4, 4, 4, 6, 5, 2),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_layers, win_len, cap, lc, sc, rc in configs:
        nodes, in_ids, out_ids = _build_kv_sink_compaction_dag(n_layers, win_len)
        max_instrs = max(256, 10 * len(nodes))
        mcase = MemoryScheduleCase(
            race_id="ML123",
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_cost=lc,
            store_cost=sc,
            recompute_cost=rc,
            nodes=tuple(nodes),
        )
        base_instrs = _compile_naive_memsched(mcase)
        ref_instrs = _compile_belady_remat_memsched(mcase)
        ok_b, base_cost, err_b, _ = simulate_mem_schedule(mcase, base_instrs)
        assert ok_b and base_cost is not None, f"{cid} base failed: {err_b}"
        ok_r, ref_cost, err_r, _ = simulate_mem_schedule(mcase, ref_instrs)
        assert ok_r and ref_cost is not None, f"{cid} ref failed: {err_r}"
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} not < base {base_cost}"
        max_instrs = max(len(base_instrs) + 32, len(ref_instrs) + 48)
        mcase = MemoryScheduleCase(
            race_id="ML123",
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_cost=lc,
            store_cost=sc,
            recompute_cost=rc,
            nodes=tuple(nodes),
        )
        # Recompute with final max_instrs
        ok_b, base_cost, err_b, _ = simulate_mem_schedule(mcase, base_instrs)
        assert ok_b and base_cost is not None
        ok_r, ref_cost, err_r, _ = simulate_mem_schedule(mcase, ref_instrs)
        assert ok_r and ref_cost is not None

        # Negative fixture: drop output store (violates required live/persisted output)
        inv_instrs = [ins for ins in ref_instrs if not (ins[0] == "store" and ins[1] == out_ids[0])]
        ok_i, _, _, _ = simulate_mem_schedule(mcase, inv_instrs)
        assert not ok_i, f"{cid} negative fixture unexpectedly passed!"

        spec_data = {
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
        # Exact trivial I/O floor: load every input once + store every output once
        trivial_floor = len(in_ids) * lc + len(out_ids) * sc
        assert ref_cost > trivial_floor, f"{cid} saturated: ref={ref_cost} <= floor={trivial_floor}"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(base_cost),
            "reference_cost": int(ref_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{n_layers}-layer attention-sink + sliding-window (W={win_len}) KV compaction DAG "
                f"under tight capacity={cap} (floor={trivial_floor}, ref={ref_cost}, base={base_cost})."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_memsched_sbean("ML123", 1, cid, "none", cap, True, base_instrs),
            "reference_sbean": _render_memsched_sbean("ML123", 1, cid, "baseline", cap, True, ref_instrs),
            "invalid_sbean": _render_memsched_sbean("ML123", 1, cid, "baseline", cap, True, inv_instrs),
            "invalid_reason": f"Missing required store({out_ids[0]}) for persisted compacted KV output block.",
        })

    return {
        "race_id": "ML123",
        "version": "v1",
        "spec_version": 1,
        "title": "Multi-layer KV-cache compaction and attention-sink eviction schedule",
        "domain_key": "kv_cache_serving",
        "impact_area": "faster_llm_inference",
        "checker_family": "MemorySchedule",
        "lean_module": "RaceToZero.Families.MemorySchedule",
        "lean_theorem": "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        "alg_block": "memsched",
        "alg_submode": None,
        "work_unit": "Modelled HBM transfer + compaction recompute cost",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json",
        "summary": "Schedule exact block loads, stores, evictions, and recomputations for multi-layer attention-sink + sliding-window KV-cache compaction under tight SRAM capacity.",
        "executable_scope_note": "Unit-slot fast-memory DAG scheduling abstraction for 2-, 3-, and 4-layer attention-sink + sliding-window KV compaction graphs (17, 24, and 35 nodes; 2 pinned sinks + rolling compacted state + W=3..4 window; tight capacity=4; allow_recompute=true; load=6, store=5, recompute=2). Both final compacted KV state and final layer output must be stored. Distinct from A05 (8..14-node no-recompute paged decode), T05 (copy-on-write prefix branch, no-recompute), and staged ML113 (radix-tree shared prefix). Scheduling abstraction only; requires_backward=false -- does not verify floating-point attention arithmetic or backward gradients.",
        "scope_disclaimer": "Discrete unit-slot fast-memory scheduling abstraction only; does not verify floating-point attention arithmetic, dynamic allocator fragmentation, or hardware HBM latency.",
        "equivalence_audit_note": "Audited against A05, T05, and staged ML113: zero radix-tree branching, zero copy-on-write prefix fan-out; models persistent sinks + mid-context compaction + rolling sliding window with allow_recompute=true.",
        "semantic_verifier_status": "implemented",
        "unproved_obligations": ["Variable-size byte compaction, dynamic sequence-length allocation, backward gradients, and floating-point arithmetic are outside this unit-slot scheduling contract."],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Shared CommunicationSchedule simulator & LB auditor (ML124 & ML125)
# ---------------------------------------------------------------------------

def _sim_comm_schedule(
    spec: dict[str, Any],
    rounds: list[list[tuple[str, int, int, int]]],
) -> tuple[bool, int | None, int | None, str | None]:
    """Exact Python mirror of RaceToZero.Families.CommunicationSchedule.checkCommSchedule."""
    P = spec["num_ranks"]
    C = spec["num_chunks"]
    edges = {(u, v): w for u, v, w in spec["edges"]}
    port_limit = spec["port_limit"]
    alpha = spec["alpha"]
    max_rounds = spec["max_rounds"]
    max_transfers = spec["max_transfers"]
    if len(rounds) > max_rounds:
        return False, None, None, f"rounds {len(rounds)} > max_rounds {max_rounds}"
    total_tx = sum(len(r) for r in rounds)
    if total_tx > max_transfers:
        return False, None, None, f"transfers {total_tx} > max_transfers {max_transfers}"

    masks = [row[:] for row in spec["init_masks"]]
    bw_cost = 0
    for r_idx, ops in enumerate(rounds):
        send_cnt = [0] * P
        recv_cnt = [0] * P
        prev = [row[:] for row in masks]
        sent_tgts: set[tuple[int, int]] = set()
        any_tgts: set[tuple[int, int]] = set()
        for kind, u, v, ch in ops:
            if not (0 <= u < P and 0 <= v < P and u != v and 0 <= ch < C):
                return False, None, None, f"round {r_idx}: out-of-bounds op {(kind, u, v, ch)}"
            if (u, v) not in edges:
                return False, None, None, f"round {r_idx}: missing edge {u}->{v}"
            send_cnt[u] += 1
            recv_cnt[v] += 1
            if send_cnt[u] > port_limit or recv_cnt[v] > port_limit:
                return False, None, None, f"round {r_idx}: port limit exceeded"
            sm = prev[u][ch]
            if sm == 0:
                return False, None, None, f"round {r_idx}: empty source mask ({u}, {ch})"
            tgt = (v, ch)
            if kind == "send":
                if tgt in any_tgts:
                    return False, None, None, f"round {r_idx}: duplicate send target {tgt}"
                masks[v][ch] = sm
                sent_tgts.add(tgt)
                any_tgts.add(tgt)
            elif kind == "reduce":
                if tgt in sent_tgts:
                    return False, None, None, f"round {r_idx}: reduce conflicts with send {tgt}"
                if (masks[v][ch] & sm) != 0:
                    return False, None, None, f"round {r_idx}: overlapping reduce masks {masks[v][ch]} & {sm}"
                masks[v][ch] |= sm
                any_tgts.add(tgt)
            else:
                return False, None, None, f"unknown kind {kind}"
            bw_cost += edges[(u, v)]

    for r in range(P):
        for c in range(C):
            tm = spec["target_masks"][r][c]
            if tm != 0 and masks[r][c] != tm:
                return False, None, None, f"target mismatch at rank={r} chunk={c}: got {masks[r][c]} != {tm}"
    return True, alpha * len(rounds) + bw_cost, bw_cost, None


def _compute_comm_lb_audit(spec: dict[str, Any]) -> dict[str, int]:
    """Compute sound cut + port + hop lower bounds matching CommCut/CommPort theorems."""
    P = spec["num_ranks"]
    C = spec["num_chunks"]
    edges = spec["edges"]
    port_limit = spec["port_limit"]
    alpha = spec["alpha"]
    init = spec["init_masks"]
    tgt = spec["target_masks"]

    # Shortest-path distance (in cost and hops) per directed graph
    adj: dict[int, list[tuple[int, int]]] = defaultdict(list)
    min_in = [10**9] * P
    min_out = [10**9] * P
    for u, v, w in edges:
        adj[u].append((v, w))
        min_in[v] = min(min_in[v], w)
        min_out[u] = min(min_out[u], w)

    # Per-rank ingress and egress required transfers
    in_req = [0] * P
    out_req = [0] * P
    in_bw_lb = 0
    out_bw_lb = 0
    hop_lb = 0

    for c in range(C):
        for r in range(P):
            tm = tgt[r][c]
            if tm == 0:
                continue
            missing = tm & ~init[r][c]
            if missing != 0:
                in_req[r] += 1
                in_bw_lb += min_in[r]
                # Shortest hops from any rank holding each missing bit
                for b in range(P):
                    if not (missing & (1 << b)):
                        continue
                    srcs = [sr for sr in range(P) if init[sr][c] & (1 << b)]
                    dist = {sr: 0 for sr in srcs}
                    q = deque(srcs)
                    while q:
                        u = q.popleft()
                        for v, _ in adj[u]:
                            if v not in dist:
                                dist[v] = dist[u] + 1
                                q.append(v)
                    hop_lb = max(hop_lb, dist[r])

        # Egress: any rank r that uniquely holds a bit b needed by some other rank t != r
        for b in range(P):
            owners = [r for r in range(P) if init[r][c] & (1 << b)]
            if len(owners) == 1:
                owner = owners[0]
                if any((tgt[t][c] & (1 << b)) and t != owner for t in range(P)):
                    out_req[owner] += 1
                    out_bw_lb += min_out[owner]

    # Wait: one egress transfer out of `owner` can carry multiple bits if already aggregated
    # in init[owner][c], so count distinct (owner, chunk) pairs needing egress!
    out_pairs = 0
    out_pair_cnt = [0] * P
    out_pair_bw_lb = 0
    for c in range(C):
        for r in range(P):
            need_out = False
            for b in range(P):
                if not (init[r][c] & (1 << b)):
                    continue
                owners = [o for o in range(P) if init[o][c] & (1 << b)]
                if len(owners) == 1 and any((tgt[t][c] & (1 << b)) and t != r for t in range(P)):
                    need_out = True
                    break
            if need_out:
                out_pairs += 1
                out_pair_cnt[r] += 1
                out_pair_bw_lb += min_out[r]

    port_rounds_in = max((ceil(x / port_limit) for x in in_req), default=0)
    port_rounds_out = max((ceil(x / port_limit) for x in out_pair_cnt), default=0)
    min_rounds = max(hop_lb, port_rounds_in, port_rounds_out)
    min_bw = max(in_bw_lb, out_pair_bw_lb)
    total_lb = alpha * min_rounds + min_bw
    return {
        "hop_rounds_lb": hop_lb,
        "port_in_rounds_lb": port_rounds_in,
        "port_out_rounds_lb": port_rounds_out,
        "min_rounds_lb": min_rounds,
        "in_bw_lb": in_bw_lb,
        "out_bw_lb": out_pair_bw_lb,
        "min_bw_lb": min_bw,
        "sound_cut_port_lb": total_lb,
    }


def _dijkstra_path(P: int, edges: list[list[int]], src: int, dst: int, alpha_bias: int = 0) -> list[int]:
    adj: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for u, v, w in edges:
        adj[u].append((v, w + alpha_bias))
    dist = [10**18] * P
    prev = [-1] * P
    dist[src] = 0
    pq = [(0, src)]
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        if u == dst:
            break
        for v, w in adj[u]:
            if d + w < dist[v]:
                dist[v] = d + w
                prev[v] = u
                heapq.heappush(pq, (d + w, v))
    assert dist[dst] < 10**18, f"No path from {src} to {dst}"
    path = []
    cur = dst
    while cur != -1:
        path.append(cur)
        cur = prev[cur]
    path.reverse()
    return path


def _schedule_comm_greedy(
    spec: dict[str, Any],
    *,
    sequential: bool = False,
    restricted_edges: list[list[int]] | None = None,
    route_alpha_bias: int = 2,
) -> list[list[tuple[str, int, int, int]]]:
    """Deterministic valid BSP scheduler for arbitrary send/reduce specs.

    Handles pure send (ML124) AND mixed send+reduce with multi-bit init masks (ML125).
    If `sequential=True`, emits one transfer per round along a restricted/first spine
    to form a clean, valid, strictly dominated baseline.
    """
    P = spec["num_ranks"]
    C = spec["num_chunks"]
    edges = restricted_edges if restricted_edges is not None else spec["edges"]
    port_limit = spec["port_limit"]
    init = [row[:] for row in spec["init_masks"]]
    tgt = spec["target_masks"]

    # Plan per-chunk tree/paths of operations with explicit dependencies
    # For each chunk c, build list of required (bit_mask_origin_rank, dst_rank, kind)
    # Track pending transfers as (chunk, dst, needed_bits_from_src, path_index, path, kind)
    # Simpler exact wave-based simulator:
    # For each chunk c:
    #   For each target rank t where tgt[t][c] != 0 and (tgt[t][c] & ~init[t][c]) != 0:
    #     Find disjoint source ranks covering missing bits (fewest sources first via greedy set cover).
    #     Route each source's exact sub-mask along Dijkstra path to t.
    #     Use 'send' if dst currently holds 0 and no overlap, or 'reduce' when accumulating disjoint bits.
    #     Intermediate relay nodes forward using disjoint slots (Wait: if a relay holds mask m for chunk c,
    #     different disjoint sub-masks can be sent if we don't clobber an unforwarded mask!).
    #
    # To guarantee zero relay clobbering across multiple (src->dst) paths sharing a chunk c,
    # we keep a per-(rank, chunk) mask state and only emit a transfer once its source holds the
    # exact non-zero mask we intend to transmit, using `send` when dst==0 or `reduce` when disjoint!
    masks = [row[:] for row in init]
    edge_cost = {(u, v): w for u, v, w in edges}

    # Build per-chunk routing plans:
    # - Phase-1 tasks: every chunk with multiple initial holders reduces into a single
    #   root (target rank for RS chunks, or rank 0 for AR chunks).
    # - Phase-2 tasks: for AR chunks (where multiple ranks need full_mask), once root
    #   holds full_mask, broadcast via shortest-path tree from root using pure `send`!
    masks = [row[:] for row in init]
    edge_cost = {(u, v): w for u, v, w in edges}
    full_mask = (1 << P) - 1

    # Detect multi-target (AllReduce) chunks vs single-target (ReduceScatter / unicast) chunks
    ar_roots: dict[int, int] = {}
    ar_bcast_tasks: list[dict[str, Any]] = []
    tasks: list[dict[str, Any]] = []
    for c in range(C):
        target_ranks = [r for r in range(P) if tgt[r][c] != 0]
        if len(target_ranks) > 1 and all(tgt[r][c] == full_mask for r in target_ranks):
            # AllReduce chunk: reduce into root=target_ranks[0], then broadcast full_mask!
            root = target_ranks[0]
            ar_roots[c] = root
            missing = full_mask & ~init[root][c]
            for s in range(P):
                if s == root or init[s][c] == 0:
                    continue
                if init[s][c] & missing:
                    path = _dijkstra_path(P, edges, s, root, alpha_bias=route_alpha_bias)
                    tasks.append({
                        "chunk": c,
                        "src": s,
                        "dst": root,
                        "bits": init[s][c],
                        "path": path,
                        "hop": 0,
                        "done": False,
                        "phase": "reduce",
                    })
                    missing &= ~init[s][c]
            for t in target_ranks:
                if t == root:
                    continue
                path = _dijkstra_path(P, edges, root, t, alpha_bias=route_alpha_bias)
                ar_bcast_tasks.append({
                    "chunk": c,
                    "src": root,
                    "dst": t,
                    "bits": full_mask,
                    "path": path,
                    "hop": 0,
                    "done": False,
                    "phase": "bcast",
                })
            continue
        for t in target_ranks:
            missing = tgt[t][c] & ~init[t][c]
            while missing:
                best = None
                for s in range(P):
                    ov = init[s][c] & missing
                    if ov == 0:
                        continue
                    if (init[s][c] & ~tgt[t][c]) != 0:
                        continue
                    path = _dijkstra_path(P, edges, s, t, alpha_bias=route_alpha_bias)
                    p_cost = sum(edge_cost[(path[i], path[i + 1])] for i in range(len(path) - 1))
                    key = (-ov.bit_count(), p_cost, len(path), s)
                    if best is None or key < best[0]:
                        best = (key, s, ov, path)
                assert best is not None, f"Cannot cover missing={missing} for chunk={c}, target={t}"
                _, s, ov, path = best
                tasks.append({
                    "chunk": c,
                    "src": s,
                    "dst": t,
                    "bits": ov,
                    "path": path,
                    "hop": 0,
                    "done": False,
                    "phase": "reduce",
                })
                missing &= ~ov

    bcast_released: set[int] = set()
    rounds: list[list[tuple[str, int, int, int]]] = []
    max_iters = spec["max_rounds"]
    for _ in range(max_iters):
        # Release AllReduce broadcast tasks as soon as root holds full_mask!
        for c, root in ar_roots.items():
            if c not in bcast_released and masks[root][c] == full_mask:
                tasks.extend(tk for tk in ar_bcast_tasks if tk["chunk"] == c)
                bcast_released.add(c)

        all_done = True
        for r in range(P):
            for c in range(C):
                if tgt[r][c] != 0 and masks[r][c] != tgt[r][c]:
                    all_done = False
                    break
            if not all_done:
                break
        if all_done:
            break

        prev = [row[:] for row in masks]
        send_cnt = [0] * P
        recv_cnt = [0] * P
        sent_tgts: set[tuple[int, int]] = set()
        any_tgts: set[tuple[int, int]] = set()
        round_ops: list[tuple[str, int, int, int]] = []

        for tk in tasks:
            if tk["done"]:
                continue
            c = tk["chunk"]
            t = tk["dst"]
            if tk["phase"] == "bcast":
                while tk["hop"] < len(tk["path"]) - 1 and prev[tk["path"][tk["hop"] + 1]][c] == full_mask:
                    tk["hop"] += 1
                if prev[t][c] == full_mask:
                    tk["done"] = True
                continue
            if tk["hop"] == len(tk["path"]) - 1 and (prev[t][c] & tk["bits"]) == tk["bits"]:
                tk["done"] = True

        pending_order = sorted(
            [tk for tk in tasks if not tk["done"] and tk["hop"] < len(tk["path"]) - 1],
            key=lambda tk: (
                0 if tk["phase"] == "reduce" else 1,
                -(len(tk["path"]) - 1 - tk["hop"]),
                tk["dst"],
                tk["chunk"],
                tk["src"],
            ),
        )
        for tk in pending_order:
            if sequential and round_ops:
                break
            c = tk["chunk"]
            t = tk["dst"]
            u = tk["path"][tk["hop"]]
            v = tk["path"][tk["hop"] + 1]
            if send_cnt[u] >= port_limit or recv_cnt[v] >= port_limit:
                continue
            sm = prev[u][c]
            if sm == 0 or (sm & tk["bits"]) != tk["bits"]:
                continue
            tgt_key = (v, c)
            if tk["phase"] == "bcast":
                if sm != full_mask or tgt_key in any_tgts or prev[v][c] == full_mask:
                    continue
                kind = "send"
                masks[v][c] = full_mask
                sent_tgts.add(tgt_key)
                any_tgts.add(tgt_key)
            elif v == t:
                if (sm & ~tgt[t][c]) != 0:
                    continue
                if masks[v][c] == 0 and tgt_key not in any_tgts:
                    kind = "send"
                    masks[v][c] = sm
                    sent_tgts.add(tgt_key)
                    any_tgts.add(tgt_key)
                elif (masks[v][c] & sm) == 0 and tgt_key not in sent_tgts:
                    kind = "reduce"
                    masks[v][c] |= sm
                    any_tgts.add(tgt_key)
                else:
                    continue
            else:
                if tgt_key in any_tgts:
                    continue
                if masks[v][c] == 0:
                    kind = "send"
                    masks[v][c] = sm
                    sent_tgts.add(tgt_key)
                    any_tgts.add(tgt_key)
                else:
                    continue
            round_ops.append((kind, u, v, c))
            send_cnt[u] += 1
            recv_cnt[v] += 1
            tk["hop"] += 1
            if tk["phase"] == "bcast" and v == t:
                tk["done"] = True
            elif tk["hop"] == len(tk["path"]) - 1 and (masks[t][c] & tk["bits"]) == tk["bits"]:
                tk["done"] = True

        if not round_ops:
            active_reads = {(tk["path"][tk["hop"]], tk["chunk"]) for tk in tasks if not tk["done"] and tk["hop"] < len(tk["path"]) - 1}
            for tk in pending_order:
                c = tk["chunk"]
                t = tk["dst"]
                u = tk["path"][tk["hop"]]
                v = tk["path"][tk["hop"] + 1]
                if v == t or (v, c) in active_reads or (v, c) in any_tgts:
                    continue
                if tgt[v][c] != 0:
                    continue
                sm = prev[u][c]
                if sm == 0 or (sm & tk["bits"]) != tk["bits"]:
                    continue
                round_ops.append(("send", u, v, c))
                masks[v][c] = sm
                sent_tgts.add((v, c))
                any_tgts.add((v, c))
                tk["hop"] += 1
                break

        if not round_ops:
            break
        rounds.append(round_ops)

    ok, cost, bw, err = _sim_comm_schedule(spec, rounds)
    assert ok, f"Generated schedule failed verification: {err}"
    return rounds


def _render_commsched_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    num_ranks: int,
    num_chunks: int,
    rounds: list[list[tuple[str, int, int, int]]],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  commsched plan(ranks: {num_ranks}, chunks: {num_chunks}) {{")
    for ops in rounds:
        lines.append("    round {")
        for kind, u, v, ch in ops:
            lines.append(f"      {kind} {u} -> {v} chunk {ch};")
        lines.append("    }")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Family 3: ML124 -- Contention-limited MoE dispatch on 2-tier relay switches
# ---------------------------------------------------------------------------

def _make_moe_fat_tree_spec(
    num_workers: int,
    num_chunks: int,
    chunk_routes: list[tuple[int, int]],
    *,
    port_limit: int,
    alpha: int,
    uplink_cost: int,
    downlink_cost: int,
    intra_cost: int = 1,
) -> dict[str, Any]:
    """2-pod worker cluster connected ONLY via 2 dedicated transit spine switches.

    Workers: 0 .. num_workers - 1 (pod 0 = first half, pod 1 = second half).
    Spine switches: num_workers, num_workers + 1 (pure transit: init=0, target=0).
    NO direct cross-pod edges exist! Asymmetric uplink vs downlink costs model
    congestion on fan-in downlinks to hot expert pods.
    """
    half = num_workers // 2
    sw0, sw1 = num_workers, num_workers + 1
    P = num_workers + 2
    edges: list[list[int]] = []
    # Intra-pod full NVLink mesh
    for pod in (range(0, half), range(half, num_workers)):
        for u in pod:
            for v in pod:
                if u != v:
                    edges.append([u, v, intra_cost])
    # Asymmetric worker <-> spine IB links (sw0 slightly cheaper uplink, sw1 alternate fabric)
    for w in range(num_workers):
        for sw, bias in ((sw0, 0), (sw1, 1)):
            edges.append([w, sw, uplink_cost + bias])
            edges.append([sw, w, downlink_cost + bias])

    init = [[0] * num_chunks for _ in range(P)]
    tgt = [[0] * num_chunks for _ in range(P)]
    assert len(chunk_routes) == num_chunks
    for c, (src, dst) in enumerate(chunk_routes):
        assert 0 <= src < num_workers and 0 <= dst < num_workers and src != dst
        init[src][c] = 1 << src
        tgt[dst][c] = 1 << src

    return {
        "num_ranks": P,
        "num_chunks": num_chunks,
        "edges": edges,
        "port_limit": port_limit,
        "max_rounds": max(24, num_chunks * 3),
        "max_transfers": max(48, num_chunks * 4),
        "alpha": alpha,
        "init_masks": init,
        "target_masks": tgt,
    }


def _build_ml124() -> dict[str, Any]:
    # ML124-1: 4 workers + 2 switches = 6 ranks, 8 skewed chunks (hot experts 0, 2 cross-pod)
    r1 = [(2, 0), (3, 0), (1, 0), (3, 1), (0, 2), (1, 2), (0, 3), (2, 1)]
    # ML124-2: 6 workers + 2 switches = 8 ranks, 12 skewed chunks (hot experts 0, 3 cross-pod)
    r2 = [
        (3, 0), (4, 0), (5, 0), (1, 0), (2, 0), (4, 1),
        (0, 3), (1, 3), (2, 3), (5, 3), (3, 1), (0, 4),
    ]
    # ML124-3: 8 workers + 2 switches = 10 ranks, 16 skewed chunks (hot experts 0, 1, 4 cross-pod)
    r3 = [
        (4, 0), (5, 0), (6, 0), (7, 0), (2, 0), (3, 0),
        (4, 1), (5, 1), (6, 1), (7, 1),
        (0, 4), (1, 4), (2, 4), (3, 4),
        (0, 5), (7, 2),
    ]
    configs = [
        ("ML124-1", "INTERMEDIATE", "Tier 4", 4, 8, r1, 1, 10, 2, 3, 1),
        ("ML124-2", "ADVANCED", "Tier 5", 6, 12, r2, 2, 10, 2, 4, 1),
        ("ML124-3", "EXPERT", "Frontier", 8, 16, r3, 2, 12, 2, 4, 1),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nw, nc, routes, pl, alpha, up_c, dn_c, in_c in configs:
        spec = _make_moe_fat_tree_spec(
            nw, nc, routes, port_limit=pl, alpha=alpha,
            uplink_cost=up_c, downlink_cost=dn_c, intra_cost=in_c,
        )
        # Baseline: sequential routing constrained strictly to spine switch 0 (no switch-1 load balancing)
        sw1 = nw + 1
        restricted = [e for e in spec["edges"] if e[0] != sw1 and e[1] != sw1]
        base_rounds = _schedule_comm_greedy(spec, sequential=True, restricted_edges=restricted, route_alpha_bias=0)
        # Reference: pipelined dual-spine load-balanced BSP schedule
        ref_rounds = _schedule_comm_greedy(spec, sequential=False, route_alpha_bias=2)
        ok_b, base_cost, _, err_b = _sim_comm_schedule(spec, base_rounds)
        assert ok_b and base_cost is not None, f"{cid} base failed: {err_b}"
        ok_r, ref_cost, _, err_r = _sim_comm_schedule(spec, ref_rounds)
        assert ok_r and ref_cost is not None, f"{cid} ref failed: {err_r}"
        lb = _compute_comm_lb_audit(spec)
        assert base_cost > ref_cost, f"{cid}: base {base_cost} <= ref {ref_cost}"
        assert ref_cost > lb["sound_cut_port_lb"], (
            f"{cid}: SATURATED! ref={ref_cost} <= lb={lb['sound_cut_port_lb']} ({lb})"
        )

        # Negative fixture: drop final delivery operation from reference schedule
        inv_rounds = [r[:] for r in ref_rounds]
        inv_rounds[-1] = inv_rounds[-1][:-1]
        if not inv_rounds[-1]:
            inv_rounds.pop()
        ok_i, _, _, _ = _sim_comm_schedule(spec, inv_rounds)
        assert not ok_i, f"{cid} negative fixture unexpectedly passed!"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(base_cost),
            "reference_cost": int(ref_cost),
            "search_space_status": "open",
            "spec_data": spec,
            "shape": compute_executable_shape({"spec_data": spec}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{nw} workers + 2 transit spine switches ({spec['num_ranks']} ranks), "
                f"{nc} skewed chunks, port_limit={pl}: base={base_cost}, ref={ref_cost}, "
                f"cut/port/hop LB={lb['sound_cut_port_lb']} (gap={ref_cost - lb['sound_cut_port_lb']})."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
            "lb_audit": lb,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_commsched_sbean("ML124", 1, cid, "none", spec["num_ranks"], nc, base_rounds),
            "reference_sbean": _render_commsched_sbean("ML124", 1, cid, "baseline", spec["num_ranks"], nc, ref_rounds),
            "invalid_sbean": _render_commsched_sbean("ML124", 1, cid, "baseline", spec["num_ranks"], nc, inv_rounds),
            "invalid_reason": "Dropped final delivery operation leaves required hot-expert token chunk undelivered.",
        })

    return {
        "race_id": "ML124",
        "version": "v1",
        "spec_version": 1,
        "title": "Contention-limited MoE expert token-dispatch over 2-tier relay-switch fat-tree",
        "domain_key": "distributed_moe",
        "impact_area": "cheaper_transformer_training",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "work_unit": "Modeled alpha-beta collective cost (alpha*rounds + directed link bytes)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json",
        "summary": "Schedule skewed MoE token dispatch across 2-pod GPU workers separated by 2 pure-transit spine switches with asymmetric uplink/downlink costs and strict port limits.",
        "executable_scope_note": "Discrete BSP MoE token-dispatch scheduling abstraction on 2-tier relay-switch fat-trees (4+2=6, 6+2=8, and 8+2=10 ranks; dedicated transit switches with zero initial/target chunks; NO direct cross-pod edges; asymmetric uplink/downlink costs 2/3 or 2/4; port_limit 1..2; 8/12/16 skewed chunks). Verified positive gap ref > max(cut_LB, port_LB, hop_LB) on all 3 cases. Strictly distinct from ML082 (flat complete graph with symmetric 1/3 costs and zero switches). Scheduling abstraction only; requires_backward=false -- does not verify floating-point token tensors, dynamic router gates, or hardware NCCL/NVLink timing.",
        "scope_disclaimer": "Discrete BSP collective schedule abstraction only; does not verify floating-point reductions, dynamic MoE token gating, or hardware NCCL/IB timing.",
        "equivalence_audit_note": "Audited against ML082 and all 13 other open CommunicationSchedule races: zero other MoE races use transit spine switches with zero init/target masks and asymmetric uplink/downlink costs with no cross-pod shortcuts.",
        "semantic_verifier_status": "implemented",
        "unproved_obligations": ["Dynamic token-to-expert routing distributions, capacity-factor dropping, backward combine pass, and real NCCL latency are outside this static BSP schedule contract."],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Family 4: ML125 -- Heterogeneous hybrid ZeRO-2/3 AR+RS (CommunicationSchedule)
# ---------------------------------------------------------------------------

def _make_hybrid_zero_spec(
    P: int,
    num_ar_chunks: int,
    num_rs_chunks: int,
    edges: list[list[int]],
    *,
    port_limit: int,
    alpha: int,
    init_groups: list[list[int]],
) -> dict[str, Any]:
    """Hybrid ZeRO-2/3 collective with pre-aggregated initial sub-groups.

    - Chunks 0 .. num_ar_chunks - 1: full AllReduce across all ranks (target = full mask).
    - Chunks num_ar_chunks .. C - 1: ZeRO-2/3 ReduceScatter to designated owner rank c % P.
    - `init_groups[c]` partitions ranks {0..P-1} into disjoint initial pre-reduced bitmasks
      (representing completed intra-micro-island NVLink reduction prior to heterogeneous exchange!).
    """
    C = num_ar_chunks + num_rs_chunks
    init = [[0] * C for _ in range(P)]
    tgt = [[0] * C for _ in range(P)]
    full_mask = (1 << P) - 1
    for c in range(C):
        groups = init_groups[c]
        seen = 0
        for gmask in groups:
            assert gmask != 0 and (seen & gmask) == 0
            # Lowest set bit rank in each group holds that pre-reduced partial sum
            holder = (gmask & -gmask).bit_length() - 1
            init[holder][c] = gmask
            seen |= gmask
        assert seen == full_mask, f"chunk {c}: init_groups {groups} do not partition all {P} ranks"
        if c < num_ar_chunks:
            for r in range(P):
                tgt[r][c] = full_mask
        else:
            owner = (c - num_ar_chunks) % P
            tgt[owner][c] = full_mask

    return {
        "num_ranks": P,
        "num_chunks": C,
        "edges": edges,
        "port_limit": port_limit,
        "max_rounds": 64,
        "max_transfers": min(256, max(96, C * P * 3)),
        "alpha": alpha,
        "init_masks": init,
        "target_masks": tgt,
    }


def _hetero_asymmetric_edges(P: int, tier_seed: int = 0) -> list[list[int]]:
    """Asymmetric directed 3-tier ring+chord+bridge graph with costs in {1, 2, 3, 4, 6, 7}."""
    edges: list[list[int]] = []
    half = P // 2
    for u in range(P):
        for v in range(P):
            if u == v:
                continue
            same_half = (u < half) == (v < half)
            ring_fwd = (v == (u + 1) % P)
            ring_bwd = (u == (v + 1) % P)
            chord = (v == (u + 2) % P) or (u == (v + 2) % P)
            if same_half:
                if ring_fwd:
                    c = 1
                elif ring_bwd:
                    c = 2
                else:
                    c = 3
                edges.append([u, v, c])
            elif ring_fwd or ring_bwd or chord or ((u + v + tier_seed) % 3 == 0):
                # Asymmetric directed cross-tier costs (e.g. congestion on one direction)
                c = 4 if u < v else (6 if (u + v) % 2 == 0 else 7)
                edges.append([u, v, c])
    return edges


def _build_ml125() -> dict[str, Any]:
    # ML125-1: P=4, 1 AR + 4 RS = 5 chunks, pre-reduced pairs (0b0011, 0b1100) vs (0b0101, 0b1010)
    # Wait: include a singleton-heavy chunk too so ingress/egress and multi-hop are rich!
    g1 = [
        [0b0001, 0b0010, 0b0100, 0b1000],  # AR chunk 0: all 4 ranks contribute
        [0b0011, 0b0100, 0b1000],          # RS->0: (0,1) pre-reduced locally
        [0b0001, 0b0010, 0b1100],          # RS->1: (2,3) pre-reduced locally
        [0b0101, 0b0010, 0b1000],          # RS->2: (0,2) pre-reduced
        [0b0001, 0b1010, 0b0100],          # RS->3: (1,3) pre-reduced
    ]
    # ML125-2: P=6, 1 AR + 5 RS = 6 chunks, heterogeneous 3-tier asymmetric links
    g2 = [
        [0b000011, 0b001100, 0b110000],             # AR chunk 0: 3 pre-reduced pairs
        [0b000111, 0b001000, 0b010000, 0b100000],   # RS->0: island-0 pre-reduced
        [0b000001, 0b000010, 0b000100, 0b111000],   # RS->1: island-1 pre-reduced
        [0b001001, 0b010010, 0b100100],             # RS->2: strided pairs
        [0b000011, 0b000100, 0b011000, 0b100000],   # RS->3: mixed pair+singleton
        [0b000001, 0b000110, 0b001000, 0b110000],   # RS->4: mixed pair+singleton
    ]
    # ML125-3: P=8, 1 AR + 6 RS = 7 chunks, heterogeneous 3-tier asymmetric links
    g3 = [
        [0b00000011, 0b00001100, 0b00110000, 0b11000000],  # AR chunk 0: 4 pre-reduced pairs
        [0b00001111, 0b00010000, 0b00100000, 0b01000000, 0b10000000],  # RS->0
        [0b00000001, 0b00000010, 0b00000100, 0b00001000, 0b11110000],  # RS->1
        [0b00010001, 0b00100010, 0b01000100, 0b10001000],  # RS->2: strided cross-island pairs
        [0b00000011, 0b00000100, 0b00001000, 0b00110000, 0b11000000],  # RS->3
        [0b00000101, 0b00001010, 0b01010000, 0b10100000],  # RS->4
        [0b00001001, 0b00000110, 0b10010000, 0b01100000],  # RS->5
    ]
    configs = [
        ("ML125-1", "INTERMEDIATE", "Tier 4", 4, 1, 4, 1, 8, g1, 0),
        ("ML125-2", "ADVANCED", "Tier 5", 6, 1, 5, 2, 10, g2, 1),
        ("ML125-3", "EXPERT", "Frontier", 8, 1, 6, 2, 10, g3, 2),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, P, n_ar, n_rs, pl, alpha, grps, tseed in configs:
        edges = _hetero_asymmetric_edges(P, tier_seed=tseed)
        spec = _make_hybrid_zero_spec(
            P, n_ar, n_rs, edges, port_limit=pl, alpha=alpha, init_groups=grps,
        )
        base_rounds = _schedule_comm_greedy(spec, sequential=True, route_alpha_bias=0)
        ref_rounds = _schedule_comm_greedy(spec, sequential=False, route_alpha_bias=3)
        ok_b, base_cost, _, err_b = _sim_comm_schedule(spec, base_rounds)
        assert ok_b and base_cost is not None, f"{cid} base failed: {err_b}"
        ok_r, ref_cost, _, err_r = _sim_comm_schedule(spec, ref_rounds)
        assert ok_r and ref_cost is not None, f"{cid} ref failed: {err_r}"
        lb = _compute_comm_lb_audit(spec)
        assert base_cost > ref_cost, f"{cid}: base {base_cost} <= ref {ref_cost}"
        assert ref_cost > lb["sound_cut_port_lb"], (
            f"{cid}: SATURATED! ref={ref_cost} <= lb={lb['sound_cut_port_lb']} ({lb})"
        )

        # Negative fixture: drop last operation from reference schedule
        inv_rounds = [r[:] for r in ref_rounds]
        inv_rounds[-1] = inv_rounds[-1][:-1]
        if not inv_rounds[-1]:
            inv_rounds.pop()
        ok_i, _, _, _ = _sim_comm_schedule(spec, inv_rounds)
        assert not ok_i, f"{cid} negative fixture unexpectedly passed!"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(base_cost),
            "reference_cost": int(ref_cost),
            "search_space_status": "open",
            "spec_data": spec,
            "shape": compute_executable_shape({"spec_data": spec}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"Hybrid ZeRO-2/3 ({n_ar} AR + {n_rs} RS) on {P}-rank asymmetric 3-tier graph "
                f"with pre-reduced multi-bit init masks: base={base_cost}, ref={ref_cost}, "
                f"cut/port/hop LB={lb['sound_cut_port_lb']} (gap={ref_cost - lb['sound_cut_port_lb']})."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
            "lb_audit": lb,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_commsched_sbean("ML125", 1, cid, "none", P, n_ar + n_rs, base_rounds),
            "reference_sbean": _render_commsched_sbean("ML125", 1, cid, "baseline", P, n_ar + n_rs, ref_rounds),
            "invalid_sbean": _render_commsched_sbean("ML125", 1, cid, "baseline", P, n_ar + n_rs, inv_rounds),
            "invalid_reason": "Dropped final reduce/send operation leaves required gradient shard incomplete.",
        })

    return {
        "race_id": "ML125",
        "version": "v1",
        "spec_version": 1,
        "title": "Heterogeneous hybrid ZeRO-2/3 gradient AllReduce + ReduceScatter with pre-reduced shards",
        "domain_key": "distributed_training",
        "impact_area": "cheaper_transformer_training",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "work_unit": "Modeled alpha-beta collective cost (alpha*rounds + directed link bytes)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json",
        "summary": "Synthesize chunked send/reduce schedules for mixed AllReduce + ReduceScatter collectives starting from pre-reduced multi-bit partial-shard masks over asymmetric 3-tier links.",
        "executable_scope_note": "Discrete BSP hybrid ZeRO-2/3 gradient-collective scheduling abstraction across 4, 6, and 8 ranks (1 full AllReduce chunk + 4/5/6 ZeRO ReduceScatter chunks; multi-bit disjoint pre-reduced initial masks; asymmetric directed link costs in {1,2,3,4,6,7}; port_limit 1..2). Verified positive gap ref > max(cut_LB, port_LB, hop_LB) on all 3 cases. Strictly distinct from ML048/ML067/ML079/ML080/P01/P02/P03/Q08 (all of which use pure one-hot init_masks=2^r and uniform single-collective targets). Scheduling abstraction only; requires_backward=false -- does not verify floating-point reductions or hardware NCCL timing.",
        "scope_disclaimer": "Discrete BSP collective schedule abstraction only; does not verify floating-point reductions, ZeRO optimizer math, or hardware NCCL timing.",
        "equivalence_audit_note": "Audited against all 14 open CommunicationSchedule races: zero open races combine multi-bit pre-reduced initial masks, mixed AllReduce+ReduceScatter chunk targets, and asymmetric directed costs u->v != v->u.",
        "semantic_verifier_status": "implemented",
        "unproved_obligations": ["Floating-point reduction associativity, overlapped compute-comm pipelines, and real NCCL/NVLink latency are outside this static BSP schedule contract."],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Family 5: ML127 -- MXFP4/FP3 block-scale dequant + Hadamard butterfly (BitwiseCircuit)
# ---------------------------------------------------------------------------

def _mxfp4_mag(e1: int, e0: int, m: int) -> int:
    """Exact MXFP4 E2M1 magnitude doubled (integer grid {0,1,2,3,4,6,8,12})."""
    table = [0, 1, 2, 3, 4, 6, 8, 12]
    return table[(e1 << 2) | (e0 << 1) | m]


def _fp3_mag(e: int, m: int) -> int:
    """Exact subnormal-aware FP3 E1M1 magnitude doubled (integer grid {0,1,2,3})."""
    return (e << 1) | m


def _ml127_targets(case_idx: int) -> tuple[int, list[list[int]]]:
    if case_idx == 1:
        # N=6: (s, e1, e0, m, b, r) -> 5-bit exact (mag << b) + canonicalized rotated sign
        N = 6
        tts = [[] for _ in range(6)]
        for mask in range(1 << N):
            s = (mask >> 0) & 1
            e1 = (mask >> 1) & 1
            e0 = (mask >> 2) & 1
            m = (mask >> 3) & 1
            b = (mask >> 4) & 1
            r = (mask >> 5) & 1
            val = _mxfp4_mag(e1, e0, m) << b
            nz = 1 if val != 0 else 0
            for bit in range(5):
                tts[bit].append((val >> bit) & 1)
            tts[5].append(nz & (s ^ r))
        return N, tts
    if case_idx == 2:
        # N=7: (s, e1, e0, m, b0, b1, r) -> 7-bit exact (mag << (b0 + 2*b1)) + canonicalized rotated sign
        N = 7
        tts = [[] for _ in range(8)]
        for mask in range(1 << N):
            s = (mask >> 0) & 1
            e1 = (mask >> 1) & 1
            e0 = (mask >> 2) & 1
            m = (mask >> 3) & 1
            b0 = (mask >> 4) & 1
            b1 = (mask >> 5) & 1
            r = (mask >> 6) & 1
            shift = b0 | (b1 << 1)
            val = _mxfp4_mag(e1, e0, m) << shift
            nz = 1 if val != 0 else 0
            for bit in range(7):
                tts[bit].append((val >> bit) & 1)
            tts[7].append(nz & (s ^ r))
        return N, tts
    # N=8: 2-lane FP3 (s0,e0,m0, s1,e1,m1, b, r) ->
    #   [0..3]: exact 4-bit aligned magnitude sum ((mag0<<b) + (mag1<<b)) in 0..12
    #   [4]:    canonicalized WHT lane-0 sign: nz0 & (s0 ^ s1)
    #   [5]:    canonicalized WHT lane-1 sign: nz1 & (s0 ^ s1 ^ r)
    #   [6]:    block non-zero flag: nz0 | nz1
    #   [7]:    aligned-sum overflow-at-8 flag: 1 if sum >= 8 else 0
    N = 8
    tts = [[] for _ in range(8)]
    for mask in range(1 << N):
        s0 = (mask >> 0) & 1
        e0 = (mask >> 1) & 1
        m0 = (mask >> 2) & 1
        s1 = (mask >> 3) & 1
        e1 = (mask >> 4) & 1
        m1 = (mask >> 5) & 1
        b = (mask >> 6) & 1
        r = (mask >> 7) & 1
        v0 = _fp3_mag(e0, m0) << b
        v1 = _fp3_mag(e1, m1) << b
        tot = v0 + v1
        nz0 = 1 if v0 != 0 else 0
        nz1 = 1 if v1 != 0 else 0
        for bit in range(4):
            tts[bit].append((tot >> bit) & 1)
        tts[4].append(nz0 & (s0 ^ s1))
        tts[5].append(nz1 & (s0 ^ s1 ^ r))
        tts[6].append(nz0 | nz1)
        tts[7].append(1 if tot >= 8 else 0)
    return N, tts


def _compile_naive_sop(num_inputs: int, tts: list[list[int]]) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Naive unshared Shannon-cofactor/minterm builder (capped cleanly to stay <= 256 ops)."""
    # Build simplified prime-implicant / ESOP-free unshared tree per output via recursive Shannon
    # WITHOUT cross-output memoization (strictly valid, deterministic baseline, stays <= 256 ops!).
    ops: list[tuple[str, int, int]] = []

    def emit(op: tuple[str, int, int]) -> int:
        ops.append(op)
        return num_inputs + len(ops) - 1

    # Per-output local NOT + local cofactor memoization only (NO cross-output gate sharing!)
    def build_tt(
        tt: tuple[int, ...],
        vars_left: tuple[int, ...],
        local_not: dict[int, int],
        local_memo: dict[tuple[tuple[int, ...], tuple[int, ...]], int],
    ) -> int:
        mkey = (tt, vars_left)
        if mkey in local_memo:
            return local_memo[mkey]
        if all(v == 0 for v in tt):
            res = emit(("const", 0, 0))
            local_memo[mkey] = res
            return res
        if all(v == 1 for v in tt):
            res = emit(("const", 1, 0))
            local_memo[mkey] = res
            return res
        for vi, var in enumerate(vars_left):
            step = 1 << vi
            lo = tuple(tt[i] for i in range(len(tt)) if (i & step) == 0)
            hi = tuple(tt[i] for i in range(len(tt)) if (i & step) != 0)
            if lo == hi:
                continue
            rem = tuple(v for j, v in enumerate(vars_left) if j != vi)
            l_id = build_tt(lo, rem, local_not, local_memo)
            h_id = build_tt(hi, rem, local_not, local_memo)
            if l_id == h_id:
                local_memo[mkey] = l_id
                return l_id
            if all(v == 0 for v in lo) and all(v == 1 for v in hi):
                local_memo[mkey] = var
                return var
            if all(v == 1 for v in lo) and all(v == 0 for v in hi):
                if var not in local_not:
                    local_not[var] = emit(("not", var, 0))
                local_memo[mkey] = local_not[var]
                return local_not[var]
            if all(v == 0 for v in lo):
                res = emit(("and", var, h_id))
                local_memo[mkey] = res
                return res
            if all(v == 1 for v in hi):
                res = emit(("or", var, l_id))
                local_memo[mkey] = res
                return res
            if all(v == 1 for v in lo):
                if var not in local_not:
                    local_not[var] = emit(("not", var, 0))
                res = emit(("or", local_not[var], h_id))
                local_memo[mkey] = res
                return res
            if all(v == 0 for v in hi):
                if var not in local_not:
                    local_not[var] = emit(("not", var, 0))
                res = emit(("and", local_not[var], l_id))
                local_memo[mkey] = res
                return res
            if var not in local_not:
                local_not[var] = emit(("not", var, 0))
            p0 = emit(("and", local_not[var], l_id))
            p1 = emit(("and", var, h_id))
            res = emit(("or", p0, p1))
            local_memo[mkey] = res
            return res
        raise AssertionError("Non-constant tt had no sensitive variable")

    outs: list[int] = []
    for tt in tts:
        outs.append(build_tt(tuple(tt), tuple(range(num_inputs)), {}, {}))
    return ops, outs


def _build_ml127_ref(case_idx: int) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Hand-structured algebraic factored Boolean DAGs sharing unpack + butterfly gates."""
    ops: list[tuple[str, int, int]] = []

    def new_op(k: str, a: int, b: int = 0) -> int:
        # Tiny local CSE within the reference builder
        key = (k, a, b) if k != "xor" and k != "and" and k != "or" else (k, min(a, b), max(a, b))
        if key in memo:
            return memo[key]
        ops.append((k, a, b))
        rid = N + len(ops) - 1
        memo[key] = rid
        return rid

    memo: dict[tuple[str, int, int], int] = {}

    if case_idx == 1:
        # N=6: 0=s, 1=e1, 2=e0, 3=m, 4=b, 5=r
        N = 6
        s, e1, e0, m, b, r = 0, 1, 2, 3, 4, 5
        ne1 = new_op("not", e1)
        ne0 = new_op("not", e0)
        nm = new_op("not", m)
        nb = new_op("not", b)
        # Exact MXFP4 E2M1 mag bits (0..12):
        # mag0 = !e1 & m          (1 for 1,3)
        # mag1 = (!e1 & e0) | (e1 & !e0 & m)  (1 for 2,3,6)
        # mag2 = e1 & (e0 ^ m)    (1 for 4,6,8? Wait: 4=100(b2=1), 6=101(b2=1), 8=110(b2=0), 12=111(b2=1)!)
        #   Let's check carefully:
        #   0:0000, 1:0001, 2:0010, 3:0011, 4:0100, 6:0110, 8:1000, 12:1100
        #   mag0 = !e1 & m
        #   mag1 = (!e1 & e0) | (e1 & !e0 & m)
        #   mag2 = e1 & (!e0 | m)
        #   mag3 = e1 & e0
        mag0 = new_op("and", ne1, m)
        t_e0m = new_op("and", ne0, m)
        mag1 = new_op("or", new_op("and", ne1, e0), new_op("and", e1, t_e0m))
        mag2 = new_op("and", e1, new_op("or", ne0, m))
        mag3 = new_op("and", e1, e0)
        # Shifted by b (1-bit mux): y[k] = (b & mag[k-1]) | (!b & mag[k])
        y0 = new_op("and", nb, mag0)
        y1 = new_op("or", new_op("and", nb, mag1), new_op("and", b, mag0))
        y2 = new_op("or", new_op("and", nb, mag2), new_op("and", b, mag1))
        y3 = new_op("or", new_op("and", nb, mag3), new_op("and", b, mag2))
        y4 = new_op("and", b, mag3)
        # nz = e1 | e0 | m; rotated sign = nz & (s ^ r)
        nz = new_op("or", e1, new_op("or", e0, m))
        y5 = new_op("and", nz, new_op("xor", s, r))
        return ops, [y0, y1, y2, y3, y4, y5]

    if case_idx == 2:
        # N=7: 0=s, 1=e1, 2=e0, 3=m, 4=b0, 5=b1, 6=r
        N = 7
        s, e1, e0, m, b0, b1, r = 0, 1, 2, 3, 4, 5, 6
        ne1 = new_op("not", e1)
        ne0 = new_op("not", e0)
        nb0 = new_op("not", b0)
        nb1 = new_op("not", b1)
        mag0 = new_op("and", ne1, m)
        mag1 = new_op("or", new_op("and", ne1, e0), new_op("and", e1, new_op("and", ne0, m)))
        mag2 = new_op("and", e1, new_op("or", ne0, m))
        mag3 = new_op("and", e1, e0)
        mags = [mag0, mag1, mag2, mag3]
        # Stage 1 barrel shift by b0 (4 -> 5 bits)
        s1 = [
            new_op("and", nb0, mags[0]),
            new_op("or", new_op("and", nb0, mags[1]), new_op("and", b0, mags[0])),
            new_op("or", new_op("and", nb0, mags[2]), new_op("and", b0, mags[1])),
            new_op("or", new_op("and", nb0, mags[3]), new_op("and", b0, mags[2])),
            new_op("and", b0, mags[3]),
        ]
        # Stage 2 barrel shift by 2*b1 (5 -> 7 bits)
        ys = [
            new_op("and", nb1, s1[0]),
            new_op("and", nb1, s1[1]),
            new_op("or", new_op("and", nb1, s1[2]), new_op("and", b1, s1[0])),
            new_op("or", new_op("and", nb1, s1[3]), new_op("and", b1, s1[1])),
            new_op("or", new_op("and", nb1, s1[4]), new_op("and", b1, s1[2])),
            new_op("and", b1, s1[3]),
            new_op("and", b1, s1[4]),
        ]
        nz = new_op("or", e1, new_op("or", e0, m))
        ys.append(new_op("and", nz, new_op("xor", s, r)))
        return ops, ys

    # case_idx == 3: N=8: 0=s0, 1=e0, 2=m0, 3=s1, 4=e1, 5=m1, 6=b, 7=r
    N = 8
    s0, e0, m0, s1, e1, m1, b, r = 0, 1, 2, 3, 4, 5, 6, 7
    # Add unshifted magnitudes first: (e0,m0) + (e1,m1) = 3-bit sum (p0,p1,p2) in 0..6, THEN shift by b!
    # That algebraic factoring saves half the barrel shifter AND ripple adder!
    p0 = new_op("xor", m0, m1)
    c0 = new_op("and", m0, m1)
    t_ex = new_op("xor", e0, e1)
    p1 = new_op("xor", t_ex, c0)
    p2 = new_op("or", new_op("and", e0, e1), new_op("and", t_ex, c0))
    nb = new_op("not", b)
    y0 = new_op("and", nb, p0)
    y1 = new_op("or", new_op("and", nb, p1), new_op("and", b, p0))
    y2 = new_op("or", new_op("and", nb, p2), new_op("and", b, p1))
    y3 = new_op("and", b, p2)  # exact (tot >= 8) overflow flag!
    nz0 = new_op("or", e0, m0)
    nz1 = new_op("or", e1, m1)
    sx = new_op("xor", s0, s1)
    y4 = new_op("and", nz0, sx)
    y5 = new_op("and", nz1, new_op("xor", sx, r))
    y6 = new_op("or", nz0, nz1)
    y7 = y3
    return ops, [y0, y1, y2, y3, y4, y5, y6, y7]


def _render_bitdag_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    alg_name: str,
    num_inputs: int,
    num_outputs: int,
    cost_mode: str,
    ops: list[tuple[str, int, int]],
    outs: list[int],
) -> str:
    def rn(idx: int) -> str:
        return f"x{idx}" if idx < num_inputs else f"t{idx - num_inputs}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {alg_name} {{")
    lines.append(f"  bitdag main(inputs: {num_inputs}, outputs: {num_outputs}, cost_mode: {cost_mode}) {{")
    for ti, (k, a, b) in enumerate(ops):
        if k in ("and", "or", "xor"):
            lines.append(f"    t{ti} = {k}({rn(a)}, {rn(b)});")
        elif k == "not":
            lines.append(f"    t{ti} = not({rn(a)});")
        elif k == "const":
            lines.append(f"    t{ti} = const({a});")
        else:
            raise ValueError(f"Unknown bitop {k}")
    for oi, reg in enumerate(outs):
        lines.append(f"    out[{oi}] = {rn(reg)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml127() -> dict[str, Any]:
    configs = [
        ("ML127-1", "INTERMEDIATE", "Tier 4", 1, "MXFP4 E2M1 element + 1-bit block scale + Hadamard sign butterfly (6->6)"),
        ("ML127-2", "ADVANCED", "Tier 5", 2, "MXFP4 E2M1 element + 2-bit shared block-scale barrel shift + sign butterfly (7->8)"),
        ("ML127-3", "EXPERT", "Frontier", 3, "2-lane FP3 E1M1 aligned magnitude sum + WHT sign butterfly + overflow flag (8->8)"),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, cidx, desc in configs:
        N, tts = _ml127_targets(cidx)
        base_ops, base_outs = _compile_naive_sop(N, tts)
        ref_ops, ref_outs = _build_ml127_ref(cidx)
        max_ops = max(len(base_ops) + 16, 64)
        assert max_ops <= 256, f"{cid}: base ops {len(base_ops)} too big for max_ops=256"
        got_b, base_cost = evaluate_bit_dag(N, base_ops, base_outs, cost_mode="total", max_ops=max_ops)
        assert got_b == tts, f"{cid} baseline truth table mismatch"
        got_r, ref_cost = evaluate_bit_dag(N, ref_ops, ref_outs, cost_mode="total", max_ops=max_ops)
        assert got_r == tts, f"{cid} reference truth table mismatch"
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} not < base {base_cost}"

        # Negative fixture: invert last output register assignment
        inv_ops = list(ref_ops)
        inv_ops.append(("not", ref_outs[-1], 0))
        inv_outs = ref_outs[:-1] + [N + len(inv_ops) - 1]
        got_i, _ = evaluate_bit_dag(N, inv_ops, inv_outs, cost_mode="total", max_ops=max_ops)
        assert got_i != tts, f"{cid} negative fixture unexpectedly matched!"

        spec_data = {
            "num_inputs": N,
            "max_ops": max_ops,
            "cost_mode": "total",
            "target_truth_tables": tts,
        }
        alg_stem = cid.lower().replace("-", "_")
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(base_cost),
            "reference_cost": int(ref_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": f"{desc}. Total gate count: base={base_cost}, ref={ref_cost} (algebraic factoring + CSE).",
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_bitdag_sbean("ML127", 1, cid, "none", f"{alg_stem}_base", N, len(tts), "total", base_ops, base_outs),
            "reference_sbean": _render_bitdag_sbean("ML127", 1, cid, "baseline", f"{alg_stem}_ref", N, len(tts), "total", ref_ops, ref_outs),
            "invalid_sbean": _render_bitdag_sbean("ML127", 1, cid, "baseline", f"{alg_stem}_bad", N, len(tts), "total", inv_ops, inv_outs),
            "invalid_reason": "Negated canonicalized rotated-sign output violates exact truth-table equivalence.",
        })

    return {
        "race_id": "ML127",
        "version": "v1",
        "spec_version": 1,
        "title": "Exact MXFP4/FP3 block-scale dequantization and Hadamard sign-butterfly bit circuits",
        "domain_key": "quantization",
        "impact_area": "faster_llm_inference",
        "checker_family": "BitwiseCircuit",
        "lean_module": "RaceToZero.Families.BitwiseCircuit",
        "lean_theorem": "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        "alg_block": "bitdag",
        "alg_submode": "total",
        "work_unit": "Total Boolean gate count (AND/OR/XOR/NOT/CONST)",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json",
        "summary": "Synthesize minimal exact Boolean DAG circuits for MXFP4 E2M1 / FP3 block-scale dequantization, barrel-shift alignment, and canonicalized Hadamard sign-butterfly stages.",
        "executable_scope_note": "Exact straight-line Boolean gate synthesis (cost_mode=total) verified exhaustively across all 2^N inputs (N=6, 7, 8): (1) MXFP4 E2M1 1-bit block-scale dequant + rotated sign (6->6), (2) MXFP4 E2M1 2-bit block-scale barrel shift + rotated sign (7->8), and (3) 2-lane FP3 E1M1 aligned magnitude sum + WHT sign butterfly + overflow flag (8->8). Zero truncation on all scaled integer magnitudes. Strictly distinct from ML038 (4/5/6-input NVFP4 2x2 mantissa multiply, nonlinear cost) and Q02 (leading-one exponent encoder). Bit-level exact micro-circuit; requires_backward=false -- does not cover wide (>16-bit) FP8/BF16 datapaths or hardware latency.",
        "scope_disclaimer": "Exact discrete Boolean gate count over N=6..8 input bits only; does not cover wider floating-point accumulators, backward gradients, or ASIC/GPU timing.",
        "equivalence_audit_note": "Audited against ML038 and Q02: distinct truth tables combining E2M1/E1M1 magnitude unpacking, multi-bit block-scale barrel shifting, aligned lane addition, and canonicalized Walsh-Hadamard sign-butterfly outputs under total gate cost.",
        "semantic_verifier_status": "implemented",
        "unproved_obligations": ["Wide (>8-bit) block-scaled FP8/MXFP4 lanes require SMT/SAT proof certificates beyond direct truth-table Lean evaluation."],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Package emitter & real Lean 4.14.0 verifier
# ---------------------------------------------------------------------------

def build_all_families() -> list[dict[str, Any]]:
    return [
        _build_ml118(),
        _build_ml123(),
        _build_ml124(),
        _build_ml125(),
        _build_ml127(),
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
        "requires_backward": False,
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "scope_disclaimer": fam["scope_disclaimer"],
        "equivalence_audit_note": fam["equivalence_audit_note"],
        "ml_frontier": {
            "ml_id": fam["race_id"],
            "generation": "gen3_batch2",
            "domain_key": fam["domain_key"],
            "impact_area": fam["impact_area"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        },
        "cases": cases_list,
        "headroom_status": "HEADROOM_UNKNOWN",
        "bot_eligible": False,
        "assignable_case_ids": [],
        "lower_bound": None,
        "lower_bound_status": "unknown",
    }


def _render_agent_txt(fam: dict[str, Any], gen_digest: str) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    lines = [
        f"RACE TO ZERO -- {rid} ({ver}): {fam['title']}",
        "",
        f"status: review (staged draft, NOT yet in open_races.json)",
        f"checker_family: {fam['checker_family']}",
        f"lean_module: {fam['lean_module']}",
        f"lean_theorem: {fam['lean_theorem']}",
        f"alg_block: {fam['alg_block']}",
        f"work_unit: {fam['work_unit']}",
        f"contract_classification: {fam['contract_classification']}",
        f"executable_scope_note: {fam['executable_scope_note']}",
        f"spec_version: {fam['spec_version']}",
        "requires_backward: false",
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
    text = "\n".join(lines)
    _assert_pure_ascii(text, f"{rid}/agent.txt")
    return text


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
        "- **Requires backward:** `false`",
        f"- **Executable scope:** {fam['executable_scope_note']}",
        f"- **Verifier theorem:** `{fam['lean_theorem']}` (pure core Lean 4.14.0, standard axioms only)",
        f"- **Equivalence audit:** {fam['equivalence_audit_note']}",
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
    text = "\n".join(lines)
    _assert_pure_ascii(text, f"{rid}/README.md")
    return text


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
            for label in ("baseline_sbean", "reference_sbean", "invalid_sbean"):
                _assert_pure_ascii(cw[label], f"{cid}/{label}")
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
        "requires_backward": False,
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
        "scope_disclaimer": fam["scope_disclaimer"],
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

    report: dict[str, Any] = {
        "families": {},
        "all_passed": True,
        "max_replay_s": 0.0,
        "max_child_rss_mb": 0.0,
    }
    with tempfile.TemporaryDirectory(prefix="rtz_ml_gen3_b2_") as td:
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
                    rss_mb = round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0, 1)
                    report["max_replay_s"] = max(report["max_replay_s"], dt)
                    report["max_child_rss_mb"] = max(report["max_child_rss_mb"], rss_mb)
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
                        "peak_child_rss_mb": rss_mb,
                        "axioms": axioms,
                        "theorem": rec.get("lean_theorem") or fam["lean_theorem"],
                    }
                    print(
                        f"[PASS] {cid:10s} {label:9s} cost={rec['cost']:4d} time={dt:.3f}s rss={rss_mb:.1f}MB axioms={axioms}",
                        flush=True,
                    )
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
            rss_mb = round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0, 1)
            report["max_replay_s"] = max(report["max_replay_s"], dt_inv)
            report["max_child_rss_mb"] = max(report["max_child_rss_mb"], rss_mb)
            print(
                f"[PASS] {rid + ' ' + ver:10s} negative  rejected={inv_rejected} time={dt_inv:.3f}s rss={rss_mb:.1f}MB ({inv_reason[:80]})",
                flush=True,
            )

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
    parser = argparse.ArgumentParser(description="Build & Lean-verify ML Frontier Gen III Batch 2.")
    parser.add_argument("--write", action="store_true", help="Write staged packages for ML118, ML123, ML124, ML125, ML127.")
    parser.add_argument("--verify-lean", action="store_true", help="Replay all 15 baselines, 15 references, and 5 negatives in Lean 4.14.0.")
    parser.add_argument("--write-evidence", action="store_true", help="Write evidence_record.json and bump maturity_level=3 after Lean pass.")
    parser.add_argument("--report-json", type=Path, default=None, help="Optional path to dump full verification JSON report.")
    args = parser.parse_args(argv)

    families = build_all_families()
    if args.write:
        write_packages(families, has_lean_evidence=False)
        print("Wrote 5 staged packages (15 cases): ML118/v1, ML123/v1, ML124/v1, ML125/v1, ML127/v1.", flush=True)

    if args.verify_lean:
        report = verify_all_with_lean(families, write_evidence=bool(args.write_evidence))
        if args.report_json is not None:
            _write_json(args.report_json, report)
        print(
            f"ALL PASSED: {report['all_passed']}, max_replay_s={report['max_replay_s']:.3f}s, "
            f"max_child_rss_mb={report['max_child_rss_mb']:.1f}MB",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
