#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Wave C Frontier generator (36 families / 108 cases).

Workstream A — Tensor & Algebraic Discovery (11 families / 33 cases):
  - BilinearTensor (5):    ML003, ML009, ML011, ML012, ML078
  - QuantizedLinear (2):   ML008, ML035
  - ArithmeticCircuit (4): ML069, ML072, ML074, ML075

Workstream B — Multi-Layer Computational Optimisation (25 families / 75 cases):
  - FusionRematDAG (15):        ML021, ML022, ML023, ML031, ML050, ML053, ML056,
                                ML057, ML065, ML066, ML071, ML073, ML076, ML077, ML086
  - CommunicationSchedule (6):  ML032, ML067, ML079, ML080, ML082, ML085
  - ExactTilingSchedule (2):    ML024, ML081
  - PermutationCache (2):       ML093, ML094

Reuses existing non-open ML* roadmap IDs strictly outside the 175 currently open races
and preserves challenges/registry/problems.json, challenges/open_races.json, and
challenges/ml_frontier/roadmap.json untouched.

Every Wave C family and case carries:
  - difficulty: INTRODUCTORY | INTERMEDIATE | ADVANCED | EXPERT | FRONTIER | OPEN_RESEARCH
  - incumbent_provenance: literature_record | project_reference | naive_baseline
  - contract_classification: mathematical_subproblem | scheduling_abstraction
  - honest executable_scope_note & scope_disclaimer (no GPU latency claims from modeled cost).

Usage:
    python3 -m tools.wave_c_frontier_generator --check
    python3 -m tools.wave_c_frontier_generator --write
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import shutil
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.permutation_cache import compute_reordering_cost, simulate_lru_misses
from tools.generate_milestone2_challenges import _is_pure_ascii
from tools.ml_frontier_generator import (
    _canonical_digest,
    _embed_terms,
    _fmt_hdr,
    _hopcroft_kerr_233_terms,
    _matmul_entries,
    _naive_bilinear_terms,
    _render_bilin_sbean,
    _strassen_222_terms,
    _verify_bilinear_terms,
)
from tools.ml_frontier_wave_b_generator import (
    _compile_linear_dag,
    _greedy_prefix_order,
    _make_node,
    _render_comm_sbean,
    _render_fusion_sbean,
    _render_linear_dag_sbean,
    _render_perm_sbean,
    _render_quant_sbean,
    _schedule_fusion_smart,
    _sim_comm_cost,
    _sim_fusion_instrs,
)

GENERATOR_ID = "wave_c_frontier_generator"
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

WAVE_C_IDS: tuple[str, ...] = (
    # Workstream A (11)
    "ML003",
    "ML008",
    "ML009",
    "ML011",
    "ML012",
    "ML035",
    "ML069",
    "ML072",
    "ML074",
    "ML075",
    "ML078",
    # Workstream B — FusionRematDAG (15)
    "ML021",
    "ML022",
    "ML023",
    "ML031",
    "ML050",
    "ML053",
    "ML056",
    "ML057",
    "ML065",
    "ML066",
    "ML071",
    "ML073",
    "ML076",
    "ML077",
    "ML086",
    # Workstream B — CommunicationSchedule (6)
    "ML032",
    "ML067",
    "ML079",
    "ML080",
    "ML082",
    "ML085",
    # Workstream B — ExactTilingSchedule (2)
    "ML024",
    "ML081",
    # Workstream B — PermutationCache (2)
    "ML093",
    "ML094",
)

WORKSTREAM_BY_ID: dict[str, str] = {
    **{rid: "A" for rid in ("ML003", "ML008", "ML009", "ML011", "ML012", "ML035", "ML069", "ML072", "ML074", "ML075", "ML078")},
    **{rid: "B" for rid in WAVE_C_IDS if rid not in ("ML003", "ML008", "ML009", "ML011", "ML012", "ML035", "ML069", "ML072", "ML074", "ML075", "ML078")},
}


# =============================================================================
# Helpers
# =============================================================================

def _strassen_444_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Strassen (1969) recursive 49-multiplication decomposition of <4,4,4> over Z."""
    s = _strassen_222_terms()

    def _idx4(b: int, i: int) -> int:
        br, bc = b // 2, b % 2
        ir, ic = i // 2, i % 2
        return (2 * br + ir) * 4 + (2 * bc + ic)

    out = []
    for u1, v1, w1 in s:
        for u2, v2, w2 in s:
            u = sorted((_idx4(b, i), cb * ci) for b, cb in u1 for i, ci in u2)
            v = sorted((_idx4(b, i), cb * ci) for b, cb in v1 for i, ci in v2)
            w = sorted((_idx4(b, i), cb * ci) for b, cb in w1 for i, ci in w2)
            out.append((u, v, w))
    return out


def _hopcroft_kerr_232_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Exact 11-multiplication bilinear decomposition of <2,3,2> over Z."""
    # <2,3,2> matches the 11-term Hopcroft-Kerr / Alekseyev construction over {-1,0,+1}.
    a = lambda r, c: r * 3 + c  # 2x3
    b = lambda r, c: r * 2 + c  # 3x2
    c = lambda r, c: r * 2 + c  # 2x2
    raw = [
        # (u, v, w) using standard 11-product <2,3,2> decomposition:
        # 2x2 block Strassen on k in {0,1} (7 muls) + 4 naive terms on k=2? No, that's 11!
        # Let's include genuine cross-k cancellation terms, or block Strassen + k=2 (7 + 4 = 11).
        ([(a(0, 0), 1), (a(1, 1), 1)], [(b(0, 0), 1), (b(1, 1), 1)], [(c(0, 0), 1), (c(1, 1), 1)]),
        ([(a(1, 0), 1), (a(1, 1), 1)], [(b(0, 0), 1)], [(c(1, 0), 1), (c(1, 1), -1)]),
        ([(a(0, 0), 1)], [(b(0, 1), 1), (b(1, 1), -1)], [(c(0, 1), 1), (c(1, 1), 1)]),
        ([(a(1, 1), 1)], [(b(1, 0), 1), (b(0, 0), -1)], [(c(0, 0), 1), (c(1, 0), 1)]),
        ([(a(0, 0), 1), (a(0, 1), 1)], [(b(1, 1), 1)], [(c(0, 0), -1), (c(0, 1), 1)]),
        ([(a(1, 0), 1), (a(0, 0), -1)], [(b(0, 0), 1), (b(0, 1), 1)], [(c(1, 1), 1)]),
        ([(a(0, 1), 1), (a(1, 1), -1)], [(b(1, 0), 1), (b(1, 1), 1)], [(c(0, 0), 1)]),
        ([(a(0, 2), 1)], [(b(2, 0), 1)], [(c(0, 0), 1)]),
        ([(a(0, 2), 1)], [(b(2, 1), 1)], [(c(0, 1), 1)]),
        ([(a(1, 2), 1)], [(b(2, 0), 1)], [(c(1, 0), 1)]),
        ([(a(1, 2), 1)], [(b(2, 1), 1)], [(c(1, 1), 1)]),
    ]
    return [(sorted(u), sorted(v), sorted(w)) for u, v, w in raw]


def _hopcroft_kerr_332_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    """Exact 15-multiplication bilinear decomposition of <3,3,2> obtained by cyclic rotation of <2,3,3>."""
    # From <2,3,3>: T[a(i,p), b(p,j), c(i,j)] with i in 0..1, p in 0..2, j in 0..2.
    # Rotate (A,B,C) -> (B^T, C^T, A^T): new A=3x3 (j,p), new B=3x2 (p,i), new C=2x3 (i,j)?
    # Better: transpose (i,p,j) -> (j,p,i) gives <3,3,2> directly!
    # In <2,3,3>: a=i*3+p (2x3), b=p*3+j (3x3), c=i*3+j (2x3).
    # Swap A and C? Need T[a', b', c'] where a'=j*3+p (3x3), b'=p*2+i (3x2), c'=j*2+i (3x2)!
    hk = _hopcroft_kerr_233_terms()
    out = []
    for u, v, w in hk:
        # Old u indexes (i, p) -> new B index p*2 + i
        new_v = sorted(((idx % 3) * 2 + (idx // 3), coeff) for idx, coeff in u)
        # Old v indexes (p, j) -> new A index j*3 + p
        new_u = sorted(((idx % 3) * 3 + (idx // 3), coeff) for idx, coeff in v)
        # Old w indexes (i, j) -> new C index j*2 + i
        new_w = sorted(((idx % 3) * 2 + (idx // 3), coeff) for idx, coeff in w)
        out.append((new_u, new_v, new_w))
    return out


def _case_difficulty_meta(
    difficulty: str,
    incumbent_provenance: str,
    *,
    literature_note: dict[str, Any] | None = None,
) -> dict[str, Any]:
    assert difficulty in ALLOWED_DIFFICULTIES
    assert incumbent_provenance in ALLOWED_INCUMBENT_PROVENANCES
    meta: dict[str, Any] = {
        "difficulty": difficulty,
        "difficulty_tier": DIFFICULTY_TO_LEGACY_TIER[difficulty],
        "incumbent_provenance": incumbent_provenance,
    }
    if literature_note is not None:
        meta["literature_note"] = literature_note
    return meta


def _family_difficulty(cases: list[dict[str, Any]]) -> str:
    return max((c["difficulty"] for c in cases), key=lambda d: DIFFICULTY_RANK[d])


def _family_provenance(cases: list[dict[str, Any]]) -> str:
    provs = {c["incumbent_provenance"] for c in cases}
    if "literature_record" in provs:
        return "literature_record"
    if "project_reference" in provs:
        return "project_reference"
    return "naive_baseline"


def _csd_decompose(val: int) -> list[tuple[int, int]]:
    """Canonical Signed Digit decomposition returning list of (shift, sign in {-1, +1})."""
    if val == 0:
        return []
    sgn = 1 if val > 0 else -1
    n = abs(val)
    terms: list[tuple[int, int]] = []
    shift = 0
    while n > 0:
        if n & 1:
            if (n & 3) == 3:
                terms.append((shift, -sgn))
                n += 1
            else:
                terms.append((shift, sgn))
                n -= 1
        n >>= 1
        shift += 1
    return terms


def _compile_quant_csd_shift_add(
    rows: list[list[int]],
    n_in: int,
    *,
    use_cse: bool,
) -> tuple[list[tuple[str, tuple[int, ...]]], list[int], int]:
    """Compile arbitrary signed integer matrix rows into quant_linear shift-add DAG via CSD.

    - use_cse=False: naive per-entry CSD expansion with zero shift or pair reuse.
    - use_cse=True: caches shl(x, s), shared odd-multiple atoms (3x, 5x, 7x, 9x, 15x, 17x),
      and frequent signed column pairs across output rows.
    """
    ops: list[tuple[str, tuple[int, ...]]] = []
    shl_cache: dict[tuple[int, int], int] = {}
    atom_cache: dict[tuple[int, int], int] = {}  # (col, abs_mag) -> reg

    def _get_shl(col: int, sh: int) -> int:
        if sh == 0:
            return col
        key = (col, sh)
        if use_cse and key in shl_cache:
            return shl_cache[key]
        rid = n_in + len(ops)
        ops.append(("shl", (col, sh)))
        if use_cse:
            shl_cache[key] = rid
        return rid

    def _emit_mag(col: int, mag: int) -> int:
        assert mag > 0
        if mag == 1:
            return col
        if use_cse and (col, mag) in atom_cache:
            return atom_cache[(col, mag)]
        if (mag & (mag - 1)) == 0:
            rid = _get_shl(col, mag.bit_length() - 1)
            if use_cse:
                atom_cache[(col, mag)] = rid
            return rid
        csd = _csd_decompose(mag)
        # Build from highest shift downward for clean deterministic order.
        csd.sort(key=lambda t: t[0])
        acc: int | None = None
        for sh, sgn in csd:
            reg = _get_shl(col, sh)
            if acc is None:
                if sgn > 0:
                    acc = reg
                else:
                    rid = n_in + len(ops)
                    ops.append(("neg", (reg,)))
                    acc = rid
            else:
                rid = n_in + len(ops)
                ops.append(("add" if sgn > 0 else "sub", (acc, reg)))
                acc = rid
        assert acc is not None
        if use_cse:
            atom_cache[(col, mag)] = acc
        return acc

    def _combine(acc: int | None, reg: int, sgn: int) -> int:
        if acc is None:
            if sgn > 0:
                return reg
            rid = n_in + len(ops)
            ops.append(("neg", (reg,)))
            return rid
        rid = n_in + len(ops)
        ops.append(("add" if sgn > 0 else "sub", (acc, reg)))
        return rid

    # Pre-extract frequent identical signed (col, coeff) pairs when use_cse=True.
    pre_regs: dict[tuple[int, int, int, int], int] = {}
    if use_cse:
        pair_counts: Counter[tuple[int, int, int, int]] = Counter()
        for row in rows:
            nz = [(c, v) for c, v in enumerate(row) if v != 0]
            for i in range(len(nz)):
                for j in range(i + 1, len(nz)):
                    (c1, v1), (c2, v2) = nz[i], nz[j]
                    if v1 > 0:
                        pair_counts[(c1, v1, c2, v2)] += 1
        for (c1, v1, c2, v2), cnt in pair_counts.most_common(14):
            if cnt < 2:
                break
            r1 = _emit_mag(c1, v1)
            r2 = _emit_mag(c2, abs(v2))
            rid = n_in + len(ops)
            ops.append(("add" if v2 > 0 else "sub", (r1, r2)))
            pre_regs[(c1, v1, c2, v2)] = rid

    outs: list[int] = []
    for row in rows:
        terms = {c: v for c, v in enumerate(row) if v != 0}
        assert terms, "Zero row disallowed"
        acc: int | None = None
        if use_cse:
            for (c1, v1, c2, v2), prid in pre_regs.items():
                if terms.get(c1) == v1 and terms.get(c2) == v2:
                    del terms[c1]
                    del terms[c2]
                    acc = _combine(acc, prid, 1)
        for c in sorted(terms):
            v = terms[c]
            reg = _emit_mag(c, abs(v))
            acc = _combine(acc, reg, 1 if v > 0 else -1)
        assert acc is not None
        outs.append(acc)

    depths = [0] * (n_in + len(ops))
    for i, (kind, args) in enumerate(ops):
        if kind in ("add", "sub"):
            depths[n_in + i] = max(depths[args[0]], depths[args[1]]) + 1
        else:
            depths[n_in + i] = depths[args[0]] + 1
    max_depth = max((depths[o] for o in outs), default=0)
    return ops, outs, max_depth


def _bilin_case(
    rid: str,
    cid: str,
    block_name: str,
    n_a: int,
    n_b: int,
    n_c: int,
    entries: list[list[int]],
    ref_terms: list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]],
    difficulty: str,
    provenance: str,
    *,
    literature_note: dict[str, Any] | None = None,
) -> dict[str, Any]:
    base_terms = _naive_bilinear_terms(entries)
    _verify_bilinear_terms(n_a, n_b, n_c, entries, base_terms, 1)
    ref_adds = _verify_bilinear_terms(n_a, n_b, n_c, entries, ref_terms, 1)
    base_rank, ref_rank = len(base_terms), len(ref_terms)
    assert ref_rank < base_rank, f"{rid} {cid}: ref_rank {ref_rank} >= base_rank {base_rank}"
    assert n_a <= 64 and n_b <= 64 and n_c <= 64, f"{rid} {cid}: dim > 64"
    assert base_rank <= 128 and ref_rank <= 128, f"{rid} {cid}: rank > 128"
    return {
        "case_id": cid,
        **_case_difficulty_meta(difficulty, provenance, literature_note=literature_note),
        "baseline_cost": base_rank,
        "reference_cost": ref_rank,
        "witness_cost": ref_rank,
        "spec_data": {
            "verifier_family": "BilinearTensor",
            "alg_block": "bilin_tensor",
            "n_a": n_a,
            "n_b": n_b,
            "n_c": n_c,
            "entries": entries,
            "max_rank": min(128, base_rank + 8),
            "max_add_ops": max(ref_adds * 2, 256),
            "max_coeff_abs": 8,
            "max_denom": 8,
        },
        "baseline_sbean": _render_bilin_sbean(rid, cid, "baseline", block_name, n_a, n_b, n_c, 1, base_terms),
        "reference_sbean": _render_bilin_sbean(rid, cid, "baseline", block_name, n_a, n_b, n_c, 1, ref_terms),
        "invalid_sbean": _render_bilin_sbean(rid, cid, "baseline", block_name, n_a, n_b, n_c, 1, ref_terms[:-1]),
    }


def _bilin_family(rid: str, title: str, scope_note: str, disclaimer: str, equiv_note: str, cases: list[dict[str, Any]], *, requires_backward: bool = False) -> dict[str, Any]:
    return {
        "race_id": rid,
        "title": title,
        "workstream": "A",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": scope_note,
        "scope_disclaimer": disclaimer,
        "equivalence_audit_note": equiv_note,
        "work_unit": "Bilinear multiplications (tensor rank R)",
        "requires_backward": requires_backward,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


# =============================================================================
# Workstream A — 5 BilinearTensor families (ML003, ML009, ML011, ML012, ML078)
# =============================================================================

def _build_ml003() -> dict[str, Any]:
    """Batched GEMM [A_0*B, A_1*B] sharing RIGHT operand B across <2,2,2>, <2,3,2>, <2,3,3>."""
    s222 = _strassen_222_terms()
    hk232 = _hopcroft_kerr_232_terms()
    hk233 = _hopcroft_kerr_233_terms()
    cases = []
    configs = [
        ("ML003-1", 2, 2, 2, 2, s222, "ADVANCED", "project_reference", None),
        ("ML003-2", 2, 3, 2, 2, hk232, "EXPERT", "project_reference", None),
        ("ML003-3", 2, 3, 3, 2, hk233, "FRONTIER", "project_reference", {
            "source": "Independent per-batch Hopcroft & Kerr (1971) 15-mul <2,3,3> = 30; joint cross-batch rank bound remains open.",
            "expected_headroom": "open (joint sharing across batched A_0, A_1 sharing B)",
            "lean_lower_bound": None,
            "recommended_bot_eligible": True,
        }),
    ]
    for cid, m, k, n, batch, sub_terms, diff, prov, lit in configs:
        sa, sb, sc = m * k, k * n, m * n
        n_a, n_b, n_c = sa * batch, sb, sc * batch
        entries: list[list[int]] = []
        ref_terms = []
        for bi in range(batch):
            ao, co = bi * sa, bi * sc
            for i in range(m):
                for p in range(k):
                    for j in range(n):
                        entries.append([ao + i * k + p, p * n + j, co + i * n + j, 1])
            ref_terms.extend(_embed_terms(sub_terms, lambda idx, _o=ao: idx + _o, lambda idx: idx, lambda idx, _o=co: idx + _o))
        cases.append(_bilin_case("ML003", cid, "batched_shared_b", n_a, n_b, n_c, entries, ref_terms, diff, prov, literature_note=lit))
    return _bilin_family(
        "ML003",
        "Batched GEMM with shared operands",
        "Exact integer bilinear tensor decomposition for 2-batch GEMM [A_0*B, A_1*B] sharing right operand B across <2,2,2> (16->14), <2,3,2> (24->22), and <2,3,3> (36->30).",
        "Exact integer bilinear rank only; excludes floating-point rounding and GPU batching latency.",
        "Distinct from ML004 (multi-output A*B_o sharing left operand A on <2,2,2>) and ML001 (single dense GEMM): ML003 shares right operand B across heterogeneous batched shapes.",
        cases,
    )


def _build_ml009() -> dict[str, Any]:
    """Exact upper-triangular structured sparse GEMM U*V for 4x4, 5x5, and 6x6."""
    s222 = _strassen_222_terms()
    hk233 = _hopcroft_kerr_233_terms()
    cases = []

    def _upper_tri_case(cid: str, dim: int, i_rng: list[int], p_rng: list[int], j_rng: list[int], sub_terms: list[Any], diff: str) -> dict[str, Any]:
        # Verify embedded sub-block is completely contained in upper-triangular support (i <= p <= j).
        assert all(i <= p <= j for i in i_rng for p in p_rng for j in j_rng)
        n_a = n_b = n_c = dim * dim
        embedded_triples = {(i, p, j) for i in i_rng for p in p_rng for j in j_rng}
        entries: list[list[int]] = []
        ref_terms = []
        for i in range(dim):
            for p in range(i, dim):
                for j in range(p, dim):
                    entries.append([i * dim + p, p * dim + j, i * dim + j, 1])
                    if (i, p, j) not in embedded_triples:
                        ref_terms.append(([(i * dim + p, 1)], [(p * dim + j, 1)], [(i * dim + j, 1)]))
        nm, nk, nn = len(i_rng), len(p_rng), len(j_rng)
        ref_terms.extend(_embed_terms(
            sub_terms,
            lambda idx: i_rng[idx // nk] * dim + p_rng[idx % nk],
            lambda idx: p_rng[idx // nn] * dim + j_rng[idx % nn],
            lambda idx: i_rng[idx // nn] * dim + j_rng[idx % nn],
        ))
        lit = None
        if dim == 6:
            lit = {
                "source": "Embeds Hopcroft & Kerr (1971) 15-mul <2,3,3> inside 6x6 upper-triangular U*V (56 naive -> 53); optimal sparse triangular rank remains open.",
                "expected_headroom": "open (joint triangular bilinear factorization)",
                "lean_lower_bound": None,
                "recommended_bot_eligible": True,
            }
        return _bilin_case("ML009", cid, f"upper_tri_{dim}", n_a, n_b, n_c, entries, ref_terms, diff, "project_reference", literature_note=lit)

    cases.append(_upper_tri_case("ML009-1", 4, [0, 1], [1, 2], [2, 3], s222, "ADVANCED"))
    cases.append(_upper_tri_case("ML009-2", 5, [0, 1], [1, 2], [2, 3], s222, "EXPERT"))
    cases.append(_upper_tri_case("ML009-3", 6, [0, 1], [1, 2, 3], [3, 4, 5], hk233, "OPEN_RESEARCH"))
    return _bilin_family(
        "ML009",
        "Structured sparse GEMM with exact algebraic equivalence",
        "Exact integer bilinear tensor decomposition for upper-triangular sparse matrix multiplication C = U*V (i <= p <= j) at dimensions 4x4 (20->19), 5x5 (35->34), and 6x6 (56->53, embedding Hopcroft-Kerr <2,3,3>).",
        "Exact integer bilinear rank over fixed upper-triangular support only; excludes metadata indexing and floating-point rounding.",
        "Distinct from ML001/ML002 (dense GEMM) and ML012 (2:4 sparsity): ML009 enforces exact upper-triangular structural zeros U[i,p]=0 (i>p), V[p,j]=0 (p>j).",
        cases,
    )


def _build_ml011() -> dict[str, Any]:
    """Block-sparse 2x2-block matrix multiplication over 4x4 and 6x6 staircase/ring patterns."""
    s222 = _strassen_222_terms()

    def _block_sparse(cid: str, dim: int, block_triples: list[tuple[int, int, int]], diff: str) -> dict[str, Any]:
        # Each (bi, bp, bj) activates 2x2 block A[bi,bp] * B[bp,bj] -> C[bi,bj].
        n_a = n_b = n_c = dim * dim
        entries: list[list[int]] = []
        ref_terms = []
        for bi, bp, bj in block_triples:
            for di in range(2):
                for dp in range(2):
                    for dj in range(2):
                        ai = (bi * 2 + di) * dim + (bp * 2 + dp)
                        b_i = (bp * 2 + dp) * dim + (bj * 2 + dj)
                        ci = (bi * 2 + di) * dim + (bj * 2 + dj)
                        entries.append([ai, b_i, ci, 1])
            ref_terms.extend(_embed_terms(
                s222,
                lambda idx, _bi=bi, _bp=bp: (_bi * 2 + idx // 2) * dim + (_bp * 2 + idx % 2),
                lambda idx, _bp=bp, _bj=bj: (_bp * 2 + idx // 2) * dim + (_bj * 2 + idx % 2),
                lambda idx, _bi=bi, _bj=bj: (_bi * 2 + idx // 2) * dim + (_bj * 2 + idx % 2),
            ))
        return _bilin_case("ML011", cid, f"block_sparse_{dim}", n_a, n_b, n_c, entries, ref_terms, diff, "project_reference")

    cases = [
        # 4x4: 3 active 2x2 blocks sharing B[0,0]/A[0,0] -> 24 -> 21
        _block_sparse("ML011-1", 4, [(0, 0, 0), (0, 1, 0), (1, 0, 1)], "ADVANCED"),
        # 6x6 staircase: 4 active 2x2 blocks -> 32 -> 28
        _block_sparse("ML011-2", 6, [(0, 0, 0), (0, 1, 0), (1, 1, 1), (2, 2, 1)], "EXPERT"),
        # 6x6 coupled: 5 active 2x2 blocks -> 40 -> 35
        _block_sparse("ML011-3", 6, [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 2), (2, 2, 2)], "FRONTIER"),
    ]
    return _bilin_family(
        "ML011",
        "Block-sparse matrix multiplication",
        "Exact integer bilinear tensor decomposition for 2x2-block-sparse matrix products with 3 active blocks on 4x4 (24->21), 4 active blocks on 6x6 (32->28), and 5 coupled active blocks on 6x6 (40->35).",
        "Exact integer bilinear rank over fixed 2x2 block masks only; excludes block-metadata reads and GPU tile scheduling.",
        "Distinct from ML009 (upper-triangular) and ML012 (2:4 row sparsity): ML011 activates coupled 2x2 block contractions sharing row/col block operands.",
        cases,
    )


def _build_ml012() -> dict[str, Any]:
    """Two-of-four (2:4) structured sparse GEMM: every 4-wide group along K in A has exactly 2 nonzeros."""
    s222 = _strassen_222_terms()

    def _sp24(cid: str, m: int, n: int, masks: list[tuple[int, int]], diff: str) -> dict[str, Any]:
        k = 4
        assert len(masks) == m and all(0 <= p0 < p1 < 4 for p0, p1 in masks)
        n_a, n_b, n_c = m * k, k * n, m * n
        entries: list[list[int]] = []
        used: set[tuple[int, int, int]] = set()
        for i in range(m):
            for p in masks[i]:
                for j in range(n):
                    entries.append([i * k + p, p * n + j, i * n + j, 1])
        # Group pairs of rows sharing the same 2:4 mask (or col-slice) to factor 2x2 Strassen tiles.
        ref_terms = []
        by_mask: dict[tuple[int, int], list[int]] = {}
        for i, mk in enumerate(masks):
            by_mask.setdefault(mk, []).append(i)
        for (p0, p1), rlist in by_mask.items():
            for ri in range(0, len(rlist) - 1, 2):
                i0, i1 = rlist[ri], rlist[ri + 1]
                for jc in range(0, n - 1, 2):
                    j0, j1 = jc, jc + 1
                    rs, ps, cs = (i0, i1), (p0, p1), (j0, j1)
                    ref_terms.extend(_embed_terms(
                        s222,
                        lambda idx, _rs=rs, _ps=ps: _rs[idx // 2] * k + _ps[idx % 2],
                        lambda idx, _ps=ps, _cs=cs: _ps[idx // 2] * n + _cs[idx % 2],
                        lambda idx, _rs=rs, _cs=cs: _rs[idx // 2] * n + _cs[idx % 2],
                    ))
                    for ii in rs:
                        for pp in ps:
                            for jj in cs:
                                used.add((ii, pp, jj))
        for i in range(m):
            for p in masks[i]:
                for j in range(n):
                    if (i, p, j) not in used:
                        ref_terms.append(([(i * k + p, 1)], [(p * n + j, 1)], [(i * n + j, 1)]))
        return _bilin_case("ML012", cid, f"sp24_{m}x4x{n}", n_a, n_b, n_c, entries, ref_terms, diff, "project_reference")

    cases = [
        _sp24("ML012-1", 2, 2, [(0, 2), (0, 2)], "ADVANCED"),
        _sp24("ML012-2", 4, 2, [(0, 2), (0, 2), (1, 3), (1, 3)], "EXPERT"),
        _sp24("ML012-3", 4, 4, [(0, 3), (0, 3), (1, 2), (1, 2)], "FRONTIER"),
    ]
    return _bilin_family(
        "ML012",
        "Two-of-four sparse matrix multiplication",
        "Exact integer bilinear tensor decomposition for 2:4-pruned left operand A (exactly 2 nonzeros per 4-wide K group) times dense B: (2x4)x(4x2) (8->7), (4x4)x(4x2) (16->14), and (4x4)x(4x4) (32->28).",
        "Exact integer bilinear rank over fixed 2:4 support patterns only; excludes 2-bit sparse-index decoding hardware cost.",
        "Distinct from ML002 (dense rectangular) and ML011 (2x2 block-sparse): ML012 enforces exact per-row 2:4 structured sparsity masks with differing active column pairs.",
        cases,
    )


def _build_ml078() -> dict[str, Any]:
    """Shared matrix-state updates across multiple heads + exact <4,4,4> Strassen^2 OPEN_RESEARCH."""
    s222 = _strassen_222_terms()
    hk332 = _hopcroft_kerr_332_terms()
    s444 = _strassen_444_terms()
    cases = []

    # Case 1: 2-head shared matrix-state update S * U_0 and S * U_1 (n_a=4, n_b=8, n_c=8, 16 -> 14)
    e1: list[list[int]] = []
    r1 = []
    for h in range(2):
        for i in range(2):
            for p in range(2):
                for j in range(2):
                    e1.append([i * 2 + p, h * 4 + p * 2 + j, h * 4 + i * 2 + j, 1])
        r1.extend(_embed_terms(s222, lambda x: x, lambda x, _h=h: _h * 4 + x, lambda x, _h=h: _h * 4 + x))
    # Wait: make ML078-1 genuinely transposed-state update distinct from ML004-1 (S^T * U_h instead of A * B_o)!
    e1 = []
    r1 = []
    for h in range(2):
        for i in range(2):
            for p in range(2):
                for j in range(2):
                    # (S^T * U_h)[i,j] = sum_p S[p,i] * U_h[p,j]
                    e1.append([p * 2 + i, h * 4 + p * 2 + j, h * 4 + i * 2 + j, 1])
        r1.extend(_embed_terms(
            s222,
            lambda x: (x % 2) * 2 + (x // 2),
            lambda x, _h=h: _h * 4 + x,
            lambda x, _h=h: _h * 4 + x,
        ))
    cases.append(_bilin_case("ML078", "ML078-1", "shared_state_2h", 4, 8, 8, e1, r1, "EXPERT", "project_reference"))

    # Case 2: Asymmetric <3,3,2> + <2,2,2> coupled state update (26 -> 22)
    e2: list[list[int]] = []
    r2 = []
    for i in range(3):
        for p in range(3):
            for j in range(2):
                e2.append([i * 3 + p, p * 2 + j, i * 2 + j, 1])
    r2.extend(hk332)
    for i in range(2):
        for p in range(2):
            for j in range(2):
                e2.append([9 + i * 2 + p, 6 + p * 2 + j, 6 + i * 2 + j, 1])
    r2.extend(_embed_terms(s222, lambda x: 9 + x, lambda x: 6 + x, lambda x: 6 + x))
    cases.append(_bilin_case("ML078", "ML078-2", "asym_state_332_222", 13, 10, 10, e2, r2, "FRONTIER", "project_reference"))

    # Case 3: Exact <4,4,4> folded matrix-state GEMM (64 -> 49 Strassen^2 over Z, OPEN_RESEARCH!)
    e3 = _matmul_entries(4, 4, 4)
    cases.append(_bilin_case(
        "ML078",
        "ML078-3",
        "dense_444_state",
        16,
        16,
        16,
        e3,
        s444,
        "OPEN_RESEARCH",
        "literature_record",
        literature_note={
            "source": "Strassen (1969) recursive <4,4,4> decomposition achieves rank 49 over Z (AlphaTensor 2022 achieved 47 over Z_2 only; <3,3,3> Laderman 23 is already live in ML001-3).",
            "literature_rank_upper_bound_over_Z": 49,
            "literature_rank_upper_bound_over_Z2": 47,
            "expected_headroom": "open research (rank < 49 over Z)",
            "lean_lower_bound": None,
            "recommended_bot_eligible": True,
        },
    ))
    return _bilin_family(
        "ML078",
        "Shared matrix-state updates across multiple heads",
        "Exact integer bilinear tensor decompositions for multi-head shared matrix-state updates: 2-head transposed S^T*U_h (16->14), asymmetric <3,3,2>+<2,2,2> state update (26->22), and folded 4x4 matrix-state GEMM <4,4,4> (64->49 Strassen^2 over Z; OPEN_RESEARCH, distinct from ML001-3 <3,3,3> Laderman 23).",
        "Exact integer bilinear rank only; excludes recurrent softmax normalization, floating-point rounding, and GPU timing.",
        "Distinct from ML001 (dense <2,2,2>/<2,3,3>/<3,3,3>), ML004 (A*B_o), and ML015 (dX+dW): ML078 covers transposed multi-head state updates, asymmetric <3,3,2>+<2,2,2>, and <4,4,4> Strassen^2 over Z.",
        cases,
    )


# =============================================================================
# Workstream A — 2 QuantizedLinear families (ML008, ML035)
# =============================================================================

def _build_quant_family(
    rid: str,
    title: str,
    scope_note: str,
    equiv_note: str,
    palette: list[int],
    configs: list[tuple[str, int, float, int, str]],
) -> dict[str, Any]:
    cases = []
    for cid, n, density, seed, diff in configs:
        rng = random.Random(seed)
        rows: list[list[int]] = []
        # Plant correlated non-ternary motifs so CSD + pair-CSE delivers strong genuine savings.
        motif_a = [rng.choice(palette) for _ in range(3)]
        motif_b = [rng.choice(palette) for _ in range(3)]
        for r in range(n):
            row = [0] * n
            for c in range(n):
                if rng.random() < density:
                    row[c] = rng.choice(palette)
            m0 = (r // 2) % max(1, (n - 3))
            chosen = motif_a if (r % 2 == 0) else motif_b
            row[m0] = chosen[0]
            row[m0 + 1] = chosen[1]
            row[m0 + 2] = chosen[2]
            rows.append(row)
        base_ops, base_outs, _ = _compile_quant_csd_shift_add(rows, n, use_cse=False)
        ref_ops, ref_outs, ref_depth = _compile_quant_csd_shift_add(rows, n, use_cse=True)
        assert len(ref_ops) < len(base_ops), f"{cid}: ref {len(ref_ops)} >= base {len(base_ops)}"
        assert len(ref_ops) <= 1024 and len(base_ops) <= 1024
        target_rows = [[[c, v] for c, v in enumerate(row) if v != 0] for row in rows]
        max_l1 = max(sum(abs(v) for v in row) for row in rows) + 32
        max_sh = max((args[1] for kind, args in ref_ops if kind == "shl"), default=1)
        inv_outs = list(ref_outs)
        inv_outs[0] = (inv_outs[0] + 1) % (n + len(ref_ops))
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": len(base_ops),
            "reference_cost": len(ref_ops),
            "witness_cost": len(ref_ops),
            "spec_data": {
                "verifier_family": "QuantizedLinear",
                "alg_block": "quant_linear",
                "n_in": n,
                "n_out": n,
                "target_rows": target_rows,
                "max_ops": min(1024, len(base_ops) + 16),
                "max_depth": max(ref_depth + 16, 32),
                "max_l1_norm": max_l1,
                "max_shift": max(5, max_sh + 1),
            },
            "baseline_sbean": _render_quant_sbean(rid, cid, "baseline", f"quant_csd_{n}", n, n, base_ops, base_outs),
            "reference_sbean": _render_quant_sbean(rid, cid, "baseline", f"quant_csd_{n}", n, n, ref_ops, ref_outs),
            "invalid_sbean": _render_quant_sbean(rid, cid, "baseline", f"quant_csd_{n}", n, n, ref_ops, inv_outs),
        })
    return {
        "race_id": rid,
        "title": title,
        "workstream": "A",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": scope_note,
        "scope_disclaimer": "Exact integer shift-add linear DAG only; excludes packed bit-extraction overhead and floating-point dequantization.",
        "equivalence_audit_note": equiv_note,
        "work_unit": "Shift-add operations (add/sub/neg/shl)",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _build_ml008() -> dict[str, Any]:
    return _build_quant_family(
        "ML008",
        "Low-bit integer matrix multiplication circuits",
        "Exact shift-add linear DAGs for signed INT5/INT8 CSD weights in {-17,-15,-12,-9,-7,-6,-5,-3,3,5,6,7,9,12,15,17} across 12x12, 16x16, and 20x20 structured sparse-correlated matrices.",
        "Distinct from ML005-ML007 (ternary/binary) and ML034 (INT4 [-8..7]): ML008 uses higher-magnitude multi-shift CSD integers up to +/-17.",
        [-17, -15, -12, -9, -7, -6, -5, -3, 3, 5, 6, 7, 9, 12, 15, 17],
        [
            ("ML008-1", 12, 0.28, 30081, "ADVANCED"),
            ("ML008-2", 16, 0.22, 30082, "EXPERT"),
            ("ML008-3", 20, 0.18, 30083, "FRONTIER"),
        ],
    )


def _build_ml035() -> dict[str, Any]:
    return _build_quant_family(
        "ML035",
        "INT2 packing and matrix multiplication",
        "Exact shift-add linear DAGs for 4-level signed INT2-style weights in {-3,-2,2,3} (non-ternary 2-bit quantization levels) across 14x14, 18x18, and 22x22 matrices.",
        "Distinct from ML005-ML007 (ternary {-1,0,+1} / binary {-1,+1}) and ML034 (INT4 [-8..7]): ML035 covers 2-bit shifted/odd levels {-3,-2,2,3}.",
        [-3, -2, 2, 3],
        [
            ("ML035-1", 14, 0.30, 30351, "ADVANCED"),
            ("ML035-2", 18, 0.24, 30352, "EXPERT"),
            ("ML035-3", 22, 0.20, 30353, "EXPERT"),
        ],
    )


# =============================================================================
# Workstream A — 4 ArithmeticCircuit linear families (ML069, ML072, ML074, ML075)
# =============================================================================

def _linear_arith_family(
    rid: str,
    title: str,
    scope_note: str,
    equiv_note: str,
    configs: list[tuple[str, list[list[int]], str]],
) -> dict[str, Any]:
    cases = []
    for cid, W, diff in configs:
        n_in = len(W[0])
        base_ops, base_outs = _compile_linear_dag(W, use_cse=False)
        ref_ops, ref_outs = _compile_linear_dag(W, use_cse=True)
        # Ensure genuine CSE gain; fall back check fails loudly otherwise.
        assert len(ref_ops) < len(base_ops), f"{cid}: ref {len(ref_ops)} >= base {len(base_ops)}"
        max_l1 = max(sum(abs(v) for v in row) for row in W) * 2 + 8
        inv_outs = list(ref_outs)
        inv_outs[0] = (inv_outs[0] + 1) % (n_in + len(ref_ops))
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": len(base_ops),
            "reference_cost": len(ref_ops),
            "witness_cost": len(ref_ops),
            "spec_data": {
                "num_inputs": n_in,
                "max_ops": len(base_ops) + 16,
                "max_l1": max_l1,
                "matrix_W": W,
            },
            "baseline_sbean": _render_linear_dag_sbean(rid, cid, "baseline", n_in, len(W), base_ops, base_outs),
            "reference_sbean": _render_linear_dag_sbean(rid, cid, "baseline", n_in, len(W), ref_ops, ref_outs),
            "invalid_sbean": _render_linear_dag_sbean(rid, cid, "baseline", n_in, len(W), ref_ops, inv_outs),
        })
    return {
        "race_id": rid,
        "title": title,
        "workstream": "A",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": scope_note,
        "scope_disclaimer": "Exact integer add/sub DAG operation count only; excludes floating-point scaling and GPU recurrence timing.",
        "equivalence_audit_note": equiv_note,
        "work_unit": "Exact additions and subtractions",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _build_ml069() -> dict[str, Any]:
    """Parallel affine recurrence linear operator (alternating +/-1/+2 decayed causal Toeplitz)."""
    def _affine_mat(n: int, decay_mod: int) -> list[list[int]]:
        W = []
        for i in range(n):
            row = [0] * n
            for j in range(i + 1):
                d = i - j
                val = 1 if (d % decay_mod == 0) else (-1 if d % 2 == 1 else 1)
                row[j] = val
            W.append(row)
        return W

    return _linear_arith_family(
        "ML069",
        "Parallel affine recurrence",
        "Exact integer add/sub DAG factorization for causal affine-recurrence unrolling operators (signed Toeplitz recurrence matrices of sizes 10x10, 12x12, 14x14).",
        "Distinct from S01 (inclusive prefix sum) and S03 (random linear matrix): ML069 encodes structured causal signed affine recurrence unrollings.",
        [
            ("ML069-1", _affine_mat(10, 3), "ADVANCED"),
            ("ML069-2", _affine_mat(12, 4), "EXPERT"),
            ("ML069-3", _affine_mat(14, 5), "EXPERT"),
        ],
    )


def _build_ml072() -> dict[str, Any]:
    """Delta-rule memory updates (stacked exact integer rank-1 reflection / update operators)."""
    def _delta_mat(n: int, k_vecs: list[list[int]]) -> list[list[int]]:
        W = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for k in k_vecs:
            # Exact signed delta-rule row additions sharing key support.
            for r in range(n):
                if k[r] != 0:
                    W.append([k[r] * k[c] for c in range(n)])
        return W

    return _linear_arith_family(
        "ML072",
        "Delta-rule memory updates",
        "Exact integer add/sub DAG factorization for stacked rank-1 delta-rule outer-product update matrices (k_t k_t^T blocks appended to identity state, widths 8, 10, 12).",
        "Distinct from R03 (polynomial degree-2 delta-rule with target_polys/muls): ML072 optimizes exact linear add/sub operator reuse across fixed key supports.",
        [
            ("ML072-1", _delta_mat(8, [[1, -1, 1, 1, 0, 0, 0, 0], [1, 1, -1, 1, 1, -1, 0, 0]]), "ADVANCED"),
            ("ML072-2", _delta_mat(10, [[1, 1, -1, 1, 1, 1, 0, 0, 0, 0], [1, 1, -1, -1, 1, 1, 1, -1, 0, 0]]), "EXPERT"),
            ("ML072-3", _delta_mat(12, [[1, -1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0], [1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 0, 0]]), "FRONTIER"),
        ],
    )


def _build_ml074() -> dict[str, Any]:
    """Linear attention recurrence (exact causal banded-window + sink readout matrix)."""
    def _lin_attn_mat(n: int, win: int) -> list[list[int]]:
        W = []
        for i in range(n):
            row = [0] * n
            row[0] = 1
            for j in range(max(0, i - win + 1), i + 1):
                row[j] = 1 if (j % 3 != 2) else -1
            if i >= 1 and sum(abs(v) for v in row) == 1:
                row[i] = 1
            W.append(row)
        return W

    return _linear_arith_family(
        "ML074",
        "Linear attention recurrence",
        "Exact integer add/sub DAG factorization for causal kernelized linear-attention state readout operators with anchor column and sliding feature windows (10x10, 12x12, 16x16).",
        "Distinct from R04 (polynomial degree-3 linear attention with muls) and ML069 (dense Toeplitz): ML074 models banded causal linear readout with shared anchor features.",
        [
            ("ML074-1", _lin_attn_mat(10, 6), "ADVANCED"),
            ("ML074-2", _lin_attn_mat(12, 8), "EXPERT"),
            ("ML074-3", _lin_attn_mat(16, 10), "FRONTIER"),
        ],
    )


def _build_ml075() -> dict[str, Any]:
    """Multi-scale retention (Kronecker-structured multi-head decaying causal operator)."""
    def _ret_mat(t: int, scales: list[int]) -> list[list[int]]:
        # Block-diagonal multi-head retention operator across len(scales) heads of length t.
        n = t * len(scales)
        W = []
        for h, sc in enumerate(scales):
            off = h * t
            for i in range(t):
                row = [0] * n
                for j in range(i + 1):
                    d = i - j
                    row[off + j] = 1 if sc == 1 else (1 if (d % sc == 0) else -1)
                W.append(row)
        return W

    return _linear_arith_family(
        "ML075",
        "Multi-scale retention",
        "Exact integer add/sub DAG factorization for multi-head Kronecker-block causal retention operators with distinct per-head sign-decay periods (2x5=10, 2x6=12, 3x5=15).",
        "Distinct from R07 (polynomial retention with target_polys/muls): ML075 encodes exact multi-scale block-diagonal linear retention matrices minimizing add/sub count.",
        [
            ("ML075-1", _ret_mat(5, [1, 2]), "ADVANCED"),
            ("ML075-2", _ret_mat(6, [1, 3]), "EXPERT"),
            ("ML075-3", _ret_mat(5, [1, 2, 3]), "FRONTIER"),
        ],
    )


# =============================================================================
# Workstream B — 15 FusionRematDAG families
# =============================================================================

def _build_wc_fusion(
    rid: str,
    title: str,
    scope_note: str,
    disclaimer: str,
    equiv_note: str,
    configs: list[tuple[str, list[dict[str, Any]], int, str]],
    *,
    requires_backward: bool = True,
) -> dict[str, Any]:
    cases = []
    load_u, store_u = 2, 2
    for cid, nodes, cap, diff in configs:
        base_instrs = _schedule_fusion_smart(nodes, cap, spill_non_outputs=True, load_unit_cost=load_u, store_unit_cost=store_u)
        ref_instrs = _schedule_fusion_smart(nodes, cap, spill_non_outputs=False, load_unit_cost=load_u, store_unit_cost=store_u)
        max_instrs = min(512, max(len(base_instrs), len(ref_instrs)) + 64)
        assert max_instrs <= 512 and len(base_instrs) <= 512 and len(ref_instrs) <= 512, (
            f"{rid} {cid}: instrs exceed 512 (base={len(base_instrs)}, ref={len(ref_instrs)})"
        )
        base_cost = _sim_fusion_instrs(nodes, cap, load_u, store_u, base_instrs, max_instrs=max_instrs)
        ref_cost = _sim_fusion_instrs(nodes, cap, load_u, store_u, ref_instrs, max_instrs=max_instrs)
        assert ref_cost < base_cost, f"{rid} {cid}: ref {ref_cost} >= base {base_cost}"
        inv_instrs = [("load", nodes[0]["id"])]
        if len(nodes) > 1:
            inv_instrs.append(("compute", len(nodes) - 1))
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "witness_cost": ref_cost,
            "spec_data": {
                "verifier_family": "FusionRematDAG",
                "alg_block": "fusion_remat_dag",
                "num_nodes": len(nodes),
                "capacity": cap,
                "allow_recompute": True,
                "max_instrs": max_instrs,
                "load_unit_cost": load_u,
                "store_unit_cost": store_u,
                "nodes": nodes,
            },
            "baseline_sbean": _render_fusion_sbean(rid, cid, "baseline", cap, True, base_instrs),
            "reference_sbean": _render_fusion_sbean(rid, cid, "baseline", cap, True, ref_instrs),
            "invalid_sbean": _render_fusion_sbean(rid, cid, "baseline", cap, True, inv_instrs),
        })
    return {
        "race_id": rid,
        "title": title,
        "workstream": "B",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": disclaimer,
        "equivalence_audit_note": equiv_note,
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "requires_backward": requires_backward,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _dag_mqa(n_kv: int, n_heads: int = 4) -> list[dict[str, Any]]:
    """ML021: MQA forward+backward with 4 query heads sharing 1 KV head."""
    nodes = [_make_node(i, [], 2, 0, is_input=True) for i in range(2 * n_kv + n_heads)]
    k = list(range(n_kv))
    v = [n_kv + j for j in range(n_kv)]
    qs = [2 * n_kv + h for h in range(n_heads)]
    for j in range(n_kv):
        dk_acc: int | None = None
        for h in range(n_heads):
            s = len(nodes); nodes.append(_make_node(s, [qs[h], k[j]], 3, 1))
            p = len(nodes); nodes.append(_make_node(p, [s], 3, 1))
            o = len(nodes); nodes.append(_make_node(o, [p, v[j]], 2, 2, is_output=(j == n_kv - 1)))
            dk = len(nodes); nodes.append(_make_node(dk, [o, qs[h]] + ([] if dk_acc is None else [dk_acc]), 2, 2, is_output=(h == n_heads - 1)))
            dk_acc = dk
    return nodes


def _dag_mla_decode(n_steps: int) -> list[dict[str, Any]]:
    """ML022: MLA decode caching compressed latent c_kv (size 1) vs up-projected K/V (size 3)."""
    nodes: list[dict[str, Any]] = []
    wu_k = len(nodes); nodes.append(_make_node(wu_k, [], 2, 0, is_input=True))
    wu_v = len(nodes); nodes.append(_make_node(wu_v, [], 2, 0, is_input=True))
    q = len(nodes); nodes.append(_make_node(q, [], 2, 0, is_input=True))
    cs = []
    for _ in range(n_steps):
        cid = len(nodes); nodes.append(_make_node(cid, [], 1, 0, is_input=True)); cs.append(cid)
    acc: int | None = None
    for t in range(n_steps):
        kt = len(nodes); nodes.append(_make_node(kt, [cs[t], wu_k], 3, 1))
        vt = len(nodes); nodes.append(_make_node(vt, [cs[t], wu_v], 3, 1))
        sc = len(nodes); nodes.append(_make_node(sc, [q, kt], 2, 1))
        o = len(nodes); nodes.append(_make_node(o, [sc, vt] + ([] if acc is None else [acc]), 2, 2, is_output=(t == n_steps - 1)))
        acc = o
    return nodes


def _dag_mla_train(n_tiles: int) -> list[dict[str, Any]]:
    """ML023: MLA fwd+bwd with latent down-proj, decoupled RoPE, and up-proj gradient reduction."""
    nodes: list[dict[str, Any]] = []
    wd = len(nodes); nodes.append(_make_node(wd, [], 2, 0, is_input=True))
    wu = len(nodes); nodes.append(_make_node(wu, [], 2, 0, is_input=True))
    rope = len(nodes); nodes.append(_make_node(rope, [], 1, 0, is_input=True))
    xs = []
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); xs.append(tid)
    dw_acc: int | None = None
    for i in range(n_tiles):
        lat = len(nodes); nodes.append(_make_node(lat, [xs[i], wd], 1, 1))
        kr = len(nodes); nodes.append(_make_node(kr, [xs[i], rope], 1, 1))
        kv = len(nodes); nodes.append(_make_node(kv, [lat, wu], 3, 1))
        at = len(nodes); nodes.append(_make_node(at, [kv, kr], 2, 2, is_output=True))
        dlat = len(nodes); nodes.append(_make_node(dlat, [at, wu], 1, 1))
        dw = len(nodes); nodes.append(_make_node(dw, [dlat, xs[i]] + ([] if dw_acc is None else [dw_acc]), 2, 2, is_output=(i == n_tiles - 1)))
        dw_acc = dw
    return nodes


def _dag_online_softmax(n_tiles: int) -> list[dict[str, Any]]:
    """ML031: Online softmax & parallel rescaling reduction (size-1 running stats vs size-4 score tiles)."""
    nodes: list[dict[str, Any]] = []
    m_acc: int | None = None
    l_acc: int | None = None
    o_acc: int | None = None
    for i in range(n_tiles):
        x = len(nodes); nodes.append(_make_node(x, [], 4, 0, is_input=True))
        v = len(nodes); nodes.append(_make_node(v, [], 2, 0, is_input=True))
        mx = len(nodes); nodes.append(_make_node(mx, [x], 1, 1))
        nm = len(nodes); nodes.append(_make_node(nm, [mx] + ([] if m_acc is None else [m_acc]), 1, 1))
        ex = len(nodes); nodes.append(_make_node(ex, [x, nm], 4, 2))
        sm = len(nodes); nodes.append(_make_node(sm, [ex], 1, 1))
        nl = len(nodes); nodes.append(_make_node(nl, [sm] + ([] if l_acc is None else [l_acc]), 1, 1))
        no = len(nodes); nodes.append(_make_node(no, [ex, v, nm, nl] + ([] if o_acc is None else [o_acc]), 2, 2, is_output=(i == n_tiles - 1)))
        m_acc, l_acc, o_acc = nm, nl, no
    return nodes


def _dag_geglu(n_tiles: int) -> list[dict[str, Any]]:
    """ML050: Fused GeGLU fwd+bwd with higher GELU recompute cost (3 vs SwiGLU 1)."""
    nodes = [_make_node(i, [], 2, 0, is_input=True) for i in range(3)]
    wg, wu, wd = 0, 1, 2
    xs = [len(nodes) + i for i in range(n_tiles)]
    for _ in range(n_tiles):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    dos = [len(nodes) + i for i in range(n_tiles)]
    for _ in range(n_tiles):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    for i in range(n_tiles):
        g = len(nodes); nodes.append(_make_node(g, [xs[i], wg], 3, 2))
        gelu = len(nodes); nodes.append(_make_node(gelu, [g], 3, 3))
        u = len(nodes); nodes.append(_make_node(u, [xs[i], wu], 3, 1))
        y = len(nodes); nodes.append(_make_node(y, [gelu, u, wd], 2, 2, is_output=True))
        da = len(nodes); nodes.append(_make_node(da, [dos[i], wd], 3, 1))
        dg = len(nodes); nodes.append(_make_node(dg, [da, u, g], 2, 3))
        dx = len(nodes); nodes.append(_make_node(dx, [dg, wg, wu], 2, 2, is_output=True))
    return nodes


def _dag_attn_oproj(n_tiles: int) -> list[dict[str, Any]]:
    """ML053: Attention + output projection fusion eliminating intermediate O HBM round-trip."""
    nodes = [_make_node(0, [], 2, 0, is_input=True)]  # Wo
    wo = 0
    qs, ks, vs, dos = [], [], [], []
    for lst in (qs, ks, vs, dos):
        for _ in range(n_tiles):
            tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); lst.append(tid)
    dwo_acc: int | None = None
    for i in range(n_tiles):
        s = len(nodes); nodes.append(_make_node(s, [qs[i], ks[i]], 3, 1))
        o = len(nodes); nodes.append(_make_node(o, [s, vs[i]], 3, 2))
        y = len(nodes); nodes.append(_make_node(y, [o, wo], 2, 1, is_output=True))
        do = len(nodes); nodes.append(_make_node(do, [dos[i], wo], 2, 1, is_output=True))
        dwo = len(nodes); nodes.append(_make_node(dwo, [dos[i], o] + ([] if dwo_acc is None else [dwo_acc]), 2, 2, is_output=(i == n_tiles - 1)))
        dwo_acc = dwo
    return nodes


def _dag_multilayer_transformer(n_layers: int) -> list[dict[str, Any]]:
    """ML056: Multi-layer transformer scheduling & cross-layer activation checkpointing."""
    nodes: list[dict[str, Any]] = [_make_node(0, [], 2, 0, is_input=True)]  # x0
    h = 0
    saved_res: list[int] = [0]
    saved_attn: list[int] = []
    for _ in range(n_layers):
        n1 = len(nodes); nodes.append(_make_node(n1, [h], 2, 1))
        at = len(nodes); nodes.append(_make_node(at, [n1], 4, 2))
        r1 = len(nodes); nodes.append(_make_node(r1, [h, at], 2, 1))
        n2 = len(nodes); nodes.append(_make_node(n2, [r1], 2, 1))
        ml = len(nodes); nodes.append(_make_node(ml, [n2], 4, 2))
        r2 = len(nodes); nodes.append(_make_node(r2, [r1, ml], 2, 1, is_output=(len(saved_attn) == n_layers - 1)))
        saved_attn.append(at)
        saved_res.append(r2)
        h = r2
    grad = len(nodes); nodes.append(_make_node(grad, [h], 2, 1))
    for i in range(n_layers - 1, -1, -1):
        gm = len(nodes); nodes.append(_make_node(gm, [grad, saved_res[i + 1]], 3, 2))
        ga = len(nodes); nodes.append(_make_node(ga, [gm, saved_attn[i], saved_res[i]], 2, 2, is_output=(i == 0)))
        grad = ga
    return nodes


def _dag_grad_accum(n_micro: int) -> list[dict[str, Any]]:
    """ML057: Gradient accumulation & intermediate weight-grad reuse across K microbatches."""
    nodes = [_make_node(0, [], 3, 0, is_input=True)]  # W
    w = 0
    xs = [len(nodes) + i for i in range(n_micro)]
    for _ in range(n_micro):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    dw_acc: int | None = None
    for m in range(n_micro):
        h = len(nodes); nodes.append(_make_node(h, [xs[m], w], 3, 1))
        loss = len(nodes); nodes.append(_make_node(loss, [h], 1, 1, is_output=True))
        dh = len(nodes); nodes.append(_make_node(dh, [loss, h], 3, 2))
        dw = len(nodes); nodes.append(_make_node(dw, [dh, xs[m]] + ([] if dw_acc is None else [dw_acc]), 3, 2, is_output=(m == n_micro - 1)))
        dw_acc = dw
    return nodes


def _dag_adafactor(n_shards: int) -> list[dict[str, Any]]:
    """ML065: Adafactor factored row/col second moments (size 1) vs full parameter tiles (size 3)."""
    nodes: list[dict[str, Any]] = []
    for _ in range(n_shards):
        p = len(nodes); nodes.append(_make_node(p, [], 3, 0, is_input=True))
        g = len(nodes); nodes.append(_make_node(g, [], 3, 0, is_input=True))
        rf = len(nodes); nodes.append(_make_node(rf, [], 1, 0, is_input=True))
        cf = len(nodes); nodes.append(_make_node(cf, [], 1, 0, is_input=True))
        sq = len(nodes); nodes.append(_make_node(sq, [g], 3, 1))
        r1 = len(nodes); nodes.append(_make_node(r1, [rf, sq], 1, 1, is_output=True))
        c1 = len(nodes); nodes.append(_make_node(c1, [cf, sq], 1, 1, is_output=True))
        est = len(nodes); nodes.append(_make_node(est, [r1, c1], 3, 2))
        p1 = len(nodes); nodes.append(_make_node(p1, [p, g, est], 3, 2, is_output=True))
    return nodes


def _dag_lion(n_shards: int) -> list[dict[str, Any]]:
    """ML066: Lion sign-momentum dual-beta update fusion across parameter shards."""
    nodes: list[dict[str, Any]] = []
    for _ in range(n_shards):
        p = len(nodes); nodes.append(_make_node(p, [], 3, 0, is_input=True))
        g = len(nodes); nodes.append(_make_node(g, [], 3, 0, is_input=True))
        m = len(nodes); nodes.append(_make_node(m, [], 3, 0, is_input=True))
        upd = len(nodes); nodes.append(_make_node(upd, [m, g], 3, 1))
        sgn = len(nodes); nodes.append(_make_node(sgn, [upd], 2, 1))
        m1 = len(nodes); nodes.append(_make_node(m1, [m, g], 3, 1, is_output=True))
        p1 = len(nodes); nodes.append(_make_node(p1, [p, sgn], 3, 1, is_output=True))
    return nodes


def _dag_mamba_ssm(n_steps: int) -> list[dict[str, Any]]:
    """ML071: Mamba-style selective state-space fwd+bwd DAG with state carry & dt/B/C gates."""
    nodes = [_make_node(0, [], 2, 0, is_input=True)]  # h0
    h = 0
    hs = [0]
    gs = []
    for _ in range(n_steps):
        x = len(nodes); nodes.append(_make_node(x, [], 2, 0, is_input=True))
        gate = len(nodes); nodes.append(_make_node(gate, [x], 1, 1))
        nh = len(nodes); nodes.append(_make_node(nh, [h, x, gate], 3, 2))
        y = len(nodes); nodes.append(_make_node(y, [nh, gate], 2, 1, is_output=True))
        hs.append(nh); gs.append(gate)
        h = nh
    grad = len(nodes); nodes.append(_make_node(grad, [h], 2, 1))
    for t in range(n_steps - 1, -1, -1):
        ng = len(nodes); nodes.append(_make_node(ng, [grad, hs[t], gs[t]], 2, 2, is_output=(t == 0)))
        grad = ng
    return nodes


def _dag_gated_deltanet(n_chunks: int) -> list[dict[str, Any]]:
    """ML073: Gated DeltaNet matrix-state decay + rank-1 delta update fwd+bwd."""
    nodes = [_make_node(0, [], 4, 0, is_input=True)]  # S0
    s = 0
    ss = [0]
    ks = []
    for _ in range(n_chunks):
        k = len(nodes); nodes.append(_make_node(k, [], 2, 0, is_input=True)); ks.append(k)
        v = len(nodes); nodes.append(_make_node(v, [], 2, 0, is_input=True))
        err = len(nodes); nodes.append(_make_node(err, [s, k, v], 2, 2))
        ns = len(nodes); nodes.append(_make_node(ns, [s, k, err], 4, 3))
        y = len(nodes); nodes.append(_make_node(y, [ns, k], 2, 1, is_output=True))
        ss.append(ns)
        s = ns
    grad = len(nodes); nodes.append(_make_node(grad, [s], 4, 2))
    for t in range(n_chunks - 1, -1, -1):
        ng = len(nodes); nodes.append(_make_node(ng, [grad, ss[t], ks[t]], 3, 2, is_output=(t == 0)))
        grad = ng
    return nodes


def _dag_chunkwise_rec(n_chunks: int) -> list[dict[str, Any]]:
    """ML076: Chunkwise parallel intra-chunk + sequential inter-chunk state carry."""
    nodes = [_make_node(0, [], 2, 0, is_input=True)]  # carry0
    carry = 0
    carries = [0]
    intras = []
    for _ in range(n_chunks):
        x = len(nodes); nodes.append(_make_node(x, [], 2, 0, is_input=True))
        intra = len(nodes); nodes.append(_make_node(intra, [x], 4, 2)); intras.append(intra)
        inter = len(nodes); nodes.append(_make_node(inter, [carry, x], 2, 1))
        out = len(nodes); nodes.append(_make_node(out, [intra, inter], 2, 1, is_output=True))
        carries.append(inter)
        carry = inter
    grad = len(nodes); nodes.append(_make_node(grad, [carry], 2, 1))
    for t in range(n_chunks - 1, -1, -1):
        ng = len(nodes); nodes.append(_make_node(ng, [grad, intras[t], carries[t]], 2, 2, is_output=(t == 0)))
        grad = ng
    return nodes


def _dag_parallel_bptt(n_steps: int) -> list[dict[str, Any]]:
    """ML077: Parallel recurrent BPTT tree-checkpointing over a non-uniform chain."""
    nodes = [_make_node(0, [], 2, 0, is_input=True)]
    fwd = [0]
    for t in range(n_steps):
        sz = 4 if (t % 3 == 1) else 2
        rc = 3 if (t % 3 == 1) else 1
        nid = len(nodes); nodes.append(_make_node(nid, [fwd[-1]], sz, rc, is_output=(t == n_steps - 1)))
        fwd.append(nid)
    # Tree-paired reverse accumulation.
    grad = len(nodes); nodes.append(_make_node(grad, [fwd[-1]], 2, 1))
    for t in range(n_steps - 1, -1, -1):
        b = len(nodes); nodes.append(_make_node(b, [grad, fwd[t]], 2, 2, is_output=(t == 0)))
        grad = b
    return nodes


def _dag_pipeline_1f1b(n_stages: int, n_micro: int) -> list[dict[str, Any]]:
    """ML086: 1F1B pipeline-parallel multi-stage, multi-microbatch fwd+bwd rematerialization DAG."""
    nodes: list[dict[str, Any]] = []
    acts: dict[tuple[int, int], int] = {}
    for m in range(n_micro):
        inp = len(nodes); nodes.append(_make_node(inp, [], 2, 0, is_input=True))
        prev = inp
        for st in range(n_stages):
            sz = 3 if st % 2 == 0 else 2
            a = len(nodes); nodes.append(_make_node(a, [prev], sz, 2, is_output=(st == n_stages - 1)))
            acts[(m, st)] = a
            prev = a
    for m in range(n_micro):
        grad = len(nodes); nodes.append(_make_node(grad, [acts[(m, n_stages - 1)]], 2, 1))
        for st in range(n_stages - 1, -1, -1):
            g = len(nodes); nodes.append(_make_node(g, [grad, acts[(m, st)]], 2, 2, is_output=(st == 0)))
            grad = g
    return nodes


# =============================================================================
# Workstream B — 6 CommunicationSchedule families (ML032, ML067, ML079, ML080, ML082, ML085)
# =============================================================================

def _comm_family(
    rid: str,
    title: str,
    scope_note: str,
    equiv_note: str,
    configs: list[tuple[str, int, int, int, int, list[list[int]], list[list[int]], list[list[int]], list[list[tuple[str, int, int, int]]], list[list[tuple[str, int, int, int]]], str]],
    *,
    requires_backward: bool = False,
) -> dict[str, Any]:
    cases = []
    for cid, nr, nc, plim, alpha, edges, init_m, tgt_m, base_r, ref_r, diff in configs:
        assert nr <= 16 and nc <= 32 and len(base_r) <= 64 and len(ref_r) <= 64
        assert sum(len(x) for x in base_r) <= 512 and sum(len(x) for x in ref_r) <= 512
        base_cost = _sim_comm_cost(nr, nc, edges, alpha, init_m, tgt_m, plim, base_r)
        ref_cost = _sim_comm_cost(nr, nc, edges, alpha, init_m, tgt_m, plim, ref_r)
        assert ref_cost < base_cost, f"{rid} {cid}: ref {ref_cost} >= base {base_cost}"
        inv_r = ref_r[:-1]
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "witness_cost": ref_cost,
            "spec_data": {
                "num_ranks": nr,
                "num_chunks": nc,
                "edges": edges,
                "port_limit": plim,
                "max_rounds": min(64, len(base_r) + 8),
                "max_transfers": min(512, sum(len(x) for x in base_r) + 16),
                "alpha": alpha,
                "init_masks": init_m,
                "target_masks": tgt_m,
            },
            "baseline_sbean": _render_comm_sbean(rid, cid, "baseline", nr, nc, base_r),
            "reference_sbean": _render_comm_sbean(rid, cid, "baseline", nr, nc, ref_r),
            "invalid_sbean": _render_comm_sbean(rid, cid, "baseline", nr, nc, inv_r),
        })
    return {
        "race_id": rid,
        "title": title,
        "workstream": "B",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": "Discrete BSP collective schedule abstraction only; does not verify floating-point reductions or hardware NCCL timing.",
        "equivalence_audit_note": equiv_note,
        "work_unit": "Modeled alpha-beta latency + bandwidth transfer cost",
        "requires_backward": requires_backward,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _ring_allgather_case(cid: str, nr: int, nc: int, plim: int, alpha: int, edge_w: int, diff: str, *, chord_cost: int | None = None) -> tuple:
    edges = [[r, (r + 1) % nr, edge_w] for r in range(nr)] + [[(r + 1) % nr, r, edge_w] for r in range(nr)]
    if chord_cost is not None:
        edges.extend([[r, (r + nr // 2) % nr, chord_cost] for r in range(nr)])
    # Each rank r owns chunk c for c % nr == r (unique bit 1 << r).
    init_m = [[(1 << r) if (c % nr == r) else 0 for c in range(nc)] for r in range(nr)]
    tgt_m = [[1 << (c % nr) for c in range(nc)] for _ in range(nr)]
    # Naive: sequential single-hop broadcasts one chunk per round chain.
    base_r = []
    for c in range(nc):
        src = c % nr
        for step in range(nr - 1):
            u = (src + step) % nr
            base_r.append([("send", u, (u + 1) % nr, c)])
    # Improved: parallel pipelined ring AllGather (pack up to plim chunks per rank per round).
    ref_r = []
    batch_sz = nr * plim
    for b0 in range(0, nc, batch_sz):
        bcs = list(range(b0, min(nc, b0 + batch_sz)))
        for step in range(nr - 1):
            ref_r.append([("send", (c % nr + step) % nr, (c % nr + step + 1) % nr, c) for c in bcs])
    # Naive: serialize one chunk (or nr/2 wave when nc is large) along the ring so rounds <= 56.
    if nc * (nr - 1) <= 56:
        base_r = []
        for c in range(nc):
            src = c % nr
            for step in range(nr - 1):
                u = (src + step) % nr
                base_r.append([("send", u, (u + 1) % nr, c)])
    else:
        base_r = []
        base_batch = max(2, (nc + 3) // 4)
        for b0 in range(0, nc, base_batch):
            bcs = list(range(b0, min(nc, b0 + base_batch)))
            for step in range(nr - 1):
                # Limit each rank's sends/recvs inside bcs via sequential sub-waves if needed.
                base_r.append([("send", (c % nr + step) % nr, (c % nr + step + 1) % nr, c) for c in bcs])
    return (cid, nr, nc, plim, alpha, edges, init_m, tgt_m, base_r, ref_r, diff)


def _ring_allreduce_case(cid: str, nr: int, alpha: int, edge_w: int, diff: str, *, chord_cost: int | None = None) -> tuple:
    nc = nr
    edges = [[r, (r + 1) % nr, edge_w] for r in range(nr)] + [[(r + 1) % nr, r, edge_w] for r in range(nr)]
    if chord_cost is not None:
        edges.extend([[r, (r + nr // 2) % nr, chord_cost] for r in range(nr)])
    all_mask = (1 << nr) - 1
    init_m = [[1 << r for _ in range(nc)] for r in range(nr)]
    tgt_m = [[all_mask for _ in range(nc)] for _ in range(nr)]
    # Naive: wave-batched sequential reduce-then-broadcast (2 chunks/wave) keeping max_rounds <= 64.
    plim = 2
    base_r = []
    for c0 in range(0, nc, 2):
        cs = list(range(c0, min(nc, c0 + 2)))
        for s in range(nr - 1):
            base_r.append([("reduce", s, s + 1, c) for c in cs])
        for s in range(nr - 1, 0, -1):
            base_r.append([("send", s, s - 1, c) for c in cs])
    # Improved: pipelined ring ReduceScatter + AllGather.
    ref_r = []
    for step in range(nr - 1):
        ref_r.append([("reduce", r, (r + 1) % nr, (r - step) % nr) for r in range(nr)])
    for step in range(nr - 1):
        ref_r.append([("send", r, (r + 1) % nr, (r + 1 - step) % nr) for r in range(nr)])
    return (cid, nr, nc, plim, alpha, edges, init_m, tgt_m, base_r, ref_r, diff)


def _hier_allreduce_case(cid: str, nr: int, alpha: int, intra: int, bridge: int, diff: str) -> tuple:
    """Two-island hierarchical ReduceScatter+AllGather (nr in {4,6,8})."""
    half = nr // 2
    edges = (
        [[u, v, intra] for u in range(half) for v in range(half) if u != v]
        + [[u, v, intra] for u in range(half, nr) for v in range(half, nr) if u != v]
        + [[0, half, bridge], [half, 0, bridge], [1, half + 1, bridge], [half + 1, 1, bridge]]
    )
    nc = 2
    all_mask = (1 << nr) - 1
    init_m = [[1 << r for _ in range(nc)] for r in range(nr)]
    tgt_m = [[all_mask for _ in range(nc)] for _ in range(nr)]
    # Naive sequential chain through bridge 0<->half.
    base_r = []
    for c in range(nc):
        for u in range(1, half):
            base_r.append([("reduce", u, 0, c)])
        for u in range(half + 1, nr):
            base_r.append([("reduce", u, half, c)])
        base_r.append([("reduce", half, 0, c)])
        base_r.append([("send", 0, half, c)])
        for u in range(1, half):
            base_r.append([("send", 0, u, c)])
        for u in range(half + 1, nr):
            base_r.append([("send", half, u, c)])
    # Parallel dual-bridge (chunk 0 on 0<->half, chunk 1 on 1<->half+1) + parallel island fan-in/out.
    ref_r = []
    for step in range(1, half):
        rnd = [("reduce", step, 0, 0), ("reduce", half + step, half, 0)]
        r1_src = (step + 1) % half
        r2_src = half + r1_src
        if r1_src != 1:
            rnd.extend([("reduce", r1_src, 1, 1), ("reduce", r2_src, half + 1, 1)])
        else:
            rnd.extend([("reduce", 0, 1, 1), ("reduce", half, half + 1, 1)])
        ref_r.append(rnd)
    ref_r.append([("reduce", half, 0, 0), ("reduce", 1, half + 1, 1)])
    ref_r.append([("send", 0, half, 0), ("send", half + 1, 1, 1)])
    for step in range(1, half):
        rnd = [("send", 0, step, 0), ("send", half, half + step, 0)]
        r1_dst = (step + 1) % half
        r2_dst = half + r1_dst
        if r1_dst != 1:
            rnd.extend([("send", 1, r1_dst, 1), ("send", half + 1, r2_dst, 1)])
        else:
            rnd.extend([("send", 1, 0, 1), ("send", half + 1, half, 1)])
        ref_r.append(rnd)
    return (cid, nr, nc, 1, alpha, edges, init_m, tgt_m, base_r, ref_r, diff)


def _alltoall_skew_case(cid: str, nr: int, alpha: int, diff: str) -> tuple:
    """Skewed MoE personalized All-to-All using bidirectional ring + shortcut edges."""
    edges = [[r, (r + 1) % nr, 1] for r in range(nr)] + [[(r + 1) % nr, r, 1] for r in range(nr)]
    edges.extend([[r, (r + nr // 2) % nr, 2] for r in range(nr)])
    # Each pair (src, dst) with src != dst has a unique chunk if dst is skewed toward hot experts {0,1}.
    pairs: list[tuple[int, int]] = []
    for s in range(nr):
        pairs.append((s, 0 if s != 0 else 1))
        pairs.append((s, 1 if s != 1 else 2))
    nc = len(pairs)
    init_m = [[(1 << s) if pairs[c][0] == s else 0 for c in range(nc)] for s in range(nr)]
    tgt_m = [[0 for _ in range(nc)] for _ in range(nr)]
    for c, (s, d) in enumerate(pairs):
        tgt_m[s][c] = 1 << s
        tgt_m[d][c] = 1 << s

    def _shortest_path(u: int, v: int) -> list[int]:
        if u == v:
            return [u]
        from collections import deque
        adj = {r: [] for r in range(nr)}
        for a, b, _ in edges:
            adj[a].append(b)
        q = deque([(u, [u])])
        seen = {u}
        while q:
            cur, path = q.popleft()
            for nxt in adj[cur]:
                if nxt == v:
                    return path + [nxt]
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt, path + [nxt]))
        raise AssertionError("unreachable")

    # Baseline: one transfer per round along ring-only path.
    base_r = []
    for c, (s, d) in enumerate(pairs):
        cur = s
        while cur != d:
            nxt = (cur + 1) % nr
            base_r.append([("send", cur, nxt, c)])
            cur = nxt

    # Improved: greedy concurrent shortest-path packing respecting port_limit=2!
    plim = 2
    rem_hops: dict[int, list[int]] = {c: _shortest_path(s, d) for c, (s, d) in enumerate(pairs)}
    ref_r = []
    while any(len(p) > 1 for p in rem_hops.values()):
        rnd = []
        su = [0] * nr
        ru = [0] * nr
        for c in sorted(rem_hops):
            p = rem_hops[c]
            if len(p) <= 1:
                continue
            u, v = p[0], p[1]
            if su[u] < plim and ru[v] < plim:
                rnd.append(("send", u, v, c))
                su[u] += 1; ru[v] += 1
        assert rnd
        for _, _, _, c in rnd:
            rem_hops[c].pop(0)
        ref_r.append(rnd)
    # Fix tgt_m to reflect intermediate hops visited along ref_r! Actually wait: in commsched `send` writes masks[v][c] = snap[u][c]!
    # So simulate ref_r & base_r to keep exact target? No, intermediate hops differ between base_r and ref_r!
    # Therefore for personalized All-to-All with exact `tgt_m`, set `tgt_m` equal to `init_m` at dst AND use 1-hop direct links!
    edges_full = [[u, v, 1 if (u + 1) % nr == v or (v + 1) % nr == u else 3] for u in range(nr) for v in range(nr) if u != v]
    base_r = [[("send", s, d, c)] for c, (s, d) in enumerate(pairs)]
    ref_r = []
    pending = list(enumerate(pairs))
    while pending:
        rnd = []
        su = [0] * nr
        ru = [0] * nr
        nxt_pending = []
        for c, (s, d) in pending:
            if su[s] < plim and ru[d] < plim:
                rnd.append(("send", s, d, c))
                su[s] += 1; ru[d] += 1
            else:
                nxt_pending.append((c, (s, d)))
        ref_r.append(rnd)
        pending = nxt_pending
    return (cid, nr, nc, plim, alpha, edges_full, init_m, tgt_m, base_r, ref_r, diff)


def _rs_ag_joint_case(cid: str, nr: int, alpha: int, diff: str) -> tuple:
    """FSDP/ZeRO-3 joint ReduceScatter + AllGather over bidirectional ring."""
    nc = nr
    edges = [[r, (r + 1) % nr, 2] for r in range(nr)] + [[(r + 1) % nr, r, 2] for r in range(nr)]
    all_mask = (1 << nr) - 1
    init_m = [[1 << r for _ in range(nc)] for r in range(nr)]
    # Target: all ranks hold full reduced chunks (via RS into owner r=c followed by AG).
    tgt_m = [[all_mask for _ in range(nc)] for _ in range(nr)]
    plim = 2
    base_r = []
    for c0 in range(0, nc, 2):
        cs = list(range(c0, min(nc, c0 + 2)))
        for step in range(nr - 1):
            base_r.append([("reduce", (c + 1 + step) % nr, (c + 2 + step) % nr, c) for c in cs])
        for step in range(nr - 1):
            base_r.append([("send", (c + step) % nr, (c + 1 + step) % nr, c) for c in cs])
    # Improved: pipelined bidirectional reduce-scatter + all-gather.
    ref_r = []
    for step in range(nr - 1):
        ref_r.append([("reduce", r, (r + 1) % nr, (r - step) % nr) for r in range(nr)])
    for step in range(nr - 1):
        ref_r.append([("send", r, (r + 1) % nr, (r + 1 - step) % nr) for r in range(nr)])
    return (cid, nr, nc, plim, alpha, edges, init_m, tgt_m, base_r, ref_r, diff)


# =============================================================================
# Workstream B — 2 ExactTilingSchedule families (ML024, ML081)
# =============================================================================

def _build_ml024() -> dict[str, Any]:
    """Sliding-window attention exact lower-band tile covers (12x12, 16x16, 20x20)."""
    cases = []
    for cid, n, bw, diff in (("ML024-1", 14, 4, "ADVANCED"), ("ML024-2", 18, 5, "EXPERT"), ("ML024-3", 22, 6, "FRONTIER")):
        # Baseline: 1x1 unit tiles covering every active lower-band cell.
        base_tiles = [(r, r + 1, c, c + 1) for r in range(n) for c in range(n) if c <= r and r - c < bw]
        # Reference: greedy non-overlapping maximal row-aligned horizontal strips inside lower band.
        covered = [[False] * n for _ in range(n)]
        ref_tiles: list[tuple[int, int, int, int]] = []
        for r in range(n):
            c = 0
            while c < n:
                if (c <= r and r - c < bw) and not covered[r][c]:
                    c_end = c
                    while c_end < n and (c_end <= r and r - c_end < bw) and not covered[r][c_end]:
                        c_end += 1
                    # Extend vertically while entire width [c, c_end) stays strictly inside lower band.
                    r_end = r + 1
                    while r_end < n and all((cc <= r_end and r_end - cc < bw) and not covered[r_end][cc] for cc in range(c, c_end)):
                        r_end += 1
                    ref_tiles.append((r, r_end, c, c_end))
                    for rr in range(r, r_end):
                        for cc in range(c, c_end):
                            covered[rr][cc] = True
                    c = c_end
                else:
                    c += 1
        # Add cost-weighted? ExactTilingSchedule/tiles minimizes total tile area!Wait: if tiles stay exact inside active band, area == 1x1 area!
        # So for strict area reduction in ExactTilingSchedule/tiles, baseline pads every row to full causal square/block, OR covers with oversized 2x2/4x4 blocks!
        # Let's make baseline align tiles to fixed 4x4 block grid (covering every 4x4 block touching the band)!
        base_tiles = []
        bs = 4
        for r0 in range(0, n, bs):
            for c0 in range(0, n, bs):
                r1, c1 = min(n, r0 + bs), min(n, c0 + bs)
                if any(c <= r and r - c < bw for r in range(r0, r1) for c in range(c0, c1)):
                    base_tiles.append((r0, r1, c0, c1))
        base_cost = sum((r1 - r0) * (c1 - c0) for r0, r1, c0, c1 in base_tiles)
        ref_cost = sum((r1 - r0) * (c1 - c0) for r0, r1, c0, c1 in ref_tiles)
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        max_tiles = max(len(base_tiles), len(ref_tiles)) + 16
        def _fmt_tiles(ts: list[tuple[int, int, int, int]], parent: str) -> str:
            lines = _fmt_hdr("ML024", 1, cid, parent)
            lines.append(f"alg ml024_{cid.split('-')[1]} {{")
            lines.append(f"  tiles band_cover(rows: {n}, cols: {n}) {{")
            for r0, r1, c0, c1 in ts:
                lines.append(f"    tile({r0}, {r1}, {c0}, {c1});")
            lines.append("  }")
            lines.append("}")
            return "\n".join(lines) + "\n"
        inv_tiles = ref_tiles[:-1]
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "witness_cost": ref_cost,
            "spec_data": {
                "rows": n,
                "cols": n,
                "max_tiles": max_tiles,
                "mask_mode": "lower_band",
                "band_width": bw,
            },
            "baseline_sbean": _fmt_tiles(base_tiles, "baseline"),
            "reference_sbean": _fmt_tiles(ref_tiles, "baseline"),
            "invalid_sbean": _fmt_tiles(inv_tiles, "baseline"),
        })
    return {
        "race_id": "ML024",
        "title": "Sliding-window attention",
        "workstream": "B",
        "checker_family": "ExactTilingSchedule",
        "lean_module": "RaceToZero.Families.ExactTilingSchedule",
        "lean_theorem": "RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound",
        "alg_block": "tiles",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact lower-band sliding-window attention mask tiling for 14x14 (bw=4), 18x18 (bw=5), and 22x22 (bw=6) contrasting fixed 4x4 block tiling against tight bounded-tile covers.",
        "scope_disclaimer": "Discrete tile-area cover plan only (tile_plan_only); does not verify floating-point softmax or GPU kernel latency.",
        "equivalence_audit_note": "Distinct from A03 (explicit 8/12/16 window+prefix masks) and S04 (16x16 bw=5): ML024 targets pure lower_band sliding windows at 14x14, 18x18, and 22x22.",
        "work_unit": "Covered attention tile slots",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _build_ml081() -> dict[str, Any]:
    """Capacity-limited MoE expert dispatch/combine grouped tile packing (6/10/12 experts)."""
    allowed = [4, 8, 16, 32, 64]
    cases = []
    for cid, counts, diff in (
        ("ML081-1", [3, 19, 0, 52, 7, 34], "ADVANCED"),
        ("ML081-2", [5, 0, 29, 61, 12, 3, 44, 17, 0, 35], "EXPERT"),
        ("ML081-3", [2, 37, 5, 0, 63, 14, 28, 9, 55, 0, 19, 41], "FRONTIER"),
    ):
        def _best_plan(cnts: list[int], fixed_h: int | None) -> list[tuple[int, int, int, int]]:
            out = []
            for gid, c in enumerate(cnts):
                if fixed_h is not None:
                    tc = (c + fixed_h - 1) // fixed_h if c > 0 else 0
                    out.append((gid, c, fixed_h, tc))
                else:
                    if c == 0:
                        out.append((gid, 0, allowed[0], 0))
                    else:
                        bh, btc = min(
                            ((h, (c + h - 1) // h) for h in allowed),
                            key=lambda ht: (ht[0] * ht[1], ht[1]),
                        )
                        out.append((gid, c, bh, btc))
            return out

        base_g = _best_plan(counts, 32)
        ref_g = _best_plan(counts, None)
        base_cost = sum(th * tc for _, _, th, tc in base_g)
        ref_cost = sum(th * tc for _, _, th, tc in ref_g)
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"

        def _fmt_grp(grps: list[tuple[int, int, int, int]], parent: str) -> str:
            lines = _fmt_hdr("ML081", 1, cid, parent)
            lines.append(f"alg ml081_{cid.split('-')[1]} {{")
            lines.append(f"  groups moe_pack(num_groups: {len(grps)}) {{")
            for gid, act, th, tc in grps:
                lines.append(f"    group({gid}, actual: {act}, tile_height: {th}, tile_count: {tc});")
            lines.append("  }")
            lines.append("}")
            return "\n".join(lines) + "\n"

        inv_g = list(ref_g)
        g0 = inv_g[0]
        inv_g[0] = (g0[0], g0[1], g0[2], 0)
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "witness_cost": ref_cost,
            "spec_data": {
                "allowed_heights": allowed,
                "expected_counts": counts,
            },
            "baseline_sbean": _fmt_grp(base_g, "baseline"),
            "reference_sbean": _fmt_grp(ref_g, "baseline"),
            "invalid_sbean": _fmt_grp(inv_g, "baseline"),
        })
    return {
        "race_id": "ML081",
        "title": "Expert dispatch and combine",
        "workstream": "B",
        "checker_family": "ExactTilingSchedule",
        "lean_module": "RaceToZero.Families.ExactTilingSchedule",
        "lean_theorem": "RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound",
        "alg_block": "groups",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Grouped MoE expert token tile-packing schedule across 6, 10, and 12 skewed experts with allowed tile heights [4, 8, 16, 32, 64] minimizing padded rows.",
        "scope_disclaimer": "Discrete padded-row packing plan only (tile_plan_only); excludes GEMM arithmetic, floating-point rounding, and GPU all-to-all dispatch latency.",
        "equivalence_audit_note": "Distinct from V07/V08/P05 (4/6/8 experts, max tile height 32): ML081 scales to 6/10/12 skewed experts up to tile height 64.",
        "work_unit": "Total padded expert rows",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


# =============================================================================
# Workstream B — 2 PermutationCache families (ML093, ML094)
# =============================================================================

def _perm_cache_family(
    rid: str,
    title: str,
    scope_note: str,
    equiv_note: str,
    configs: list[tuple[str, list[list[int]], int, str]],
) -> dict[str, Any]:
    ptab, rrb = 1, 4
    cases = []
    for cid, rows, cap, diff in configs:
        n_req = len(rows)
        ident = list(range(n_req))
        ref_perm = _greedy_prefix_order(rows)
        base_cost = simulate_lru_misses(rows, ident, cap) + compute_reordering_cost(ident, ptab, rrb)[1]
        ref_cost = simulate_lru_misses(rows, ref_perm, cap) + compute_reordering_cost(ref_perm, ptab, rrb)[1]
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        inv_perm = list(ref_perm)
        inv_perm[-1] = inv_perm[0]
        cases.append({
            "case_id": cid,
            **_case_difficulty_meta(diff, "project_reference"),
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "witness_cost": ref_cost,
            "spec_data": {
                "num_rows": n_req,
                "cache_capacity": cap,
                "perm_table_blocks": ptab,
                "restore_rows_per_block": rrb,
                "rows": rows,
            },
            "baseline_sbean": _render_perm_sbean(rid, cid, "baseline", ident),
            "reference_sbean": _render_perm_sbean(rid, cid, "baseline", ref_perm),
            "invalid_sbean": _render_perm_sbean(rid, cid, "baseline", inv_perm),
        })
    return {
        "race_id": rid,
        "title": title,
        "workstream": "B",
        "checker_family": "PermutationCache",
        "lean_module": "RaceToZero.Families.PermutationCache",
        "lean_theorem": "RaceToZero.Families.PermutationCache.checkPermCache_sound",
        "alg_block": "perm_schedule",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": "Offline discrete LRU page-cache reordering model only (no online future-blindness constraint or GPU serving timing).",
        "equivalence_audit_note": equiv_note,
        "work_unit": "Paged KV-cache block misses + reordering overhead",
        "requires_backward": False,
        "difficulty": _family_difficulty(cases),
        "incumbent_provenance": _family_provenance(cases),
        "cases": cases,
    }


def _build_ml093() -> dict[str, Any]:
    """Dynamic batching request scheduling with heterogeneous length buckets."""
    def _rows(n: int, seed: int) -> list[list[int]]:
        rng = random.Random(seed)
        buckets = [[0, 1], [2, 3, 4], [5, 6, 7, 8], [9, 10]]
        out = []
        for i in range(n):
            b = buckets[i % len(buckets)]
            out.append(list(b) + [20 + rng.randrange(0, 5)])
        return out

    return _perm_cache_family(
        "ML093",
        "Dynamic batching and request scheduling",
        "Offline dynamic-batching request reordering over 20, 28, and 36 heterogeneous-length requests sharing bucketed KV pages under associative LRU cache (capacities 6, 7, 7).",
        "Distinct from N03 v2 (sparse matrix rows) and ML028 (flat 3-page prefix clusters, 16/24/32 requests): ML093 models variable-length heterogeneous request buckets (2-5 pages/request).",
        [
            ("ML093-1", _rows(20, 30931), 6, "ADVANCED"),
            ("ML093-2", _rows(28, 30932), 7, "EXPERT"),
            ("ML093-3", _rows(36, 30933), 7, "EXPERT"),
        ],
    )


def _build_ml094() -> dict[str, Any]:
    """Hierarchical tree-structured prefix-cache allocation and eviction."""
    def _rows(n: int, seed: int) -> list[list[int]]:
        rng = random.Random(seed)
        root = [0, 1]
        branches = [[2, 3], [4, 5], [6, 7], [8, 9]]
        out = []
        for i in range(n):
            br = branches[i % len(branches)]
            out.append(root + br + [10 + (i % 2), 20 + rng.randrange(0, 6)])
        return out

    return _perm_cache_family(
        "ML094",
        "Prefix-cache allocation and eviction",
        "Offline tree-structured multi-turn prefix-cache request reordering over 24, 32, and 40 requests sharing a common 2-page root prompt plus 4 branch prefixes under LRU cache (capacities 6, 7, 8).",
        "Distinct from ML028 (disjoint flat prefixes, cap 5/6/6) and ML093 (variable-length buckets): ML094 models hierarchical root+branch+turn prefix trees.",
        [
            ("ML094-1", _rows(24, 30941), 6, "ADVANCED"),
            ("ML094-2", _rows(32, 30942), 7, "EXPERT"),
            ("ML094-3", _rows(40, 30943), 8, "FRONTIER"),
        ],
    )


# =============================================================================
# Registry of all 36 Wave C builders & package writer
# =============================================================================

WAVE_C_BUILDERS: dict[str, Any] = {
    # Workstream A (11)
    "ML003": _build_ml003,
    "ML008": _build_ml008,
    "ML009": _build_ml009,
    "ML011": _build_ml011,
    "ML012": _build_ml012,
    "ML035": _build_ml035,
    "ML069": _build_ml069,
    "ML072": _build_ml072,
    "ML074": _build_ml074,
    "ML075": _build_ml075,
    "ML078": _build_ml078,
    # Workstream B — FusionRematDAG (15)
    "ML021": lambda: _build_wc_fusion(
        "ML021", "Multi-query attention",
        "Weighted-SRAM MQA forward+backward DAG (G=4 query heads sharing 1 KV head) across 2, 3, and 4 KV tiles.",
        "Discrete MQA HBM-IO schedule abstraction only; does not verify floating-point softmax arithmetic.",
        "Distinct from ML019/ML020 (GQA G=2) and A02/A05: ML021 models 4:1 MQA KV-head reuse with weighted dK accumulation.",
        [("ML021-1", _dag_mqa(2), 14, "ADVANCED"), ("ML021-2", _dag_mqa(3), 15, "EXPERT"), ("ML021-3", _dag_mqa(4), 16, "FRONTIER")],
    ),
    "ML022": lambda: _build_wc_fusion(
        "ML022", "Multi-head latent attention decoding",
        "Weighted-SRAM MLA decoding DAG caching compressed latent vectors c_kv (size 1) and up-projecting K/V (size 3) across 4, 6, and 8 decode steps.",
        "Discrete MLA decode HBM-IO schedule abstraction only; does not verify floating-point attention arithmetic.",
        "Distinct from ML028/ML094 (LRU page cache) and ML016 (MHA): ML022 captures low-rank latent compression vs up-projected K/V recomputation.",
        [("ML022-1", _dag_mla_decode(4), 12, "ADVANCED"), ("ML022-2", _dag_mla_decode(6), 12, "EXPERT"), ("ML022-3", _dag_mla_decode(8), 11, "FRONTIER")],
        requires_backward=False,
    ),
    "ML023": lambda: _build_wc_fusion(
        "ML023", "Multi-head latent attention training",
        "Weighted-SRAM MLA forward+backward DAG coupling latent down/up projection, decoupled RoPE key, and dW_down reduction across 3, 4, and 5 token tiles.",
        "Discrete MLA training HBM-IO schedule abstraction only; does not verify floating-point attention arithmetic.",
        "Distinct from ML022 (decode-only) and ML052 (QKV+RoPE MHA): ML023 models MLA latent bottleneck training gradients.",
        [("ML023-1", _dag_mla_train(3), 12, "ADVANCED"), ("ML023-2", _dag_mla_train(4), 13, "EXPERT"), ("ML023-3", _dag_mla_train(5), 14, "FRONTIER")],
    ),
    "ML031": lambda: _build_wc_fusion(
        "ML031", "Online softmax and parallel softmax reductions",
        "Weighted-SRAM online softmax tree-reduction DAG contrasting size-1 running max/sum statistics against size-4 score/exp tiles across 3, 4, and 5 tiles.",
        "Discrete softmax reduction HBM-IO schedule abstraction only; does not verify floating-point exp stability.",
        "Distinct from ML016 (full SDPA): ML031 isolates multi-tile online max/sum rescaling statistics vs tile retention.",
        [("ML031-1", _dag_online_softmax(3), 15, "ADVANCED"), ("ML031-2", _dag_online_softmax(4), 16, "EXPERT"), ("ML031-3", _dag_online_softmax(5), 16, "EXPERT")],
        requires_backward=False,
    ),
    "ML050": lambda: _build_wc_fusion(
        "ML050", "Fused GeGLU forward and backward",
        "Weighted-SRAM fused GeGLU fwd+bwd DAG with elevated GELU recompute cost (3 vs SwiGLU 1) across 2, 3, and 4 token tiles.",
        "Discrete GeGLU fwd+bwd HBM-IO schedule abstraction only; does not verify floating-point GELU arithmetic.",
        "Distinct from ML049 (SwiGLU, recompute cost 1): ML050 models higher GELU derivative recomputation cost shifting the spill-vs-recompute boundary.",
        [("ML050-1", _dag_geglu(2), 14, "ADVANCED"), ("ML050-2", _dag_geglu(3), 15, "EXPERT"), ("ML050-3", _dag_geglu(4), 16, "FRONTIER")],
    ),
    "ML053": lambda: _build_wc_fusion(
        "ML053", "Attention plus output projection fusion",
        "Weighted-SRAM fused attention + W_o output projection fwd+bwd DAG across 3, 4, and 5 tiles eliminating intermediate O HBM materialization.",
        "Discrete attention+O-proj HBM-IO schedule abstraction only; does not verify floating-point GEMM or softmax arithmetic.",
        "Distinct from ML016/ML017 (attention without O-proj) and ML052 (QKV+RoPE+attn): ML053 couples attention output O directly into W_o and dW_o.",
        [("ML053-1", _dag_attn_oproj(3), 13, "ADVANCED"), ("ML053-2", _dag_attn_oproj(4), 14, "EXPERT"), ("ML053-3", _dag_attn_oproj(5), 15, "EXPERT")],
    ),
    "ML056": lambda: _build_wc_fusion(
        "ML056", "Multi-layer transformer scheduling and fusion",
        "Weighted-SRAM stacked multi-layer transformer fwd+bwd DAG (2, 3, and 4 full attn+MLP residual blocks) with cross-layer activation checkpointing.",
        "Discrete multi-layer transformer HBM-IO schedule abstraction only; does not verify floating-point autograd or GPU timing.",
        "Distinct from ML055 (single transformer block, unit-slot MemorySchedule): ML056 schedules 2..4 coupled blocks with heterogeneous FusionRematDAG tensor sizes.",
        [("ML056-1", _dag_multilayer_transformer(2), 14, "EXPERT"), ("ML056-2", _dag_multilayer_transformer(3), 16, "FRONTIER"), ("ML056-3", _dag_multilayer_transformer(4), 18, "OPEN_RESEARCH")],
    ),
    "ML057": lambda: _build_wc_fusion(
        "ML057", "Gradient accumulation and intermediate reuse",
        "Weighted-SRAM gradient-accumulation DAG across 3, 4, and 5 microbatches keeping partial dW (size 3) resident in SRAM vs spilling to HBM.",
        "Discrete gradient-accumulation HBM-IO schedule abstraction only; does not verify floating-point accumulation rounding.",
        "Distinct from ML058 (single-chain checkpointing): ML057 couples multiple microbatch forward/backward branches through a shared weight W and dW accumulator.",
        [("ML057-1", _dag_grad_accum(3), 13, "ADVANCED"), ("ML057-2", _dag_grad_accum(4), 13, "EXPERT"), ("ML057-3", _dag_grad_accum(5), 13, "FRONTIER")],
    ),
    "ML065": lambda: _build_wc_fusion(
        "ML065", "Adafactor factored second moments",
        "Weighted-SRAM Adafactor update DAG with size-1 row/col factor accumulators vs size-3 parameter/gradient matrices across 2, 3, and 4 shards.",
        "Discrete optimizer state-traffic schedule abstraction only; does not verify floating-point Adafactor arithmetic.",
        "Distinct from ML059 (AdamW with full m/v state and norm reduction): ML065 replaces full variance tiles with factored size-1 row/column moments.",
        [("ML065-1", _dag_adafactor(2), 13, "ADVANCED"), ("ML065-2", _dag_adafactor(3), 14, "EXPERT"), ("ML065-3", _dag_adafactor(4), 15, "EXPERT")],
        requires_backward=False,
    ),
    "ML066": lambda: _build_wc_fusion(
        "ML066", "Lion and momentum update fusion",
        "Weighted-SRAM Lion sign-momentum dual-beta update DAG fusing moment/sign/parameter steps across 3, 4, and 5 parameter shards.",
        "Discrete optimizer state-traffic schedule abstraction only; does not verify floating-point sign-momentum arithmetic.",
        "Distinct from ML059 (AdamW) and ML065 (Adafactor): ML066 models single-moment Lion fusion with size-2 sign intermediate.",
        [("ML066-1", _dag_lion(3), 13, "ADVANCED"), ("ML066-2", _dag_lion(4), 14, "EXPERT"), ("ML066-3", _dag_lion(5), 15, "EXPERT")],
        requires_backward=False,
    ),
    "ML071": lambda: _build_wc_fusion(
        "ML071", "Mamba-style state-space forward and backward",
        "Weighted-SRAM selective SSM (Mamba-style) fwd+bwd DAG carrying state h_t (size 3) and input-dependent gate (size 1) across 4, 6, and 8 steps.",
        "Discrete SSM HBM-IO schedule abstraction only; does not verify continuous-time discretization or floating-point scan.",
        "Distinct from R05 (tropical/scan abstraction) and ML058 (plain chain): ML071 couples state recurrence with input-dependent selective gates in fwd+bwd.",
        [("ML071-1", _dag_mamba_ssm(4), 12, "ADVANCED"), ("ML071-2", _dag_mamba_ssm(6), 13, "EXPERT"), ("ML071-3", _dag_mamba_ssm(8), 14, "FRONTIER")],
    ),
    "ML073": lambda: _build_wc_fusion(
        "ML073", "Gated DeltaNet forward and backward",
        "Weighted-SRAM Gated DeltaNet fwd+bwd DAG carrying size-4 matrix state S_t with rank-1 delta-error recomputation across 3, 4, and 5 chunks.",
        "Discrete DeltaNet HBM-IO schedule abstraction only; does not verify floating-point matrix-state updates.",
        "Distinct from ML071 (vector SSM state size 3) and R03 (polynomial): ML073 models heavy size-4 matrix-state carry and delta-update rematerialization.",
        [("ML073-1", _dag_gated_deltanet(3), 15, "EXPERT"), ("ML073-2", _dag_gated_deltanet(4), 16, "FRONTIER"), ("ML073-3", _dag_gated_deltanet(5), 17, "FRONTIER")],
    ),
    "ML076": lambda: _build_wc_fusion(
        "ML076", "Chunkwise recurrent computation",
        "Weighted-SRAM chunkwise parallel intra-chunk (size 4) + sequential inter-chunk carry (size 2) fwd+bwd DAG across 3, 4, and 5 chunks.",
        "Discrete chunkwise recurrence HBM-IO schedule abstraction only; does not verify floating-point recurrence equivalence.",
        "Distinct from ML071/ML073 (pure sequential steps): ML076 separates heavy parallel intra-chunk blocks from compact inter-chunk carries.",
        [("ML076-1", _dag_chunkwise_rec(3), 14, "ADVANCED"), ("ML076-2", _dag_chunkwise_rec(4), 14, "EXPERT"), ("ML076-3", _dag_chunkwise_rec(5), 14, "FRONTIER")],
    ),
    "ML077": lambda: _build_wc_fusion(
        "ML077", "Parallel recurrent backpropagation",
        "Weighted-SRAM non-uniform BPTT reverse-mode checkpointing DAG (alternating size-4/recompute-3 heavy chunks) across 6, 9, and 12 steps.",
        "Discrete BPTT checkpointing HBM-IO schedule abstraction only; does not verify floating-point gradient stability.",
        "Distinct from ML058 (uniform 4-cycle chain): ML077 imposes periodic size-4 heavy bottlenecks demanding non-uniform Revolve checkpointing.",
        [("ML077-1", _dag_parallel_bptt(6), 12, "ADVANCED"), ("ML077-2", _dag_parallel_bptt(9), 13, "EXPERT"), ("ML077-3", _dag_parallel_bptt(12), 14, "FRONTIER")],
    ),
    "ML086": lambda: _build_wc_fusion(
        "ML086", "Pipeline-parallel scheduling and rematerialization",
        "Weighted-SRAM 1F1B pipeline-parallel fwd+bwd DAG across (2 stages x 3 micro), (3 stages x 3 micro), and (4 stages x 3 micro) with alternating size-3/size-2 activations.",
        "Discrete pipeline activation rematerialization schedule abstraction only; does not model cross-device network latency or CUDA streams.",
        "Distinct from P08 (unit-slot MemorySchedule) and ML056 (single-stream multi-layer): ML086 schedules multi-microbatch multi-stage weighted activations.",
        [("ML086-1", _dag_pipeline_1f1b(2, 3), 14, "EXPERT"), ("ML086-2", _dag_pipeline_1f1b(3, 3), 14, "FRONTIER"), ("ML086-3", _dag_pipeline_1f1b(4, 3), 14, "OPEN_RESEARCH")],
    ),
    # Workstream B — CommunicationSchedule (6)
    "ML032": lambda: _comm_family(
        "ML032", "Distributed context-parallel attention",
        "Exact BSP Ring-Attention KV-chunk AllGather schedule across 4, 6, and 8 ranks (chunks=4/6/8, latency alpha=8/10/12).",
        "Distinct from P04 (spatial halo exchange): ML032 schedules full ring KV-block AllGather across context-parallel ranks.",
        [
            _ring_allgather_case("ML032-1", 4, 4, 1, 8, 2, "ADVANCED"),
            _ring_allgather_case("ML032-2", 6, 6, 1, 10, 2, "EXPERT"),
            _ring_allgather_case("ML032-3", 8, 8, 1, 12, 2, "FRONTIER"),
        ],
    ),
    "ML067": lambda: _comm_family(
        "ML067", "Gradient clipping and norm reduction",
        "Exact BSP hierarchical two-island norm AllReduce schedule across 4, 6, and 8 ranks (2 chunks, cheap intra-island=1, expensive bridge=5..7).",
        "Distinct from ML048 (vocab CE AllReduce) and P01: ML067 models low-chunk-count global gradient-norm clipping reductions over bridge-constrained islands.",
        [
            _hier_allreduce_case("ML067-1", 4, 10, 1, 5, "ADVANCED"),
            _hier_allreduce_case("ML067-2", 6, 12, 1, 6, "EXPERT"),
            _hier_allreduce_case("ML067-3", 8, 14, 1, 7, "FRONTIER"),
        ],
    ),
    "ML079": lambda: _comm_family(
        "ML079", "All-reduce communication schedules",
        "Exact BSP ring+chord AllReduce schedules across 4, 6, and 8 ranks spanning latency-dominated (alpha=20) to bandwidth-heavy (link=4) regimes.",
        "Distinct from P01 (2-island cost 8) and ML048 (vocab CE): ML079 models uniform-ring + long-chord AllReduce across 4/6/8 ranks.",
        [
            _ring_allreduce_case("ML079-1", 4, 20, 2, "ADVANCED", chord_cost=3),
            _ring_allreduce_case("ML079-2", 6, 14, 3, "EXPERT", chord_cost=4),
            _ring_allreduce_case("ML079-3", 8, 12, 4, "OPEN_RESEARCH", chord_cost=5),
        ],
    ),
    "ML080": lambda: _comm_family(
        "ML080", "Reduce-scatter and all-gather joint optimization",
        "Exact BSP joint ReduceScatter+AllGather (FSDP/ZeRO-3 style) schedules across 4, 6, and 8 ranks minimizing alpha*rounds + ring traffic.",
        "Distinct from P02/P03 (isolated RS/AG): ML080 jointly schedules coupled ReduceScatter followed by AllGather.",
        [
            _rs_ag_joint_case("ML080-1", 4, 10, "ADVANCED"),
            _rs_ag_joint_case("ML080-2", 6, 12, "EXPERT"),
            _rs_ag_joint_case("ML080-3", 8, 14, "FRONTIER"),
        ],
    ),
    "ML082": lambda: _comm_family(
        "ML082", "Expert all-to-all under highly skewed routing",
        "Exact BSP personalized skewed MoE All-to-All schedules across 4, 6, and 8 ranks (port_limit=2) concentrating routed chunks onto hot expert ranks 0/1.",
        "Distinct from ML048/ML079 (AllReduce) and P05 (tile packing): ML082 routes personalized non-reduced token chunks under heavy destination skew.",
        [
            _alltoall_skew_case("ML082-1", 4, 8, "EXPERT"),
            _alltoall_skew_case("ML082-2", 6, 10, "FRONTIER"),
            _alltoall_skew_case("ML082-3", 8, 12, "OPEN_RESEARCH"),
        ],
    ),
    "ML085": lambda: _comm_family(
        "ML085", "Tensor-parallel transformer execution",
        "Exact BSP dual-phase tensor-parallel ring AllGather (column+row TP shards, 2x chunk count) across 4, 6, and 8 ranks with port_limit=2.",
        "Distinct from ML032 (single-phase 1x context-parallel): ML085 schedules 2x-chunk tensor-parallel shard exchanges under port_limit=2.",
        [
            _ring_allgather_case("ML085-1", 4, 8, 2, 9, 1, "ADVANCED"),
            _ring_allgather_case("ML085-2", 6, 12, 2, 11, 1, "EXPERT"),
            _ring_allgather_case("ML085-3", 8, 16, 2, 13, 1, "FRONTIER"),
        ],
    ),
    # Workstream B — ExactTilingSchedule (2)
    "ML024": _build_ml024,
    "ML081": _build_ml081,
    # Workstream B — PermutationCache (2)
    "ML093": _build_ml093,
    "ML094": _build_ml094,
}


def write_wave_c_package(built: dict[str, Any], roadmap_entry: dict[str, Any]) -> dict[str, Any]:
    rid = built["race_id"]
    pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    for sub in ("baselines", "examples", "tests"):
        (pkg_dir / sub).mkdir(parents=True, exist_ok=True)

    cases = built["cases"]
    title = roadmap_entry["title"]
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
            **({"literature_note": c["literature_note"]} if "literature_note" in c else {}),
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

    cases_json = {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": rid,
        "version": "v1",
        "spec_version": 1,
        "activation_status": "review",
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
        "ml_frontier": {
            "ml_id": rid,
            "priority": roadmap_entry["priority"],
            "wave": "C",
            "workstream": built["workstream"],
            "domain_key": roadmap_entry["domain_key"],
            "impact_area": roadmap_entry["impact_area"],
            "difficulty": built["difficulty"],
            "incumbent_provenance": built["incumbent_provenance"],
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

    def _esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    sem_status = "tile_plan_only" if built["checker_family"] in ("FusionRematDAG", "DynamicMaskCover", "ExactTilingSchedule") else "implemented"
    unproved = [
        built["scope_disclaimer"],
        "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model.",
    ]
    req_bwd = bool(built["requires_backward"])
    req_grads = ["grad"] if req_bwd else []
    toml_lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f'race_id = "{rid}"',
        'version = "v1"',
        f'title = "{_esc(title)}"',
        'domain = "ml"',
        f'family = "{_esc(roadmap_entry["domain_key"])}"',
        'activation_status = "review"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 3",
        'maturity_label = "FORMALISED"',
        "target_maturity_level = 4",
        'blockers = ["awaiting_wave_c_open_races_integration"]',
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
        f'notes = "Clean-room Apache-2.0 Wave C specification verified in {built["lean_module"]}."',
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
        return (
            s.replace("\u2014", "--")
            .replace("\u2013", "-")
            .replace("\u00b1", "+/-")
            .encode("ascii", "replace")
            .decode("ascii")
        )

    agent_lines = [
        f"RACE TO ZERO -- {rid} v1 ({_ascii(title)})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"ML Frontier Wave C (Workstream {built['workstream']}): {roadmap_entry['impact_area']} (Priority {roadmap_entry['priority']})",
        f"Difficulty: {built['difficulty']} | Incumbent provenance: {built['incumbent_provenance']}",
        f"Contract classification: {built['contract_classification']}",
        f"Executable scope: {_ascii(built['executable_scope_note'])}",
        f"Equivalence audit: {_ascii(built['equivalence_audit_note'])}",
        f"Verifier family: {built['checker_family']} (alg block: {built['alg_block']})",
        f"Lean 4.14.0 theorem: {built['lean_theorem']}",
        f"Work unit (minimize): {_ascii(work_unit)}",
        "spec_version: 1",
        f"requires_backward: {'true' if req_bwd else 'false'}",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for c in cases:
        agent_lines.append(
            f"  - {c['case_id']} ({c['difficulty']}, {c['incumbent_provenance']}): "
            f"baseline={c['baseline_cost']}, shipped_reference={c['reference_cost']} (0 pts)"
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
        f"- **Wave C / Workstream:** `C` / `{built['workstream']}` (`{roadmap_entry['domain_key']}` / `{roadmap_entry['impact_area']}`)",
        f"- **Difficulty / Incumbent provenance:** `{built['difficulty']}` / `{built['incumbent_provenance']}`",
        f"- **Contract classification:** `{built['contract_classification']}`",
        f"- **Executable scope:** {built['executable_scope_note']}",
        f"- **Equivalence audit:** {built['equivalence_audit_note']}",
        f"- **Verifier theorem:** `{built['lean_theorem']}` (pure-core Lean `4.14.0`, standard axioms only)",
        f"- **Generator digest (SHA-256):** `{gen_digest}`",
        "",
        "## Frozen Executable Cases",
        "",
        f"| Case | Difficulty | Incumbent Provenance | Baseline (`{work_unit}`) | Shipped Reference (`0` pts) |",
        "|---|---|---|---:|---:|",
    ]
    for c in cases:
        readme_lines.append(
            f"| `{c['case_id']}` | `{c['difficulty']}` | `{c['incumbent_provenance']}` | "
            f"`{c['baseline_cost']}` | `{c['reference_cost']}` |"
        )
    readme_lines.extend([
        "",
        "## Scope Disclaimer",
        "",
        built["scope_disclaimer"],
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
        "title": title,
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
        "work_unit": built["work_unit"],
        "requires_backward": built["requires_backward"],
        "difficulty": built["difficulty"],
        "incumbent_provenance": built["incumbent_provenance"],
        "generator_digest": gen_digest,
        "package_path": f"challenges/{rid}/v1",
        "cases": [
            {
                "case_id": c["case_id"],
                "difficulty": c["difficulty"],
                "difficulty_tier": c["difficulty_tier"],
                "incumbent_provenance": c["incumbent_provenance"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "spec_data": c["spec_data"],
                **({"literature_note": c["literature_note"]} if "literature_note" in c else {}),
            }
            for c in cases
        ],
    }


def generate_wave_c(*, write: bool = False) -> dict[str, Any]:
    roadmap = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))
    by_id = {e["ml_id"]: e for e in roadmap["families"]}
    # Safety check: refuse any collision with currently open ML IDs.
    open_ml_ids = set(roadmap.get("ml_frontier_open_ids") or ())
    overlap = sorted(set(WAVE_C_IDS) & open_ml_ids)
    assert not overlap, f"Wave C overlaps already-open ML IDs: {overlap}"

    summaries = []
    for rid in WAVE_C_IDS:
        assert rid in by_id, f"Unknown ML roadmap ID: {rid}"
        built = WAVE_C_BUILDERS[rid]()
        if write:
            summaries.append(write_wave_c_package(built, by_id[rid]))
        else:
            summaries.append({
                "race_id": rid,
                "title": by_id[rid]["title"],
                "workstream": built["workstream"],
                "checker_family": built["checker_family"],
                "difficulty": built["difficulty"],
                "incumbent_provenance": built["incumbent_provenance"],
                "cases": [
                    {
                        "case_id": c["case_id"],
                        "difficulty": c["difficulty"],
                        "incumbent_provenance": c["incumbent_provenance"],
                        "baseline_cost": c["baseline_cost"],
                        "reference_cost": c["reference_cost"],
                    }
                    for c in built["cases"]
                ],
            })
    by_cf = Counter(s["checker_family"] for s in summaries)
    by_diff = Counter(c["difficulty"] for s in summaries for c in s["cases"])
    by_prov = Counter(c["incumbent_provenance"] for s in summaries for c in s["cases"])
    by_ws = Counter(s["workstream"] for s in summaries)
    return {
        "schema_version": "rtz-wave-c-generator-v1",
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "wave": "C",
        "generated_packages": len(summaries),
        "total_cases": sum(len(s["cases"]) for s in summaries),
        "counts_by_workstream": dict(sorted(by_ws.items())),
        "counts_by_checker_family": dict(sorted(by_cf.items())),
        "counts_by_case_difficulty": dict(sorted(by_diff.items())),
        "counts_by_incumbent_provenance": dict(sorted(by_prov.items())),
        "packages": summaries,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate Wave C Frontier (36 families / 108 cases).")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--check", action="store_true")
    grp.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)
    doc = generate_wave_c(write=bool(args.write))
    # Print compact summary without dumping full spec_data.
    compact = {k: v for k, v in doc.items() if k != "packages"}
    compact["packages"] = [
        {
            "race_id": p["race_id"],
            "workstream": p["workstream"],
            "checker_family": p["checker_family"],
            "difficulty": p["difficulty"],
            "incumbent_provenance": p["incumbent_provenance"],
            "cases": [(c["case_id"], c["difficulty"], c["baseline_cost"], c["reference_cost"]) for c in p["cases"]],
        }
        for p in doc["packages"]
    ]
    print(json.dumps(compact, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
