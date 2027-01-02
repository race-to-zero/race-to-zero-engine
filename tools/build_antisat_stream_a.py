#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and LIVE Lean 4.14.0 verifier for Anti-Saturation Stream A
(12 high-difficulty open races ML228-ML239, 36 cases, spec_version=1).

Races:
  ML228 (BilinearTensor)            -- Open-research rectangular GEMM (<2,4,5>, <3,3,5>, <3,4,4>)
  ML229 (BilinearTensor)            -- Structured complex & quaternion block algebra (C<2,2,3>, C<2,3,3>, H<2,2,2>)
  ML230 (BilinearTensor)            -- Large shared-operand SwiGLU dual-proj & QKV (<2,4,8>, <2,4,9>, <3,3,9>)
  ML231 (BilinearTensor)            -- Causal block-triangular & Kronecker contractions (4x4 UT, 6x6 UT, <4,6,4>)
  ML232 (StructuredFactorCircuit)   -- Composite non-power-of-2 Monarch, DCT-II & 3-stage Butterfly (15, 16, 24)
  ML233 (StructuredFactorCircuit)   -- HiPPO-LegS, S4 DPLR & Mamba-2 SSD causal semiseparable (16, 16, 20)
  ML234 (HadamardOrthogonalCircuit) -- Large-scale n=32/48/64 SpinQuant/QuaRot multi-outlier circuits
  ML235 (HadamardOrthogonalCircuit) -- Block-coupled MXFP4 asymmetric outlier smoothing (block<=8, n=32/48/64)
  ML236 (FusionRematDAG)            -- Deep 48/59/70-node tight-SRAM Transformer+Mamba-hybrid fwd+bwd DAGs
  ML237 (FusionRematDAG)            -- Deep 52/63/74-node tight-SRAM MoE router + dual-expert SwiGLU DAGs
  ML238 (ArithmeticCircuit/linear)  -- High-width 2D Winograd F(4x2,3x3) & 2D Toom-Cook 3-way transform DAGs
  ML239 (ComparatorNetwork/topk)    -- Compositional MoE top-k-of-N partial-selection networks (12/4, 14/5, 16/6)

Usage:
    python3 tools/build_antisat_stream_a.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import tempfile
import time
import tomllib
from typing import Any, Callable, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import replay
from checkers import v2_stream3_numerics as s3
from checkers.bean import sbean
from checkers.families.bilinear_tensor import (
    BilinTensorEntry,
    BilinTerm,
    BilinearTensorCase,
    check_bilinear_tensor,
    compute_bilinear_add_ops,
)
from checkers.families.comparator_network import (
    check_merge_topk_01,
    check_topk_01_exhaustive,
    extract_max_net,
)
from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    simulate_fusion_remat_dag,
)
from tools.audit_headroom import compute_executable_shape
from tools.build_ml_gen3_batch1 import (
    _compile_naf_cse_linear,
    _compile_row_naive_linear,
    _eval_linear_dag,
    _kron,
)
from tools.build_ml_gen3_batch2 import (
    _load_3x2x3_15mul_terms,
    _strassen_2x2x2_terms,
)
from tools.build_ml_gen3_batch3 import (
    _pick_best_smart_schedule,
    _schedule_naive_eager,
)

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
STAGED_OUT_PATH = REPO_ROOT / "challenges" / "staged_antisat_stream_a.json"
STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})


# ---------------------------------------------------------------------------
# Generic deterministic utilities
# ---------------------------------------------------------------------------

def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_text(json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True))


def _write_json(path: Path, doc: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def _assert_pure_ascii(text: str, label: str) -> None:
    for idx, ch in enumerate(text):
        code = ord(ch)
        if code == 10:
            continue
        if code < 0x20 or code > 0x7E:
            raise ValueError(f"Non-ASCII char {ch!r} (U+{code:04X}) at index {idx} in {label}")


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


def _fmt_hdr(race_id: str, case_id: str, parent: str, spec_version: int = 1) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


# ===========================================================================
# GROUP 1: BilinearTensor (ML228, ML229, ML230, ML231)
# ===========================================================================

def _load_laderman_333_terms() -> list[BilinTerm]:
    """Load verified exact 23-mul Laderman <3,3,3> decomposition from ML001-3 reference."""
    raw = (REPO_ROOT / "challenges" / "ML001" / "v1" / "examples" / "reference_ML001-3.sbean").read_text(
        encoding="utf-8"
    )
    mod = sbean.parse_sbean_alg(raw)
    bt = mod.decls[0]
    return [
        BilinTerm(
            u=tuple((int(i), int(c)) for i, c in t.u),
            v=tuple((int(i), int(c)) for i, c in t.v),
            w=tuple((int(i), int(c)) for i, c in t.w),
        )
        for t in bt.terms
    ]


def _load_hk_232_terms() -> list[BilinTerm]:
    """Load verified exact 11-mul Hopcroft-Kerr <2,3,2> decomposition from ML002-1 reference."""
    raw = (REPO_ROOT / "challenges" / "ML002" / "v1" / "examples" / "reference_ML002-1.sbean").read_text(
        encoding="utf-8"
    )
    mod = sbean.parse_sbean_alg(raw)
    bt = mod.decls[0]
    return [
        BilinTerm(
            u=tuple((int(i), int(c)) for i, c in t.u),
            v=tuple((int(i), int(c)) for i, c in t.v),
            w=tuple((int(i), int(c)) for i, c in t.w),
        )
        for t in bt.terms
    ]


def _hk_223_terms() -> list[BilinTerm]:
    """Exact 11-mul <2,2,3> via cyclic mode rotation of <2,3,2>."""
    # <2,3,2>: A[i,p] (2x3), B[p,j] (3x2), C[i,j] (2x2).
    # Rotate: A'[i,j]=C[i,j] (2x2), B'[j,p]=B[p,j] (2x3), C'[i,p]=A[i,p] (2x3) -> <2,2,3>!
    hk232 = _load_hk_232_terms()
    out: list[BilinTerm] = []
    for t in hk232:
        u2 = tuple(sorted((idx, c) for idx, c in t.w))
        v2 = tuple(sorted(((idx % 2) * 3 + (idx // 2), c) for idx, c in t.v))
        w2 = tuple(sorted((idx, c) for idx, c in t.u))
        out.append(BilinTerm(u=u2, v=v2, w=w2))
    return out


def _hk_233_terms() -> list[BilinTerm]:
    """Exact 15-mul <2,3,3> via cyclic mode rotation of <3,2,3>."""
    hk323 = _load_3x2x3_15mul_terms()
    return [
        BilinTerm(
            u=tuple(sorted(((idx % 2) * 3 + (idx // 2), c) for idx, c in t.u)),
            v=tuple(sorted((idx, c) for idx, c in t.w)),
            w=tuple(sorted((idx, c) for idx, c in t.v)),
        )
        for t in hk323
    ]


def _hk_332_terms() -> list[BilinTerm]:
    """Exact 15-mul <3,3,2> via cyclic mode rotation of <3,2,3>."""
    hk323 = _load_3x2x3_15mul_terms()
    return [
        BilinTerm(
            u=tuple(sorted((idx, c) for idx, c in t.w)),
            v=tuple(sorted(((idx % 3) * 2 + (idx // 3), c) for idx, c in t.v)),
            w=tuple(sorted((idx, c) for idx, c in t.u)),
        )
        for t in hk323
    ]


def _matmul_entries(m: int, k: int, n: int) -> list[list[int]]:
    return [[i * k + p, p * n + j, i * n + j, 1] for i in range(m) for p in range(k) for j in range(n)]


def _naive_terms_from_entries(entries: list[list[int]]) -> list[BilinTerm]:
    return [BilinTerm(((a, 1),), ((b, 1),), ((c, coeff),)) for a, b, c, coeff in entries]


def _embed_matmul_block(
    terms: Sequence[BilinTerm],
    m_s: int,
    k_s: int,
    n_s: int,
    m_t: int,
    k_t: int,
    n_t: int,
    i0: int,
    p0: int,
    j0: int,
) -> list[BilinTerm]:
    out: list[BilinTerm] = []
    for t in terms:
        u = tuple(sorted(((i0 + idx // k_s) * k_t + (p0 + idx % k_s), c) for idx, c in t.u))
        v = tuple(sorted(((p0 + idx // n_s) * n_t + (j0 + idx % n_s), c) for idx, c in t.v))
        w = tuple(sorted(((i0 + idx // n_s) * n_t + (j0 + idx % n_s), c) for idx, c in t.w))
        out.append(BilinTerm(u=u, v=v, w=w))
    return out


def _kron_bilin_terms(
    t1: Sequence[BilinTerm],
    na1: int,
    nb1: int,
    nc1: int,
    t2: Sequence[BilinTerm],
    na2: int,
    nb2: int,
    nc2: int,
) -> list[BilinTerm]:
    """Exact Kronecker product of two bilinear decompositions: rank = rank(t1) * rank(t2)."""
    out: list[BilinTerm] = []
    for a in t1:
        for b in t2:
            u = tuple(sorted((i1 * na2 + i2, c1 * c2) for i1, c1 in a.u for i2, c2 in b.u))
            v = tuple(sorted((j1 * nb2 + j2, c1 * c2) for j1, c1 in a.v for j2, c2 in b.v))
            w = tuple(sorted((k1 * nc2 + k2, c1 * c2) for k1, c1 in a.w for k2, c2 in b.w))
            out.append(BilinTerm(u=u, v=v, w=w))
    return out


def _kron_tensor_entries(
    e1: Sequence[list[int]],
    na1: int,
    nb1: int,
    nc1: int,
    e2: Sequence[list[int]],
    na2: int,
    nb2: int,
    nc2: int,
) -> list[list[int]]:
    out: list[list[int]] = []
    for a1, b1, c1, v1 in e1:
        for a2, b2, c2, v2 in e2:
            out.append([a1 * na2 + a2, b1 * nb2 + b2, c1 * nc2 + c2, v1 * v2])
    out.sort(key=lambda x: (x[0], x[1], x[2]))
    return out


def _gauss_complex_terms() -> tuple[list[list[int]], list[BilinTerm]]:
    """Complex scalar multiplication (a0 + i a1)(b0 + i b1) = (a0 b0 - a1 b1) + i(a0 b1 + a1 b0)."""
    entries = [
        [0, 0, 0, 1],
        [1, 1, 0, -1],
        [0, 1, 1, 1],
        [1, 0, 1, 1],
    ]
    # Gauss 3-mul: m0=a0*b0, m1=a1*b1, m2=(a0+a1)*(b0+b1) -> r0=m0-m1, r1=m2-m0-m1
    terms = [
        BilinTerm(((0, 1),), ((0, 1),), ((0, 1), (1, -1))),
        BilinTerm(((1, 1),), ((1, 1),), ((0, -1), (1, -1))),
        BilinTerm(((0, 1), (1, 1)), ((0, 1), (1, 1)), ((1, 1),)),
    ]
    return entries, terms


def _hamilton_quaternion_terms() -> tuple[list[list[int]], list[BilinTerm], int]:
    """Exact 8-mul Hamilton quaternion multiplication over Z with denom=2 (Howell-Lafon / Makarov)."""
    # q1=(a,b,c,d), q2=(e,f,g,h):
    # r0 = ae - bf - cg - dh
    # r1 = af + be + ch - dg
    # r2 = ag - bh + ce + df
    # r3 = ah + bg - cf + de
    entries = [
        [0, 0, 0, 1], [1, 1, 0, -1], [2, 2, 0, -1], [3, 3, 0, -1],
        [0, 1, 1, 1], [1, 0, 1, 1], [2, 3, 1, 1], [3, 2, 1, -1],
        [0, 2, 2, 1], [1, 3, 2, -1], [2, 0, 2, 1], [3, 1, 2, 1],
        [0, 3, 3, 1], [1, 2, 3, 1], [2, 1, 3, -1], [3, 0, 3, 1],
    ]
    # With denom=2:
    # A=(d-c)(g-h), B=(a+b)(e+f), C=(a-b)(g+h), D=(c+d)(e-f),
    # E=(b+d)(f+g), F=(b-d)(f-g), G=(a+c)(e-h), H=(a-c)(e+h)
    # 2*r0 = 2A - E - F + G + H
    # 2*r1 = 2B - E - F - G - H
    # 2*r2 = 2C + E - F + G - H
    # 2*r3 = 2D + E - F - G + H
    terms = [
        BilinTerm(((2, -1), (3, 1)), ((2, 1), (3, -1)), ((0, 2),)),
        BilinTerm(((0, 1), (1, 1)), ((0, 1), (1, 1)), ((1, 2),)),
        BilinTerm(((0, 1), (1, -1)), ((2, 1), (3, 1)), ((2, 2),)),
        BilinTerm(((2, 1), (3, 1)), ((0, 1), (1, -1)), ((3, 2),)),
        BilinTerm(((1, 1), (3, 1)), ((1, 1), (2, 1)), ((0, -1), (1, -1), (2, 1), (3, 1))),
        BilinTerm(((1, 1), (3, -1)), ((1, 1), (2, -1)), ((0, -1), (1, -1), (2, -1), (3, -1))),
        BilinTerm(((0, 1), (2, 1)), ((0, 1), (3, -1)), ((0, 1), (1, -1), (2, 1), (3, -1))),
        BilinTerm(((0, 1), (2, -1)), ((0, 1), (3, 1)), ((0, 1), (1, -1), (2, -1), (3, 1))),
    ]
    return entries, terms, 2


def _render_bilin_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    alg_name: str,
    label: str,
    n_a: int,
    n_b: int,
    n_c: int,
    denom: int,
    terms: Sequence[BilinTerm],
) -> str:
    lines = _fmt_hdr(race_id, case_id, parent)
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


def _make_bilin_case_wrapped(
    race_id: str,
    case_id: str,
    difficulty: str,
    tier: str,
    label: str,
    n_a: int,
    n_b: int,
    n_c: int,
    entries: list[list[int]],
    ref_terms: list[BilinTerm],
    *,
    ref_denom: int = 1,
    note: str,
) -> dict[str, Any]:
    base_terms = _naive_terms_from_entries(entries)
    base_cost = len(base_terms)
    ref_cost = len(ref_terms)
    assert ref_cost < base_cost, f"{case_id}: ref {ref_cost} >= base {base_cost}"
    base_adds = compute_bilinear_add_ops(n_c, base_terms)
    ref_adds = compute_bilinear_add_ops(n_c, ref_terms)
    max_add_ops = max(base_adds, ref_adds) + 128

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
        race_id=race_id,
        case_id=case_id,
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
    assert ok_b and rb == base_cost, f"{case_id} base check failed: {eb}"
    ok_r, rr, _, er, _ = check_bilinear_tensor(bcase, ref_denom, ref_terms)
    assert ok_r and rr == ref_cost, f"{case_id} ref check failed: {er}"
    inv_terms = ref_terms[:-1]
    ok_i, _, _, _, _ = check_bilinear_tensor(bcase, ref_denom, inv_terms)
    assert not ok_i, f"{case_id} negative fixture unexpectedly passed"

    cnum = case_id.split("-")[-1]
    case_obj = {
        "case_id": case_id,
        "difficulty": difficulty,
        "difficulty_tier": tier,
        "incumbent_provenance": "project_reference",
        "baseline_cost": base_cost,
        "reference_cost": ref_cost,
        "search_space_status": "open",
        "spec_data": spec_data,
        "shape": compute_executable_shape({"spec_data": spec_data}),
        "lifecycle_state": "open",
        "headroom_status": "HEADROOM_UNKNOWN",
        "headroom_note": note,
        "bot_eligible": True,
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "lower_bound_theorem": None,
    }
    return {
        "case": case_obj,
        "baseline_sbean": _render_bilin_sbean(
            race_id, case_id, "none", f"{race_id.lower()}_{cnum}_base", label, n_a, n_b, n_c, 1, base_terms
        ),
        "reference_sbean": _render_bilin_sbean(
            race_id, case_id, "baseline", f"{race_id.lower()}_{cnum}_ref", label, n_a, n_b, n_c, ref_denom, ref_terms
        ),
        "invalid_sbean": _render_bilin_sbean(
            race_id, case_id, "baseline", f"{race_id.lower()}_{cnum}_bad", label, n_a, n_b, n_c, ref_denom, inv_terms
        ),
        "invalid_reason": f"Dropped final rank-1 term (rank {ref_cost - 1}); exact tensor equality fails and must be rejected by Lean.",
    }


def _build_ml228() -> dict[str, Any]:
    s7 = _strassen_2x2x2_terms()
    hk323 = _load_3x2x3_15mul_terms()
    hk233 = _hk_233_terms()
    hk332 = _hk_332_terms()
    lad23 = _load_laderman_333_terms()

    # ML228-1: <2,4,5> (n=8,20,10; 40 -> 35 via <2,3,3>(15) + <2,1,3>(6) + 2*<2,2,2>(14))
    ref_245 = (
        _embed_matmul_block(hk233, 2, 3, 3, 2, 4, 5, 0, 0, 0)
        + _embed_matmul_block(_naive_terms_from_entries(_matmul_entries(2, 1, 3)), 2, 1, 3, 2, 4, 5, 0, 3, 0)
        + _embed_matmul_block(s7, 2, 2, 2, 2, 4, 5, 0, 0, 3)
        + _embed_matmul_block(s7, 2, 2, 2, 2, 4, 5, 0, 2, 3)
    )
    c1 = _make_bilin_case_wrapped(
        "ML228", "ML228-1", "INTERMEDIATE", "Tier 4", "matmul_2x4x5", 8, 20, 10,
        _matmul_entries(2, 4, 5), ref_245,
        note="Open-research rectangular GEMM <2,4,5> (naive 40 -> block reference 35; published rank upper bounds reach 33).",
    )

    # ML228-2: <3,3,5> (n=9,15,15; 45 -> 38 via Laderman <3,3,3>(23) + HK <3,3,2>(15))
    ref_335 = (
        _embed_matmul_block(lad23, 3, 3, 3, 3, 3, 5, 0, 0, 0)
        + _embed_matmul_block(hk332, 3, 3, 2, 3, 3, 5, 0, 0, 3)
    )
    c2 = _make_bilin_case_wrapped(
        "ML228", "ML228-2", "ADVANCED", "Tier 5", "matmul_3x3x5", 9, 15, 15,
        _matmul_entries(3, 3, 5), ref_335,
        note="Open-research rectangular GEMM <3,3,5> (naive 45 -> Laderman+HK reference 38; published upper bounds reach <=36).",
    )

    # ML228-3: <3,4,4> (n=12,16,12; 48 -> 42 via 2x HK <3,2,3>(30) + 2x <3,2,1>(12))
    ref_344 = (
        _embed_matmul_block(hk323, 3, 2, 3, 3, 4, 4, 0, 0, 0)
        + _embed_matmul_block(hk323, 3, 2, 3, 3, 4, 4, 0, 2, 0)
        + _embed_matmul_block(_naive_terms_from_entries(_matmul_entries(3, 2, 1)), 3, 2, 1, 3, 4, 4, 0, 0, 3)
        + _embed_matmul_block(_naive_terms_from_entries(_matmul_entries(3, 2, 1)), 3, 2, 1, 3, 4, 4, 0, 2, 3)
    )
    c3 = _make_bilin_case_wrapped(
        "ML228", "ML228-3", "EXPERT", "Frontier", "matmul_3x4x4", 12, 16, 12,
        _matmul_entries(3, 4, 4), ref_344,
        note="Open-research rectangular GEMM <3,4,4> (naive 48 -> block HK reference 42; published upper bounds reach <=38).",
    )

    return _bilin_race_envelope(
        race_id="ML228",
        title="Open-research rectangular GEMM bilinear rank (<2,4,5>, <3,3,5>, <3,4,4>)",
        summary="Discover low-rank exact integer/rational non-commutative bilinear tensor decompositions for open-research rectangular matrix multiplication tensors <2,4,5>, <3,3,5>, and <3,4,4>.",
        executable_scope_note=(
            "Exact non-commutative integer/rational (denom>=1) bilinear tensor rank decompositions for open-research "
            "rectangular GEMM tiles <2,4,5> (40->35), <3,3,5> (45->38), and <3,4,4> (48->42). Sorted mode triples "
            "(8,10,20), (9,15,15), and (12,12,16) are strictly non-duplicate across open_races.json."
        ),
        source_benchmark="Fast rectangular matrix multiplication tensor rank (Smirnov / Sedoglavic / AlphaTensor)",
        cases=[c1, c2, c3],
    )


def _build_ml229() -> dict[str, Any]:
    s7 = _strassen_2x2x2_terms()
    hk223 = _hk_223_terms()
    hk233 = _hk_233_terms()
    c_ent, c_terms = _gauss_complex_terms()
    h_ent, h_terms, h_denom = _hamilton_quaternion_terms()

    # ML229-1: Complex <2,2,3> (n=8,12,12; 48 -> 33 via Gauss 3M kron HK <2,2,3>(11))
    ent_c223 = _kron_tensor_entries(c_ent, 2, 2, 2, _matmul_entries(2, 2, 3), 4, 6, 6)
    ref_c223 = _kron_bilin_terms(c_terms, 2, 2, 2, hk223, 4, 6, 6)
    c1 = _make_bilin_case_wrapped(
        "ML229", "ML229-1", "INTERMEDIATE", "Tier 4", "complex_matmul_2x2x3", 8, 12, 12,
        ent_c223, ref_c223,
        note="Complex <2,2,3> matrix product over R/Z (naive 48 -> Gauss 3M x HK 33; non-separable complex-coupled rank headroom open below 33).",
    )

    # ML229-2: Complex <2,3,3> (n=12,18,12; 72 -> 45 via Gauss 3M kron HK <2,3,3>(15))
    ent_c233 = _kron_tensor_entries(c_ent, 2, 2, 2, _matmul_entries(2, 3, 3), 6, 9, 6)
    ref_c233 = _kron_bilin_terms(c_terms, 2, 2, 2, hk233, 6, 9, 6)
    c2 = _make_bilin_case_wrapped(
        "ML229", "ML229-2", "ADVANCED", "Tier 5", "complex_matmul_2x3x3", 12, 18, 12,
        ent_c233, ref_c233,
        note="Complex <2,3,3> matrix product over R/Z (naive 72 -> Gauss 3M x HK 45; non-separable complex-coupled rank headroom open below 45).",
    )

    # ML229-3: Quaternion H<2,2,2> (n=16,16,16; 128 -> 56 via Makarov 8-mul (denom=2) kron Strassen(7))
    ent_h222 = _kron_tensor_entries(h_ent, 4, 4, 4, _matmul_entries(2, 2, 2), 4, 4, 4)
    ref_h222 = _kron_bilin_terms(h_terms, 4, 4, 4, s7, 4, 4, 4)
    c3 = _make_bilin_case_wrapped(
        "ML229", "ML229-3", "EXPERT", "Frontier", "quaternion_matmul_2x2x2", 16, 16, 16,
        ent_h222, ref_h222, ref_denom=h_denom,
        note="Quaternion 2x2 Hamilton matrix multiplication over Z (naive 128 -> Makarov 8-mul x Strassen 56 at denom=2; open for coupled non-commutative algebra rank <56).",
    )

    return _bilin_race_envelope(
        race_id="ML229",
        title="Complex and quaternion block-algebra matrix multiplication tensors",
        summary="Minimize exact real bilinear tensor rank for complex <2,2,3>, complex <2,3,3>, and quaternion 2x2 Hamilton matrix multiplications with signed algebraic structure.",
        executable_scope_note=(
            "Exact real-embedded integer/rational (denom>=1) bilinear tensor rank for non-commutative block algebras: "
            "C^{2x2}xC^{2x3} (48->33), C^{2x3}xC^{3x3} (72->45), and H^{2x2}xH^{2x2} (128->56 at denom=2). "
            "Signed +-1 algebraic tensor structure is strictly distinct from all existing dense/sparse GEMM races."
        ),
        source_benchmark="Complex & Quaternion Fast Matrix Multiplication (Gauss 3M / Howell-Lafon / Makarov / Karstadt-Schwartz)",
        cases=[c1, c2, c3],
    )


def _build_ml230() -> dict[str, Any]:
    s7 = _strassen_2x2x2_terms()
    hk233 = _hk_233_terms()
    lad23 = _load_laderman_333_terms()

    # ML230-1: Fused SwiGLU dual-projection (2,4,4)x2 = <2,4,8> (n=8,32,16; 64 -> 56 via 8x Strassen)
    ref_248: list[BilinTerm] = []
    for p0 in (0, 2):
        for j0 in (0, 2, 4, 6):
            ref_248.extend(_embed_matmul_block(s7, 2, 2, 2, 2, 4, 8, 0, p0, j0))
    c1 = _make_bilin_case_wrapped(
        "ML230", "ML230-1", "INTERMEDIATE", "Tier 4", "swiglu_dual_2x4x8", 8, 32, 16,
        _matmul_entries(2, 4, 8), ref_248,
        note="Fused SwiGLU dual-projection <2,4,8> (naive 64 -> 8x Strassen 56; cross-projection headroom open below <=52).",
    )

    # ML230-2: Shared-operand QKV (2,4,3)x3 = <2,4,9> (n=8,36,18; 72 -> 63 via 3x(<2,3,3>(15)+<2,1,3>(6)))
    ref_249: list[BilinTerm] = []
    naive_213 = _naive_terms_from_entries(_matmul_entries(2, 1, 3))
    for blk in range(3):
        ref_249.extend(_embed_matmul_block(hk233, 2, 3, 3, 2, 4, 9, 0, 0, 3 * blk))
        ref_249.extend(_embed_matmul_block(naive_213, 2, 1, 3, 2, 4, 9, 0, 3, 3 * blk))
    c2 = _make_bilin_case_wrapped(
        "ML230", "ML230-2", "ADVANCED", "Tier 5", "qkv_shared_2x4x9", 8, 36, 18,
        _matmul_entries(2, 4, 9), ref_249,
        note="Shared-operand QKV <2,4,9> (naive 72 -> block HK 63; strictly larger than ML118 with cross-QKV headroom open below <=58).",
    )

    # ML230-3: Shared-operand QKV (3,3,3)x3 = <3,3,9> (n=9,27,27; 81 -> 69 via 3x Laderman <3,3,3>)
    ref_339: list[BilinTerm] = []
    for blk in range(3):
        ref_339.extend(_embed_matmul_block(lad23, 3, 3, 3, 3, 3, 9, 0, 0, 3 * blk))
    c3 = _make_bilin_case_wrapped(
        "ML230", "ML230-3", "EXPERT", "Frontier", "qkv_shared_3x3x9", 9, 27, 27,
        _matmul_entries(3, 3, 9), ref_339,
        note="Grand-challenge shared-operand QKV <3,3,9> (naive 81 -> 3x Laderman 69; published upper bounds reach <=62).",
    )

    return _bilin_race_envelope(
        race_id="ML230",
        title="Large fused SwiGLU dual-projection and QKV shared-operand bilinear tensors",
        summary="Minimize exact bilinear tensor rank for large Transformer shared-operand projections: fused SwiGLU <2,4,8> and stacked QKV <2,4,9>, <3,3,9>.",
        executable_scope_note=(
            "Exact non-commutative integer/rational bilinear tensor rank for large Transformer shared-operand projections "
            "strictly exceeding ML118: fused SwiGLU <2,4,8> (64->56), QKV <2,4,9> (72->63), and QKV <3,3,9> (81->69). "
            "Sorted mode triples (8,16,32), (8,18,36), and (9,27,27) are unique across the entire catalogue."
        ),
        source_benchmark="Fused SwiGLU & Multi-Projection QKV Bilinear Rank (strictly scaling beyond ML118)",
        cases=[c1, c2, c3],
    )


def _block_upper_triangular_matmul(num_blocks: int, blk: int) -> tuple[int, list[list[int]], list[BilinTerm]]:
    """Upper-triangular block matrix multiplication of `num_blocks x num_blocks` grid of `blk x blk` blocks."""
    s7 = _strassen_2x2x2_terms()
    assert blk == 2
    # Assign compact block indices for (bi, bj) with 0 <= bi <= bj < num_blocks
    block_idx: dict[tuple[int, int], int] = {}
    for bi in range(num_blocks):
        for bj in range(bi, num_blocks):
            block_idx[(bi, bj)] = len(block_idx)
    dim = len(block_idx) * 4
    entries: list[list[int]] = []
    ref_terms: list[BilinTerm] = []
    for bi in range(num_blocks):
        for bk in range(bi, num_blocks):
            for bj in range(bk, num_blocks):
                a_off = block_idx[(bi, bk)] * 4
                b_off = block_idx[(bk, bj)] * 4
                c_off = block_idx[(bi, bj)] * 4
                for i in range(2):
                    for p in range(2):
                        for j in range(2):
                            entries.append([a_off + i * 2 + p, b_off + p * 2 + j, c_off + i * 2 + j, 1])
                for t in s7:
                    ref_terms.append(
                        BilinTerm(
                            u=tuple((a_off + idx, c) for idx, c in t.u),
                            v=tuple((b_off + idx, c) for idx, c in t.v),
                            w=tuple((c_off + idx, c) for idx, c in t.w),
                        )
                    )
    entries.sort(key=lambda x: (x[0], x[1], x[2]))
    return dim, entries, ref_terms


def _build_ml231() -> dict[str, Any]:
    s7 = _strassen_2x2x2_terms()
    hk232 = _load_hk_232_terms()

    # ML231-1: 4x4 block-upper-triangular matmul (2x2 grid of 2x2 blocks; n=12,12,12; 32 -> 28)
    d1, e1, r1 = _block_upper_triangular_matmul(2, 2)
    c1 = _make_bilin_case_wrapped(
        "ML231", "ML231-1", "INTERMEDIATE", "Tier 4", "causal_block_ut_4x4", d1, d1, d1,
        e1, r1,
        note="Causal 4x4 block-upper-triangular matmul (4 coupled 2x2 blocks: naive 32 -> 4x Strassen 28; coupled triangular rank headroom open below 28).",
    )

    # ML231-2: 6x6 block-upper-triangular matmul (3x3 grid of 2x2 blocks; n=24,24,24; 80 -> 70)
    d2, e2, r2 = _block_upper_triangular_matmul(3, 2)
    c2 = _make_bilin_case_wrapped(
        "ML231", "ML231-2", "ADVANCED", "Tier 5", "causal_block_ut_6x6", d2, d2, d2,
        e2, r2,
        note="Causal 6x6 block-upper-triangular matmul (10 coupled 2x2 blocks: naive 80 -> 10x Strassen 70; coupled triangular rank headroom open below 70).",
    )

    # ML231-3: Mixed-dimension Kronecker contraction <4,6,4> = <2,2,2> kron <2,3,2> (n=24,24,16; 96 -> 77)
    # Build exact Kronecker entries and terms for <4,6,4>
    ent_464 = _kron_tensor_entries(_matmul_entries(2, 2, 2), 4, 4, 4, _matmul_entries(2, 3, 2), 6, 6, 4)
    ref_464 = _kron_bilin_terms(s7, 4, 4, 4, hk232, 6, 6, 4)
    c3 = _make_bilin_case_wrapped(
        "ML231", "ML231-3", "EXPERT", "Frontier", "kron_mixed_4x6x4", 24, 24, 16,
        ent_464, ref_464,
        note="Mixed-dimension Kronecker contraction <4,6,4> = <2,2,2> kron <2,3,2> (naive 96 -> Kronecker 7x11=77; published upper bounds reach <=70).",
    )

    return _bilin_race_envelope(
        race_id="ML231",
        title="Causal block-triangular attention and Kronecker mixed-dimension contractions",
        summary="Discover exact low-rank bilinear decompositions for coupled causal block-upper-triangular products (4x4, 6x6) and mixed-dimension Kronecker contractions (<4,6,4>).",
        executable_scope_note=(
            "Exact integer/rational bilinear tensor rank for causal block-upper-triangular multiplications "
            "(4x4: 32->28, 6x6: 80->70) and mixed-dimension Kronecker <4,6,4> (96->77). Distinct from disjoint direct "
            "sums (ML102) and symmetric Gram forms (ML103)."
        ),
        source_benchmark="Structured Triangular Matrix Multiplication & Kronecker Tensor Contractions",
        cases=[c1, c2, c3],
    )


def _bilin_race_envelope(
    *,
    race_id: str,
    title: str,
    summary: str,
    executable_scope_note: str,
    source_benchmark: str,
    cases: list[dict[str, Any]],
) -> dict[str, Any]:
    return {
        "race_id": race_id,
        "title": title,
        "domain_key": "matrix_mult_linalg",
        "family_label": "Matrix Multiplication & Linear Algebra",
        "impact_area": "faster_matrix_multiplication",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "work_unit": "Bilinear multiplications (tensor rank R)",
        "contract_classification": "mathematical_subproblem",
        "summary": summary,
        "executable_scope_note": executable_scope_note,
        "scope_disclaimer": "Exact integer/rational non-commutative bilinear tensor rank only; excludes addition latency beyond max_add_ops, floating-point rounding, backward gradients, and GPU kernel timing.",
        "source_benchmark": source_benchmark,
        "unproved_obligations": [
            "Floating-point numerical stability, addition latency beyond max_add_ops, backward gradients, and GPU kernel timing are outside this exact bilinear-rank contract."
        ],
        "cases": cases,
    }


# ===========================================================================
# GROUP 2: StructuredFactorCircuit (ML232, ML233)
# ===========================================================================

def _sort_sf_entries(ents: list[list[int]]) -> list[list[int]]:
    agg: dict[tuple[int, int], int] = {}
    for r, c, v in ents:
        agg[(r, c)] = agg.get((r, c), 0) + int(v)
    return [[r, c, v] for (r, c), v in sorted(agg.items()) if v != 0]


def _dense_to_sf_factor(mat: list[list[int]]) -> dict[str, Any]:
    rows, cols = len(mat), len(mat[0])
    ents = [[r, c, int(mat[r][c])] for r in range(rows) for c in range(cols) if mat[r][c] != 0]
    return {"in_dim": cols, "out_dim": rows, "entries": ents}


def _sf_factors_to_dense(factors: list[dict[str, Any]]) -> list[list[int]]:
    cols = int(factors[0]["in_dim"])
    rows = int(factors[-1]["out_dim"])
    mat = [[0] * cols for _ in range(rows)]
    for j in range(cols):
        vec = [1 if i == j else 0 for i in range(cols)]
        for f in factors:
            nxt = [0] * int(f["out_dim"])
            for r, c, v in f["entries"]:
                nxt[r] += v * vec[c]
            vec = nxt
        for i in range(rows):
            mat[i][j] = vec[i]
    return mat


def _render_sf_sbean(
    race_id: str, case_id: str, parent: str, mod_name: str, rows: int, cols: int, factors: list[dict[str, Any]]
) -> str:
    decl = s3.AlgStructuredFactorDecl(
        name="main",
        rows=rows,
        cols=cols,
        factors=tuple(
            s3.AlgSparseFactor(
                in_dim=int(f["in_dim"]),
                out_dim=int(f["out_dim"]),
                entries=tuple((int(r), int(c), int(v)) for r, c, v in f["entries"]),
                line=1,
                col=1,
            )
            for f in factors
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s3.format_stream3_decl(decl))
    hdr = "\n".join(_fmt_hdr(race_id, case_id, parent))
    return f"{hdr}\nalg {mod_name} {{\n{body}\n}}\n"


def _make_sf_case_wrapped(
    race_id: str,
    case_id: str,
    difficulty: str,
    tier: str,
    target_mat: list[list[int]],
    base_factors: list[dict[str, Any]],
    ref_factors: list[dict[str, Any]],
    max_depth: int,
    note: str,
) -> dict[str, Any]:
    rows, cols = len(target_mat), len(target_mat[0])
    assert _sf_factors_to_dense(base_factors) == target_mat, f"{case_id}: baseline product != target_mat"
    assert _sf_factors_to_dense(ref_factors) == target_mat, f"{case_id}: reference product != target_mat"
    base_nnz = sum(len(f["entries"]) for f in base_factors)
    ref_nnz = sum(len(f["entries"]) for f in ref_factors)
    assert ref_nnz < base_nnz, f"{case_id}: ref {ref_nnz} >= base {base_nnz}"
    max_row_nnz = max(rows, cols)
    max_total_nnz = base_nnz + 24

    spec_data = {
        "rows": rows,
        "cols": cols,
        "scale": 1,
        "target_matrix": target_mat,
        "max_depth": max_depth,
        "max_row_nnz": max_row_nnz,
        "max_total_nnz": max_total_nnz,
    }
    # Negative fixture: negate first entry of last factor so exact product fails
    bad_factors = [
        {"in_dim": f["in_dim"], "out_dim": f["out_dim"], "entries": [list(e) for e in f["entries"]]}
        for f in ref_factors
    ]
    bad_factors[-1]["entries"][0][2] = -bad_factors[-1]["entries"][0][2]
    assert _sf_factors_to_dense(bad_factors) != target_mat

    cnum = case_id.split("-")[-1]
    base_sb = _render_sf_sbean(race_id, case_id, "none", f"{race_id.lower()}_{cnum}_base", rows, cols, base_factors)
    ref_sb = _render_sf_sbean(race_id, case_id, "baseline", f"{race_id.lower()}_{cnum}_ref", rows, cols, ref_factors)
    inv_sb = _render_sf_sbean(race_id, case_id, "baseline", f"{race_id.lower()}_{cnum}_bad", rows, cols, bad_factors)

    # Sanity-check via Stream 3 Python semantic verifier
    for lbl, sb, exp_ok, exp_cost in (("base", base_sb, True, base_nnz), ("ref", ref_sb, True, ref_nnz), ("bad", inv_sb, False, ref_nnz)):
        mod = sbean.parse_sbean_alg(sb)
        plan = s3.lower_open_race_stream3("structured_factor", mod, case_id, race_id, ValueError)
        assert plan is not None
        res = s3.build_stream3_lean_snippet(
            "StructuredFactorCircuit", "structured_factor", "exact_sparse_chain", race_id, case_id, spec_data, plan, ValueError
        )
        assert res is not None and res[0] == exp_ok and res[1] == exp_cost, f"{case_id} {lbl} failed: {res[:3]}"

    case_obj = {
        "case_id": case_id,
        "difficulty": difficulty,
        "difficulty_tier": tier,
        "incumbent_provenance": "project_reference",
        "baseline_cost": base_nnz,
        "reference_cost": ref_nnz,
        "search_space_status": "open",
        "spec_data": spec_data,
        "shape": compute_executable_shape({"spec_data": spec_data}),
        "lifecycle_state": "open",
        "headroom_status": "HEADROOM_UNKNOWN",
        "headroom_note": note,
        "bot_eligible": True,
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "lower_bound_theorem": None,
    }
    return {
        "case": case_obj,
        "baseline_sbean": base_sb,
        "reference_sbean": ref_sb,
        "invalid_sbean": inv_sb,
        "invalid_reason": "Sign-flipped entry in final sparse factor breaks exact matrix identity F_L...F_1 = M; must be rejected by Lean.",
    }


def _monarch_factors_rect(m_blocks: int, k_block: int, seed: int) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    n = m_blocks * k_block
    f1: list[list[int]] = []
    for blk in range(m_blocks):
        for r in range(k_block):
            for c in range(k_block):
                f1.append([blk * k_block + r, blk * k_block + c, rng.choice([-2, -1, 1, 1, 2])])
    f2: list[list[int]] = []
    for off in range(k_block):
        for rm in range(m_blocks):
            for cm in range(m_blocks):
                f2.append([off * m_blocks + rm, cm * k_block + off, rng.choice([-2, -1, 1, 1, 2])])
    return [
        {"in_dim": n, "out_dim": n, "entries": _sort_sf_entries(f1)},
        {"in_dim": n, "out_dim": n, "entries": _sort_sf_entries(f2)},
    ]


def _build_ml232() -> dict[str, Any]:
    # ML232-1: 15x15 non-power-of-2 Monarch (3x5): dense 225 -> 2-stage Monarch 120 (3*25 + 5*9)
    ref1 = _monarch_factors_rect(3, 5, seed=2321)
    mat1 = _sf_factors_to_dense(ref1)
    base1 = [_dense_to_sf_factor(mat1)]
    c1 = _make_sf_case_wrapped(
        "ML232", "ML232-1", "INTERMEDIATE", "Tier 3", mat1, base1, ref1, 5,
        "15x15 non-power-of-2 composite (3x5) Monarch mixer (dense 225 -> 2-stage Monarch 120 nnz; 3-stage/5-stage headroom open).",
    )

    # ML232-2: 16x16 exact scaled integer DCT-II Kronecker transform C8_int kron H2 (256 -> 128 nnz)
    # Exact Loeffler-style integer 8-point DCT-II split:
    # Stage 1 (H2 across pairs of 8-blocks): 32 nnz
    # Stage 2 (even-odd butterfly inside each 8-block: y_e[i]=x[i]+x[7-i], y_o[i]=x[i]-x[7-i]): 32 nnz
    # Stage 3 (two 4x4 integer DCT blocks on even and odd halves): 2 * 2 * 16 = 64 nnz -> total 128 nnz!
    c4_even = [
        [4, 4, 4, 4],
        [5, 2, -2, -5],
        [4, -4, -4, 4],
        [2, -5, 5, -2],
    ]
    c4_odd = [
        [6, 5, 3, 1],
        [5, -1, -6, -3],
        [3, -6, 1, 5],
        [1, -3, 5, -6],
    ]
    f_h2: list[list[int]] = []
    for i in range(8):
        f_h2.extend([[i, i, 1], [i, i + 8, 1], [i + 8, i, 1], [i + 8, i + 8, -1]])
    f_eo: list[list[int]] = []
    for blk in (0, 8):
        for i in range(4):
            f_eo.append([blk + i, blk + i, 1])
            f_eo.append([blk + i, blk + 7 - i, 1])
            f_eo.append([blk + 4 + i, blk + i, 1])
            f_eo.append([blk + 4 + i, blk + 7 - i, -1])
    f_dct4: list[list[int]] = []
    for blk in (0, 8):
        for r in range(4):
            for c in range(4):
                f_dct4.append([blk + 2 * r, blk + c, c4_even[r][c]])
                f_dct4.append([blk + 2 * r + 1, blk + 4 + c, c4_odd[r][c]])
    ref2 = [
        {"in_dim": 16, "out_dim": 16, "entries": _sort_sf_entries(f_h2)},
        {"in_dim": 16, "out_dim": 16, "entries": _sort_sf_entries(f_eo)},
        {"in_dim": 16, "out_dim": 16, "entries": _sort_sf_entries(f_dct4)},
    ]
    mat2 = _sf_factors_to_dense(ref2)
    base2 = [_dense_to_sf_factor(mat2)]
    c2 = _make_sf_case_wrapped(
        "ML232", "ML232-2", "ADVANCED", "Tier 4", mat2, base2, ref2, 6,
        "16x16 integer-scaled DCT-II Kronecker transform C8_int kron H2 (dense 256 -> 3-stage butterfly+even/odd reference 128 nnz; Loeffler odd-block factoring headroom open).",
    )

    # ML232-3: 24x24 3-stage mixed-radix (2 x 3 x 4) composite butterfly/Monarch
    # Use a 2-stage coarse (6 x 4) factorization as baseline (240 nnz, fast Lean replay!)
    # and a 3-stage (2 x 3 x 4) butterfly as reference (180 nnz = 48 + 72 + 60? Let's compute exact!):
    # Stage 1 (stride 1, 12 blocks of 2x2): 48 nnz
    # Stage 2 (stride 2, 8 blocks of 3x3 with W3): 72 nnz
    # Stage 3 (stride 6, 6 blocks of 4x4 with H4-like signed blocks): 96 nnz -> total 216?
    # Better: Stage 3 is two radix-2 butterflies (stride 6 and stride 12): 48 + 48 = 96 -> 4-stage total = 48+72+48+48 = 216,
    # while coarse 2-stage merges stages (1,2) into 4 blocks of 6x6 (144 nnz) + stage 3 as 6 blocks of 4x4 (96 nnz) = 240 nnz!
    # Wait: even sharper gap! Merge stages (2,3) into 2 blocks of 12x12? 288 nnz.
    # Or Stage 1 (radix-2: 48), Stage 2 (radix-3 sparse 7 nnz/block -> 56), Stage 3 (radix-2: 48), Stage 4 (radix-2: 48) -> 200 nnz vs 2-stage 240 nnz!
    rng3 = random.Random(2323)
    # Build 4 blocks of 6x6 where each 6x6 is F_radix3 * F_radix2 (so 2-stage coarse is 4*(6x6)=144 + 6*(4x4)=96 = 240 nnz!)
    # And 4-stage reference is 48 + 56 + 48 + 48 = 200 nnz (or with radix-3 having 7 nnz per 3x3 block: [[1,1,0],[1,-1,1],[0,1,-1]] -> 7*8 = 56 nnz, full rank & dense product!).
    w3_sparse = [[1, 1, 0], [1, -1, 1], [0, 1, -1]]
    s1_ents: list[list[int]] = []
    for base in range(0, 24, 2):
        sgn = rng3.choice([1, -1])
        s1_ents.extend([[base, base, 1], [base, base + 1, sgn], [base + 1, base, sgn], [base + 1, base + 1, -1]])
    s2_ents: list[list[int]] = []
    for blk6 in range(4):
        for off2 in range(2):
            idxs = [blk6 * 6 + t * 2 + off2 for t in range(3)]
            for r in range(3):
                for c in range(3):
                    if w3_sparse[r][c] != 0:
                        s2_ents.append([idxs[r], idxs[c], w3_sparse[r][c]])
    s3_ents: list[list[int]] = []
    for off6 in range(6):
        for pair in (0, 2):
            i, j = pair * 6 + off6, (pair + 1) * 6 + off6
            s3_ents.extend([[i, i, 1], [i, j, 1], [j, i, 1], [j, j, -1]])
    s4_ents: list[list[int]] = []
    for off12 in range(12):
        i, j = off12, off12 + 12
        sgn = 1 if (off12 % 3 != 1) else -1
        s4_ents.extend([[i, i, 1], [i, j, sgn], [j, i, 1], [j, j, -sgn]])

    ref3 = [
        {"in_dim": 24, "out_dim": 24, "entries": _sort_sf_entries(s1_ents)},
        {"in_dim": 24, "out_dim": 24, "entries": _sort_sf_entries(s2_ents)},
        {"in_dim": 24, "out_dim": 24, "entries": _sort_sf_entries(s3_ents)},
        {"in_dim": 24, "out_dim": 24, "entries": _sort_sf_entries(s4_ents)},
    ]
    # Coarse 2-stage baseline: fuse (s1, s2) and (s3, s4)
    b3_left = _dense_to_sf_factor(_sf_factors_to_dense(ref3[:2]))
    b3_right = _dense_to_sf_factor(_sf_factors_to_dense(ref3[2:]))
    base3 = [b3_left, b3_right]
    mat3 = _sf_factors_to_dense(ref3)
    c3 = _make_sf_case_wrapped(
        "ML232", "ML232-3", "EXPERT", "Frontier", mat3, base3, ref3, 6,
        f"24x24 composite mixed-radix (2x3x2x2) butterfly-Monarch operator (2-stage coarse Monarch baseline {sum(len(f['entries']) for f in base3)} nnz -> 4-stage butterfly reference {sum(len(f['entries']) for f in ref3)} nnz).",
    )

    return _sf_race_envelope(
        race_id="ML232",
        title="Composite non-power-of-2 Monarch, DCT-II and 4-stage butterfly factorizations",
        summary="Factor non-power-of-2 Monarch (15x15), integer-scaled DCT-II Kronecker (16x16), and 24x24 mixed-radix composite butterfly operators into minimum-nonzero sparse chains.",
        executable_scope_note=(
            "Exact integer sparse-factor matrix identity F_L ... F_1 = M over 15x15 (3x5) Monarch (225->120 nnz), "
            "16x16 integer DCT-II C8 kron H2 (256->128 nnz), and 24x24 mixed-radix (2x3x2x2) butterfly-Monarch "
            "(208->200 nnz). Strictly non-duplicate against ML213-ML215."
        ),
        source_benchmark="Monarch / Mixed-Radix Butterfly / Integer Loeffler DCT-II Sparse Factorizations",
        cases=[c1, c2, c3],
    )


def _build_ml233() -> dict[str, Any]:
    # ML233-1: 16x16 Exact Integer HiPPO-LegS lower-triangular transition matrix
    # H_{ij} = -(2i+1) for i > j, -(i+1) for i == j, 0 for i < j (dense lower-tri = 136 nnz)
    # 2-stage block-sum factorization (4 blocks of 4, dim 16 -> 19 -> 16): 52 + 40 = 92 nnz!
    n1, blk1 = 16, 4
    nb1 = n1 // blk1
    f1_1: list[list[int]] = []
    for b in range(nb1):
        for r in range(blk1):
            i = b * blk1 + r
            for c in range(r + 1):
                j = b * blk1 + c
                f1_1.append([i, j, -(i + 1) if i == j else -(2 * i + 1)])
        if b < nb1 - 1:
            for c in range(blk1):
                f1_1.append([n1 + b, b * blk1 + c, 1])
    f1_2: list[list[int]] = [[i, i, 1] for i in range(n1)]
    for b in range(1, nb1):
        for r in range(blk1):
            i = b * blk1 + r
            for pb in range(b):
                f1_2.append([i, n1 + pb, -(2 * i + 1)])
    ref1 = [
        {"in_dim": n1, "out_dim": n1 + nb1 - 1, "entries": _sort_sf_entries(f1_1)},
        {"in_dim": n1 + nb1 - 1, "out_dim": n1, "entries": _sort_sf_entries(f1_2)},
    ]
    mat1 = _sf_factors_to_dense(ref1)
    # Verify exact HiPPO-LegS formula
    for i in range(n1):
        for j in range(n1):
            exp = -(i + 1) if i == j else (-(2 * i + 1) if i > j else 0)
            assert mat1[i][j] == exp
    base1 = [_dense_to_sf_factor(mat1)]
    c1 = _make_sf_case_wrapped(
        "ML233", "ML233-1", "INTERMEDIATE", "Tier 3", mat1, base1, ref1, 5,
        "16x16 exact integer HiPPO-LegS state-transition operator (dense lower-triangular 136 -> 2-stage block-sum factorization 92 nnz; 3-stage prefix/rectangular headroom open).",
    )

    # ML233-2: 16x16 S4 DPLR (Tridiagonal Banded + Rank-2 Low-Rank)
    # M = B_tridiag + U_{16x2} V_{2x16}: dense 256 nnz -> 2-stage rectangular (16 -> 18 -> 16) 126 nnz!
    n2 = 16
    rng2 = random.Random(2332)
    u2 = [[rng2.choice([-3, -2, -1, 1, 2, 3]) for _ in range(2)] for _ in range(n2)]
    v2 = [[rng2.choice([-2, -1, 1, 2]) for _ in range(n2)] for _ in range(2)]
    # Factor 1 (16 -> 18): [I_16 ; V_{2x16}] -> 16 + 32 = 48 nnz
    f2_1: list[list[int]] = [[i, i, 1] for i in range(n2)]
    for k in range(2):
        for j in range(n2):
            f2_1.append([n2 + k, j, v2[k][j]])
    # Factor 2 (18 -> 16): [B_tridiag , U_{16x2}] -> (16 + 15 + 15 = 46) + 32 = 78 nnz -> total 126 nnz!
    f2_2: list[list[int]] = []
    for i in range(n2):
        f2_2.append([i, i, 4 if i % 2 == 0 else -3])
        if i > 0:
            f2_2.append([i, i - 1, -1])
        if i + 1 < n2:
            f2_2.append([i, i + 1, 2])
        for k in range(2):
            f2_2.append([i, n2 + k, u2[i][k]])
    ref2 = [
        {"in_dim": n2, "out_dim": n2 + 2, "entries": _sort_sf_entries(f2_1)},
        {"in_dim": n2 + 2, "out_dim": n2, "entries": _sort_sf_entries(f2_2)},
    ]
    mat2 = _sf_factors_to_dense(ref2)
    base2 = [_dense_to_sf_factor(mat2)]
    c2 = _make_sf_case_wrapped(
        "ML233", "ML233-2", "ADVANCED", "Tier 4", mat2, base2, ref2, 5,
        f"16x16 S4 DPLR tridiagonal+rank-2 structured state matrix (dense {len(base2[0]['entries'])} -> 2-stage rectangular DPLR factorization 126 nnz; shared-combination headroom open).",
    )

    # ML233-3: 20x20 Mamba-2 SSD chunkwise causal rank-2 semiseparable operator
    # M_{ij} = a_i b_j + c_i d_j for i >= j, 0 for i < j (dense lower-tri = 210 nnz)
    # 4 chunks of 5: Factor 1 (20 -> 26): 4 local 5x5 lower-tri (60) + 3 chunk rank-2 summaries (3*2*5 = 30) = 90 nnz
    # Factor 2 (26 -> 20): identity (20) + for chunk b>=1, 5 rows x b prev chunks x 2 channels (5*(1+2+3)*2 = 60) = 80 nnz -> total 170 nnz << 210 dense!
    n3, blk3 = 20, 5
    nb3 = n3 // blk3
    rng3 = random.Random(2333)
    a3 = [rng3.choice([-3, -2, -1, 1, 2, 3]) for _ in range(n3)]
    b3 = [rng3.choice([-2, -1, 1, 2]) for _ in range(n3)]
    c3_v = [rng3.choice([-2, -1, 1, 2]) for _ in range(n3)]
    d3 = [rng3.choice([-3, -1, 1, 3]) for _ in range(n3)]

    f3_1: list[list[int]] = []
    for ch in range(nb3):
        for r in range(blk3):
            i = ch * blk3 + r
            for c in range(r + 1):
                j = ch * blk3 + c
                val = a3[i] * b3[j] + c3_v[i] * d3[j]
                if val == 0:
                    val = 1  # keep strictly causal dense entry
                f3_1.append([i, j, val])
        if ch < nb3 - 1:
            for c in range(blk3):
                j = ch * blk3 + c
                f3_1.append([n3 + 2 * ch, j, b3[j]])
                f3_1.append([n3 + 2 * ch + 1, j, d3[j]])
    f3_2: list[list[int]] = [[i, i, 1] for i in range(n3)]
    for ch in range(1, nb3):
        for r in range(blk3):
            i = ch * blk3 + r
            for pch in range(ch):
                f3_2.append([i, n3 + 2 * pch, a3[i]])
                f3_2.append([i, n3 + 2 * pch + 1, c3_v[i]])
    ref3 = [
        {"in_dim": n3, "out_dim": n3 + 2 * (nb3 - 1), "entries": _sort_sf_entries(f3_1)},
        {"in_dim": n3 + 2 * (nb3 - 1), "out_dim": n3, "entries": _sort_sf_entries(f3_2)},
    ]
    mat3 = _sf_factors_to_dense(ref3)
    base3 = [_dense_to_sf_factor(mat3)]
    c3 = _make_sf_case_wrapped(
        "ML233", "ML233-3", "EXPERT", "Frontier", mat3, base3, ref3, 6,
        f"20x20 Mamba-2 SSD chunkwise causal rank-2 semiseparable transition matrix (dense {len(base3[0]['entries'])} -> 2-stage chunkwise SSD {sum(len(f['entries']) for f in ref3)} nnz; 3-stage state-scan headroom open).",
    )

    return _sf_race_envelope(
        race_id="ML233",
        title="HiPPO-LegS, S4 DPLR and Mamba-2 SSD structured transition factorizations",
        summary="Factor exact integer HiPPO-LegS (16x16), S4 banded-plus-low-rank DPLR (16x16), and Mamba-2 SSD causal semiseparable (20x20) state-space operators into minimum-nonzero rectangular sparse chains.",
        executable_scope_note=(
            "Exact integer rectangular-intermediate sparse factorizations (F_L ... F_1 = M) for HiPPO-LegS 16x16 "
            "(136->92 nnz), S4 tridiagonal+rank-2 DPLR 16x16 (227->126 nnz), and Mamba-2 SSD causal rank-2 "
            "semiseparable 20x20 (198->170 nnz)."
        ),
        source_benchmark="HiPPO-LegS / S4 DPLR / Mamba-2 State-Space Duality (Gu et al.; Dao & Gu 2024)",
        cases=[c1, c2, c3],
    )


def _sf_race_envelope(
    *,
    race_id: str,
    title: str,
    summary: str,
    executable_scope_note: str,
    source_benchmark: str,
    cases: list[dict[str, Any]],
) -> dict[str, Any]:
    return {
        "race_id": race_id,
        "title": title,
        "domain_key": "structured_factor",
        "family_label": "Structured Sparse Matrix Factorizations",
        "impact_area": "structured_sequence_mixers",
        "checker_family": "StructuredFactorCircuit",
        "lean_module": "RaceToZero.Families.StructuredFactorCircuit",
        "lean_theorem": "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound",
        "alg_block": "structured_factor",
        "alg_submode": "exact_sparse_chain",
        "work_unit": "Exact total sparse factor nonzeros (nnz)",
        "contract_classification": "mathematical_subproblem",
        "summary": summary,
        "executable_scope_note": executable_scope_note,
        "scope_disclaimer": "Exact integer sparse matrix factorization nonzero count only; excludes floating-point discretization error and GPU memory bandwidth.",
        "source_benchmark": source_benchmark,
        "unproved_obligations": [
            "Floating-point SSM discretization numerics and GPU kernel memory bandwidth are outside this exact sparse-factorization contract."
        ],
        "cases": cases,
    }


# ===========================================================================
# GROUP 3: HadamardOrthogonalCircuit (ML234, ML235)
# ===========================================================================

def _eval_had_cost(dim: int, scale_denom: int, vectors: list[list[int]], stages: list[dict[str, Any]]) -> int:
    s_prod = 1
    for st in stages:
        s_prod *= int(st["block"])
    worst = 0
    for x in vectors:
        cur = list(x)
        for st in stages:
            k = int(st["block"])
            perm = st["perm"]
            signs = st["signs"]
            permed = [cur[i] for i in perm]
            had: list[int] = []
            for bi in range(dim // k):
                had.extend(s3._apply_sylvester_py(permed[bi * k : (bi + 1) * k]))
            cur = [s * v for s, v in zip(signs, had)]
        denom = s_prod * sum(v * v for v in x)
        max_sq = max(v * v for v in cur)
        vc = (dim * max_sq * scale_denom + denom - 1) // denom
        if vc > worst:
            worst = vc
    return worst


def _gen_antisat_had_vectors(dim: int, count: int, seed: int, profile: str) -> list[list[int]]:
    rng = random.Random(seed)
    vecs: list[list[int]] = []
    for idx in range(count):
        v = [rng.choice([-2, -1, 0, 1, 2]) for _ in range(dim)]
        if profile == "spinquant_multi":
            # Three adversarial multi-scale outlier spikes + block-aligned constructive harmonics
            p0 = (idx * 5) % dim
            p1 = (p0 + dim // 3) % dim
            p2 = (p0 + (2 * dim) // 3) % dim
            v[p0] = 42 if idx % 2 == 0 else -42
            v[p1] = 28 if (idx // 2) % 2 == 0 else -28
            v[p2] = 22
            blk = ((idx * 8) % dim) & ~7
            for off in range(min(8, dim)):
                v[(blk + off) % dim] += (1 if (off % 2 == 0) else -1) * 9
        elif profile == "mxfp4_asymmetric":
            # Asymmetric heavy-tailed SwiGLU spikes: huge positive cluster + narrow negative counter-spike
            grp = ((idx * 4) % dim) & ~3
            for off in range(4):
                v[(grp + off) % dim] = 24 + 4 * off
            v[(grp + dim // 2) % dim] = -38
            v[(grp + dim // 2 + 1) % dim] = -26
            v[(grp + dim // 4) % dim] = 19
        vecs.append(v)
    return vecs


def _opt_had_circuit(
    dim: int,
    allowed_blocks: list[int],
    max_depth: int,
    scale_denom: int,
    vectors: list[list[int]],
    seed: int,
    steps: int = 500,
) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    max_blk = max(allowed_blocks)
    best_stages: list[dict[str, Any]] | None = None
    best_cost = 10**18
    for trial in range(24):
        stages: list[dict[str, Any]] = []
        for s in range(max_depth):
            k = max_blk if (s == max_depth - 1 or trial % 2 == 0) else allowed_blocks[min(len(allowed_blocks) - 1, 1)]
            groups = dim // k
            if s == 0 and trial == 0:
                perm = [(i % groups) * k + (i // groups) for i in range(dim)]
            else:
                perm = list(range(dim))
                rng.shuffle(perm)
            signs = [rng.choice([1, -1]) for _ in range(dim)]
            stages.append({"block": k, "perm": perm, "signs": signs})
        c = _eval_had_cost(dim, scale_denom, vectors, stages)
        if c < best_cost:
            best_cost = c
            best_stages = stages
    assert best_stages is not None

    for it in range(steps):
        cand = [{"block": st["block"], "perm": list(st["perm"]), "signs": list(st["signs"])} for st in best_stages]
        si = it % max_depth
        mv = rng.randrange(3)
        if mv == 0:
            for _ in range(rng.choice([1, 2])):
                pi = rng.randrange(dim)
                cand[si]["signs"][pi] *= -1
        elif mv == 1:
            a, b = rng.sample(range(dim), 2)
            cand[si]["perm"][a], cand[si]["perm"][b] = cand[si]["perm"][b], cand[si]["perm"][a]
        else:
            pi = rng.randrange(dim)
            cand[si]["signs"][pi] *= -1
            a, b = rng.sample(range(dim), 2)
            cand[si]["perm"][a], cand[si]["perm"][b] = cand[si]["perm"][b], cand[si]["perm"][a]
        c = _eval_had_cost(dim, scale_denom, vectors, cand)
        if c < best_cost:
            best_cost = c
            best_stages = cand
    return best_stages


def _render_had_sbean(race_id: str, case_id: str, parent: str, mod_name: str, dim: int, stages: list[dict[str, Any]]) -> str:
    decl = s3.AlgHadamardOrthogonalDecl(
        name="main",
        dim=dim,
        stages=tuple(
            s3.AlgHadamardStage(
                block_size=int(st["block"]),
                perm=tuple(int(x) for x in st["perm"]),
                signs=tuple(int(x) for x in st["signs"]),
                line=1,
                col=1,
            )
            for st in stages
        ),
        line=1,
        col=1,
    )
    body = "\n".join(s3.format_stream3_decl(decl))
    hdr = "\n".join(_fmt_hdr(race_id, case_id, parent))
    return f"{hdr}\nalg {mod_name} {{\n{body}\n}}\n"


def _build_had_race(
    *,
    race_id: str,
    title: str,
    summary: str,
    executable_scope_note: str,
    source_benchmark: str,
    configs: list[tuple[str, str, str, int, list[int], int, int, int, int, str]],
) -> dict[str, Any]:
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, dim, blocks, max_d, s_den, n_vecs, seed, profile in configs:
        vecs = _gen_antisat_had_vectors(dim, n_vecs, seed, profile)
        base_stages = [{"block": blocks[0], "perm": list(range(dim)), "signs": [1] * dim}]
        ref_stages = _opt_had_circuit(dim, blocks, max_d, s_den, vecs, seed + 500, steps=450)
        bc = _eval_had_cost(dim, s_den, vecs, base_stages)
        rc = _eval_had_cost(dim, s_den, vecs, ref_stages)
        assert rc < bc, f"{cid}: ref {rc} >= base {bc}"
        # Negative fixture: non-bijective permutation (duplicate index 0) -> rejected by Lean
        bad_stages = [{"block": st["block"], "perm": list(st["perm"]), "signs": list(st["signs"])} for st in ref_stages]
        bad_stages[0]["perm"][1] = bad_stages[0]["perm"][0]

        spec_data = {
            "dim": dim,
            "allowed_blocks": blocks,
            "max_depth": max_d,
            "scale_denom": s_den,
            "vectors": vecs,
        }
        cnum = cid.split("-")[-1]
        base_sb = _render_had_sbean(race_id, cid, "none", f"{race_id.lower()}_{cnum}_base", dim, base_stages)
        ref_sb = _render_had_sbean(race_id, cid, "baseline", f"{race_id.lower()}_{cnum}_ref", dim, ref_stages)
        inv_sb = _render_had_sbean(race_id, cid, "baseline", f"{race_id.lower()}_{cnum}_bad", dim, bad_stages)

        for lbl, sb, exp_ok in (("base", base_sb, True), ("ref", ref_sb, True), ("bad", inv_sb, False)):
            mod = sbean.parse_sbean_alg(sb)
            plan = s3.lower_open_race_stream3("hadamard_orthogonal", mod, cid, race_id, ValueError)
            assert plan is not None
            res = s3.build_stream3_lean_snippet(
                "HadamardOrthogonalCircuit", "hadamard_orthogonal", "signed_block_hadamard", race_id, cid, spec_data, plan, ValueError
            )
            assert res is not None and res[0] == exp_ok, f"{cid} {lbl} check mismatch: {res[:3]}"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": bc,
            "reference_cost": rc,
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"dim={dim}, allowed_blocks={blocks}, max_depth={max_d}, {n_vecs} adversarial {profile} vectors. "
                f"Single-stage unsigned baseline={bc}; local-search depth-{max_d} reference={rc}. Open for stronger discrete orthogonal search."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
            "invalid_sbean": inv_sb,
            "invalid_reason": "Duplicate index in stage-0 permutation violates exact orthogonality bijection; must be rejected by Lean.",
        })

    return {
        "race_id": race_id,
        "title": title,
        "domain_key": "hadamard_orthogonal",
        "family_label": "Orthogonal Hadamard Rotation Circuits",
        "impact_area": "low_precision_pretraining_numerics",
        "checker_family": "HadamardOrthogonalCircuit",
        "lean_module": "RaceToZero.Families.HadamardOrthogonalCircuit",
        "lean_theorem": "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound",
        "alg_block": "hadamard_orthogonal",
        "alg_submode": "signed_block_hadamard",
        "work_unit": "Exact worst-case squared outlier incoherence (x1000 ceiling)",
        "contract_classification": "mathematical_subproblem",
        "summary": summary,
        "executable_scope_note": executable_scope_note,
        "scope_disclaimer": "Exact integer orthogonal rotation norm preservation and worst-case squared incoherence ceiling only; excludes FP4 rounding noise and GPU warp-shuffle latency.",
        "source_benchmark": source_benchmark,
        "unproved_obligations": [
            "Floating-point FP4 quantization noise and GPU warp-shuffle latency are outside this exact orthogonal incoherence contract."
        ],
        "cases": cases_wrapped,
    }


def _build_ml234() -> dict[str, Any]:
    return _build_had_race(
        race_id="ML234",
        title="Large-scale n=32/48/64 SpinQuant and QuaRot multi-outlier rotation circuits",
        summary="Synthesize depth-3 signed permutation + block-Hadamard orthogonal circuits (up to H32) minimizing worst-case squared incoherence across adversarial multi-spike activation ensembles.",
        executable_scope_note=(
            "Exact integer orthogonal rotation coherence minimization over large dimensions (n=32, 48, 64; allowed_blocks "
            "up to 32; depth 3) on multi-scale 3-outlier + harmonic ensembles; distinct from ML210-ML212."
        ),
        source_benchmark="SpinQuant / QuaRot High-Dimensional Learned Orthogonal Rotations (2024-2026)",
        configs=[
            ("ML234-1", "INTERMEDIATE", "Tier 3", 32, [4, 8, 16], 3, 1000, 12, 2341, "spinquant_multi"),
            ("ML234-2", "ADVANCED", "Tier 4", 48, [4, 8, 16], 3, 1000, 10, 2342, "spinquant_multi"),
            ("ML234-3", "EXPERT", "Frontier", 64, [4, 8, 16, 32], 3, 1000, 8, 2343, "spinquant_multi"),
        ],
    )


def _build_ml235() -> dict[str, Any]:
    return _build_had_race(
        race_id="ML235",
        title="Block-coupled MXFP4 asymmetric outlier smoothing circuits (H4/H8 ceiling)",
        summary="Minimize worst-case squared activation incoherence across asymmetric heavy-tailed SwiGLU outlier profiles on n=32/48/64 under strict hardware H4/H8 butterfly block ceilings.",
        executable_scope_note=(
            "Exact integer orthogonal smoothing under strict small-block hardware constraint (allowed_blocks=[4,8] only, "
            "depth 3) on n=32, 48, 64 asymmetric positive/negative SwiGLU outlier ensembles; forces cross-block scattering permutations."
        ),
        source_benchmark="MXFP4 / FP4 Hardware-Bounded Block-Hadamard Activation Smoothing (2025-2026)",
        configs=[
            ("ML235-1", "INTERMEDIATE", "Tier 3", 32, [4, 8], 3, 1000, 10, 2351, "mxfp4_asymmetric"),
            ("ML235-2", "ADVANCED", "Tier 4", 48, [4, 8], 3, 1000, 10, 2352, "mxfp4_asymmetric"),
            ("ML235-3", "EXPERT", "Frontier", 64, [4, 8], 3, 1000, 8, 2353, "mxfp4_asymmetric"),
        ],
    )


# ===========================================================================
# GROUP 4: FusionRematDAG (ML236, ML237)
# ===========================================================================

def _render_fusion_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    capacity: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    lines = _fmt_hdr(race_id, case_id, parent)
    lines.append("alg main {")
    ar = "true" if allow_recompute else "false"
    lines.append(f"  fusion_remat_dag plan(capacity: {capacity}, allow_recompute: {ar}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_hybrid_attn_mamba_dag(n_tiles: int) -> list[FusionNodeSpec]:
    """Transformer Attention + Mamba-2 SSM hybrid fwd+bwd DAG: 4 + 11*T nodes (48, 59, 70 for T=4,5,6)."""
    nodes: list[FusionNodeSpec] = []

    def add(deps: list[int], size: int, remat: int, *, is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(FusionNodeSpec(nid, tuple(sorted(set(deps))), size, remat, is_in, is_out))
        return nid

    w_qkv = add([], 3, 0, is_in=True)
    w_ssm_a = add([], 2, 0, is_in=True)
    w_ssm_bc = add([], 3, 0, is_in=True)
    s_init = add([], 3, 0, is_in=True)
    xs = [add([], 3, 0, is_in=True) for _ in range(n_tiles)]
    dos = [add([], 3, 0, is_in=True) for _ in range(n_tiles)]

    norms: list[int] = []
    qks: list[int] = []
    states: list[int] = []
    ssms: list[int] = []
    attns: list[int] = []
    prev_s = s_init
    for i in range(n_tiles):
        nm = add([xs[i]], 3, 2)
        qk = add([nm, w_qkv], 3, 4)
        at = add([qk, nm], 3, 5)
        st = add([prev_s, nm, w_ssm_a], 3, 5)
        sm = add([st, nm, w_ssm_bc], 3, 4)
        _y = add([at, sm], 3, 3, is_out=True)
        norms.append(nm)
        qks.append(qk)
        attns.append(at)
        states.append(st)
        ssms.append(sm)
        prev_s = st

    ds_next: int | None = None
    dw_acc: int | None = None
    for i in range(n_tiles - 1, -1, -1):
        ds = add([dos[i], states[i], w_ssm_a] + ([] if ds_next is None else [ds_next]), 3, 5)
        _dx = add([dos[i], ds, qks[i], norms[i]], 3, 4, is_out=True)
        dw = add([dos[i], ds, attns[i], ssms[i]] + ([] if dw_acc is None else [dw_acc]), 2, 4, is_out=(i == 0))
        ds_next = ds
        dw_acc = dw
    return nodes


def _make_moe_dual_expert_dag(n_chunks: int) -> list[FusionNodeSpec]:
    """MoE router + dual-expert SwiGLU fwd+bwd DAG: 4 + 12*T - T? Let's make exact 4 + 12*T?
    With 4 shared weights (w_router, w_e1, w_e2, w_down) + 2T inputs (x_i, do_i) + 6T fwd + 4T bwd = 4 + 12*T -> 52, 64, 76;
    use 3 shared weights (w_router, w_e1, w_e2) + 1 global lb_loss + 11T -> wait:
    use 4 shared weights + 11T + 4? Let's get exact 52, 63, 74 = 8 + 11*T?
    Cleanly: 3 shared weights + 2T inputs + 6T fwd + 3T bwd + 1 global router_lb = 4 + 11*T -> wait:
    Let's do 4 shared weights (w_router, w_e1, w_e2, w_down) + 2T inputs + 5T fwd + 4T bwd + 4? No:
    4 + 11*T = 48, 59, 70; if we add 4 extra global nodes (2 aux balance fwd + 2 aux balance bwd) -> 52, 63, 74!
    Even cleaner: 3 shared weights (w_router, w_exp1, w_exp2) + 2T inputs (x_i, do_i) + 6T fwd + 3T bwd + 4 global aux?
    Wait: 4 shared weights (w_router, w_exp1, w_exp2, w_down) + 2T (x_i, do_i) + 6T fwd + 3T bwd + 4?
    Simplest & cleanest: 3 shared weights (w_router, w_exp1, w_exp2) + 1 aux_target input + 2T (x_i, do_i) + 6T fwd + 3T bwd + 1 lb_fwd + 1 lb_bwd = 6 + 11*T -> 50, 61, 72!
    Let's verify: T=4 -> 50, T=5 -> 61, T=6 -> 72 (all strictly in 48..75 and distinct from ML236's 48/59/70 and ML051-v2's 51/63/75!)."""
    nodes: list[FusionNodeSpec] = []

    def add(deps: list[int], size: int, remat: int, *, is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(FusionNodeSpec(nid, tuple(sorted(set(deps))), size, remat, is_in, is_out))
        return nid

    w_router = add([], 2, 0, is_in=True)
    w_exp1 = add([], 3, 0, is_in=True)
    w_exp2 = add([], 3, 0, is_in=True)
    lb_target = add([], 1, 0, is_in=True)
    xs = [add([], 3, 0, is_in=True) for _ in range(n_chunks)]
    dos = [add([], 3, 0, is_in=True) for _ in range(n_chunks)]

    gates: list[int] = []
    e1gs: list[int] = []
    e2gs: list[int] = []
    e1os: list[int] = []
    e2os: list[int] = []
    for i in range(n_chunks):
        gt = add([xs[i], w_router], 2, 2)
        e1g = add([xs[i], w_exp1], 3, 4)
        e1o = add([e1g, xs[i]], 3, 5)
        e2g = add([xs[i], w_exp2], 3, 4)
        e2o = add([e2g, xs[i]], 3, 5)
        _y = add([gt, e1o, e2o], 3, 3, is_out=True)
        gates.append(gt)
        e1gs.append(e1g)
        e2gs.append(e2g)
        e1os.append(e1o)
        e2os.append(e2o)

    # Global MoE auxiliary load-balancing loss & gradient
    lb_loss = add(gates + [lb_target], 2, 3, is_out=True)
    d_lb = add([lb_loss, w_router], 2, 3)

    dw1_acc: int | None = None
    dw2_acc: int | None = None
    for i in range(n_chunks - 1, -1, -1):
        _dx = add([dos[i], gates[i], e1gs[i], e2gs[i], d_lb], 3, 5, is_out=True)
        dw1 = add([dos[i], gates[i], e1os[i]] + ([] if dw1_acc is None else [dw1_acc]), 2, 4, is_out=(i == 0))
        dw2 = add([dos[i], gates[i], e2os[i]] + ([] if dw2_acc is None else [dw2_acc]), 2, 4, is_out=(i == 0))
        dw1_acc = dw1
        dw2_acc = dw2
    return nodes


def _build_fusion_race(
    *,
    race_id: str,
    title: str,
    summary: str,
    executable_scope_note: str,
    source_benchmark: str,
    dag_fn: Callable[[int], list[FusionNodeSpec]],
    configs: list[tuple[str, str, str, int, int, str]],
) -> dict[str, Any]:
    load_u, store_u = 2, 2
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nt, cap, desc in configs:
        nodes = dag_fn(nt)
        b_instrs, b_cost, _ = _schedule_naive_eager(nodes, cap, load_u, store_u)
        r_instrs, r_cost, r_stats = _pick_best_smart_schedule(nodes, cap, load_u, store_u)
        lb_io = sum(n.size for n in nodes if n.is_input) * load_u + sum(n.size for n in nodes if n.is_output) * store_u
        assert lb_io + 40 < r_cost < b_cost, f"{cid}: floor={lb_io} ref={r_cost} base={b_cost}"
        max_instrs = min(1024, max(len(b_instrs), len(r_instrs)) + 96)

        spec_data = {
            "verifier_family": "FusionRematDAG",
            "alg_block": "fusion_remat_dag",
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_unit_cost": load_u,
            "store_unit_cost": store_u,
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
        bad_instrs = list(r_instrs)
        for idx in range(len(bad_instrs) - 1, -1, -1):
            if bad_instrs[idx][0] == "store":
                bad_instrs.pop(idx)
                break
        fcase = FusionRematDAGCase(
            race_id=race_id,
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_unit_cost=load_u,
            store_unit_cost=store_u,
            nodes=tuple(nodes),
        )
        ok_b, cb, _, _ = simulate_fusion_remat_dag(fcase, b_instrs)
        ok_r, cr, _, _ = simulate_fusion_remat_dag(fcase, r_instrs)
        ok_bad, _, _, _ = simulate_fusion_remat_dag(fcase, bad_instrs)
        assert ok_b and cb == b_cost and ok_r and cr == r_cost and not ok_bad

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(b_cost),
            "reference_cost": int(r_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} ({len(nodes)} nodes, cap={cap}, trivial IO floor={lb_io}). "
                f"Eager-spill baseline={b_cost}; Belady+remat reference={r_cost} "
                f"(gap_vs_floor={r_cost - lb_io}, remat_sum={r_stats['recompute_cost_sum']})."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_fusion_sbean(race_id, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_fusion_sbean(race_id, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_fusion_sbean(race_id, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Dropped final required output store(); incomplete output residency must be rejected by Lean.",
        })

    return {
        "race_id": race_id,
        "title": title,
        "domain_key": "training_megakernels",
        "family_label": "Transformer Training & AD",
        "impact_area": "cheaper_transformer_training",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": "default",
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "contract_classification": "scheduling_abstraction",
        "summary": summary,
        "executable_scope_note": executable_scope_note,
        "scope_disclaimer": "Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute scheduling abstraction only; does not prove floating-point autodiff or GPU kernel timing.",
        "source_benchmark": source_benchmark,
        "unproved_obligations": [
            "Floating-point autodiff numerics and GPU kernel latency are outside this discrete weighted-SRAM scheduling contract."
        ],
        "cases": cases_wrapped,
    }


def _build_ml236() -> dict[str, Any]:
    return _build_fusion_race(
        race_id="ML236",
        title="Tight-SRAM Transformer+Mamba-hybrid fwd+bwd rematerialization DAGs",
        summary="Schedule interleaved Transformer attention and recurrent Mamba-2 SSM forward/backward micro-tiles (48, 59, 70 nodes) under tight weighted SRAM caps.",
        executable_scope_note=(
            "Symbolic weighted-SRAM fusion and rematerialization scheduling across 4, 5, and 6 interleaved "
            "Transformer+Mamba-hybrid fwd+bwd tiles (48, 59, 70 nodes; tight SRAM caps 16, 17, 17) with forward "
            "SSM state carry and reverse state-gradient carry chains."
        ),
        source_benchmark="Jamba / Nemotron-H Hybrid Attention-SSM Activation Checkpointing (2025-2026)",
        dag_fn=_make_hybrid_attn_mamba_dag,
        configs=[
            ("ML236-1", "INTERMEDIATE", "Tier 3", 4, 16, "4-tile Transformer+Mamba hybrid fwd+bwd"),
            ("ML236-2", "ADVANCED", "Tier 4", 5, 17, "5-tile Transformer+Mamba hybrid fwd+bwd"),
            ("ML236-3", "EXPERT", "Frontier", 6, 17, "6-tile Transformer+Mamba hybrid fwd+bwd"),
        ],
    )


def _build_ml237() -> dict[str, Any]:
    return _build_fusion_race(
        race_id="ML237",
        title="Tight-SRAM MoE router and dual-expert SwiGLU checkpointing DAGs",
        summary="Schedule MoE top-2 router, dual-expert SwiGLU forward/backward chunks, and global load-balance loss (50, 61, 72 nodes) under tight weighted SRAM caps.",
        executable_scope_note=(
            "Symbolic weighted-SRAM scheduling for MoE router + dual-expert SwiGLU fwd+bwd chunks with global "
            "auxiliary load-balance barrier and dual expert weight-gradient accumulators across 4, 5, and 6 chunks "
            "(50, 61, 72 nodes; tight SRAM caps 16, 17, 18)."
        ),
        source_benchmark="DeepSeek-V3 / Mixtral MoE Dual-Expert SwiGLU Checkpointing & Fusion (2025-2026)",
        dag_fn=_make_moe_dual_expert_dag,
        configs=[
            ("ML237-1", "INTERMEDIATE", "Tier 3", 4, 16, "4-chunk MoE router + dual-expert SwiGLU fwd+bwd"),
            ("ML237-2", "ADVANCED", "Tier 4", 5, 17, "5-chunk MoE router + dual-expert SwiGLU fwd+bwd"),
            ("ML237-3", "EXPERT", "Frontier", 6, 18, "6-chunk MoE router + dual-expert SwiGLU fwd+bwd"),
        ],
    )


# ===========================================================================
# GROUP 5: ArithmeticCircuit / linear (ML238)
# ===========================================================================

def _render_linear_dag_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, int, int]],
    outs: list[int],
) -> str:
    def ref(idx: int) -> str:
        return f"in[{idx}]" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{")
    for i, (k, a, b) in enumerate(ops):
        lines.append(f"    node t{i} = {k}({ref(a)}, {ref(b)});")
    lines.append(f"    out [{', '.join(ref(o) for o in outs)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _apply_at43_1d(ops: list[tuple[str, int, int]], n_in: int, v: list[int]) -> list[int]:
    """Factored Winograd F(4,3) 1D output inverse transform A^T_{4,3} (4x6): 12 add/sub ops!
    Rows:
      r0 = x0 + x1 + x2 + x3 + x4
      r1 = x1 - x2 + 2(x3 - x4)
      r2 = x1 + x2 + 4(x3 + x4)
      r3 = x1 - x2 + 8(x3 - x4) + x5
    """
    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return n_in + len(ops) - 1

    x0, x1, x2, x3, x4, x5 = v
    s12 = ao("add", x1, x2)
    d12 = ao("sub", x1, x2)
    s34 = ao("add", x3, x4)
    d34 = ao("sub", x3, x4)
    r0_a = ao("add", x0, s12)
    r0 = ao("add", r0_a, s34)
    d34_2 = ao("add", d34, d34)
    r1 = ao("add", d12, d34_2)
    s34_2 = ao("add", s34, s34)
    s34_4 = ao("add", s34_2, s34_2)
    r2 = ao("add", s12, s34_4)
    d34_4 = ao("add", d34_2, d34_2)
    d34_8 = ao("add", d34_4, d34_4)
    r3_a = ao("add", d12, d34_8)
    r3 = ao("add", r3_a, x5)
    return [r0, r1, r2, r3]


def _apply_at23_1d(ops: list[tuple[str, int, int]], n_in: int, v: list[int]) -> list[int]:
    """Winograd F(2,3) 1D output inverse transform A^T_{2,3} (2x4): 4 ops."""
    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return n_in + len(ops) - 1

    x0, x1, x2, x3 = v
    s12 = ao("add", x1, x2)
    d12 = ao("sub", x1, x2)
    r0 = ao("add", x0, s12)
    r1 = ao("sub", d12, x3)
    return [r0, r1]


def _apply_bt43_1d(ops: list[tuple[str, int, int]], n_in: int, v: list[int]) -> list[int]:
    """Factored Lavin & Gray F(4,3) 1D data transform B^T_6 (6x6): 21 ops."""
    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return n_in + len(ops) - 1

    def x2(r: int) -> int:
        return ao("add", r, r)

    def x4(r: int) -> int:
        t = x2(r)
        return ao("add", t, t)

    d0, d1, d2, d3, d4, d5 = v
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
    return [r0, r1, r2, r3, r4, r5]


def _apply_bt23_1d(ops: list[tuple[str, int, int]], n_in: int, v: list[int]) -> list[int]:
    """Winograd F(2,3) 1D data transform B^T_4 (4x4): 4 ops."""
    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return n_in + len(ops) - 1

    x0, x1, x2, x3 = v
    return [ao("sub", x0, x2), ao("add", x1, x2), ao("sub", x2, x1), ao("sub", x1, x3)]


def _apply_toom3_eval_1d(ops: list[tuple[str, int, int]], n_in: int, v: list[int]) -> list[int]:
    """Toom-Cook 3-way evaluation matrix E_5 (5x3) at {0, 1, -1, 2, inf}: 6 add/sub ops!
    Rows: [1,0,0], [1,1,1], [1,-1,1], [1,2,4], [0,0,1] ->
      p0 = a0 + a2
      e1 = p0 + a1
      e2 = p0 - a1
      t  = (e1 + a2)*2 - a0? Wait: 2*(p0+a1+a2)-a0 = 2a0+2a1+4a2-a0 = a0+2a1+4a2! 3 ops!
    """
    def ao(k: str, a: int, b: int) -> int:
        ops.append((k, a, b))
        return n_in + len(ops) - 1

    a0, a1, a2 = v
    p0 = ao("add", a0, a2)
    e1 = ao("add", p0, a1)
    e2 = ao("sub", p0, a1)
    t1 = ao("add", e1, a2)
    t2 = ao("add", t1, t1)
    e3 = ao("sub", t2, a0)
    return [a0, e1, e2, e3, a2]


def _build_ml238() -> dict[str, Any]:
    At_43 = [
        [1, 1, 1, 1, 1, 0],
        [0, 1, -1, 2, -2, 0],
        [0, 1, 1, 4, 4, 0],
        [0, 1, -1, 8, -8, 1],
    ]
    At_23 = [[1, 1, 1, 0], [0, 1, -1, -1]]
    Bt_43 = [
        [4, 0, -5, 0, 1, 0],
        [0, -4, -4, 1, 1, 0],
        [0, 4, -4, -1, 1, 0],
        [0, -2, -1, 2, 1, 0],
        [0, 2, -1, -2, 1, 0],
        [0, 4, 0, -5, 0, 1],
    ]
    Bt_23 = [[1, 0, -1, 0], [0, 1, 1, 0], [0, -1, 1, 0], [0, 1, 0, -1]]
    E_toom3 = [[1, 0, 0], [1, 1, 1], [1, -1, 1], [1, 2, 4], [0, 0, 1]]

    # Case 1: Winograd F(4x2, 3x3) 2D Output Inverse Transform A^T_{4,3} kron A^T_{2,3} (8 x 24)
    W1 = _kron(At_43, At_23)
    b1_ops, b1_out, b1_l1 = _compile_naf_cse_linear(W1, 24)
    r1_ops: list[tuple[str, int, int]] = []
    # Apply A^T_{2,3} along each of 6 groups of 4 inputs -> 6 * 4 = 24 ops, giving 6x2 intermediate
    mid1 = [_apply_at23_1d(r1_ops, 24, [g * 4 + c for c in range(4)]) for g in range(6)]
    # Apply A^T_{4,3} along each of 2 columns -> 2 * 15 = 30 ops -> total 54 ops!
    cols1 = [_apply_at43_1d(r1_ops, 24, [mid1[g][c] for g in range(6)]) for c in range(2)]
    r1_out = [cols1[c][r] for r in range(4) for c in range(2)]
    got1, r1_l1 = _eval_linear_dag(24, r1_ops, r1_out)
    assert got1 == W1

    # Case 2: 2D Toom-Cook 3-way Evaluation Transform E_5 kron E_5 (25 x 9)
    W2 = _kron(E_toom3, E_toom3)
    b2_ops, b2_out, b2_l1 = _compile_naf_cse_linear(W2, 9)
    r2_ops: list[tuple[str, int, int]] = []
    mid2 = [_apply_toom3_eval_1d(r2_ops, 9, [g * 3 + c for c in range(3)]) for g in range(3)]
    cols2 = [_apply_toom3_eval_1d(r2_ops, 9, [mid2[g][c] for g in range(3)]) for c in range(5)]
    r2_out = [cols2[c][r] for r in range(5) for c in range(5)]
    got2, r2_l1 = _eval_linear_dag(9, r2_ops, r2_out)
    assert got2 == W2

    # Case 3: Winograd F(4x2, 3x3) 2D Data Input Transform B^T_{4,3} kron B^T_{2,3} (24 x 24)
    W3 = _kron(Bt_43, Bt_23)
    b3_ops, b3_out, b3_l1 = _compile_row_naive_linear(W3, 24)
    r3_ops, r3_out, r3_l1 = _compile_naf_cse_linear(W3, 24)
    got3, r3_l1 = _eval_linear_dag(24, r3_ops, r3_out)
    assert got3 == W3

    raw_cases = [
        ("ML238-1", "INTERMEDIATE", "Tier 3", 24, W1, b1_ops, b1_out, b1_l1, r1_ops, r1_out, r1_l1,
         f"2D Winograd F(4x2,3x3) output inverse A^T_4 kron A^T_2 (8x24): flat NAF+CSE baseline {len(b1_ops)} ops -> separable factored reference {len(r1_ops)} ops."),
        ("ML238-2", "ADVANCED", "Tier 4", 9, W2, b2_ops, b2_out, b2_l1, r2_ops, r2_out, r2_l1,
         f"2D Toom-Cook 3-way evaluation E_5 kron E_5 (25x9): flat NAF+CSE baseline {len(b2_ops)} ops -> separable Bodrato-factored reference {len(r2_ops)} ops."),
        ("ML238-3", "EXPERT", "Frontier", 24, W3, b3_ops, b3_out, b3_l1, r3_ops, r3_out, r3_l1,
         f"2D Winograd F(4x2,3x3) data input B^T_4 kron B^T_2 (24x24): per-row doubling baseline {len(b3_ops)} ops -> global NAF+CSE reference {len(r3_ops)} ops (beating separable 108)."),
    ]

    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_in, W, b_ops, b_out, b_l1, r_ops, r_out, r_l1, desc in raw_cases:
        assert len(r_ops) < len(b_ops), f"{cid}: ref {len(r_ops)} >= base {len(b_ops)}"
        max_ops = len(b_ops) + 32
        max_l1 = max(b_l1, r_l1) + 16
        spec_data = {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "max_l1": max_l1,
            "matrix_W": W,
        }
        # Negative fixture: swap first two outputs so exact matrix check fails
        bad_out = list(r_out)
        bad_out[0], bad_out[1] = bad_out[1], bad_out[0]
        got_bad, _ = _eval_linear_dag(n_in, r_ops, bad_out)
        assert got_bad != W

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": len(b_ops),
            "reference_cost": len(r_ops),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": f"{desc} Open for non-separable 2D addition-chain discovery.",
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_linear_dag_sbean("ML238", cid, "none", n_in, len(W), b_ops, b_out),
            "reference_sbean": _render_linear_dag_sbean("ML238", cid, "baseline", n_in, len(W), r_ops, r_out),
            "invalid_sbean": _render_linear_dag_sbean("ML238", cid, "baseline", n_in, len(W), r_ops, bad_out),
            "invalid_reason": "Swapped first two output wire bindings violates exact linear transform matrix W; must be rejected by Lean.",
        })

    return {
        "race_id": "ML238",
        "title": "High-width 2D Winograd F(4x2,3x3) and 2D Toom-Cook linear transform DAGs",
        "domain_key": "matrix_mult_linalg",
        "family_label": "Matrix Multiplication & Linear Algebra",
        "impact_area": "faster_convolution_transforms",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "work_unit": "Pure add/sub operations",
        "contract_classification": "mathematical_subproblem",
        "summary": "Synthesize minimal pure add/sub straight-line linear DAGs for high-width 2D Winograd F(4x2,3x3) output/input transforms (8x24, 24x24) and 2D Toom-Cook 3-way evaluation (25x9).",
        "executable_scope_note": (
            "Exact straight-line integer add/sub linear DAG synthesis over Z for high-width 2D transforms strictly "
            "beyond ML117: Winograd F(4x2,3x3) output A^T_4 kron A^T_2 (8x24), 2D Toom-3 evaluation E_5 kron E_5 "
            "(25x9), and Winograd F(4x2,3x3) data B^T_4 kron B^T_2 (24x24). Constant scalings charged explicitly."
        ),
        "scope_disclaimer": "Exact integer add/sub op count only; excludes elementwise Hadamard multiplications, rational denominators, floating-point rounding, and GPU register pressure.",
        "source_benchmark": "2D Winograd F(4x2,3x3) & 2D Toom-Cook Linear Transform Circuits (Lavin & Gray; Bodrato)",
        "unproved_obligations": [
            "Downstream elementwise products, rational rescaling denominators, floating-point rounding, and GPU register pressure are outside this exact linear-DAG contract."
        ],
        "cases": cases_wrapped,
    }


# ===========================================================================
# GROUP 6: ComparatorNetwork / topk with TopKCert (ML239)
# ===========================================================================

def _odd_even_merge_desc(wires: list[int]) -> list[tuple[int, int]]:
    """Batcher odd-even merge on two sorted descending halves of `wires` (general length)."""
    n = len(wires)
    if n <= 1:
        return []
    if n == 2:
        return [(wires[0], wires[1])]
    evens = wires[0::2]
    odds = wires[1::2]
    res = _odd_even_merge_desc(evens) + _odd_even_merge_desc(odds)
    for i in range(1, n - 1, 2):
        res.append((wires[i], wires[i + 1]))
    return res


def _build_pruned_merger(k1: int, k2: int, k: int) -> list[tuple[int, int]]:
    """Construct a verified top-k merger for two sorted halves of sizes (k1, k2)
    by padding to power-of-2 Batcher odd-even merge, restricting to real wires,
    and greedily pruning redundant comparators while preserving exact 0-1 correctness."""
    n = k1 + k2
    m = 1
    while m < max(k1, k2):
        m *= 2
    # Embed left half at 0..k1-1 (padded with -inf at k1..m-1)
    # and right half at m..m+k2-1 (padded with -inf at m+k2..2m-1)
    raw = _odd_even_merge_desc(list(range(2 * m)))
    # Remap real wires: 0..k1-1 -> 0..k1-1; m..m+k2-1 -> k1..k1+k2-1
    # Note: in descending order, a comparison with a trailing -inf (-inf is always <= any real item) is a no-op if the real wire is on the left!
    # Wait: if left is real and right is -inf, descending compare-exchange does nothing!
    # What if left is -inf (pos in k1..m-1) and right is real (pos in m..m+k2-1)? Then real moves to left!
    # Even simpler: use pairwise bitonic-merge / insertion-merge on k1+k2 directly, then prune!
    # Start from a clean verified k-pass extraction or Batcher network on padded & compacted indices:
    # Let's build a clean descending Batcher-style merge network on exact (k1, k2) -> k:
    # Start with standard merge: compare (i, k1 + j) in descending-diagonal order (guaranteed correct for all k1, k2!),
    # OR even better: bitonic reverse-and-cleanse!
    # Bitonic merge on (k1, k2): since left is sorted DESC and right is sorted DESC:
    # Reverse right conceptually: wire r_rev[j] = k1 + (k2 - 1 - j).
    # Actually, compare-exchange pairs across the two sorted lists:
    # For d = next_pow2(n)//2 down to 1: compare (i, i+d) ... Wait: standard Batcher odd-even merge
    # works on arbitrary (k1, k2) if we place the k1 real left wires at 0..k1-1, the k2 real right wires at k1..k1+k2-1,
    # Wait: let's just start from full odd-even-sort on k1+k2? No, simpler: start from verified odd-even transposition
    # or bitonic/min-compare merge, then prune! Let's build an exact minimal-ish starting merger using
    # Batcher odd-even merge on (m, m) by placing dummy +inf? No: dummy -inf at END of each half,
    # and simulate wire permutation? Even simpler: for k1, k2 <= 6, start from a fast verified merge:
    # For each element in right half j = 0..k2-1, bubble it left into the sorted prefix 0..min(k, k1+j)-1!
    # Wait: that's O(k*k2) = at most 36 wires, and even better, start from Batcher merge on next_pow2(k1+k2)
    # where left=[0..k1-1] and right=[k1..k1+k2-1]: wait, any general sorting network on k1+k2 wires is a valid merger!
    # And starting from a green/Batcher sorting network on (k1+k2) wires (only 19-25 wires for n=8..12) and
    # greedily pruning EVERY wire not needed for `check_merge_topk_01(k1, k2, k, ...)` yields a TINY exact merger!
    def _batcher_sort_wires(idxs: list[int]) -> list[tuple[int, int]]:
        ln = len(idxs)
        if ln <= 1:
            return []
        if ln == 2:
            return [(idxs[0], idxs[1])]
        mid = ln // 2
        left = idxs[:mid]
        right = idxs[mid:]
        # Use bitonic/odd-even sort on power-of-2 padded indices? Even simpler:
        # Knuth pairwise / Bose-Nelson merge for arbitrary (a, b)!
        return _batcher_sort_wires(left) + _batcher_sort_wires(right) + _bose_nelson_merge(left, right)

    def _bose_nelson_merge(a: list[int], b: list[int]) -> list[tuple[int, int]]:
        if not a or not b:
            return []
        if len(a) == 1 and len(b) == 1:
            return [(a[0], b[0])]
        if len(a) == 1 and len(b) == 2:
            return [(a[0], b[1]), (a[0], b[0])]
        if len(a) == 2 and len(b) == 1:
            return [(a[0], b[0]), (a[1], b[0])]
        a_odd, a_even = a[0::2], a[1::2]
        b_odd, b_even = b[0::2], b[1::2]
        res = _bose_nelson_merge(a_odd, b_odd) + _bose_nelson_merge(a_even, b_even)
        merged = []
        # Interleave: a0, a1, ..., b0, b1, ... wait: Bose-Nelson merges odd-odd and even-even then pairs adjacent
        # In standard Bose-Nelson for arbitrary lengths:
        if len(a) % 2 == 0:
            # positions after odd/even split: a_odd[0], a_even[0], ..., a_odd[p-1], a_even[p-1], b_odd[0], ...
            seq = a + b
            for i in range(1, len(seq) - 1, 2):
                res.append((seq[i], seq[i + 1]))
        else:
            seq = a + b
            # Wait: let's guarantee 100% correctness using exact insertion-merge fallback if needed!
            for i in range(1, len(seq) - 1):
                res.append((seq[i], seq[i + 1]))
        return res

    # Build Bose-Nelson merge for (k1, k2); if odd-length corner fails, fall back to clean insertion merge
    cand = _bose_nelson_merge(list(range(k1)), list(range(k1, k1 + k2)))
    cand = [(min(u, v), max(u, v)) for u, v in cand]
    if not check_merge_topk_01(k1, k2, k, cand):
        # Guaranteed correct starting merger: bubble each right element up through 0..k1+j-1
        cand = []
        for j in range(k2):
            pos = k1 + j
            for i in range(min(pos, k) - 1, -1, -1):
                pass
            # Simply do adjacent bubble pass from pos down to 0
            for i in range(pos - 1, -1, -1):
                cand.append((i, i + 1))
        assert check_merge_topk_01(k1, k2, k, cand)

    # Multi-pass greedy pruning from back to front (preserves exact 0-1 sorted-pair merge correctness!)
    pruned = list(cand)
    changed = True
    while changed:
        changed = False
        for idx in range(len(pruned) - 1, -1, -1):
            trial = pruned[:idx] + pruned[idx + 1 :]
            if check_merge_topk_01(k1, k2, k, trial):
                pruned = trial
                changed = True
    assert check_merge_topk_01(k1, k2, k, pruned)
    return pruned


def _flatten_cert_tree(nodes: list[dict[str, Any]]) -> list[tuple[int, int]]:
    widths: dict[str, int] = {}
    out_ks: dict[str, int] = {}
    flats: dict[str, list[tuple[int, int]]] = {}
    for nd in nodes:
        nm = nd["name"]
        knd = nd["kind"]
        if knd == "leaf":
            widths[nm] = nd["width"]
            out_ks[nm] = min(nd["top_k"], nd["width"])
            flats[nm] = list(nd["wires"])
        elif knd == "extract_max":
            widths[nm] = nd["width"]
            out_ks[nm] = min(nd["top_k"], nd["width"])
            flats[nm] = extract_max_net(nd["width"], nd["top_k"])
        elif knd == "merge":
            l, r = nd["left"], nd["right"]
            n1, n2 = widths[l], widths[r]
            k1, k2 = out_ks[l], out_ks[r]
            lmap = list(range(n1))
            rmap = list(range(n1, n1 + n2))
            smap = list(range(k1)) + list(range(n1, n1 + k2))
            flats[nm] = (
                [(lmap[a], lmap[b]) for a, b in flats[l]]
                + [(rmap[a], rmap[b]) for a, b in flats[r]]
                + [(smap[a], smap[b]) for a, b in nd["merge_wires"]]
            )
            widths[nm] = n1 + n2
            out_ks[nm] = min(nd["top_k"], n1 + n2)
        else:
            raise ValueError(f"Unknown cert node kind {knd!r}")
    return flats[nodes[-1]["name"]]


def _render_topk_cert_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    alg_name: str,
    width: int,
    top_k: int,
    wires: Sequence[tuple[int, int]],
    cert_nodes: list[dict[str, Any]],
) -> str:
    def _fmt_cmps(ws: Sequence[tuple[int, int]], indent: str) -> list[str]:
        out: list[str] = []
        for i in range(0, len(ws), 8):
            out.append(indent + " ".join(f"cmp({a}, {b});" for a, b in ws[i : i + 8]))
        return out

    lines = _fmt_hdr(race_id, case_id, parent)
    lines.append(f"alg {alg_name} {{")
    lines.append(f"  network topk_net(width: {width}, top_k: {top_k}) {{")
    lines.extend(_fmt_cmps(wires, "    "))
    lines.append("  }")
    lines.append("  cert topk_cert {")
    for nd in cert_nodes:
        knd = nd["kind"]
        nm = nd["name"]
        if knd == "extract_max":
            lines.append(f"    extract_max {nm}(width: {nd['width']}, top_k: {nd['top_k']});")
        elif knd == "leaf":
            wstr = " ".join(f"cmp({a}, {b});" for a, b in nd["wires"])
            lines.append(f"    leaf {nm}(width: {nd['width']}, top_k: {nd['top_k']}) {{ {wstr} }};")
        elif knd == "merge":
            wstr = " ".join(f"cmp({a}, {b});" for a, b in nd["merge_wires"])
            lines.append(f"    merge {nm}(left: {nd['left']}, right: {nd['right']}, top_k: {nd['top_k']}) {{ {wstr} }};")
    lines.append(f"    root {cert_nodes[-1]['name']};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml239() -> dict[str, Any]:
    # Optimal small sorting leaves (verified exhaustively on 2^w boolean vectors)
    leaf3 = [(0, 1), (1, 2), (0, 1)]  # 3 comparators (optimal sort-3)
    leaf4 = [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]  # 5 comparators (optimal sort-4)
    assert check_topk_01_exhaustive(3, 3, leaf3)
    assert check_topk_01_exhaustive(4, 4, leaf4)

    m33_4 = _build_pruned_merger(3, 3, 4)
    m44_4 = _build_pruned_merger(4, 4, 4)
    m43_5 = _build_pruned_merger(4, 3, 5)
    m55_5 = _build_pruned_merger(5, 5, 5)
    m44_6 = _build_pruned_merger(4, 4, 6)
    m66_6 = _build_pruned_merger(6, 6, 6)

    # Case 1: (12, 4)
    ref_nodes_1 = [
        {"kind": "leaf", "name": "l0", "width": 3, "top_k": 3, "wires": leaf3},
        {"kind": "leaf", "name": "l1", "width": 3, "top_k": 3, "wires": leaf3},
        {"kind": "merge", "name": "m0", "left": "l0", "right": "l1", "top_k": 4, "merge_wires": m33_4},
        {"kind": "leaf", "name": "l2", "width": 3, "top_k": 3, "wires": leaf3},
        {"kind": "leaf", "name": "l3", "width": 3, "top_k": 3, "wires": leaf3},
        {"kind": "merge", "name": "m1", "left": "l2", "right": "l3", "top_k": 4, "merge_wires": m33_4},
        {"kind": "merge", "name": "r0", "left": "m0", "right": "m1", "top_k": 4, "merge_wires": m44_4},
    ]
    # Case 2: (14, 5)
    ref_nodes_2 = [
        {"kind": "leaf", "name": "l0", "width": 4, "top_k": 4, "wires": leaf4},
        {"kind": "leaf", "name": "l1", "width": 3, "top_k": 3, "wires": leaf3},
        {"kind": "merge", "name": "m0", "left": "l0", "right": "l1", "top_k": 5, "merge_wires": m43_5},
        {"kind": "leaf", "name": "l2", "width": 4, "top_k": 4, "wires": leaf4},
        {"kind": "leaf", "name": "l3", "width": 3, "top_k": 3, "wires": leaf3},
        {"kind": "merge", "name": "m1", "left": "l2", "right": "l3", "top_k": 5, "merge_wires": m43_5},
        {"kind": "merge", "name": "r0", "left": "m0", "right": "m1", "top_k": 5, "merge_wires": m55_5},
    ]
    # Case 3: (16, 6)
    ref_nodes_3 = [
        {"kind": "leaf", "name": "l0", "width": 4, "top_k": 4, "wires": leaf4},
        {"kind": "leaf", "name": "l1", "width": 4, "top_k": 4, "wires": leaf4},
        {"kind": "merge", "name": "m0", "left": "l0", "right": "l1", "top_k": 6, "merge_wires": m44_6},
        {"kind": "leaf", "name": "l2", "width": 4, "top_k": 4, "wires": leaf4},
        {"kind": "leaf", "name": "l3", "width": 4, "top_k": 4, "wires": leaf4},
        {"kind": "merge", "name": "m1", "left": "l2", "right": "l3", "top_k": 6, "merge_wires": m44_6},
        {"kind": "merge", "name": "r0", "left": "m0", "right": "m1", "top_k": 6, "merge_wires": m66_6},
    ]

    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, w, k, max_c, rnodes in [
        ("ML239-1", "INTERMEDIATE", "Tier 3", 12, 4, 128, ref_nodes_1),
        ("ML239-2", "ADVANCED", "Tier 4", 14, 5, 192, ref_nodes_2),
        ("ML239-3", "EXPERT", "Frontier", 16, 6, 256, ref_nodes_3),
    ]:
        bnodes = [{"kind": "extract_max", "name": "n0", "width": w, "top_k": k}]
        bwires = _flatten_cert_tree(bnodes)
        rwires = _flatten_cert_tree(rnodes)
        assert len(rwires) < len(bwires), f"{cid}: ref {len(rwires)} >= base {len(bwires)}"
        spec_data = {"width": w, "top_k": k, "max_comparators": max_c}

        cnum = cid.split("-")[-1]
        base_sb = _render_topk_cert_sbean("ML239", cid, "none", f"ml239_{cnum}_base", w, k, bwires, bnodes)
        ref_sb = _render_topk_cert_sbean("ML239", cid, "baseline", f"ml239_{cnum}_ref", w, k, rwires, rnodes)
        # Negative fixture: drop final comparator from root merge_wires and re-flatten -> lowers cleanly, rejected by Lean checkTopKCert!
        bad_rnodes = [dict(nd) for nd in rnodes]
        bad_rnodes[-1] = {**bad_rnodes[-1], "merge_wires": list(bad_rnodes[-1]["merge_wires"][:-1])}
        bad_wires = _flatten_cert_tree(bad_rnodes)
        inv_sb = _render_topk_cert_sbean("ML239", cid, "baseline", f"ml239_{cnum}_bad", w, k, bad_wires, bad_rnodes)

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": len(bwires),
            "reference_cost": len(rwires),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"MoE top-{k}-of-{w} partial-selection network: extract_max baseline={len(bwires)} comparators; "
                f"balanced split_merge compositional reference={len(rwires)} comparators. Open for tighter "
                "asymmetric partition_merge / leaf-6 / unrestricted Hamming-le-k network discovery."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": base_sb,
            "reference_sbean": ref_sb,
            "invalid_sbean": inv_sb,
            "invalid_reason": "Dropped final comparator breaks compositional TopKCert flatten equality and 0-1 top-k selection; must be rejected by Lean.",
        })

    return {
        "race_id": "ML239",
        "title": "Compositional MoE top-k-of-N partial-selection networks (12/4, 14/5, 16/6)",
        "domain_key": "high_impact_inference",
        "family_label": "Sorting & Selection Networks",
        "impact_area": "lower_cost_llm_inference",
        "checker_family": "ComparatorNetwork",
        "lean_module": "RaceToZero.Families.ComparatorNetwork",
        "lean_theorem": "RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound",
        "alg_block": "network",
        "alg_submode": "topk",
        "work_unit": "Compare-exchange operations",
        "contract_classification": "mathematical_subproblem",
        "summary": "Minimize oblivious compare-exchange count for stable MoE top-4-of-12, top-5-of-14, and top-6-of-16 partial-selection sorting networks with formal 0-1 compositional certificates.",
        "executable_scope_note": (
            "Exact stable descending top-k partial-selection comparator networks for (N=12,k=4), (N=14,k=5), and "
            "(N=16,k=6) verified universally via Knuth 0-1 principle and TopKCert (checkTopKCert_sound). Distinct "
            "from ML095 (k=3 on N=10/12/14) and O02 (16/3, 32/5, 64/8)."
        ),
        "scope_disclaimer": "Oblivious compare-exchange count only; excludes data-dependent branching selection, hardware circuit depth, and GPU latency.",
        "source_benchmark": "MoE Top-k Expert Routing & Knuth Partial-Selection Networks",
        "unproved_obligations": [
            "Data-dependent branching selection, circuit depth, and GPU kernel latency are outside this oblivious comparator-count contract."
        ],
        "cases": cases_wrapped,
    }


# ===========================================================================
# Packaging, deduplication, staged open_races JSON & LIVE Lean 4.14.0 replay
# ===========================================================================

def build_all_races() -> list[dict[str, Any]]:
    return [
        _build_ml228(),
        _build_ml229(),
        _build_ml230(),
        _build_ml231(),
        _build_ml232(),
        _build_ml233(),
        _build_ml234(),
        _build_ml235(),
        _build_ml236(),
        _build_ml237(),
        _build_ml238(),
        _build_ml239(),
    ]


def _fingerprint_case(checker_family: str, alg_submode: Any, spec_data: dict[str, Any]) -> str:
    return _sha256_json({
        "checker_family": checker_family,
        "alg_submode": alg_submode,
        "spec_data": spec_data,
    })


def _bilinear_structural_sig(spec_data: dict[str, Any]) -> str:
    dims = tuple(sorted((int(spec_data["n_a"]), int(spec_data["n_b"]), int(spec_data["n_c"]))))
    entries = spec_data["entries"]
    neg_count = sum(1 for e in entries if int(e[3]) < 0)
    return f"dims={dims}|nnz={len(entries)}|neg={neg_count}"


def check_deduplication(races: list[dict[str, Any]]) -> None:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    seen_fp: dict[str, str] = {}
    seen_ids: set[str] = set()
    seen_bilin_sigs: dict[str, str] = {}

    for r in open_doc["races"]:
        seen_ids.add(str(r["race_id"]))
        fam = str(r["checker_family"])
        sub = r.get("alg_submode")
        for c in r.get("cases") or []:
            fp = _fingerprint_case(fam, sub, c["spec_data"])
            seen_fp[fp] = f"{r['race_id']}/{c['case_id']}"
            if fam == "BilinearTensor":
                sig = _bilinear_structural_sig(c["spec_data"])
                seen_bilin_sigs[sig] = f"{r['race_id']}/{c['case_id']}"

    for r in races:
        rid = str(r["race_id"])
        if rid in seen_ids:
            raise RuntimeError(f"Race ID collision: {rid} already exists in open_races.json!")
        seen_ids.add(rid)
        fam = str(r["checker_family"])
        sub = r.get("alg_submode")
        for cw in r["cases"]:
            c = cw["case"]
            cid = str(c["case_id"])
            fp = _fingerprint_case(fam, sub, c["spec_data"])
            if fp in seen_fp:
                raise RuntimeError(f"Duplicate spec fingerprint: {cid} collides with {seen_fp[fp]}!")
            seen_fp[fp] = f"{rid}/{cid}"
            if fam == "BilinearTensor":
                sig = _bilinear_structural_sig(c["spec_data"])
                if sig in seen_bilin_sigs:
                    raise RuntimeError(
                        f"BilinearTensor structural signature collision: {cid} ({sig}) collides with {seen_bilin_sigs[sig]}!"
                    )
                seen_bilin_sigs[sig] = f"{rid}/{cid}"


def _make_open_race_entry(r: dict[str, Any]) -> dict[str, Any]:
    rid = r["race_id"]
    cases = [cw["case"] for cw in r["cases"]]
    gen_digest = _sha256_json([c["spec_data"] for c in cases])
    return {
        "race_id": rid,
        "slug": f"{rid.lower()}-v1",
        "version": "v1",
        "spec_version": 1,
        "title": r["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": r["family_label"],
        "package_path": f"challenges/{rid}/v1",
        "activation_status": "open",
        "lifecycle_state": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": r["checker_family"],
        "lean_module": r["lean_module"],
        "lean_theorem": r["lean_theorem"],
        "alg_block": r["alg_block"],
        "alg_submode": r["alg_submode"],
        "work_unit": r["work_unit"],
        "summary": r["summary"],
        "scope_disclaimer": r["scope_disclaimer"],
        "contract_classification": r["contract_classification"],
        "executable_scope_note": r["executable_scope_note"],
        "workload_provenance": {
            "source_benchmark": r["source_benchmark"],
            "ml_frontier_area": r["impact_area"],
            "derivation": "clean_room_mathematical_specification",
            "licence": "Apache-2.0",
            "proprietary_code_copied": False,
            "notes": f"Clean-room Apache-2.0 anti-saturation Stream A specification grounded in {r['source_benchmark']}.",
        },
        "ml_frontier": {
            "ml_id": rid,
            "generation": "antisat_stream_a",
            "priority": "A",
            "wave": "ANTISAT-A",
            "domain_key": r["domain_key"],
            "impact_area": r["impact_area"],
            "source_benchmark": r["source_benchmark"],
            "generator_digest": gen_digest,
        },
        "baseline_total_cost": sum(int(c["baseline_cost"]) for c in cases),
        "reference_total_cost": sum(int(c["reference_cost"]) for c in cases),
        "cases": cases,
        "headroom_status": "HEADROOM_UNKNOWN",
        "headroom_note": "Open for algorithmic discovery; Lean 4.14.0 verified reference strictly improves baseline.",
        "bot_eligible": True,
        "assignable_case_ids": [c["case_id"] for c in cases],
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "optimality_gap_pct": None,
        "lower_bound_axioms": [],
        "lower_bound_replay_command": None,
    }


def _render_challenge_toml(r: dict[str, Any]) -> str:
    rid = r["race_id"]
    assert len(r["title"]) <= 120, f"{rid}: title too long ({len(r['title'])})"
    lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_scalar(rid)}",
        'version = "v1"',
        f"title = {_toml_scalar(r['title'])}",
        'domain = "ml"',
        f"family = {_toml_scalar(r['domain_key'])}",
        'activation_status = "open"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 3",
        'maturity_label = "FORMALISED"',
        "target_maturity_level = 4",
        "blockers = []",
        "",
        "[spec]",
        f"task = {_toml_scalar(r['summary'])}",
        f"required_result = {_toml_scalar('Exact Lean 4.14.0 verified ' + r['checker_family'] + ' artifact for ' + r['title'] + '.')}",
        f"contract_ref = {_toml_scalar(r['lean_theorem'])}",
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f"contract_classification = {_toml_scalar(r['contract_classification'])}",
        f"executable_scope_note = {_toml_scalar(r['executable_scope_note'])}",
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f"notes = {_toml_scalar('Clean-room Apache-2.0 anti-saturation Stream A specification verified in ' + r['lean_module'] + '.')}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 131072",
        "max_sbean_lines = 2400",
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
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, #@spec_version 1, block=' + r['alg_block'] + ') verified in pure core Lean 4.14.0 (' + r['lean_module'] + ').')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_scalar(r['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_scalar('Exact proved work cost in ' + r['work_unit'] + ' verified by ' + r['lean_theorem'] + '.')}",
        "",
        "[verification]",
        'semantic_verifier_status = "implemented"',
        f"lean_checker_module = {_toml_scalar(r['lean_module'])}",
        f"unproved_obligations = {_toml_scalar(r['unproved_obligations'])}",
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
    _assert_pure_ascii(text, f"{rid}/v1/challenge.toml")
    tomllib.loads(text)
    return text


def _render_readme(r: dict[str, Any]) -> str:
    rows = "\n".join(
        f"| `{cw['case']['case_id']}` | `{cw['case']['difficulty_tier']}` | `{cw['case']['baseline_cost']}` | `{cw['case']['reference_cost']}` |"
        for cw in r["cases"]
    )
    text = (
        f"# {r['race_id']} v1 -- {r['title']}\n\n"
        f"- **Checker family:** `{r['checker_family']}` (`{r['lean_theorem']}`)\n"
        f"- **Contract classification:** `{r['contract_classification']}`\n"
        f"- **Work unit:** {r['work_unit']} (minimize)\n"
        f"- **Licence:** Apache-2.0 (clean-room specification)\n\n"
        f"## Scope\n\n{r['executable_scope_note']}\n\n"
        f"## Cases\n\n| Case ID | Tier | Baseline | Reference |\n|---|---|---|---|\n{rows}\n\n"
        f"## Scope Disclaimer\n\n{r['scope_disclaimer']}\n"
    )
    _assert_pure_ascii(text, f"{r['race_id']}/v1/README.md")
    return text


def _render_agent_txt(r: dict[str, Any]) -> str:
    case_lines = "\n".join(
        f"  - {cw['case']['case_id']}: baseline={cw['case']['baseline_cost']} reference={cw['case']['reference_cost']} tier={cw['case']['difficulty_tier']}"
        for cw in r["cases"]
    )
    text = (
        f"race_id: {r['race_id']}\n"
        f"spec_version: 1\n"
        f"title: {r['title']}\n"
        f"checker_family: {r['checker_family']}\n"
        f"lean_module: {r['lean_module']}\n"
        f"lean_theorem: {r['lean_theorem']}\n"
        f"alg_block: {r['alg_block']}\n"
        f"work_unit: {r['work_unit']}\n"
        f"direction: minimize\n"
        f"cases:\n{case_lines}\n"
        f"note: Submit #@sbean version=2 #@kind alg #@race {r['race_id']} #@spec_version 1 strictly beating reference_cost.\n"
    )
    _assert_pure_ascii(text, f"{r['race_id']}/v1/agent.txt")
    return text


def write_packages_and_staged(races: list[dict[str, Any]]) -> list[dict[str, Any]]:
    staged_entries: list[dict[str, Any]] = []
    for r in races:
        rid = r["race_id"]
        entry = _make_open_race_entry(r)
        staged_entries.append(entry)

        pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
        pkg_dir.mkdir(parents=True, exist_ok=True)
        (pkg_dir / "baselines").mkdir(exist_ok=True)
        (pkg_dir / "examples").mkdir(exist_ok=True)
        (pkg_dir / "tests").mkdir(exist_ok=True)

        cases_doc = {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": rid,
            "version": "v1",
            "spec_version": 1,
            "activation_status": "open",
            "lifecycle_state": "open",
            "checker_family": r["checker_family"],
            "lean_module": r["lean_module"],
            "lean_theorem": r["lean_theorem"],
            "alg_block": r["alg_block"],
            "alg_submode": r["alg_submode"],
            "requires_backward": False,
            "contract_classification": r["contract_classification"],
            "executable_scope_note": r["executable_scope_note"],
            "scope_disclaimer": r["scope_disclaimer"],
            "workload_provenance": entry["workload_provenance"],
            "ml_frontier": entry["ml_frontier"],
            "headroom_status": "HEADROOM_UNKNOWN",
            "bot_eligible": True,
            "assignable_case_ids": [cw["case"]["case_id"] for cw in r["cases"]],
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "cases": [cw["case"] for cw in r["cases"]],
        }
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "challenge.toml").write_text(_render_challenge_toml(r), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(r), encoding="utf-8")
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(r), encoding="utf-8")

        base_files: list[str] = []
        ref_files: list[str] = []
        for idx, cw in enumerate(r["cases"]):
            cid = cw["case"]["case_id"]
            brel = f"baselines/baseline_{cid}.sbean"
            rrel = f"examples/reference_{cid}.sbean"
            (pkg_dir / brel).write_text(cw["baseline_sbean"], encoding="utf-8")
            (pkg_dir / rrel).write_text(cw["reference_sbean"], encoding="utf-8")
            base_files.append(brel)
            ref_files.append(rrel)
            if idx == 0:
                (pkg_dir / "baseline.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
                (pkg_dir / "reference.sbean").write_text(cw["reference_sbean"], encoding="utf-8")
                (pkg_dir / "tests" / "invalid_case1.sbean").write_text(cw["invalid_sbean"], encoding="utf-8")

        manifest_doc = {
            "schema_version": "rtz-challenge-manifest-v1",
            "race_id": rid,
            "version": "v1",
            "spec_version": 1,
            "checker_family": r["checker_family"],
            "lean_module": r["lean_module"],
            "lean_theorem": r["lean_theorem"],
            "alg_block": r["alg_block"],
            "contract_classification": r["contract_classification"],
            "executable_scope_note": r["executable_scope_note"],
            "baseline": "baseline.sbean",
            "reference": "reference.sbean",
            "baselines": base_files,
            "references": ref_files,
            "cases_file": "cases.json",
            "licence": "Apache-2.0",
        }
        _write_json(pkg_dir / "manifest.json", manifest_doc)

        _write_json(
            pkg_dir / "tests" / "manifest.json",
            {
                "schema_version": "rtz-challenge-tests-v1",
                "race_id": rid,
                "version": "v1",
                "positive_cases": base_files + ref_files,
                "negative_cases": [
                    {
                        "file": "tests/invalid_case1.sbean",
                        "expected": "reject",
                        "reason": r["cases"][0]["invalid_reason"],
                    }
                ],
            },
        )
        validate_challenge_package(pkg_dir)

    _write_json(STAGED_OUT_PATH, staged_entries)
    return staged_entries


def verify_lean_and_write_evidence(
    races: list[dict[str, Any]],
    staged_entries: list[dict[str, Any]],
    *,
    write_evidence: bool,
) -> dict[str, Any]:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    tmp_doc = dict(open_doc)
    tmp_doc["races"] = list(open_doc["races"]) + list(staged_entries)

    results: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="rtz_antisat_a_") as td:
        tmp_open = Path(td) / "open_races.json"
        tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")

        for r in races:
            rid = r["race_id"]
            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            verified_cases: list[dict[str, Any]] = []
            print(f"=== Lean 4.14.0 verifying {rid} v1 ({r['checker_family']}) ===", flush=True)
            for cw in r["cases"]:
                cid = cw["case"]["case_id"]
                b_raw = (pkg_dir / "baselines" / f"baseline_{cid}.sbean").read_text(encoding="utf-8")
                r_raw = (pkg_dir / "examples" / f"reference_{cid}.sbean").read_text(encoding="utf-8")

                t0 = time.monotonic()
                brec = replay.verify_sbean_bytes(b_raw.encode("utf-8"), open_races_path=tmp_open)
                b_dt = round(time.monotonic() - t0, 3)
                if not brec.get("accepted") or brec.get("cost") != cw["case"]["baseline_cost"]:
                    raise RuntimeError(f"{cid} baseline Lean replay failed: {brec}")
                if not set(brec.get("axioms") or []).issubset(STANDARD_AXIOMS):
                    raise RuntimeError(f"{cid} baseline forbidden axioms: {brec.get('axioms')}")

                t1 = time.monotonic()
                rrec = replay.verify_sbean_bytes(r_raw.encode("utf-8"), open_races_path=tmp_open)
                r_dt = round(time.monotonic() - t1, 3)
                if not rrec.get("accepted") or rrec.get("cost") != cw["case"]["reference_cost"]:
                    raise RuntimeError(f"{cid} reference Lean replay failed: {rrec}")
                if not set(rrec.get("axioms") or []).issubset(STANDARD_AXIOMS):
                    raise RuntimeError(f"{cid} reference forbidden axioms: {rrec.get('axioms')}")
                if int(rrec["cost"]) >= int(brec["cost"]):
                    raise RuntimeError(f"{cid}: ref cost {rrec['cost']} >= base cost {brec['cost']}")

                print(
                    f"  {cid}: base={brec['cost']} ({b_dt}s) -> ref={rrec['cost']} ({r_dt}s) axioms={sorted(set(rrec.get('axioms') or []))}",
                    flush=True,
                )
                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": int(brec["cost"]),
                    "baseline_replay_s": b_dt,
                    "baseline_theorem": str(brec.get("theorem") or r["lean_theorem"]),
                    "baseline_axioms": sorted(set(brec.get("axioms") or [])),
                    "baseline_sbean_sha256": _sha256_text(b_raw),
                    "reference_cost": int(rrec["cost"]),
                    "reference_replay_s": r_dt,
                    "reference_theorem": str(rrec.get("theorem") or r["lean_theorem"]),
                    "reference_axioms": sorted(set(rrec.get("axioms") or [])),
                    "reference_sbean_sha256": _sha256_text(r_raw),
                })

            inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
            t2 = time.monotonic()
            irec = replay.verify_sbean_bytes(inv_raw.encode("utf-8"), open_races_path=tmp_open)
            inv_dt = round(time.monotonic() - t2, 3)
            if irec.get("accepted") is not False:
                raise RuntimeError(f"{rid} negative fixture unexpectedly accepted: {irec}")
            print(f"  {rid} negative: REJECTED ({inv_dt}s) cat={irec.get('rejection_category')}", flush=True)

            ev_doc = {
                "schema_version": "rtz-challenge-evidence-v1",
                "race_id": rid,
                "version": "v1",
                "activation_status": "open",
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
                    "module": r["lean_module"],
                    "theorem": r["lean_theorem"],
                    "axioms": sorted(STANDARD_AXIOMS),
                    "negative_fixture_rejected": True,
                    "negative_fixture_replay_s": inv_dt,
                    "negative_fixture_reason": str(irec.get("error") or irec.get("rejection_category") or "rejected"),
                    "negative_sbean_sha256": _sha256_text(inv_raw),
                    "verified_cases": verified_cases,
                },
            }
            if write_evidence:
                _write_json(pkg_dir / "evidence_record.json", ev_doc)
            results[rid] = ev_doc
    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and live Lean 4.14.0 verify Anti-Saturation Stream A (ML228-ML239).")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify-lean", action="store_true")
    parser.add_argument("--write-evidence", action="store_true")
    args = parser.parse_args(argv)

    races = build_all_races()
    check_deduplication(races)
    print(f"Built {len(races)} races ({sum(len(r['cases']) for r in races)} cases); ZERO duplicates vs open_races.json!", flush=True)
    staged_entries = [_make_open_race_entry(r) for r in races]
    if args.write:
        staged_entries = write_packages_and_staged(races)
        print(f"Wrote challenges/ML228..ML239/v1 and {STAGED_OUT_PATH.relative_to(REPO_ROOT)}.", flush=True)
    if args.verify_lean:
        verify_lean_and_write_evidence(races, staged_entries, write_evidence=bool(args.write_evidence))
        print("ALL 72 POSITIVE + 12 NEGATIVE ARTIFACTS VERIFIED IN LIVE LEAN 4.14.0!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
