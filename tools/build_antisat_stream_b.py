#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and LIVE Lean 4.14.0 verifier for Anti-Saturation Stream B.

Builds 16 genuinely hard, deduplicated packages (48 cases) directly replenishing
saturated verifier families while leaving ALL frozen v1 directories untouched:

Part 1 -- 10 v2 successors replacing dead PROVEN_OPTIMAL v1 races (spec_version=2):
  1. C05 v2   (BitwiseCircuit / nonlinear)         -- Coupled GF(2) / S-box / quantization Boolean synthesis
  2. Q05 v2   (BitwiseCircuit / total)             -- Bit-sliced LUT / masked-popcount / SIMD-swizzle circuits
  3. P02 v2   (CommunicationSchedule)              -- Hierarchical multi-island ring/tree AllReduce
  4. P03 v2   (CommunicationSchedule)              -- Asymmetric MoE all-to-all dispatch/combine on heterogeneous links
  5. P04 v2   (CommunicationSchedule)              -- Overlapped multi-phase ReduceScatter + AllGather
  6. ML063 v2 (PolyDAGApprox)                      -- Wide-domain multi-output inv_sqrt + smooth_clip + spectral_filter DAGs
  7. ML086 v2 (FusionRematDAG)                     -- Deep 50/61/72-node GQA + RMSNorm + SwiGLU fwd+bwd DAG
  8. ML084 v2 (JointCommComputeSchedule)           -- Multi-source non-star MoE torus overlap (compute_slots=2, port_limit=2)
  9. ML087 v2 (JointCommComputeSchedule)           -- Pipelined FSDP grad-bucket overlap with asymmetric latencies & multi-owner shards
 10. ML097 v2 (JointCommComputeSchedule)           -- Hierarchical NVLink+IB dual-source TP+EP overlap

Part 2 -- 6 brand-new open races ML240..ML245 (spec_version=1):
 11. ML240    (TropicalCircuit / min_plus)         -- 12x12, 14x14, 16x16 Viterbi / beam-search DP min-plus circuits
 12. ML241    (TropicalCircuit / max_plus)         -- 12x12, 14x14, 16x16 multi-source longest-path & attention-max-pool circuits
 13. ML242    (CoupledHierarchySchedule)           -- 18/22/26-node long-context GQA/MLA 3-tier HBM/SRAM/Reg hierarchy
 14. ML243    (QuantizedLinear)                    -- 24x18, 32x20, 40x22 BitNet-b1.58 ternary multi-block CSE operators
 15. ML244    (QuantizedLinear)                    -- 20x16, 28x18, 36x20 INT2/INT4 group-quantized weight-sharing projections
 16. ML245    (PermutationCache)                   -- n=48, 64, 80 MoE token-bucket / SpMV permutation cache ordering

Usage:
    python3 tools/build_antisat_stream_b.py --check
    python3 tools/build_antisat_stream_b.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
import hashlib
import heapq
import json
import math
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

from checkers import replay
from checkers.families.bitwise_circuit import (
    BitwiseCircuitCase,
    BitwiseCircuitChecker,
    evaluate_bit_dag,
)
from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    simulate_fusion_remat_dag,
)
from checkers.families.permutation_cache import (
    PermutationCacheCase,
    PermutationCacheChecker,
    simulate_lru_misses,
)
from checkers.families.quantized_linear import (
    QuantizedLinearCase,
    QuantizedLinearChecker,
    simulate_quant_linear_dag,
)
from checkers.families.tropical_circuit import (
    TropicalCircuitCase,
    TropicalCircuitChecker,
    evaluate_tropical_dag_symbolic,
)
from tools.audit_headroom import compute_executable_shape
from tools.build_ml_gen3_batch3 import (
    _pick_best_smart_schedule,
    _schedule_naive_eager,
)
from tools.build_v2_successors_batch import (
    _build_shifted_multi_poly_dag,
    _make_poly_spec,
    _render_fusion_sbean,
    _render_polydag_sbean,
)
from tools.wave_d_frontier_generator import (
    _hier_mandatory_hbm_lb,
    _hier_naive_spill,
    _hier_smart_reuse,
    _polydag_verify_intervals,
    _sim_cc,
    _sim_hier,
)

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
STAGED_OUT_PATH = REPO_ROOT / "challenges" / "staged_antisat_stream_b.json"
STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})


# ---------------------------------------------------------------------------
# Generic utilities
# ---------------------------------------------------------------------------

def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_text(json.dumps(obj, sort_keys=True, separators=(",", ":")))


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


def _fmt_hdr(race_id: str, spec_version: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


def _case_obj(
    case_id: str,
    difficulty: str,
    difficulty_tier: str,
    baseline_cost: int,
    reference_cost: int,
    spec_data: dict[str, Any],
    headroom_note: str,
) -> dict[str, Any]:
    assert reference_cost < baseline_cost, f"{case_id}: ref {reference_cost} >= base {baseline_cost}"
    return {
        "case_id": case_id,
        "difficulty": difficulty,
        "difficulty_tier": difficulty_tier,
        "incumbent_provenance": "project_reference",
        "baseline_cost": int(baseline_cost),
        "reference_cost": int(reference_cost),
        "search_space_status": "open",
        "spec_data": spec_data,
        "shape": compute_executable_shape({"spec_data": spec_data}),
        "lifecycle_state": "draft",
        "headroom_status": "HEADROOM_UNKNOWN",
        "headroom_note": headroom_note,
        "bot_eligible": False,
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "lower_bound_theorem": None,
    }


# ---------------------------------------------------------------------------
# 1 & 2. BitwiseCircuit builders (C05 v2, Q05 v2)
# ---------------------------------------------------------------------------

def _render_bitdag_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    cost_mode: str,
    ops: list[tuple[str, int, int]],
    out: list[int],
) -> str:
    def _ref(idx: int) -> str:
        return f"x{idx}" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  bitdag main(inputs: {n_in}, outputs: {n_out}, cost_mode: {cost_mode}) {{")
    for k, (kind, a, b) in enumerate(ops):
        if kind in ("and", "or", "xor"):
            lines.append(f"    t{k} = {kind}({_ref(a)}, {_ref(b)});")
        elif kind == "not":
            lines.append(f"    t{k} = not({_ref(a)});")
        elif kind == "const":
            lines.append(f"    t{k} = const({a});")
        else:
            raise ValueError(f"Unknown bit op: {kind!r}")
    for oi, reg in enumerate(out):
        lines.append(f"    out[{oi}] = {_ref(reg)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _unshare_bitdag_per_output(
    n_in: int,
    ref_ops: list[tuple[str, int, int]],
    ref_out: list[int],
    max_ops: int,
) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Duplicate each output's dependency cone (up to max_ops) to create an unshared baseline."""
    base_ops: list[tuple[str, int, int]] = []
    base_out: list[int] = []

    def _collect_cone(reg: int, visited: set[int]) -> None:
        if reg < n_in or reg in visited:
            return
        visited.add(reg)
        kind, a, b = ref_ops[reg - n_in]
        if kind in ("and", "or", "xor"):
            _collect_cone(a, visited)
            _collect_cone(b, visited)
        elif kind == "not":
            _collect_cone(a, visited)

    # First check total size if fully unshared; if > max_ops, unshare selectively by groups
    cones = []
    for reg in ref_out:
        v: set[int] = set()
        _collect_cone(reg, v)
        cones.append(sorted(v))

    if sum(len(c) for c in cones) <= max_ops:
        for reg, cone in zip(ref_out, cones):
            remap: dict[int, int] = {i: i for i in range(n_in)}
            for r in cone:
                kind, a, b = ref_ops[r - n_in]
                na = remap[a] if kind != "const" else a
                nb = remap[b] if kind in ("and", "or", "xor") else 0
                new_id = n_in + len(base_ops)
                base_ops.append((kind, na, nb))
                remap[r] = new_id
            base_out.append(remap[reg])
        return base_ops, base_out

    # Group outputs into 2-3 independent partitions so total ops <= max_ops while strictly unsharing across groups
    n_groups = 3 if len(ref_out) >= 6 else 2
    groups: list[list[int]] = [[] for _ in range(n_groups)]
    for oi in range(len(ref_out)):
        groups[oi % n_groups].append(oi)
    out_map: dict[int, int] = {}
    for grp in groups:
        union_cone: set[int] = set()
        for oi in grp:
            union_cone.update(cones[oi])
        remap = {i: i for i in range(n_in)}
        for r in sorted(union_cone):
            kind, a, b = ref_ops[r - n_in]
            na = remap[a] if kind != "const" else a
            nb = remap[b] if kind in ("and", "or", "xor") else 0
            new_id = n_in + len(base_ops)
            base_ops.append((kind, na, nb))
            remap[r] = new_id
        for oi in grp:
            out_map[oi] = remap[ref_out[oi]]
    base_out = [out_map[i] for i in range(len(ref_out))]
    return base_ops, base_out


def _anf_max_degree(tt: list[int], n: int) -> int:
    a = list(tt)
    for i in range(n):
        step = 1 << i
        for m in range(1 << n):
            if m & step:
                a[m] ^= a[m ^ step]
    best = 0
    for m, v in enumerate(a):
        if v:
            d = m.bit_count()
            if d > best:
                best = d
    return best


class _BitBuilder:
    def __init__(self, n_in: int) -> None:
        self.n_in = n_in
        self.ops: list[tuple[str, int, int]] = []

    def _emit(self, kind: str, a: int, b: int = 0) -> int:
        idx = self.n_in + len(self.ops)
        self.ops.append((kind, a, b))
        return idx

    def AND(self, a: int, b: int) -> int:
        return self._emit("and", a, b)

    def OR(self, a: int, b: int) -> int:
        return self._emit("or", a, b)

    def XOR(self, a: int, b: int) -> int:
        return self._emit("xor", a, b)

    def NOT(self, a: int) -> int:
        return self._emit("not", a, 0)

    def CONST(self, v: int) -> int:
        return self._emit("const", v, 0)

    def MUX(self, sel: int, t_val: int, f_val: int) -> int:
        # f ^ (sel & (t ^ f)) -- 1 nonlinear gate, 2 xors!
        diff = self.XOR(t_val, f_val)
        masked = self.AND(sel, diff)
        return self.XOR(f_val, masked)

    def HA(self, a: int, b: int) -> tuple[int, int]:
        return self.XOR(a, b), self.AND(a, b)

    def FA(self, a: int, b: int, c: int) -> tuple[int, int]:
        s1 = self.XOR(a, b)
        s = self.XOR(s1, c)
        c1 = self.AND(a, b)
        c2 = self.AND(s1, c)
        cout = self.OR(c1, c2)
        return s, cout


def _build_c05_v2() -> dict[str, Any]:
    """C05 v2: High-fanin coupled GF(2) / S-box / quantization multi-output Boolean logic (nonlinear mode)."""
    # Case 1 (N=6, M=6): Coupled GF(2^3) mult + nonlinear cubic quantization S-box
    b1 = _BitBuilder(6)
    a0, a1, a2, x3, x4, x5 = 0, 1, 2, 3, 4, 5
    # GF(2^3) (mod t^3+t+1) product of (a0,a1,a2) and (x3,x4,x5) plus cross-coupled cubic inversion terms
    p00 = b1.AND(a0, x3)
    p11 = b1.AND(a1, x4)
    p22 = b1.AND(a2, x5)
    s01 = b1.XOR(a0, a1); t01 = b1.XOR(x3, x4); k01 = b1.AND(s01, t01)
    s12 = b1.XOR(a1, a2); t12 = b1.XOR(x4, x5); k12 = b1.AND(s12, t12)
    s02 = b1.XOR(a0, a2); t02 = b1.XOR(x3, x5); k02 = b1.AND(s02, t02)
    m0 = b1.XOR(p00, b1.XOR(k12, b1.XOR(p11, p22)))
    m1 = b1.XOR(b1.XOR(k01, p00), b1.XOR(k12, p11))
    m2 = b1.XOR(b1.XOR(k02, p00), b1.XOR(p11, p22))
    # Nonlinear cubic/quartic S-box layer over (m0,m1,m2) and inputs
    c0 = b1.AND(m0, m1)
    c1 = b1.AND(m1, m2)
    c2 = b1.AND(m2, m0)
    d0 = b1.OR(c0, b1.AND(a2, x3))
    d1 = b1.OR(c1, b1.AND(a0, x5))
    d2 = b1.OR(c2, b1.AND(a1, x4))
    q0 = b1.XOR(m0, c1)
    q1 = b1.XOR(m1, c2)
    q2 = b1.XOR(m2, c0)
    q3 = b1.XOR(d0, b1.AND(q1, x5))
    q4 = b1.XOR(d1, b1.AND(q2, a0))
    q5 = b1.XOR(d2, b1.AND(q0, x4))
    outs1 = [q0, q1, q2, q3, q4, q5]

    # Case 2 (N=7, M=8): 7-input 8-output nonlinear quantization-rounding + GF(2) coupled S-box
    b2 = _BitBuilder(7)
    x = list(range(7))
    # Linear mixing layer
    l0 = b2.XOR(x[0], x[3]); l1 = b2.XOR(x[1], x[4]); l2 = b2.XOR(x[2], x[5]); l3 = b2.XOR(x[3], x[6])
    # Shared quadratic layer
    u0 = b2.AND(l0, l1); u1 = b2.AND(l1, l2); u2 = b2.AND(l2, l3); u3 = b2.AND(l3, l0)
    u4 = b2.AND(x[0], x[5]); u5 = b2.AND(x[1], x[6]); u6 = b2.AND(x[2], x[4]); u7 = b2.OR(x[3], x[5])
    # Mid nonlinear mixing
    v0 = b2.XOR(u0, u4); v1 = b2.XOR(u1, u5); v2 = b2.XOR(u2, u6); v3 = b2.XOR(u3, u7)
    # Cubic & quartic coupled quantization saturation S-box
    w0 = b2.AND(v0, v1); w1 = b2.AND(v1, v2); w2 = b2.AND(v2, v3); w3 = b2.AND(v3, v0)
    w4 = b2.OR(v0, v2); w5 = b2.OR(v1, v3)
    w6 = b2.AND(w4, x[6]); w7 = b2.AND(w5, x[0])
    y0 = b2.XOR(w0, b2.XOR(l2, u5))
    y1 = b2.XOR(w1, b2.XOR(l3, u6))
    y2 = b2.XOR(w2, b2.XOR(l0, u7))
    y3 = b2.XOR(w3, b2.XOR(l1, u4))
    y4 = b2.XOR(w6, b2.AND(y0, v2))
    y5 = b2.XOR(w7, b2.AND(y1, v3))
    y6 = b2.XOR(b2.OR(w0, w2), b2.AND(y2, x[4]))
    y7 = b2.XOR(b2.OR(w1, w3), b2.AND(y3, x[5]))
    outs2 = [y0, y1, y2, y3, y4, y5, y6, y7]

    # Case 3 (N=8, M=8): Dual-nibble GF(2^4) tower-field multiplicative S-box + carry-saturate
    b3 = _BitBuilder(8)
    a = [0, 1, 2, 3]
    c = [4, 5, 6, 7]
    # Tower field GF((2^2)^2) multiplication of high/low 2-bit halves
    ah0, ah1 = b3.XOR(a[0], a[2]), b3.XOR(a[1], a[3])
    ch0, ch1 = b3.XOR(c[0], c[2]), b3.XOR(c[1], c[3])
    # GF(2^2) mults: (lo_a * lo_c), (hi_a * hi_c), (sum_a * sum_c)
    def _gf4_mul(bb: _BitBuilder, u0: int, u1: int, v0: int, v1: int) -> tuple[int, int]:
        p0 = bb.AND(u0, v0)
        p1 = bb.AND(u1, v1)
        su = bb.XOR(u0, u1); sv = bb.XOR(v0, v1)
        ps = bb.AND(su, sv)
        return bb.XOR(p0, p1), bb.XOR(ps, p0)

    lo0, lo1 = _gf4_mul(b3, a[0], a[1], c[0], c[1])
    hi0, hi1 = _gf4_mul(b3, a[2], a[3], c[2], c[3])
    sm0, sm1 = _gf4_mul(b3, ah0, ah1, ch0, ch1)
    # Phi-scale hi by (t) in GF(2^2): (hi1, hi0^hi1)
    phi0 = hi1; phi1 = b3.XOR(hi0, hi1)
    r0 = b3.XOR(lo0, phi0)
    r1 = b3.XOR(lo1, phi1)
    r2 = b3.XOR(sm0, lo0)
    r3 = b3.XOR(sm1, lo1)
    # Coupled nonlinear Feistel/S-box round + carry saturation
    f0 = b3.AND(r0, r2); f1 = b3.AND(r1, r3)
    f2 = b3.OR(r0, r3); f3 = b3.OR(r1, r2)
    g0 = b3.AND(f0, b3.XOR(a[3], c[1]))
    g1 = b3.AND(f1, b3.XOR(a[2], c[0]))
    g2 = b3.AND(f2, b3.XOR(r2, c[3]))
    g3 = b3.AND(f3, b3.XOR(r3, a[1]))
    z0 = b3.XOR(r0, g1)
    z1 = b3.XOR(r1, g2)
    z2 = b3.XOR(r2, g3)
    z3 = b3.XOR(r3, g0)
    z4 = b3.XOR(f0, b3.AND(z1, z2))
    z5 = b3.XOR(f1, b3.AND(z2, z3))
    z6 = b3.XOR(f2, b3.AND(z3, z0))
    z7 = b3.XOR(f3, b3.AND(z0, z1))
    outs3 = [z0, z1, z2, z3, z4, z5, z6, z7]

    cases_wrapped: list[dict[str, Any]] = []
    specs = [
        ("C05-v2-1", "INTERMEDIATE", "Tier 3", 6, 180, b1.ops, outs1, "6-in 6-out coupled GF(2^3) mult + cubic S-box."),
        ("C05-v2-2", "ADVANCED", "Tier 4", 7, 220, b2.ops, outs2, "7-in 8-out nonlinear quantization-rounding + GF(2) S-box."),
        ("C05-v2-3", "EXPERT", "Frontier", 8, 256, b3.ops, outs3, "8-in 8-out dual-nibble GF(2^4) tower-field S-box + carry-saturate."),
    ]
    checker = BitwiseCircuitChecker()
    for cid, diff, tier, n_in, max_ops, ref_ops, ref_out, desc in specs:
        target_tts, ref_cost = evaluate_bit_dag(n_in, ref_ops, ref_out, cost_mode="nonlinear", max_ops=max_ops)
        max_deg = max(_anf_max_degree(tt, n_in) for tt in target_tts)
        assert max_deg >= 3, f"{cid}: ANF degree too low ({max_deg})"
        base_ops, base_out = _unshare_bitdag_per_output(n_in, ref_ops, ref_out, max_ops)
        base_tts, base_cost = evaluate_bit_dag(n_in, base_ops, base_out, cost_mode="nonlinear", max_ops=max_ops)
        assert base_tts == target_tts, f"{cid}: baseline truth table mismatch"
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        assert len(base_ops) <= max_ops and len(ref_ops) <= max_ops

        bcase = BitwiseCircuitCase(
            race_id="C05",
            case_id=cid,
            num_inputs=n_in,
            max_ops=max_ops,
            cost_mode="nonlinear",
            target_truth_tables=tuple(tuple(r) for r in target_tts),
        )
        def _to_chk_ops(ops_list: list[tuple[str, int, int]]) -> list[list[Any]]:
            return [[k, a] if k in ("not", "const") else [k, a, b] for k, a, b in ops_list]

        assert checker.verify_case(bcase, {"ops": _to_chk_ops(base_ops), "out": base_out}).valid
        assert checker.verify_case(bcase, {"ops": _to_chk_ops(ref_ops), "out": ref_out}).valid

        # Negative fixture: invert output 0
        inv_ops = list(ref_ops) + [("not", ref_out[0], 0)]
        inv_out = [n_in + len(ref_ops)] + list(ref_out[1:])
        assert not checker.verify_case(bcase, {"ops": _to_chk_ops(inv_ops), "out": inv_out}).valid

        spec_data = {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "cost_mode": "nonlinear",
            "target_truth_tables": target_tts,
        }
        cobj = _case_obj(
            cid, diff, tier, base_cost, ref_cost, spec_data,
            f"{desc} Max ANF degree={max_deg}. Unshared baseline uses {base_cost} nonlinear gates "
            f"({len(base_ops)} total ops); shared-subproduct reference uses {ref_cost} nonlinear gates "
            f"({len(ref_ops)} total ops). Open for multiplicative-complexity / Boyar-Peralta Boolean synthesis.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_bitdag_sbean("C05", 2, cid, "none", n_in, len(ref_out), "nonlinear", base_ops, base_out),
            "reference_sbean": _render_bitdag_sbean("C05", 2, cid, "baseline", n_in, len(ref_out), "nonlinear", ref_ops, ref_out),
            "invalid_sbean": _render_bitdag_sbean("C05", 2, cid, "baseline", n_in, len(ref_out), "nonlinear", inv_ops, inv_out),
            "invalid_reason": "Inverted output bit 0 violates exact universal 2^N truth-table equivalence; must be rejected by Lean.",
        })

    return {
        "race_id": "C05",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "primary",
        "domain": "ml",
        "domain_key": "vision_and_convolution",
        "family_label": "Vision and convolution",
        "impact_area": "faster_boolean_quantization_logic",
        "title": "High-fanin coupled GF(2) S-box and quantization Boolean synthesis (v2)",
        "checker_family": "BitwiseCircuit",
        "lean_module": "RaceToZero.Families.BitwiseCircuit",
        "lean_theorem": "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        "alg_block": "bitdag",
        "alg_submode": "nonlinear",
        "work_unit": "Nonlinear Boolean gates (AND/OR)",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/C05/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Synthesize coupled multi-output GF(2) multiplicative S-boxes and nonlinear quantization-rounding Boolean functions with minimum AND/OR gate count across all 2^N inputs.",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL C05 v1 (v1 archived untouched). "
            "Exact universal 2^N Boolean DAG synthesis in nonlinear gate-count mode (AND+OR) over "
            "6-in/6-out GF(2^3)+cubic S-box, 7-in/8-out quantization-rounding S-box, and 8-in/8-out "
            "dual-nibble GF(2^4) tower-field S-box; verified across all 2^N vectors by checkBitDAG_sound."
        ),
        "scope_disclaimer": "Exact discrete Boolean multiplicative-complexity synthesis over all 2^N input vectors; does not verify floating-point vision kernels or hardware timing.",
        "equivalence_audit_note": "Strictly harder and structurally distinct from C05 v1 (4..6-in priority argmax) and all existing BitwiseCircuit races: couples high-ANF-degree GF(2^k) products across 6..8 outputs.",
        "unproved_obligations": [
            "Floating-point convolution/pooling arithmetic and hardware LUT/ASIC wall-clock timing are outside this discrete Boolean gate-count contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_q05_v2() -> dict[str, Any]:
    """Q05 v2: Bit-sliced LUT / masked-popcount / SIMD-swizzle Boolean circuits (total gate mode)."""
    # Case 1 (N=6, M=6): 6-bit masked popcount + threshold + bit-swizzle
    b1 = _BitBuilder(6)
    # Use x[0..3] as data bits, x[4..5] as mask/swizzle control
    d = [0, 1, 2, 3]
    c0, c1 = 4, 5
    nc0 = b1.NOT(c0); nc1 = b1.NOT(c1)
    # Masked data bits under dynamic mask derived from (c0, c1)
    m0 = b1.AND(d[0], b1.OR(c0, nc1))
    m1 = b1.AND(d[1], b1.OR(nc0, c1))
    m2 = b1.AND(d[2], b1.XOR(c0, c1))
    m3 = b1.AND(d[3], b1.OR(c0, c1))
    # 4-bit masked popcount via shared CSA / half-adders -> 3-bit count (p0, p1, p2)
    s01, k01 = b1.HA(m0, m1)
    s23, k23 = b1.HA(m2, m3)
    p0, k_lo = b1.HA(s01, s23)
    p1, p2 = b1.FA(k01, k23, k_lo)
    # Coupled SIMD swizzle outputs controlled by (c0, c1) + popcount parity
    sw0 = b1.MUX(c0, b1.MUX(c1, d[3], d[2]), b1.MUX(c1, d[1], d[0]))
    sw1 = b1.MUX(c0, b1.MUX(c1, d[2], d[1]), b1.MUX(c1, d[0], d[3]))
    sw2 = b1.XOR(b1.OR(p1, p2), b1.AND(sw0, sw1))
    outs1 = [p0, p1, p2, sw0, sw1, sw2]

    # Case 2 (N=7, M=8): 7-input bit-sliced 4-entry LUT bank + 3-bit masked popcount + SIMD swizzle
    b2 = _BitBuilder(7)
    # x[0..4] = 5 data bits, x[5..6] = 2-bit selector
    x = list(range(7))
    s0, s1 = x[5], x[6]
    ns0 = b2.NOT(s0); ns1 = b2.NOT(s1)
    # 2x4 decoder one-hot lines (shared across LUT bank & masked popcount!)
    e0 = b2.AND(ns0, ns1)
    e1 = b2.AND(s0, ns1)
    e2 = b2.AND(ns0, s1)
    e3 = b2.AND(s0, s1)
    # 5-bit masked popcount (mask drops bit depending on selector)
    u0 = b2.AND(x[0], b2.NOT(e0))
    u1 = b2.AND(x[1], b2.NOT(e1))
    u2 = b2.AND(x[2], b2.NOT(e2))
    u3 = b2.AND(x[3], b2.NOT(e3))
    u4 = b2.AND(x[4], b2.XOR(s0, s1))
    cs_s, cs_c = b2.FA(u0, u1, u2)
    h_s, h_c = b2.HA(u3, u4)
    pc0, c_low = b2.HA(cs_s, h_s)
    pc1, pc2 = b2.FA(cs_c, h_c, c_low)
    # Bit-sliced 4-entry LUT bank using shared one-hot decode (e0..e3)
    lut0 = b2.OR(b2.OR(b2.AND(e0, x[0]), b2.AND(e1, x[1])), b2.OR(b2.AND(e2, x[2]), b2.AND(e3, x[3])))
    lut1 = b2.OR(b2.OR(b2.AND(e0, x[1]), b2.AND(e1, x[2])), b2.OR(b2.AND(e2, x[3]), b2.AND(e3, x[4])))
    lut2 = b2.OR(b2.OR(b2.AND(e0, x[2]), b2.AND(e1, x[3])), b2.OR(b2.AND(e2, x[4]), b2.AND(e3, x[0])))
    lut3 = b2.XOR(lut0, b2.AND(lut1, lut2))
    sat = b2.OR(pc2, b2.AND(pc1, b2.OR(pc0, lut3)))
    outs2 = [pc0, pc1, pc2, lut0, lut1, lut2, lut3, sat]

    # Case 3 (N=8, M=10): Dual-lane masked 6-bit popcount + 2-bit SIMD nibble swizzle & saturate
    b3 = _BitBuilder(8)
    # x[0..5] = 6 payload bits, x[6..7] = 2-bit SIMD swizzle/mask opcode
    op0, op1 = 6, 7
    nop0 = b3.NOT(op0); nop1 = b3.NOT(op1)
    sel0 = b3.AND(nop0, nop1)
    sel1 = b3.AND(op0, nop1)
    sel2 = b3.AND(nop0, op1)
    sel3 = b3.AND(op0, op1)
    # Masked 6-bit vector
    v0 = b3.AND(0, b3.OR(op0, nop1))
    v1 = b3.AND(1, b3.OR(nop0, op1))
    v2 = b3.AND(2, b3.NOT(sel0))
    v3 = b3.AND(3, b3.NOT(sel1))
    v4 = b3.AND(4, b3.NOT(sel2))
    v5 = b3.AND(5, b3.NOT(sel3))
    # Two 3:2 CSA compressors for 6-bit popcount -> (b0, b1, b2)
    sA, cA = b3.FA(v0, v1, v2)
    sB, cB = b3.FA(v3, v4, v5)
    pop0, k0 = b3.HA(sA, sB)
    pop1, pop2 = b3.FA(cA, cB, k0)
    # 4-bit SIMD cyclic swizzle of x[0..3] with x[4..5] cross-lane blend
    sw0 = b3.OR(b3.OR(b3.AND(sel0, 0), b3.AND(sel1, 1)), b3.OR(b3.AND(sel2, 2), b3.AND(sel3, 3)))
    sw1 = b3.OR(b3.OR(b3.AND(sel0, 1), b3.AND(sel1, 2)), b3.OR(b3.AND(sel2, 3), b3.AND(sel3, 0)))
    sw2 = b3.OR(b3.OR(b3.AND(sel0, 2), b3.AND(sel1, 3)), b3.OR(b3.AND(sel2, 4), b3.AND(sel3, 5)))
    sw3 = b3.OR(b3.OR(b3.AND(sel0, 3), b3.AND(sel1, 4)), b3.OR(b3.AND(sel2, 5), b3.AND(sel3, 0)))
    # Coupled threshold & LUT-blend outputs
    th0 = b3.OR(pop2, b3.AND(pop1, pop0))
    th1 = b3.XOR(b3.AND(sw0, sw2), b3.AND(sw1, sw3))
    th2 = b3.MUX(th0, b3.OR(sw0, sw1), b3.XOR(sw2, sw3))
    outs3 = [pop0, pop1, pop2, sw0, sw1, sw2, sw3, th0, th1, th2]

    cases_wrapped: list[dict[str, Any]] = []
    specs = [
        ("Q05-v2-1", "INTERMEDIATE", "Tier 3", 6, 180, b1.ops, outs1, "6-in 6-out masked popcount + SIMD swizzle."),
        ("Q05-v2-2", "ADVANCED", "Tier 4", 7, 220, b2.ops, outs2, "7-in 8-out 4-entry bit-sliced LUT bank + masked popcount + saturate."),
        ("Q05-v2-3", "EXPERT", "Frontier", 8, 256, b3.ops, outs3, "8-in 10-out dual-CSA 6-bit masked popcount + 4-way SIMD swizzle + threshold."),
    ]
    checker = BitwiseCircuitChecker()
    for cid, diff, tier, n_in, max_ops, ref_ops, ref_out, desc in specs:
        target_tts, ref_cost = evaluate_bit_dag(n_in, ref_ops, ref_out, cost_mode="total", max_ops=max_ops)
        base_ops, base_out = _unshare_bitdag_per_output(n_in, ref_ops, ref_out, max_ops)
        base_tts, base_cost = evaluate_bit_dag(n_in, base_ops, base_out, cost_mode="total", max_ops=max_ops)
        assert base_tts == target_tts, f"{cid}: baseline mismatch"
        assert ref_cost < base_cost, f"{cid}: ref {ref_cost} >= base {base_cost}"
        assert len(base_ops) <= max_ops and len(ref_ops) <= max_ops

        bcase = BitwiseCircuitCase(
            race_id="Q05",
            case_id=cid,
            num_inputs=n_in,
            max_ops=max_ops,
            cost_mode="total",
            target_truth_tables=tuple(tuple(r) for r in target_tts),
        )
        def _to_chk_ops(ops_list: list[tuple[str, int, int]]) -> list[list[Any]]:
            return [[k, a] if k in ("not", "const") else [k, a, b] for k, a, b in ops_list]

        assert checker.verify_case(bcase, {"ops": _to_chk_ops(base_ops), "out": base_out}).valid
        assert checker.verify_case(bcase, {"ops": _to_chk_ops(ref_ops), "out": ref_out}).valid

        inv_ops = list(ref_ops) + [("not", ref_out[0], 0)]
        inv_out = [n_in + len(ref_ops)] + list(ref_out[1:])
        assert not checker.verify_case(bcase, {"ops": _to_chk_ops(inv_ops), "out": inv_out}).valid

        spec_data = {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "cost_mode": "total",
            "target_truth_tables": target_tts,
        }
        cobj = _case_obj(
            cid, diff, tier, base_cost, ref_cost, spec_data,
            f"{desc} Unshared per-lane baseline uses {base_cost} total gates; shared CSA/decoder reference "
            f"uses {ref_cost} total gates. Open for global multi-output bit-sliced LUT/popcount logic synthesis.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_bitdag_sbean("Q05", 2, cid, "none", n_in, len(ref_out), "total", base_ops, base_out),
            "reference_sbean": _render_bitdag_sbean("Q05", 2, cid, "baseline", n_in, len(ref_out), "total", ref_ops, ref_out),
            "invalid_sbean": _render_bitdag_sbean("Q05", 2, cid, "baseline", n_in, len(ref_out), "total", inv_ops, inv_out),
            "invalid_reason": "Inverted popcount LSB violates exact 2^N truth-table equivalence; must be rejected by Lean.",
        })

    return {
        "race_id": "Q05",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "primary",
        "domain": "ml",
        "domain_key": "quantisation_and_low_precision",
        "family_label": "Quantisation and low precision",
        "impact_area": "faster_bitsliced_quantization",
        "title": "Bit-sliced LUT, masked popcount, and SIMD-swizzle Boolean circuits (v2)",
        "checker_family": "BitwiseCircuit",
        "lean_module": "RaceToZero.Families.BitwiseCircuit",
        "lean_theorem": "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        "alg_block": "bitdag",
        "alg_submode": "total",
        "work_unit": "Total Boolean gates (AND/OR/XOR/NOT/CONST)",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/Q05/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Synthesize coupled bit-sliced LUT banks, dynamic masked popcounts, and SIMD nibble-swizzle Boolean circuits with minimum total gate count across all 2^N inputs.",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL Q05 v1 (v1 archived untouched). "
            "Exact universal 2^N Boolean DAG synthesis in total gate-count mode over 6-in/6-out, "
            "7-in/8-out, and 8-in/10-out masked popcount + bit-sliced LUT + SIMD swizzle circuits; "
            "verified universally by checkBitDAG_sound."
        ),
        "scope_disclaimer": "Exact discrete Boolean total-gate count over 2^N truth tables; excludes floating-point dequantization error and hardware warp/SIMD timing.",
        "equivalence_audit_note": "Strictly distinct from Q05 v1 (4..6-in 3..4-out nonlinear mode) and C05 v2 (GF(2) S-box nonlinear mode): Q05 v2 targets total gate count on coupled masked popcount + LUT + SIMD swizzle.",
        "unproved_obligations": [
            "Floating-point quantized GEMM kernels and hardware AVX/PTX latency are outside this discrete Boolean gate-count contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 3, 4, 5. CommunicationSchedule builders (P02 v2, P03 v2, P04 v2)
# ---------------------------------------------------------------------------

def _sim_comm(spec: dict[str, Any], rounds: list[list[tuple[str, int, int, int]]]) -> tuple[bool, int, str | None]:
    nr = spec["num_ranks"]
    nc = spec["num_chunks"]
    edge_cost: dict[tuple[int, int], int] = {}
    for u, v, c in spec["edges"]:
        edge_cost.setdefault((u, v), c)
    if len(rounds) > spec["max_rounds"]:
        return False, 0, f"rounds {len(rounds)} > max_rounds {spec['max_rounds']}"
    tot_tr = sum(len(r) for r in rounds)
    if tot_tr > spec["max_transfers"]:
        return False, 0, f"transfers {tot_tr} > max_transfers {spec['max_transfers']}"

    masks = [list(row) for row in spec["init_masks"]]
    bw_cost = 0
    for ridx, ops in enumerate(rounds):
        s_cnt = Counter()
        r_cnt = Counter()
        for kind, u, v, ch in ops:
            s_cnt[u] += 1
            r_cnt[v] += 1
        if any(c > spec["port_limit"] for c in s_cnt.values()) or any(c > spec["port_limit"] for c in r_cnt.values()):
            return False, 0, f"round {ridx}: port_limit exceeded"
        prev = [list(row) for row in masks]
        sent_tgts: set[tuple[int, int]] = set()
        any_tgts: set[tuple[int, int]] = set()
        for kind, u, v, ch in ops:
            if not (0 <= u < nr and 0 <= v < nr and u != v and 0 <= ch < nc):
                return False, 0, f"round {ridx}: oob op {(kind, u, v, ch)}"
            if (u, v) not in edge_cost:
                return False, 0, f"round {ridx}: missing edge {u}->{v}"
            sm = prev[u][ch]
            if sm == 0:
                return False, 0, f"round {ridx}: empty source mask ({u},{ch})"
            tgt = (v, ch)
            if kind == "send":
                if tgt in any_tgts:
                    return False, 0, f"round {ridx}: conflicting send to {tgt}"
                masks[v][ch] = sm
                sent_tgts.add(tgt)
                any_tgts.add(tgt)
            elif kind == "reduce":
                if tgt in sent_tgts:
                    return False, 0, f"round {ridx}: reduce after send on {tgt}"
                if (masks[v][ch] & sm) != 0:
                    return False, 0, f"round {ridx}: overlapping reduce mask on {tgt}"
                masks[v][ch] |= sm
                any_tgts.add(tgt)
            else:
                return False, 0, f"unknown op kind {kind!r}"
            bw_cost += edge_cost[(u, v)]

    for r in range(nr):
        for ch in range(nc):
            tm = spec["target_masks"][r][ch]
            if tm != 0 and masks[r][ch] != tm:
                return False, 0, f"target mismatch at ({r},{ch}): got {masks[r][ch]} != {tm}"
    return True, spec["alpha"] * len(rounds) + bw_cost, None


def _render_comm_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    nr: int,
    nc: int,
    rounds: list[list[tuple[str, int, int, int]]],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  commsched plan(ranks: {nr}, chunks: {nc}) {{")
    for ops in rounds:
        lines.append("    round {")
        for kind, u, v, ch in ops:
            lines.append(f"      {kind} {u} -> {v} chunk {ch};")
        lines.append("    }")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_p02_v2() -> dict[str, Any]:
    """P02 v2: High-scale hierarchical multi-island ring/tree AllReduce schedules (P=8, 12, 16)."""
    configs = [
        ("P02-v2-1", "INTERMEDIATE", "Tier 3", 2, 4, 4, 6, "2-island x 4 ranks (P=8, C=4) hierarchical AllReduce."),
        ("P02-v2-2", "ADVANCED", "Tier 4", 3, 4, 4, 8, "3-island x 4 ranks (P=12, C=4) hierarchical AllReduce."),
        ("P02-v2-3", "EXPERT", "Frontier", 4, 4, 4, 10, "4-island x 4 ranks (P=16, C=4) hierarchical AllReduce."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_isl, g_sz, nc, alpha, desc in configs:
        nr = n_isl * g_sz
        full_mask = (1 << nr) - 1
        # Topology: intra-island complete bidirectional links (cost=1),
        # inter-island rail bridges (cost=3), cross-island diagonal bypasses (cost=4)
        edges_dict: dict[tuple[int, int], int] = {}
        for isl in range(n_isl):
            base = isl * g_sz
            for i in range(g_sz):
                for j in range(g_sz):
                    if i != j:
                        edges_dict[(base + i, base + j)] = 1
        for isl in range(n_isl):
            nxt = (isl + 1) % n_isl
            prv = (isl - 1) % n_isl
            for l in range(g_sz):
                u = isl * g_sz + l
                for o in (nxt, prv):
                    if o != isl:
                        edges_dict[(u, o * g_sz + l)] = 3
                        edges_dict[(u, o * g_sz + ((l + 1) % g_sz))] = 4
        # Ensure Hamiltonian ring edges exist (already do because (isl*g+g-1)->((isl+1)*g+0) is diagonal cost 4)
        edges = [[u, v, c] for (u, v), c in sorted(edges_dict.items())]
        init_masks = [[1 << r for _ in range(nc)] for r in range(nr)]
        target_masks = [[full_mask for _ in range(nc)] for _ in range(nr)]

        # Baseline: flat single-ring Reduce-to-leader + Broadcast along 0->1->...->P-1->0 (2 chunks at a time = port_limit 2)
        # Wait: even cleaner flat ring RS+AG over 2 chunks per batch -> 2*(P-1) rounds for 2 batches!
        base_rounds: list[list[tuple[str, int, int, int]]] = []
        # Flat ring: for each batch of 2 chunks, do reduce along 0->1->...->P-1 (P-1 rounds) then broadcast (P-1 rounds)
        # Actually pipelined flat ring Reduce-Scatter then All-Gather over P ranks with 1 chunk per step:
        # Let's do standard flat ring AllReduce: each chunk c is reduced around ring ending at rank (c % nr), then broadcast!
        # With port_limit=2, pack 2 chunks per round in reduce phase and 2 chunks per round in broadcast phase:
        for batch_start in range(0, nc, 2):
            batch = list(range(batch_start, min(nc, batch_start + 2)))
            # Reduce along flat ring 0->1->...->P-1->0 into leader = c (for c in batch)
            # Step s = 0..nr-2: rank ((leader + 1 + s) % nr) reduces to ((leader + 2 + s) % nr)
            for s in range(nr - 1):
                rd: list[tuple[str, int, int, int]] = []
                for c in batch:
                    u = (c + 1 + s) % nr
                    v = (c + 2 + s) % nr
                    rd.append(("reduce", u, v, c))
                base_rounds.append(rd)
            # Broadcast from leader = c around ring
            for s in range(nr - 1):
                rd = []
                for c in batch:
                    u = (c + s) % nr
                    v = (c + 1 + s) % nr
                    rd.append(("send", u, v, c))
                base_rounds.append(rd)

        # Reference: Hierarchical 3-phase AllReduce!
        # Phase 1: Intra-island tree reduce to chunk leader l = c % g_sz (2 rounds for g_sz=4, all 4 chunks in parallel?
        # Wait: each local rank has port_limit=2; pack chunks 0,1 in rounds 0..1 and chunks 2,3 in rounds 2..3!)
        ref_rounds: list[list[tuple[str, int, int, int]]] = []
        # Phase 1: Intra-island reduce (2-step binomial tree per chunk, 2 chunks concurrently per round!)
        for batch_start in range(0, nc, 2):
            batch = list(range(batch_start, min(nc, batch_start + 2)))
            # Step 1: (l+1)->(l) and (l+3)->(l+2)
            r1: list[tuple[str, int, int, int]] = []
            r2: list[tuple[str, int, int, int]] = []
            for c in batch:
                l = c % g_sz
                for isl in range(n_isl):
                    b = isl * g_sz
                    r1.append(("reduce", b + (l + 1) % g_sz, b + l, c))
                    r1.append(("reduce", b + (l + 3) % g_sz, b + (l + 2) % g_sz, c))
                    r2.append(("reduce", b + (l + 2) % g_sz, b + l, c))
            ref_rounds.append(r1)
            ref_rounds.append(r2)
        # Phase 2: Inter-island ring AllReduce among island leaders (local lane l = c % g_sz; all 4 lanes are DISJOINT ranks!)
        # Because c=0,1,2,3 have DISTINCT local lanes l=0,1,2,3, ALL 4 chunks run inter-island concurrently using 1 port!
        for s in range(n_isl - 1):
            rd = []
            for c in range(nc):
                l = c % g_sz
                # Reduce across islands into island 0 leader (0*g_sz + l): isl = (1+s)%n_isl -> (2+s)%n_isl?
                # Wait: start from island 1 -> 2 -> ... -> n_isl-1 -> 0!
                u_isl = (1 + s) % n_isl
                v_isl = (2 + s) % n_isl
                rd.append(("reduce", u_isl * g_sz + l, v_isl * g_sz + l, c))
            ref_rounds.append(rd)
        for s in range(n_isl - 1):
            rd = []
            for c in range(nc):
                l = c % g_sz
                u_isl = s % n_isl
                v_isl = (s + 1) % n_isl
                rd.append(("send", u_isl * g_sz + l, v_isl * g_sz + l, c))
            ref_rounds.append(rd)
        # Phase 3: Intra-island binomial broadcast from island leader l = c % g_sz
        for batch_start in range(0, nc, 2):
            batch = list(range(batch_start, min(nc, batch_start + 2)))
            r1 = []
            r2 = []
            for c in batch:
                l = c % g_sz
                for isl in range(n_isl):
                    b = isl * g_sz
                    r1.append(("send", b + l, b + (l + 2) % g_sz, c))
                    r2.append(("send", b + l, b + (l + 1) % g_sz, c))
                    r2.append(("send", b + (l + 2) % g_sz, b + (l + 3) % g_sz, c))
            ref_rounds.append(r1)
            ref_rounds.append(r2)

        max_rounds = min(64, max(len(base_rounds), len(ref_rounds)) + 8)
        max_transfers = min(1024, max(sum(len(r) for r in base_rounds), sum(len(r) for r in ref_rounds)) + 64)
        spec_data = {
            "num_ranks": nr,
            "num_chunks": nc,
            "edges": edges,
            "port_limit": 2,
            "max_rounds": max_rounds,
            "max_transfers": max_transfers,
            "alpha": alpha,
            "init_masks": init_masks,
            "target_masks": target_masks,
        }
        bok, bcost, berr = _sim_comm(spec_data, base_rounds)
        rok, rcost, rerr = _sim_comm(spec_data, ref_rounds)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert rcost < bcost, f"{cid}: ref {rcost} >= base {bcost}"

        # Negative fixture: drop last round
        inv_rounds = ref_rounds[:-1]
        iok, _, _ = _sim_comm(spec_data, inv_rounds)
        assert not iok, f"{cid} invalid unexpectedly passed"

        cobj = _case_obj(
            cid, diff, tier, bcost, rcost, spec_data,
            f"{desc} Flat-ring baseline takes {len(base_rounds)} rounds (cost {bcost}); hierarchical "
            f"3-phase tree+bridge reference takes {len(ref_rounds)} rounds (cost {rcost}). "
            "Open for overlapped pipelined intra/inter-island AllReduce discovery.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_comm_sbean("P02", 2, cid, "none", nr, nc, base_rounds),
            "reference_sbean": _render_comm_sbean("P02", 2, cid, "baseline", nr, nc, ref_rounds),
            "invalid_sbean": _render_comm_sbean("P02", 2, cid, "baseline", nr, nc, inv_rounds),
            "invalid_reason": "Truncated final intra-island broadcast round leaves ranks with incomplete AllReduce masks; must be rejected by Lean.",
        })

    return {
        "race_id": "P02",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "primary",
        "domain": "ml",
        "domain_key": "distributed_training",
        "family_label": "Distributed training",
        "impact_area": "faster_hierarchical_allreduce",
        "title": "Hierarchical multi-island ring and tree AllReduce schedules (v2)",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "work_unit": "Modelled collective communication cost (alpha * rounds + directed link bytes)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/P02/v1/challenge.toml",
        "semantic_verifier_status": "tile_plan_only",
        "summary": "Schedule multi-chunk AllReduce collectives across hierarchical 2-, 3-, and 4-island GPU fabrics (P=8, 12, 16) with fast intra-island links and expensive inter-island bridges.",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL P02 v1 (v1 archived untouched; v1 was flat 6/8/10-rank AllGather). "
            "Full multi-chunk AllReduce (reduce + send) across 8, 12, and 16 ranks grouped into 4-rank NVLink islands "
            "(intra-island cost 1, inter-island rail cost 3, cross-rail bypass cost 4, port_limit=2); verified universally "
            "for exact algebraic sum conservation by checkCommSchedule_sound."
        ),
        "scope_disclaimer": "Discrete BSP alpha-beta collective scheduling abstraction only; does not prove floating-point reduction rounding or NCCL hardware timing.",
        "equivalence_audit_note": "Distinct from P02 v1 (flat AllGather), P03 v2 (asymmetric MoE all-to-all), and P04 v2 (overlapped RS+AG): P02 v2 models hierarchical multi-island full AllReduce up to P=16.",
        "unproved_obligations": [
            "Floating-point reduction non-associativity and hardware NCCL/NVSHMEM latency are outside this exact-integer BSP contract.",
        ],
        "cases": cases_wrapped,
    }


def _dijkstra_path(nr: int, adj: dict[int, list[tuple[int, int]]], src: int, dst: int, *, unit_hops: bool = False) -> list[int]:
    dist = [10**9] * nr
    parent = [-1] * nr
    dist[src] = 0
    pq = [(0, src)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        if u == dst:
            break
        for v, w in adj[u]:
            nd = d + (1 if unit_hops else w)
            if nd < dist[v]:
                dist[v] = nd
                parent[v] = u
                heapq.heappush(pq, (nd, v))
    path = []
    cur = dst
    while cur != -1:
        path.append(cur)
        cur = parent[cur]
    path.reverse()
    assert path[0] == src and path[-1] == dst
    return path


def _build_p03_v2() -> dict[str, Any]:
    """P03 v2: Asymmetric all-to-all MoE dispatch/combine schedules on heterogeneous 2D torus+shortcut links."""
    configs = [
        ("P03-v2-1", "INTERMEDIATE", "Tier 3", 2, 4, 12, 6, 3031, "2x4 heterogeneous torus (P=8, C=12) asymmetric MoE dispatch+combine."),
        ("P03-v2-2", "ADVANCED", "Tier 4", 2, 5, 15, 7, 3032, "2x5 heterogeneous torus (P=10, C=15) asymmetric MoE dispatch+combine."),
        ("P03-v2-3", "EXPERT", "Frontier", 3, 4, 16, 8, 3033, "3x4 heterogeneous torus (P=12, C=16) asymmetric MoE dispatch+combine."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, rows, cols, nc, alpha, seed, desc in configs:
        rng = random.Random(seed)
        nr = rows * cols
        edges_dict: dict[tuple[int, int], int] = {}
        for r in range(rows):
            for c in range(cols):
                u = r * cols + c
                # East (fast, cost 1), West (slower, cost 2)
                edges_dict[(u, r * cols + (c + 1) % cols)] = 1
                edges_dict[(u, r * cols + (c - 1) % cols)] = 2
                # South / North (cost 3 / 2)
                if rows > 1:
                    edges_dict[(u, ((r + 1) % rows) * cols + c)] = 3
                    edges_dict[(u, ((r - 1) % rows) * cols + c)] = 2
                # Express diagonal (cost 2 or 3)
                d_v = ((r + 1) % rows) * cols + (c + 1) % cols
                if d_v != u:
                    edges_dict[(u, d_v)] = 2 if (r + c) % 2 == 0 else 3
                d_v2 = ((r + 1) % rows) * cols + (c + 2) % cols
                if d_v2 != u and (u, d_v2) not in edges_dict:
                    edges_dict[(u, d_v2)] = 4
        edges = [[u, v, w] for (u, v), w in sorted(edges_dict.items())]
        adj: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for u, v, w in edges:
            adj[u].append((v, w))

        init_masks = [[0 for _ in range(nc)] for _ in range(nr)]
        target_masks = [[0 for _ in range(nc)] for _ in range(nr)]

        # First half of chunks: asymmetric MoE dispatch (1 source -> 2..3 remote target experts)
        # Second half of chunks: asymmetric MoE combine (3 source ranks -> 1 target home rank via reduce)
        dispatch_specs: list[tuple[int, int, list[int]]] = []  # (chunk, src, dsts)
        combine_specs: list[tuple[int, list[int], int]] = []   # (chunk, srcs, dst)
        n_disp = nc // 2
        for ch in range(n_disp):
            src = (ch * 3 + rng.randint(0, nr - 1)) % nr
            init_masks[src][ch] = 1 << src
            k_dst = 2 if ch % 2 == 0 else 3
            cands = [r for r in range(nr) if r != src]
            dsts = rng.sample(cands, k_dst)
            for d in dsts:
                target_masks[d][ch] = 1 << src
            dispatch_specs.append((ch, src, dsts))
        for ch in range(n_disp, nc):
            dst = (ch * 5 + rng.randint(0, nr - 1)) % nr
            cands = [r for r in range(nr) if r != dst]
            srcs = sorted(rng.sample(cands, 3))
            mask = 0
            for s in srcs:
                init_masks[s][ch] = 1 << s
                mask |= 1 << s
            target_masks[dst][ch] = mask
            combine_specs.append((ch, srcs, dst))

        # Helper to greedily pack transfer sequences into BSP rounds respecting port_limit=2
        def _pack_transfers(tasks_chains: list[list[tuple[str, int, int, int]]], *, max_per_round: int) -> list[list[tuple[str, int, int, int]]]:
            # Each chain is an ordered sequence of ops for one (chunk, flow); for combine reduces,
            # we schedule chains respecting mask availability via live state simulation!
            # Wait: simplest rock-solid approach: simulate live masks and schedule ready ops!
            live = [list(row) for row in init_masks]
            pending: list[list[tuple[str, int, int, int]]] = [list(ch_ops) for ch_ops in tasks_chains if ch_ops]
            rounds: list[list[tuple[str, int, int, int]]] = []
            while any(pending):
                rd: list[tuple[str, int, int, int]] = []
                s_cnt: Counter[int] = Counter()
                r_cnt: Counter[int] = Counter()
                sent_tgts: set[tuple[int, int]] = set()
                any_tgts: set[tuple[int, int]] = set()
                cur_masks = [list(row) for row in live]
                progressed = False
                for chain in pending:
                    if not chain:
                        continue
                    if len(rd) >= max_per_round:
                        break
                    kind, u, v, ch = chain[0]
                    if s_cnt[u] >= 2 or r_cnt[v] >= 2:
                        continue
                    sm = live[u][ch]
                    if sm == 0:
                        continue
                    tgt = (v, ch)
                    if kind == "send":
                        if tgt in any_tgts or cur_masks[v][ch] != 0:
                            continue
                        cur_masks[v][ch] = sm
                        sent_tgts.add(tgt)
                        any_tgts.add(tgt)
                    else:
                        if tgt in sent_tgts or (cur_masks[v][ch] & sm) != 0:
                            continue
                        cur_masks[v][ch] |= sm
                        any_tgts.add(tgt)
                    rd.append((kind, u, v, ch))
                    s_cnt[u] += 1
                    r_cnt[v] += 1
                    chain.pop(0)
                    progressed = True
                assert progressed, f"{cid}: scheduler stalled!"
                live = cur_masks
                rounds.append(rd)
            return rounds

        # Baseline: unit-hop paths (ignoring expensive links!), serialized conservatively (max 2 ops/round)
        base_chains: list[list[tuple[str, int, int, int]]] = []
        for ch, src, dsts in dispatch_specs:
            # Independent unicast to each dst? Careful: don't overwrite already-populated intermediate!
            # Instead route sequential chain src -> dst0 -> dst1 -> dst2 so each node is visited cleanly
            cur = src
            seen_nodes = {src}
            ops: list[tuple[str, int, int, int]] = []
            for d in dsts:
                path = _dijkstra_path(nr, adj, cur, d, unit_hops=True)
                for a, b in zip(path, path[1:]):
                    if b not in seen_nodes:
                        ops.append(("send", a, b, ch))
                        seen_nodes.add(b)
                cur = d
            base_chains.append(ops)
        for ch, srcs, dst in combine_specs:
            # For each source, route to dst with reduce (avoiding colliding intermediate masks by chaining srcs)
            # Route src0 -> src1 -> src2 -> dst using reduce at src1, src2, dst and send along empty intermediate hops!
            # Wait: easiest valid exact combine: chain srcs[0] -> ... -> srcs[1] -> ... -> srcs[2] -> ... -> dst,
            # using `reduce` at EVERY hop! Since mask(dst_hop) starts 0 on empty hops, `0 | sm = sm` and `dst_hop & sm == 0`!
            # Even better: as long as no node is visited twice with the same source bit, `reduce` ALWAYS works on empty or disjoint nodes!
            # To guarantee no self-overlap when path revisits a node, use simple sequential 1-source-at-a-time? No, a bit stays at visited nodes!
            # Cleanest guaranteed-disjoint combine: build a spanning tree rooted at `dst` (BFS tree from dst in reversed graph!),
            # then reduce bottom-up from the 3 sources toward `dst`! Each edge in the tree is traversed AT MOST ONCE!
            rev_adj: dict[int, list[tuple[int, int]]] = defaultdict(list)
            for u, v, w in edges:
                rev_adj[v].append((u, w))
            # Unit-hop BFS tree rooted at dst for baseline
            dist_b = {dst: 0}
            par_b: dict[int, int] = {}
            q = [dst]
            while q:
                x = q.pop(0)
                for prev_u, _w in rev_adj[x]:
                    if prev_u not in dist_b:
                        dist_b[prev_u] = dist_b[x] + 1
                        par_b[prev_u] = x
                        q.append(prev_u)
            # Collect tree edges needed by srcs, ordered deepest-first (leaves -> root)
            active_nodes = set(srcs)
            tree_edges: list[tuple[int, int]] = []
            visited_e: set[tuple[int, int]] = set()
            for s in srcs:
                u = s
                while u != dst:
                    p = par_b[u]
                    if (u, p) not in visited_e:
                        visited_e.add((u, p))
                        tree_edges.append((u, p))
                    u = p
            tree_edges.sort(key=lambda e: -dist_b[e[0]])
            # Emit one chain per level? No, emit in deepest-first order as a single chain so children finish before parent!
            base_chains.append([("reduce", u, p, ch) for u, p in tree_edges])

        base_rounds = _pack_transfers(base_chains, max_per_round=2)

        # Reference: cost-weighted Dijkstra tree for both dispatch & combine + full port-limit=2 parallel packing!
        ref_chains: list[list[tuple[str, int, int, int]]] = []
        for ch, src, dsts in dispatch_specs:
            # Cost-weighted shortest-path tree rooted at src
            dist_r = [10**9] * nr
            par_r = [-1] * nr
            dist_r[src] = 0
            pq = [(0, src)]
            while pq:
                d, u = heapq.heappop(pq)
                if d > dist_r[u]:
                    continue
                for v, w in adj[u]:
                    if d + w < dist_r[v]:
                        dist_r[v] = d + w
                        par_r[v] = u
                        heapq.heappush(pq, (d + w, v))
            # Collect tree edges covering all dsts, ordered shallowest-first (root -> leaves)
            used_edges: set[tuple[int, int]] = set()
            for d in dsts:
                cur = d
                while cur != src:
                    p = par_r[cur]
                    used_edges.add((p, cur))
                    cur = p
            ordered = sorted(used_edges, key=lambda e: dist_r[e[0]])
            ref_chains.append([("send", p, c_node, ch) for p, c_node in ordered])

        for ch, srcs, dst in combine_specs:
            rev_adj2: dict[int, list[tuple[int, int]]] = defaultdict(list)
            for u, v, w in edges:
                rev_adj2[v].append((u, w))
            dist_r = [10**9] * nr
            par_r = [-1] * nr
            dist_r[dst] = 0
            pq = [(0, dst)]
            while pq:
                d, u = heapq.heappop(pq)
                if d > dist_r[u]:
                    continue
                for prev_u, w in rev_adj2[u]:
                    if d + w < dist_r[prev_u]:
                        dist_r[prev_u] = d + w
                        par_r[prev_u] = u
                        heapq.heappush(pq, (d + w, prev_u))
            used_edges2: set[tuple[int, int]] = set()
            for s in srcs:
                cur = s
                while cur != dst:
                    p = par_r[cur]
                    used_edges2.add((cur, p))
                    cur = p
            ordered2 = sorted(used_edges2, key=lambda e: -dist_r[e[0]])
            ref_chains.append([("reduce", u, p, ch) for u, p in ordered2])

        ref_rounds = _pack_transfers(ref_chains, max_per_round=nr * 2)

        max_rounds = min(64, max(len(base_rounds), len(ref_rounds)) + 8)
        max_transfers = min(1024, max(sum(len(r) for r in base_rounds), sum(len(r) for r in ref_rounds)) + 64)
        spec_data = {
            "num_ranks": nr,
            "num_chunks": nc,
            "edges": edges,
            "port_limit": 2,
            "max_rounds": max_rounds,
            "max_transfers": max_transfers,
            "alpha": alpha,
            "init_masks": init_masks,
            "target_masks": target_masks,
        }
        bok, bcost, berr = _sim_comm(spec_data, base_rounds)
        rok, rcost, rerr = _sim_comm(spec_data, ref_rounds)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert rcost < bcost, f"{cid}: ref {rcost} >= base {bcost}"

        inv_rounds = ref_rounds[:-1]
        iok, _, _ = _sim_comm(spec_data, inv_rounds)
        assert not iok, f"{cid} invalid unexpectedly passed"

        cobj = _case_obj(
            cid, diff, tier, bcost, rcost, spec_data,
            f"{desc} Unit-hop serialized baseline takes {len(base_rounds)} rounds (cost {bcost}); "
            f"cost-weighted tree + port-packed reference takes {len(ref_rounds)} rounds (cost {rcost}). "
            "Open for joint Steiner-tree and congestion-aware multi-path MoE schedule optimization.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_comm_sbean("P03", 2, cid, "none", nr, nc, base_rounds),
            "reference_sbean": _render_comm_sbean("P03", 2, cid, "baseline", nr, nc, ref_rounds),
            "invalid_sbean": _render_comm_sbean("P03", 2, cid, "baseline", nr, nc, inv_rounds),
            "invalid_reason": "Dropped final combine/dispatch round leaves target expert chunks undelivered; must be rejected by Lean.",
        })

    return {
        "race_id": "P03",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "primary",
        "domain": "ml",
        "domain_key": "distributed_training",
        "family_label": "Distributed training",
        "impact_area": "faster_moe_alltoall_communication",
        "title": "Asymmetric MoE all-to-all dispatch and combine on heterogeneous links (v2)",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "work_unit": "Modelled collective communication cost (alpha * rounds + directed link bytes)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/P03/v1/challenge.toml",
        "semantic_verifier_status": "tile_plan_only",
        "summary": "Schedule asymmetric MoE token-dispatch broadcasts and sparse expert-combine reductions over heterogeneous 2D torus + express-link fabrics (P=8, 10, 12).",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL P03 v1 (v1 archived untouched; v1 duplicated uniform AllGather). "
            "Combines asymmetric personalized multi-target dispatch (send) and sparse 3-source expert combine (reduce) "
            "over asymmetric directional link costs (1..4) on 2x4, 2x5, and 3x4 torus+express topologies; verified universally "
            "by checkCommSchedule_sound."
        ),
        "scope_disclaimer": "Discrete BSP alpha-beta collective scheduling abstraction only; excludes floating-point MoE gating and NCCL kernel timing.",
        "equivalence_audit_note": "Strictly distinct from P03 v1 (uniform AllGather), P02 v2 (full AllReduce), and P04 v2 (RS+AG): P03 v2 models asymmetric personalized dispatch+partial-combine on heterogeneous directional tori.",
        "unproved_obligations": [
            "Floating-point MoE routing weights and hardware AllToAll latency are outside this exact-integer BSP contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_p04_v2() -> dict[str, Any]:
    """P04 v2: Multi-phase Reduce-Scatter + All-Gather overlapped collective schedules (P=8, 10, 12)."""
    configs = [
        ("P04-v2-1", "INTERMEDIATE", "Tier 3", 8, 4, 6, "P=8 (2x4 islands), C=16 (8 RS + 8 AG) overlapped ZeRO-3 collective."),
        ("P04-v2-2", "ADVANCED", "Tier 4", 10, 5, 7, "P=10 (2x5 islands), C=20 (10 RS + 10 AG) overlapped ZeRO-3 collective."),
        ("P04-v2-3", "EXPERT", "Frontier", 12, 4, 8, "P=12 (3x4 islands), C=24 (12 RS + 12 AG) overlapped ZeRO-3 collective."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nr, isl_sz, alpha, desc in configs:
        nc = 2 * nr
        full_mask = (1 << nr) - 1
        # Heterogeneous chordal ring: ring edges cost 1 (intra-island) or 3 (inter-island);
        # +/-2 chords cost 2 (intra-island) or 4 (inter-island); +/-3 chords cost 3
        edges_dict: dict[tuple[int, int], int] = {}
        for u in range(nr):
            for step in (1, -1, 2, -2, 3, -3):
                v = (u + step) % nr
                if u == v:
                    continue
                same_isl = (u // isl_sz) == (v // isl_sz)
                if abs(step) == 1:
                    cost = 1 if same_isl else 3
                elif abs(step) == 2:
                    cost = 2 if same_isl else 4
                else:
                    cost = 3 if same_isl else 4
                edges_dict[(u, v)] = min(cost, edges_dict.get((u, v), 999))
        edges = [[u, v, w] for (u, v), w in sorted(edges_dict.items())]

        # Chunks 0..nr-1: ReduceScatter (every rank r holds 1<<r; rank c must end with full_mask for chunk c)
        # Chunks nr..2*nr-1: AllGather (rank c-nr holds 1<<(c-nr); every rank r must end with 1<<(c-nr) for chunk c)
        init_masks = [[0 for _ in range(nc)] for _ in range(nr)]
        target_masks = [[0 for _ in range(nc)] for _ in range(nr)]
        for r in range(nr):
            for c in range(nr):
                init_masks[r][c] = 1 << r
            target_masks[r][r] = full_mask
            init_masks[r][nr + r] = 1 << r
            for c in range(nr):
                target_masks[r][nr + c] = 1 << c

        # Baseline: sequential non-overlapped ring RS (nr-1 rounds) THEN ring AG (nr-1 rounds) -> 2*(nr-1) rounds!
        base_rounds: list[list[tuple[str, int, int, int]]] = []
        for s in range(nr - 1):
            rd_rs: list[tuple[str, int, int, int]] = []
            for r in range(nr):
                ch = (r - s - 1) % nr
                rd_rs.append(("reduce", r, (r + 1) % nr, ch))
            base_rounds.append(rd_rs)
        for s in range(nr - 1):
            rd_ag: list[tuple[str, int, int, int]] = []
            for r in range(nr):
                ch = nr + ((r - s) % nr)
                rd_ag.append(("send", r, (r + 1) % nr, ch))
            base_rounds.append(rd_ag)

        # Reference: dual-port overlapped RS (clockwise) + AG (counter-clockwise) in just (nr-1) rounds!
        ref_rounds: list[list[tuple[str, int, int, int]]] = []
        for s in range(nr - 1):
            rd: list[tuple[str, int, int, int]] = []
            for r in range(nr):
                ch_rs = (r - s - 1) % nr
                rd.append(("reduce", r, (r + 1) % nr, ch_rs))
                ch_ag = nr + ((r + s) % nr)
                rd.append(("send", r, (r - 1) % nr, ch_ag))
            ref_rounds.append(rd)

        max_rounds = min(64, max(len(base_rounds), len(ref_rounds)) + 8)
        max_transfers = min(1024, max(sum(len(r) for r in base_rounds), sum(len(r) for r in ref_rounds)) + 64)
        spec_data = {
            "num_ranks": nr,
            "num_chunks": nc,
            "edges": edges,
            "port_limit": 2,
            "max_rounds": max_rounds,
            "max_transfers": max_transfers,
            "alpha": alpha,
            "init_masks": init_masks,
            "target_masks": target_masks,
        }
        bok, bcost, berr = _sim_comm(spec_data, base_rounds)
        rok, rcost, rerr = _sim_comm(spec_data, ref_rounds)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert rcost < bcost, f"{cid}: ref {rcost} >= base {bcost}"

        inv_rounds = ref_rounds[:-1]
        iok, _, _ = _sim_comm(spec_data, inv_rounds)
        assert not iok, f"{cid} invalid unexpectedly passed"

        cobj = _case_obj(
            cid, diff, tier, bcost, rcost, spec_data,
            f"{desc} Sequential RS-then-AG baseline takes {len(base_rounds)} rounds (cost {bcost}); "
            f"overlapped dual-port ring reference takes {len(ref_rounds)} rounds (cost {rcost}). "
            "Open for chordal-shortcut + hierarchical multi-phase RS/AG overlap discovery.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_comm_sbean("P04", 2, cid, "none", nr, nc, base_rounds),
            "reference_sbean": _render_comm_sbean("P04", 2, cid, "baseline", nr, nc, ref_rounds),
            "invalid_sbean": _render_comm_sbean("P04", 2, cid, "baseline", nr, nc, inv_rounds),
            "invalid_reason": "Dropped final overlapped RS+AG round leaves partial gradient reductions and missing weight shards; must be rejected by Lean.",
        })

    return {
        "race_id": "P04",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "primary",
        "domain": "ml",
        "domain_key": "distributed_training",
        "family_label": "Distributed training",
        "impact_area": "faster_fsdp_zero_collectives",
        "title": "Multi-phase overlapped ReduceScatter and AllGather collective schedules (v2)",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "work_unit": "Modelled collective communication cost (alpha * rounds + directed link bytes)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/P04/v1/challenge.toml",
        "semantic_verifier_status": "tile_plan_only",
        "summary": "Jointly schedule concurrent gradient ReduceScatter and next-layer weight AllGather collectives across heterogeneous chordal-island rings (P=8, 10, 12; C=16, 20, 24).",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL P04 v1 (v1 archived untouched; v1 was single-phase RS). "
            "Couples P gradient ReduceScatter chunks with P weight AllGather chunks simultaneously on 8-, 10-, and 12-rank "
            "heterogeneous multi-island chordal rings (ring + +/-2/+/-3 chords, port_limit=2); verified universally "
            "by checkCommSchedule_sound."
        ),
        "scope_disclaimer": "Discrete BSP alpha-beta collective scheduling abstraction only; excludes floating-point FSDP arithmetic and hardware timing.",
        "equivalence_audit_note": "Distinct from P04 v1 (single-phase RS), P02 v2 (full AllReduce), and P03 v2 (asymmetric MoE): P04 v2 couples simultaneous RS + AG across 2P chunks on chordal multi-island rings.",
        "unproved_obligations": [
            "Floating-point FSDP gradient accumulation and hardware NCCL overlap latency are outside this discrete BSP contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 6. PolyDAGApprox builder (ML063 v2)
# ---------------------------------------------------------------------------

def _build_ml063_v2() -> dict[str, Any]:
    """ML063 v2: Wide-domain multi-output composite inv_sqrt + smooth_clip + spectral_filter DAGs."""
    case_defs = [
        {
            "case_id": "ML063-v2-1", "difficulty": "INTERMEDIATE", "difficulty_tier": "Tier 3",
            "dlo": 30, "dhi": 100, "en": 22, "ed": 1000, "deg": 5, "odd_only": False, "reject_low_deg": 2,
            "targets": ["inv_sqrt", "smooth_clip"],
            "fns": [lambda x: x ** (-0.5), lambda x: x / (1.0 + abs(x))],
            "desc": "2-output coupled inv_sqrt + smooth_clip on [0.30, 1.00] (eps=0.022).",
        },
        {
            "case_id": "ML063-v2-2", "difficulty": "ADVANCED", "difficulty_tier": "Tier 4",
            "dlo": 25, "dhi": 100, "en": 24, "ed": 1000, "deg": 6, "odd_only": False, "reject_low_deg": 2,
            "targets": [
                "inv_sqrt",
                "smooth_clip",
                {"kind": "spectral_filter", "param_num": 1, "param_den": 3},
            ],
            "fns": [lambda x: x ** (-0.5), lambda x: x / (1.0 + abs(x)), lambda x: x / (x * x + 1.0 / 3.0)],
            "desc": "3-output coupled inv_sqrt + smooth_clip + spectral_filter(1/3) on [0.25, 1.00] (eps=0.024).",
        },
        {
            "case_id": "ML063-v2-3", "difficulty": "EXPERT", "difficulty_tier": "Frontier",
            "dlo": 22, "dhi": 100, "en": 26, "ed": 1000, "deg": 6, "odd_only": False, "reject_low_deg": 2,
            "targets": [
                "inv_sqrt",
                "smooth_clip",
                {"kind": "spectral_filter", "param_num": 1, "param_den": 3},
                {"kind": "spectral_filter", "param_num": 1, "param_den": 5},
            ],
            "fns": [
                lambda x: x ** (-0.5),
                lambda x: x / (1.0 + abs(x)),
                lambda x: x / (x * x + 1.0 / 3.0),
                lambda x: x / (x * x + 0.2),
            ],
            "desc": "4-output coupled inv_sqrt + smooth_clip + spectral_filter(1/3, 1/5) on [0.22, 1.00] (eps=0.026).",
        },
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cd in case_defs:
        cid = cd["case_id"]
        spec = _make_poly_spec(cd["dlo"], cd["dhi"], cd["en"], cd["ed"], cd["targets"], work_scale=10000, max_ivs=256)
        bn, bo = _build_shifted_multi_poly_dag(
            cd["fns"], cd["dlo"] / 100.0, cd["dhi"] / 100.0, cd["deg"],
            shared_ps=False, odd_only=False, denom=1000,
        )
        rn, ro = _build_shifted_multi_poly_dag(
            cd["fns"], cd["dlo"] / 100.0, cd["dhi"] / 100.0, cd["deg"],
            shared_ps=True, odd_only=False, denom=1000,
        )
        bok, bc, biv = _polydag_verify_intervals(spec, bn, bo)
        rok, rc, riv = _polydag_verify_intervals(spec, rn, ro)
        assert bok, f"{cid}: baseline failed interval check (ivs={biv})"
        assert rok, f"{cid}: reference failed interval check (ivs={riv})"
        assert 3 <= rc < bc, f"{cid}: require 3 <= ref({rc}) < base({bc})"
        ln, lo = _build_shifted_multi_poly_dag(
            cd["fns"], cd["dlo"] / 100.0, cd["dhi"] / 100.0, cd["reject_low_deg"],
            shared_ps=True, odd_only=False, denom=1000,
        )
        lok, _, _ = _polydag_verify_intervals(spec, ln, lo)
        assert not lok, f"{cid}: low-degree polynomial unexpectedly passed!"

        inv_nodes = [{"kind": "var"}, {"kind": "const", "num": 0, "den": 1}]
        inv_outs = [1] * len(cd["targets"])
        iok, _, _ = _polydag_verify_intervals(spec, inv_nodes, inv_outs)
        assert not iok, f"{cid}: negative fixture unexpectedly passed!"

        mod_base = f"ml063_{cid.lower().replace('-', '_')}_base"
        mod_ref = f"ml063_{cid.lower().replace('-', '_')}_ref"
        mod_bad = f"ml063_{cid.lower().replace('-', '_')}_bad"
        cobj = _case_obj(
            cid, cd["difficulty"], cd["difficulty_tier"], bc, rc, spec,
            f"{cd['desc']} Unshared monomial baseline uses {bc} muls ({biv} intervals); shared "
            f"Paterson-Stockmeyer reference uses {rc} muls ({riv} intervals). Open for multi-output "
            "polynomial DAG sharing and composition discovery.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_polydag_sbean("ML063", 2, cid, mod_base, bn, bo, parent="none"),
            "reference_sbean": _render_polydag_sbean("ML063", 2, cid, mod_ref, rn, ro, parent="baseline"),
            "invalid_sbean": _render_polydag_sbean("ML063", 2, cid, mod_bad, inv_nodes, inv_outs, parent="none"),
            "invalid_reason": "Constant zero polynomial violates certified supremum error bound; must be rejected by Lean.",
        })

    return {
        "race_id": "ML063",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "matrix_mult_linalg",
        "family_label": "Matrix Multiplication & Linear Algebra",
        "impact_area": "faster_composite_spectral_activations",
        "title": "Composite reciprocal-sqrt, smooth-clip, and spectral-filter polynomial DAGs (v2)",
        "checker_family": "PolyDAGApprox",
        "lean_module": "RaceToZero.Families.PolyDAGApprox",
        "lean_theorem": "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
        "alg_block": "poly_dag_approx",
        "alg_submode": "composite_multi_output",
        "work_unit": "Scalar/matrix multiplications (mul DAG nodes)",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ML063/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Jointly approximate reciprocal-sqrt x^(-1/2), smooth activation x/(1+|x|), and ridge spectral filters x/(x^2+lam) on wide domains [0.30..0.22, 1] in one shared polynomial DAG.",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL ML063 v1 (v1 archived untouched; v1 was loose single-output sign_one). "
            "Multi-output exact-rational PolyDAGApprox coupling inv_sqrt + smooth_clip + spectral_filter(1/3, 1/5) over "
            "[0.30, 1] (eps=0.022), [0.25, 1] (eps=0.024), and [0.22, 1] (eps=0.026); verified universally by checkPolyDAGApprox_sound."
        ),
        "scope_disclaimer": "Exact rational scalar polynomial DAG supremum approximation; excludes floating-point rounding and GPU kernel runtime.",
        "equivalence_audit_note": "Strictly distinct from ML013 v2 (pure spectral banks on [0,1]), ML029 v2 (symmetric odd [-1,1]), and ML064 v2 (single-output inv_sqrt): ML063 v2 couples heterogeneous inv_sqrt + smooth_clip + spectral filters in one shared DAG.",
        "unproved_obligations": [
            "IEEE-754 rounding error and GPU matrix-polynomial runtime are outside this exact-rational supremum contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 7. FusionRematDAG builder (ML086 v2)
# ---------------------------------------------------------------------------

def _make_ml086_v2_gqa_dag(n_blocks: int) -> list[FusionNodeSpec]:
    """Deep checkpointed GQA (2 Q-head groups sharing K/V) + RMSNorm + SwiGLU fwd+bwd DAG."""
    nodes: list[FusionNodeSpec] = []

    def add(deps: list[int], size: int, remat: int, *, is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(FusionNodeSpec(nid, tuple(sorted(set(deps))), size, remat, is_in, is_out))
        return nid

    # 6 shared layer weights
    gamma = add([], 2, 0, is_in=True)
    w_q0 = add([], 2, 0, is_in=True)
    w_q1 = add([], 2, 0, is_in=True)
    w_kv = add([], 2, 0, is_in=True)
    w_gate = add([], 3, 0, is_in=True)
    w_up = add([], 3, 0, is_in=True)

    xs = [add([], 3, 0, is_in=True) for _ in range(n_blocks)]
    dos = [add([], 3, 0, is_in=True) for _ in range(n_blocks)]

    invs: list[int] = []
    xns: list[int] = []
    kvs: list[int] = []
    a0s: list[int] = []
    a1s: list[int] = []

    # Forward pass across all blocks (6 nodes per block)
    for i in range(n_blocks):
        inv = add([xs[i]], 1, 2)
        xn = add([xs[i], inv, gamma], 3, 3)
        kv = add([xn, w_kv], 2, 4)              # shared GQA KV projection
        a0 = add([xn, kv, w_q0], 2, 4)          # Q-head group 0 attention
        a1 = add([xn, kv, w_q1], 2, 4)          # Q-head group 1 attention
        _y = add([a0, a1, w_gate, w_up], 3, 5, is_out=True)  # fused SwiGLU output
        invs.append(inv)
        xns.append(xn)
        kvs.append(kv)
        a0s.append(a0)
        a1s.append(a1)

    # Reverse-order backward pass (3 nodes per block: dAttn+dKV, dX, shared dW accumulator)
    dw_acc: int | None = None
    for i in range(n_blocks - 1, -1, -1):
        dkv = add([dos[i], a0s[i], a1s[i], kvs[i]], 2, 4)
        _dx = add([dos[i], dkv, invs[i], gamma], 3, 4, is_out=True)
        dw = add([dos[i], xns[i], dkv] + ([] if dw_acc is None else [dw_acc]), 2, 4, is_out=(i == 0))
        dw_acc = dw

    # Total nodes = 6 + 11 * n_blocks -> n_blocks=4,5,6 gives 50, 61, 72 nodes!
    return nodes


def _build_ml086_v2() -> dict[str, Any]:
    load_u, store_u = 3, 2
    configs = [
        ("ML086-v2-1", "INTERMEDIATE", "Tier 3", 4, 16, "4-block GQA+RMSNorm+SwiGLU fwd+bwd (50 nodes, SRAM cap=16)."),
        ("ML086-v2-2", "ADVANCED", "Tier 4", 5, 17, "5-block GQA+RMSNorm+SwiGLU fwd+bwd (61 nodes, SRAM cap=17)."),
        ("ML086-v2-3", "EXPERT", "Frontier", 6, 18, "6-block GQA+RMSNorm+SwiGLU fwd+bwd (72 nodes, SRAM cap=18)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nb, cap, desc in configs:
        nodes = _make_ml086_v2_gqa_dag(nb)
        b_instrs, b_cost, _ = _schedule_naive_eager(nodes, cap, load_u, store_u)
        r_instrs, r_cost, r_stats = _pick_best_smart_schedule(nodes, cap, load_u, store_u)
        lb_io = sum(n.size for n in nodes if n.is_input) * load_u + sum(n.size for n in nodes if n.is_output) * store_u
        assert lb_io + 60 < r_cost < b_cost, f"{cid}: floor={lb_io} ref={r_cost} base={b_cost}"
        max_instrs = min(1024, max(len(b_instrs), len(r_instrs)) + 80)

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
            race_id="ML086",
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_unit_cost=load_u,
            store_unit_cost=store_u,
            nodes=tuple(nodes),
        )
        ok_bad, _, _, _ = simulate_fusion_remat_dag(fcase, bad_instrs)
        assert not ok_bad, f"{cid}: negative fixture unexpectedly passed!"

        cobj = _case_obj(
            cid, diff, tier, b_cost, r_cost, spec_data,
            f"{desc} Trivial unique-IO floor is {lb_io}. Eager-spill baseline achieves {b_cost}; "
            f"Belady+remat reference achieves {r_cost} (gap_vs_floor={r_cost - lb_io}, "
            f"recompute_cost_sum={r_stats['recompute_cost_sum']}). Open for joint topological reordering and rematerialization.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_fusion_sbean("ML086", 2, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_fusion_sbean("ML086", 2, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_fusion_sbean("ML086", 2, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Dropped required output store(); incomplete activation/gradient output residency must be rejected by Lean.",
        })

    return {
        "race_id": "ML086",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "training_megakernels",
        "family_label": "Transformer Training & AD",
        "impact_area": "cheaper_gqa_checkpointed_training",
        "title": "Deep checkpointed GQA, RMSNorm, and SwiGLU activation-rematerialization DAG (v2)",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": "default",
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML086/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Schedule deep 50-, 61-, and 72-node checkpointed Grouped-Query Attention (shared KV across dual Q groups) + RMSNorm + SwiGLU forward and reverse-order backward DAGs under tight SRAM caps.",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL ML086 v1 (v1 archived untouched; v1 hit mandatory-IO floor at 18..30 nodes). "
            "Scales to 50, 61, and 72 nodes with shared GQA KV projections, dual Q-head attention paths, fused SwiGLU, "
            "reverse-order backward gradient accumulation, and asymmetric HBM costs (load=3, store=2) under tight SRAM caps 16..18."
        ),
        "scope_disclaimer": "Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute scheduling abstraction only; excludes floating-point autodiff and GPU kernel latency.",
        "equivalence_audit_note": "Strictly distinct from ML086 v1 (18..30 nodes) and ML051 v2 (51/63/75-node residual+SwiGLU with load=2,store=2): ML086 v2 couples dual Q-head GQA sharing KV tensors with asymmetric load=3,store=2 costs across 50/61/72 nodes.",
        "unproved_obligations": [
            "Floating-point GQA/SwiGLU autodiff numerics and GPU kernel runtime are outside this discrete weighted-SRAM contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 8, 9, 10. JointCommComputeSchedule builders (ML084 v2, ML087 v2, ML097 v2)
# ---------------------------------------------------------------------------

def _render_cc_sbean_v(
    race_id: str,
    spec_version: int,
    case_id: str,
    mod_name: str,
    spec: dict[str, Any],
    events: list[dict[str, Any]],
    *,
    parent: str,
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(
        f"  comm_comp_schedule main(ranks: {spec['num_ranks']}, chunks: {spec['num_chunks']}, tasks: {spec['num_tasks']}) {{"
    )
    for ev in events:
        if ev["kind"] == "send":
            lines.append(
                f"    send({ev['src']} -> {ev['dst']}, chunk: {ev['chunk']}, start: {ev['start_slot']}, dur: {ev['dur']});"
            )
        else:
            lines.append(
                f"    exec(rank: {ev['rank']}, task: {ev['task_id']}, start: {ev['start_slot']}, dur: {ev['dur']});"
            )
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _cc_list_schedule(
    spec: dict[str, Any],
    actions: list[tuple[str, ...]],
    *,
    overlapped: bool,
) -> list[dict[str, Any]]:
    """Deterministic discrete-event scheduler supporting multi-slot compute (compute_slots>=2) and port_limit>=2."""
    nr = spec["num_ranks"]
    port_lim = spec["port_limit"]
    comp_lim = spec["compute_slots"]
    csizes = spec.get("chunk_sizes") or [1] * spec["num_chunks"]
    edge_map: dict[tuple[int, int], tuple[int, int]] = {}
    for u, v, lat, bw in spec["edges"]:
        edge_map.setdefault((u, v), (lat, bw))
    tasks_by_id = {t["id"]: t for t in spec["tasks"]}

    chunk_ready: dict[tuple[int, int], int] = {(r, c): 0 for r, c in spec["init_chunks"]}
    task_done: dict[int, int] = {}
    send_occ: list[dict[int, int]] = [defaultdict(int) for _ in range(nr)]
    recv_occ: list[dict[int, int]] = [defaultdict(int) for _ in range(nr)]
    comp_occ: list[dict[int, int]] = [defaultdict(int) for _ in range(nr)]

    events: list[dict[str, Any]] = []
    global_cursor = 0

    for act in actions:
        if act[0] == "send":
            u, v, c = int(act[1]), int(act[2]), int(act[3])
            lat, bw = edge_map[(u, v)]
            dur = max(1, lat + bw * csizes[c])
            earliest = chunk_ready[(u, c)] if overlapped else max(global_cursor, chunk_ready[(u, c)])
            t = earliest
            while True:
                if all(send_occ[u][tt] + 1 <= port_lim and recv_occ[v][tt] + 1 <= port_lim for tt in range(t, t + dur)):
                    break
                t += 1
            for tt in range(t, t + dur):
                send_occ[u][tt] += 1
                recv_occ[v][tt] += 1
            end_t = t + dur
            if (v, c) not in chunk_ready or end_t < chunk_ready[(v, c)]:
                chunk_ready[(v, c)] = end_t
            events.append({"kind": "send", "src": u, "dst": v, "chunk": c, "start_slot": t, "dur": dur})
            global_cursor = max(global_cursor, end_t)
        else:
            tid = int(act[1])
            tk = tasks_by_id[tid]
            r = tk["rank"]
            dur = tk["min_dur"]
            cslots = tk["compute_slots"]
            dep_t = 0
            for ch in tk["deps_chunks"]:
                dep_t = max(dep_t, chunk_ready[(r, ch)])
            for dt in tk["deps_tasks"]:
                dep_t = max(dep_t, task_done[dt])
            earliest = dep_t if overlapped else max(global_cursor, dep_t)
            t = earliest
            while True:
                if all(comp_occ[r][tt] + cslots <= comp_lim for tt in range(t, t + dur)):
                    break
                t += 1
            for tt in range(t, t + dur):
                comp_occ[r][tt] += cslots
            end_t = t + dur
            task_done[tid] = end_t
            for oc in tk["out_chunks"]:
                if (r, oc) not in chunk_ready or end_t < chunk_ready[(r, oc)]:
                    chunk_ready[(r, oc)] = end_t
            events.append({"kind": "exec", "rank": r, "task_id": tid, "start_slot": t, "dur": dur})
            global_cursor = max(global_cursor, end_t)
    return events


def _verify_cc_open_headroom(cid: str, spec: dict[str, Any], ref_ms: int) -> dict[str, int]:
    """Verify mathematically that NO trivial single-rank compute/egress/ingress/critical-path bound equals ref_ms."""
    assert spec["compute_slots"] >= 2, f"{cid}: compute_slots must be >= 2 to prevent trivial rank-compute LB!"
    nr = spec["num_ranks"]
    # 1. Rank compute area bound: ceil(sum(min_dur * cslots) / compute_slots)
    rank_area = [0] * nr
    for t in spec["tasks"]:
        rank_area[t["rank"]] += t["min_dur"] * t["compute_slots"]
    compute_lb = max((a + spec["compute_slots"] - 1) // spec["compute_slots"] for a in rank_area)

    # 2. Pure task-DAG critical path bound (ignoring link congestion, using min shortest-path transfer time)
    csizes = spec.get("chunk_sizes") or [1] * spec["num_chunks"]
    min_edge_by_rank_out = [10**9] * nr
    adj_c: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    for u, v, lat, bw in spec["edges"]:
        adj_c[u].append((v, lat, bw))
        min_edge_by_rank_out[u] = min(min_edge_by_rank_out[u], lat + bw)

    def _min_transfer(src: int, dst: int, ch: int) -> int:
        if src == dst:
            return 0
        dist = [10**9] * nr
        dist[src] = 0
        pq = [(0, src)]
        while pq:
            d, u = heapq.heappop(pq)
            if d > dist[u]:
                continue
            for v, lat, bw in adj_c[u]:
                w = max(1, lat + bw * csizes[ch])
                if d + w < dist[v]:
                    dist[v] = d + w
                    heapq.heappush(pq, (d + w, v))
        return dist[dst]

    # Earliest possible arrival ignoring port/compute contention
    c_early: dict[tuple[int, int], int] = {(r, c): 0 for r, c in spec["init_chunks"]}
    t_early: dict[int, int] = {}
    for _ in range(spec["num_tasks"] + 4):
        changed = False
        for t in spec["tasks"]:
            tid = t["id"]
            r = t["rank"]
            est = 0
            ready = True
            for dt in t["deps_tasks"]:
                if dt not in t_early:
                    ready = False
                    break
                est = max(est, t_early[dt])
            if not ready:
                continue
            for ch in t["deps_chunks"]:
                best_arr = 10**9
                for (sr, sc), st in c_early.items():
                    if sc == ch:
                        best_arr = min(best_arr, st + _min_transfer(sr, r, ch))
                if best_arr >= 10**8:
                    ready = False
                    break
                est = max(est, best_arr)
            if not ready:
                continue
            fin = est + t["min_dur"]
            if tid not in t_early or fin < t_early[tid]:
                t_early[tid] = fin
                changed = True
                for oc in t["out_chunks"]:
                    if (r, oc) not in c_early or fin < c_early[(r, oc)]:
                        c_early[(r, oc)] = fin
        if not changed:
            break
    cp_lb = max([t_early.get(tid, 0) for tid in spec["target_tasks"]] + [0])

    # Ensure strictly non-star init_chunks (every rank owns >= 1 init chunk)
    init_owners = {r for r, _ in spec["init_chunks"]}
    assert len(init_owners) == nr, f"{cid}: init_chunks must be multi-source across all {nr} ranks (got {init_owners})"
    assert ref_ms > compute_lb, f"{cid}: ref_ms={ref_ms} not strictly above compute_lb={compute_lb}"
    assert ref_ms > cp_lb, f"{cid}: ref_ms={ref_ms} not strictly above cp_lb={cp_lb}"
    return {"compute_lb": compute_lb, "cp_lb": cp_lb}


def _shortest_cc_path(spec: dict[str, Any], src: int, dst: int, ch: int) -> list[int]:
    nr = spec["num_ranks"]
    csz = spec["chunk_sizes"][ch]
    adj: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for u, v, lat, bw in spec["edges"]:
        adj[u].append((v, max(1, lat + bw * csz)))
    dist = [10**9] * nr
    par = [-1] * nr
    dist[src] = 0
    pq = [(0, src)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        if u == dst:
            break
        for v, w in adj[u]:
            if d + w < dist[v]:
                dist[v] = d + w
                par[v] = u
                heapq.heappush(pq, (d + w, v))
    path = []
    cur = dst
    while cur != -1:
        path.append(cur)
        cur = par[cur]
    path.reverse()
    return path


def _build_ml084_v2() -> dict[str, Any]:
    """ML084 v2: Multi-source non-star MoE dispatch/compute/combine overlap (compute_slots=2, port_limit=2)."""
    configs = [
        ("ML084-v2-1", "INTERMEDIATE", "Tier 3", 2, 2, "4-rank 2x2 torus+diag multi-source MoE overlap (slots=2, ports=2)."),
        ("ML084-v2-2", "ADVANCED", "Tier 4", 2, 3, "6-rank 2x3 torus multi-source MoE overlap (slots=2, ports=2)."),
        ("ML084-v2-3", "EXPERT", "Frontier", 2, 4, "8-rank 2x4 torus multi-source MoE overlap (slots=2, ports=2)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, rows, cols, desc in configs:
        nr = rows * cols
        edges_d: dict[tuple[int, int], tuple[int, int]] = {}
        for r in range(rows):
            for c in range(cols):
                u = r * cols + c
                # Horizontal fast links (lat=1, bw=1)
                e1 = r * cols + (c + 1) % cols
                e2 = r * cols + (c - 1) % cols
                if e1 != u:
                    edges_d[(u, e1)] = (1, 1)
                if e2 != u:
                    edges_d[(u, e2)] = (1, 1)
                # Vertical slower links (lat=2, bw=1)
                v1 = ((r + 1) % rows) * cols + c
                if v1 != u:
                    edges_d[(u, v1)] = (2, 1)
                # Asymmetric diagonal link (lat=2, bw=2) giving multi-path routing choice!
                dv = ((r + 1) % rows) * cols + (c + 1) % cols
                if dv != u and (u, dv) not in edges_d:
                    edges_d[(u, dv)] = (2, 2)
        edges = [[u, v, lat, bw] for (u, v), (lat, bw) in sorted(edges_d.items())]

        # Each rank r owns 2 initial token micro-batches: chunk 2*r (size 2) and chunk 2*r+1 (size 3)
        # Expert outputs: chunks 2*nr + 2*r and 2*nr + 2*r + 1
        num_chunks = 4 * nr
        chunk_sizes = [2 if (i % 2 == 0) else 3 for i in range(num_chunks)]
        init_chunks = [[r, 2 * r] for r in range(nr)] + [[r, 2 * r + 1] for r in range(nr)]

        # Routing targets: chunk 2*r -> expert rank (r + 1) % nr; chunk 2*r+1 -> expert rank (r + cols + 1) % nr (2 hops!)
        # Tasks per rank (4 tasks/rank -> 4*nr tasks total):
        #   tid 0..nr-1:      local pre-gate/norm (1 slot, dur 3+(r%2)) on local chunk 2*r
        #   tid nr..2*nr-1:   expert GEMM A (2 slots, dur 5+(r%3)) on remote incoming chunk 2*srcA -> out 2*nr+2*r
        #   tid 2*nr..3*nr-1: expert GEMM B (1 slot, dur 6+(r%2)) on remote incoming chunk 2*srcB+1 -> out 2*nr+2*r+1
        #   tid 3*nr..4*nr-1: final combine (2 slots, dur 4+(r%2)) requiring BOTH combined chunks returning to rank r + pre-gate!
        tasks: list[dict[str, Any]] = []
        dst_a = {r: (r + 1) % nr for r in range(nr)}
        dst_b = {r: (r + cols + 1) % nr if (r + cols + 1) % nr != r else (r + 2) % nr for r in range(nr)}
        src_for_a = {v: k for k, v in dst_a.items()}
        src_for_b = {v: k for k, v in dst_b.items()}

        for r in range(nr):
            tasks.append({
                "id": r, "rank": r, "deps_chunks": [2 * r], "deps_tasks": [],
                "min_dur": 3 + (r % 2), "out_chunks": [], "compute_slots": 1,
            })
        for r in range(nr):
            sa = src_for_a[r]
            tasks.append({
                "id": nr + r, "rank": r, "deps_chunks": [2 * sa], "deps_tasks": [],
                "min_dur": 5 + (r % 3), "out_chunks": [2 * nr + 2 * r], "compute_slots": 2,
            })
        for r in range(nr):
            sb = src_for_b[r]
            tasks.append({
                "id": 2 * nr + r, "rank": r, "deps_chunks": [2 * sb + 1], "deps_tasks": [],
                "min_dur": 6 + (r % 2), "out_chunks": [2 * nr + 2 * r + 1], "compute_slots": 1,
            })
        target_tasks: list[int] = []
        target_chunks: list[list[int]] = []
        for r in range(nr):
            exp_a_rank = dst_a[r]
            exp_b_rank = dst_b[r]
            c_back_a = 2 * nr + 2 * exp_a_rank
            c_back_b = 2 * nr + 2 * exp_b_rank + 1
            tasks.append({
                "id": 3 * nr + r, "rank": r,
                "deps_chunks": [c_back_a, c_back_b], "deps_tasks": [r],
                "min_dur": 4 + (r % 2), "out_chunks": [], "compute_slots": 2,
            })
            target_tasks.append(3 * nr + r)
            target_chunks.append([r, c_back_a])
            target_chunks.append([r, c_back_b])

        spec_data = {
            "num_ranks": nr,
            "num_chunks": num_chunks,
            "num_tasks": 4 * nr,
            "port_limit": 2,
            "compute_slots": 2,
            "max_events": 160,
            "max_makespan": 500,
            "chunk_sizes": chunk_sizes,
            "edges": edges,
            "tasks": tasks,
            "init_chunks": init_chunks,
            "target_chunks": target_chunks,
            "target_tasks": target_tasks,
        }

        # Build action list: dispatch sends -> local+expert tasks -> combine sends -> final tasks
        actions: list[tuple[str, ...]] = []
        # Dispatch A and B along shortest paths
        for r in range(nr):
            pa = _shortest_cc_path(spec_data, r, dst_a[r], 2 * r)
            for u, v in zip(pa, pa[1:]):
                actions.append(("send", str(u), str(v), str(2 * r)))
            pb = _shortest_cc_path(spec_data, r, dst_b[r], 2 * r + 1)
            for u, v in zip(pb, pb[1:]):
                actions.append(("send", str(u), str(v), str(2 * r + 1)))
        for r in range(nr):
            actions.append(("exec", str(r)))
        for r in range(nr):
            actions.append(("exec", str(nr + r)))
            actions.append(("exec", str(2 * nr + r)))
        # Combine back to home ranks
        for r in range(nr):
            exp_a_rank = dst_a[r]
            c_back_a = 2 * nr + 2 * exp_a_rank
            pa2 = _shortest_cc_path(spec_data, exp_a_rank, r, c_back_a)
            for u, v in zip(pa2, pa2[1:]):
                actions.append(("send", str(u), str(v), str(c_back_a)))
            exp_b_rank = dst_b[r]
            c_back_b = 2 * nr + 2 * exp_b_rank + 1
            pb2 = _shortest_cc_path(spec_data, exp_b_rank, r, c_back_b)
            for u, v in zip(pb2, pb2[1:]):
                actions.append(("send", str(u), str(v), str(c_back_b)))
        for r in range(nr):
            actions.append(("exec", str(3 * nr + r)))

        # Reference order: interleave pre-gate + dispatch + expert GEMM + combine so list scheduler overlaps well,
        # while still leaving genuine headroom (e.g., suboptimal tie-breaking / ordering of 2-slot vs 1-slot tasks & hops)!
        ref_actions: list[tuple[str, ...]] = []
        for r in range(nr):
            ref_actions.append(("exec", str(r)))
        for r in range(nr):
            pa = _shortest_cc_path(spec_data, r, dst_a[r], 2 * r)
            for u, v in zip(pa, pa[1:]):
                ref_actions.append(("send", str(u), str(v), str(2 * r)))
            pb = _shortest_cc_path(spec_data, r, dst_b[r], 2 * r + 1)
            for u, v in zip(pb, pb[1:]):
                ref_actions.append(("send", str(u), str(v), str(2 * r + 1)))
        # Deliberately schedule 2-slot expert GEMM A before 1-slot B (good overlap, not globally optimal packing!)
        for r in range(nr):
            ref_actions.append(("exec", str(nr + r)))
        for r in range(nr):
            ref_actions.append(("exec", str(2 * nr + r)))
        for r in range(nr):
            exp_a_rank = dst_a[r]
            c_back_a = 2 * nr + 2 * exp_a_rank
            for u, v in zip(_shortest_cc_path(spec_data, exp_a_rank, r, c_back_a), _shortest_cc_path(spec_data, exp_a_rank, r, c_back_a)[1:]):
                ref_actions.append(("send", str(u), str(v), str(c_back_a)))
            exp_b_rank = dst_b[r]
            c_back_b = 2 * nr + 2 * exp_b_rank + 1
            for u, v in zip(_shortest_cc_path(spec_data, exp_b_rank, r, c_back_b), _shortest_cc_path(spec_data, exp_b_rank, r, c_back_b)[1:]):
                ref_actions.append(("send", str(u), str(v), str(c_back_b)))
        for r in range(nr):
            ref_actions.append(("exec", str(3 * nr + r)))

        base_evs = _cc_list_schedule(spec_data, actions, overlapped=False)
        ref_evs = _cc_list_schedule(spec_data, ref_actions, overlapped=True)
        bok, bms, berr = _sim_cc(spec_data, base_evs)
        rok, rms, rerr = _sim_cc(spec_data, ref_evs)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert rms < bms, f"{cid}: ref {rms} >= base {bms}"
        lbs = _verify_cc_open_headroom(cid, spec_data, rms)

        inv_evs = ref_evs[:-1]
        iok, _, _ = _sim_cc(spec_data, inv_evs)
        assert not iok, f"{cid} invalid unexpectedly passed"

        mod = f"ml084_{cid.lower().replace('-', '_')}"
        cobj = _case_obj(
            cid, diff, tier, bms, rms, spec_data,
            f"{desc} Serialized baseline makespan={bms}; list-scheduled overlapped reference makespan={rms} "
            f"(strictly above compute_area_lb={lbs['compute_lb']} and critical_path_lb={lbs['cp_lb']}). "
            "Open for joint multi-path routing and heterogeneous 2-slot compute co-scheduling.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_cc_sbean_v("ML084", 2, cid, f"{mod}_base", spec_data, base_evs, parent="none"),
            "reference_sbean": _render_cc_sbean_v("ML084", 2, cid, f"{mod}_ref", spec_data, ref_evs, parent="baseline"),
            "invalid_sbean": _render_cc_sbean_v("ML084", 2, cid, f"{mod}_bad", spec_data, inv_evs, parent="baseline"),
            "invalid_reason": "Dropped final combine task leaves target_tasks incomplete; must be rejected by Lean.",
        })

    return {
        "race_id": "ML084",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "distributed_moe",
        "family_label": "Distributed MoE & Collective Scheduling",
        "impact_area": "faster_moe_comm_compute_overlap",
        "title": "Multi-source non-star MoE dispatch, expert compute, and combine overlap (v2)",
        "checker_family": "JointCommComputeSchedule",
        "lean_module": "RaceToZero.Families.JointCommComputeSchedule",
        "lean_theorem": "RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound",
        "alg_block": "comm_comp_schedule",
        "alg_submode": "moe_multi_source_overlap",
        "work_unit": "Discrete-event schedule makespan (slots)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML084/v1/challenge.toml",
        "semantic_verifier_status": "tile_plan_only",
        "summary": "Co-schedule multi-source multi-hop MoE token dispatch, heterogeneous 1-slot/2-slot expert compute kernels, and return combine over 2D torus+diagonal fabrics (P=4, 6, 8; port_limit=2, compute_slots=2).",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL ML084 v1 (v1 archived untouched; v1 had compute_slots=1 and hit rank-compute LB). "
            "Multi-source non-star 2D torus+diagonal topology across 4, 6, and 8 ranks with port_limit=2, compute_slots=2, "
            "mixed 1-slot/2-slot expert tasks, and 2-hop dispatch/combine paths; reference makespan strictly exceeds compute-area "
            "and critical-path lower bounds. Verified universally by checkCommCompSchedule_sound."
        ),
        "scope_disclaimer": "Discrete-event overlapped send/exec makespan model only; excludes floating-point MoE numerics and real cluster timing.",
        "equivalence_audit_note": "Strictly distinct from ML084 v1 (compute_slots=1 single-hop ring) and ML087/ML097 v2: ML084 v2 models multi-source 2D-torus MoE dispatch/combine with mixed 1/2-slot compute packing.",
        "unproved_obligations": [
            "Floating-point MoE arithmetic and hardware NCCL/CUDA-stream timing are outside this discrete-event makespan contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_ml087_v2() -> dict[str, Any]:
    """ML087 v2: Pipelined FSDP gradient-bucket overlap with asymmetric rank latencies & multi-owner shards."""
    configs = [
        ("ML087-v2-1", "INTERMEDIATE", "Tier 3", 4, 3, "4-rank 3-layer FSDP multi-owner shard & grad-bucket overlap (slots=2, ports=2)."),
        ("ML087-v2-2", "ADVANCED", "Tier 4", 6, 3, "6-rank 3-layer FSDP multi-owner shard & grad-bucket overlap (slots=2, ports=2)."),
        ("ML087-v2-3", "EXPERT", "Frontier", 8, 2, "8-rank 2-layer FSDP multi-owner shard & grad-bucket overlap (slots=2, ports=2)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nr, n_layers, desc in configs:
        # Chordal ring with asymmetric link latencies/bandwidths
        edges_d: dict[tuple[int, int], tuple[int, int]] = {}
        for u in range(nr):
            edges_d[(u, (u + 1) % nr)] = (1, 1)
            edges_d[(u, (u - 1) % nr)] = (2, 1)
            if nr >= 4:
                c2 = (u + 2) % nr
                if c2 != u and (u, c2) not in edges_d:
                    edges_d[(u, c2)] = (2, 2)
                c2b = (u - 2) % nr
                if c2b != u and (u, c2b) not in edges_d:
                    edges_d[(u, c2b)] = (3, 1)
        edges = [[u, v, lat, bw] for (u, v), (lat, bw) in sorted(edges_d.items())]

        # Chunks:
        #   Layer l=0..L-1 weight shards: chunks l*nr + r owned initially by rank r (multi-owner!)
        #   Layer l=0..L-1 gradient buckets: chunks (L + l)*nr + r produced by rank r's bwd task
        # To keep event count compact and fast in Lean (<= 160 events):
        #   In each layer l, rank r needs the weight shard owned by peer p1 = (r + 1 + l) % nr AND peer p2 = (r + 2) % nr!
        #   After fwd+bwd on rank r, rank r produces grad bucket (L+l)*nr + r and sends it to shard owner p1!
        #   Final optimizer step on rank r requires all incoming grad buckets for layers 0..L-1!
        num_chunks = 2 * n_layers * nr
        chunk_sizes = [2 if (i % 3 != 0) else 3 for i in range(num_chunks)]
        init_chunks = [[r, l * nr + r] for l in range(n_layers) for r in range(nr)]

        tasks: list[dict[str, Any]] = []
        # For each layer l and rank r:
        #   fwd_id = (2*l)*nr + r       (1 slot, asymmetric dur = 3 + ((r + l) % 3))
        #   bwd_id = (2*l + 1)*nr + r   (2 slots, asymmetric dur = 5 + ((2*r + l) % 3), outputs grad chunk (L+l)*nr + r)
        # Plus final optimizer step opt_id = 2*L*nr + r (1 slot, dur 3 + (r % 2))
        for l in range(n_layers):
            for r in range(nr):
                p1 = (r + 1 + l) % nr
                if p1 == r:
                    p1 = (r + 1) % nr
                p2 = (r + 2) % nr
                if p2 == r or p2 == p1:
                    p2 = (r + nr - 1) % nr
                w_local = l * nr + r
                w_p1 = l * nr + p1
                w_p2 = l * nr + p2
                fwd_id = (2 * l) * nr + r
                deps_t_fwd = [] if l == 0 else [(2 * (l - 1)) * nr + r]
                tasks.append({
                    "id": fwd_id, "rank": r,
                    "deps_chunks": sorted({w_local, w_p1, w_p2}),
                    "deps_tasks": deps_t_fwd,
                    "min_dur": 3 + ((r + l) % 3),
                    "out_chunks": [],
                    "compute_slots": 1,
                })
            for r in range(nr):
                fwd_id = (2 * l) * nr + r
                bwd_id = (2 * l + 1) * nr + r
                grad_ch = (n_layers + l) * nr + r
                deps_t_bwd = [fwd_id] if l == 0 else [fwd_id, (2 * (l - 1) + 1) * nr + r]
                tasks.append({
                    "id": bwd_id, "rank": r,
                    "deps_chunks": [],
                    "deps_tasks": deps_t_bwd,
                    "min_dur": 5 + ((2 * r + l) % 3),
                    "out_chunks": [grad_ch],
                    "compute_slots": 2,
                })

        # Grad bucket routing: rank r sends grad chunk (L+l)*nr + r to owner dest = (r + 1 + l) % nr (or (r+1)%nr)
        grad_dest: dict[tuple[int, int], int] = {}
        incoming_grads: dict[int, list[int]] = defaultdict(list)
        for l in range(n_layers):
            for r in range(nr):
                d = (r + 1 + l) % nr
                if d == r:
                    d = (r + 1) % nr
                gch = (n_layers + l) * nr + r
                grad_dest[(l, r)] = d
                incoming_grads[d].append(gch)

        target_tasks: list[int] = []
        target_chunks: list[list[int]] = []
        for r in range(nr):
            opt_id = 2 * n_layers * nr + r
            glist = sorted(incoming_grads[r])
            tasks.append({
                "id": opt_id, "rank": r,
                "deps_chunks": glist,
                "deps_tasks": [(2 * (n_layers - 1) + 1) * nr + r],
                "min_dur": 3 + (r % 2),
                "out_chunks": [],
                "compute_slots": 1,
            })
            target_tasks.append(opt_id)
            for gc in glist:
                target_chunks.append([r, gc])

        spec_data = {
            "num_ranks": nr,
            "num_chunks": num_chunks,
            "num_tasks": len(tasks),
            "port_limit": 2,
            "compute_slots": 2,
            "max_events": 256,
            "max_makespan": 800,
            "chunk_sizes": chunk_sizes,
            "edges": edges,
            "tasks": tasks,
            "init_chunks": init_chunks,
            "target_chunks": target_chunks,
            "target_tasks": target_tasks,
        }

        def _layer_weight_sends(l: int) -> list[tuple[str, ...]]:
            out: list[tuple[str, ...]] = []
            # Each weight chunk l*nr + owner must reach every rank r that needs it
            needed_by: dict[int, list[int]] = defaultdict(list)
            for r in range(nr):
                tk = tasks[(2 * l) * nr + r]
                for ch in tk["deps_chunks"]:
                    owner = ch - l * nr
                    if owner != r:
                        needed_by[owner].append(r)
            for owner, dsts in sorted(needed_by.items()):
                ch = l * nr + owner
                # Send via shortest path from owner to each dst (avoid duplicating edges already delivering ch)
                has_ch = {owner}
                for d in dsts:
                    path = _shortest_cc_path(spec_data, owner, d, ch)
                    for u, v in zip(path, path[1:]):
                        if v not in has_ch:
                            out.append(("send", str(u), str(v), str(ch)))
                            has_ch.add(v)
            return out

        def _layer_grad_sends(l: int) -> list[tuple[str, ...]]:
            out: list[tuple[str, ...]] = []
            for r in range(nr):
                d = grad_dest[(l, r)]
                gch = (n_layers + l) * nr + r
                path = _shortest_cc_path(spec_data, r, d, gch)
                for u, v in zip(path, path[1:]):
                    out.append(("send", str(u), str(v), str(gch)))
            return out

        # Baseline: non-overlapped layer-by-layer (all weight gathers -> fwd -> bwd -> grad sends -> next layer)
        base_actions: list[tuple[str, ...]] = []
        for l in range(n_layers):
            base_actions.extend(_layer_weight_sends(l))
            for r in range(nr):
                base_actions.append(("exec", str((2 * l) * nr + r)))
            for r in range(nr):
                base_actions.append(("exec", str((2 * l + 1) * nr + r)))
            base_actions.extend(_layer_grad_sends(l))
        for r in range(nr):
            base_actions.append(("exec", str(2 * n_layers * nr + r)))

        # Reference: pipelined prefetch of next-layer weight shards overlapped with current fwd/bwd & grad buckets!
        ref_actions: list[tuple[str, ...]] = []
        ref_actions.extend(_layer_weight_sends(0))
        for l in range(n_layers):
            for r in range(nr):
                ref_actions.append(("exec", str((2 * l) * nr + r)))
            if l + 1 < n_layers:
                ref_actions.extend(_layer_weight_sends(l + 1))
            for r in range(nr):
                ref_actions.append(("exec", str((2 * l + 1) * nr + r)))
            ref_actions.extend(_layer_grad_sends(l))
        for r in range(nr):
            ref_actions.append(("exec", str(2 * n_layers * nr + r)))

        base_evs = _cc_list_schedule(spec_data, base_actions, overlapped=False)
        ref_evs = _cc_list_schedule(spec_data, ref_actions, overlapped=True)
        spec_data["max_events"] = min(1024, max(len(base_evs), len(ref_evs)) + 64)
        spec_data["max_makespan"] = max(ev["start_slot"] + ev["dur"] for ev in base_evs) + 100

        bok, bms, berr = _sim_cc(spec_data, base_evs)
        rok, rms, rerr = _sim_cc(spec_data, ref_evs)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert rms < bms, f"{cid}: ref {rms} >= base {bms}"
        lbs = _verify_cc_open_headroom(cid, spec_data, rms)

        inv_evs = ref_evs[:-1]
        iok, _, _ = _sim_cc(spec_data, inv_evs)
        assert not iok, f"{cid} invalid unexpectedly passed"

        mod = f"ml087_{cid.lower().replace('-', '_')}"
        cobj = _case_obj(
            cid, diff, tier, bms, rms, spec_data,
            f"{desc} Non-overlapped FSDP baseline makespan={bms}; 1-layer prefetch overlapped reference "
            f"makespan={rms} (strictly above compute_area_lb={lbs['compute_lb']} and critical_path_lb={lbs['cp_lb']}). "
            "Open for multi-layer prefetch, chordal multi-path routing, and straggler-aware co-scheduling.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_cc_sbean_v("ML087", 2, cid, f"{mod}_base", spec_data, base_evs, parent="none"),
            "reference_sbean": _render_cc_sbean_v("ML087", 2, cid, f"{mod}_ref", spec_data, ref_evs, parent="baseline"),
            "invalid_sbean": _render_cc_sbean_v("ML087", 2, cid, f"{mod}_bad", spec_data, inv_evs, parent="baseline"),
            "invalid_reason": "Dropped final optimizer step leaves target_tasks incomplete; must be rejected by Lean.",
        })

    return {
        "race_id": "ML087",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "distributed_training",
        "family_label": "Distributed Training & FSDP",
        "impact_area": "faster_fsdp_grad_bucket_overlap",
        "title": "Pipelined FSDP gradient-bucket overlap with asymmetric rank latencies (v2)",
        "checker_family": "JointCommComputeSchedule",
        "lean_module": "RaceToZero.Families.JointCommComputeSchedule",
        "lean_theorem": "RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound",
        "alg_block": "comm_comp_schedule",
        "alg_submode": "fsdp_grad_bucket_overlap",
        "work_unit": "Discrete-event schedule makespan (slots)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML087/v1/challenge.toml",
        "semantic_verifier_status": "tile_plan_only",
        "summary": "Overlap multi-owner FSDP weight-shard prefetching, asymmetric-latency forward/backward kernels, and gradient-bucket routing across 4-, 6-, and 8-rank chordal rings (port_limit=2, compute_slots=2).",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL ML087 v1 (v1 archived untouched; v1 hit compute_slots=1 rank-compute LB). "
            "3-layer FSDP weight-gather + fwd(1-slot) + bwd(2-slot) + grad-bucket scatter + optimizer step across 4, 6, and 8 ranks "
            "with multi-owner shards, asymmetric link latencies, and straggler rank compute skew; reference makespan strictly exceeds "
            "compute-area and critical-path lower bounds. Verified universally by checkCommCompSchedule_sound."
        ),
        "scope_disclaimer": "Discrete-event overlapped send/exec makespan model only; excludes floating-point FSDP numerics and hardware NCCL timing.",
        "equivalence_audit_note": "Strictly distinct from ML087 v1 (compute_slots=1 ring), ML084 v2 (MoE 2D torus), and ML097 v2 (hierarchical NVLink+IB): ML087 v2 models 3-layer pipelined FSDP with straggler compute skew.",
        "unproved_obligations": [
            "Floating-point gradient precision and hardware FSDP wall-clock runtime are outside this discrete-event contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_ml097_v2() -> dict[str, Any]:
    """ML097 v2: Hierarchical NVLink+IB dual-source TP+EP joint comm/compute overlap."""
    configs = [
        ("ML097-v2-1", "INTERMEDIATE", "Tier 3", 2, 3, "2-node x 3 GPUs (P=6) NVLink+IB dual-source TP+EP overlap."),
        ("ML097-v2-2", "ADVANCED", "Tier 4", 2, 4, "2-node x 4 GPUs (P=8) NVLink+IB dual-source TP+EP overlap."),
        ("ML097-v2-3", "EXPERT", "Frontier", 3, 4, "3-node x 4 GPUs (P=12) NVLink+IB dual-source TP+EP overlap."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_nodes, g_sz, desc in configs:
        nr = n_nodes * g_sz
        edges_d: dict[tuple[int, int], tuple[int, int]] = {}
        # Fast intra-node NVLink clique (lat=1, bw=1)
        for nd in range(n_nodes):
            base = nd * g_sz
            for i in range(g_sz):
                for j in range(g_sz):
                    if i != j:
                        edges_d[(base + i, base + j)] = (1, 1)
        # Slower inter-node InfiniBand rails: primary rail (lat=3, bw=2), cross-rail backup (lat=4, bw=2)
        for nd in range(n_nodes):
            for other in range(n_nodes):
                if other == nd:
                    continue
                for l in range(g_sz):
                    u = nd * g_sz + l
                    edges_d[(u, other * g_sz + l)] = (3, 2)
                    edges_d[(u, other * g_sz + ((l + 1) % g_sz))] = (4, 2)
        edges = [[u, v, lat, bw] for (u, v), (lat, bw) in sorted(edges_d.items())]

        # Dual-source multi-rank chunks (4 chunks per rank):
        #   chunks 0..nr-1:        TP shard chunks (size 2), exchanged intra-node to neighbor (l+1)%g_sz
        #   chunks nr..2*nr-1:     EP token batch A (size 2 or 3), sent cross-node to direct rail ((nd+1)%n_nodes)*g_sz + l
        #   chunks 2*nr..3*nr-1:   EP token batch B (size 2 or 3), sent cross-node to cross-rail ((nd+1)%n_nodes)*g_sz + (l+1)%g_sz
        #   chunks 3*nr..4*nr-1:   EP expert outputs (size 2), returned cross-node to home rank!
        num_chunks = 4 * nr
        chunk_sizes = [2 if (i % 3 != 1) else 3 for i in range(num_chunks)]
        init_chunks = (
            [[r, r] for r in range(nr)]
            + [[r, nr + r] for r in range(nr)]
            + [[r, 2 * nr + r] for r in range(nr)]
        )

        tp_peer = {nd * g_sz + l: nd * g_sz + ((l + 1) % g_sz) for nd in range(n_nodes) for l in range(g_sz)}
        ep_dst_a = {
            nd * g_sz + l: ((nd + 1) % n_nodes) * g_sz + l
            for nd in range(n_nodes) for l in range(g_sz)
        }
        ep_dst_b = {
            nd * g_sz + l: ((nd + 1) % n_nodes) * g_sz + ((l + 1) % g_sz)
            for nd in range(n_nodes) for l in range(g_sz)
        }
        tp_src = {v: k for k, v in tp_peer.items()}
        ep_src_a = {v: k for k, v in ep_dst_a.items()}
        ep_src_b = {v: k for k, v in ep_dst_b.items()}

        # Tasks per rank (4 tasks/rank):
        #   tid 0..nr-1:      TP-Attention (1 slot, dur 4+(r%2)) requiring local chunk r + intra-node peer TP chunk tp_src[r]
        #   tid nr..2*nr-1:   EP-Expert A (2 slots, dur 5+(r%3)) requiring cross-node EP A chunk nr+ep_src_a[r] -> out 3*nr+r
        #   tid 2*nr..3*nr-1: EP-Expert B (1 slot, dur 5+(r%2)) requiring cross-node EP B chunk 2*nr+ep_src_b[r]
        #   tid 3*nr..4*nr-1: Fused TP+EP Merge (2 slots, dur 4+(r%2)) requiring TP-Attn r, EP-Expert B r, and returned EP output 3*nr+ep_dst_a[r]
        tasks: list[dict[str, Any]] = []
        target_tasks: list[int] = []
        target_chunks: list[list[int]] = []
        for r in range(nr):
            tasks.append({
                "id": r, "rank": r,
                "deps_chunks": sorted({r, tp_src[r]}),
                "deps_tasks": [],
                "min_dur": 4 + (r % 2),
                "out_chunks": [],
                "compute_slots": 1,
            })
        for r in range(nr):
            tasks.append({
                "id": nr + r, "rank": r,
                "deps_chunks": [nr + ep_src_a[r]],
                "deps_tasks": [],
                "min_dur": 5 + (r % 3),
                "out_chunks": [3 * nr + r],
                "compute_slots": 2,
            })
        for r in range(nr):
            tasks.append({
                "id": 2 * nr + r, "rank": r,
                "deps_chunks": [2 * nr + ep_src_b[r]],
                "deps_tasks": [],
                "min_dur": 5 + (r % 2),
                "out_chunks": [],
                "compute_slots": 1,
            })
        for r in range(nr):
            ret_ch = 3 * nr + ep_dst_a[r]
            tasks.append({
                "id": 3 * nr + r, "rank": r,
                "deps_chunks": [ret_ch],
                "deps_tasks": [r, 2 * nr + r],
                "min_dur": 4 + (r % 2),
                "out_chunks": [],
                "compute_slots": 2,
            })
            target_tasks.append(3 * nr + r)
            target_chunks.append([r, ret_ch])

        spec_data = {
            "num_ranks": nr,
            "num_chunks": num_chunks,
            "num_tasks": 4 * nr,
            "port_limit": 2,
            "compute_slots": 2,
            "max_events": 300,
            "max_makespan": 1000,
            "chunk_sizes": chunk_sizes,
            "edges": edges,
            "tasks": tasks,
            "init_chunks": init_chunks,
            "target_chunks": target_chunks,
            "target_tasks": target_tasks,
        }

        # Baseline: serialized TP exchange -> TP compute -> EP A & B dispatch -> EP compute -> EP return -> merge
        base_actions: list[tuple[str, ...]] = []
        for r in range(nr):
            base_actions.append(("send", str(r), str(tp_peer[r]), str(r)))
        for r in range(nr):
            base_actions.append(("exec", str(r)))
        for r in range(nr):
            base_actions.append(("send", str(r), str(ep_dst_a[r]), str(nr + r)))
            base_actions.append(("send", str(r), str(ep_dst_b[r]), str(2 * nr + r)))
        for r in range(nr):
            base_actions.append(("exec", str(nr + r)))
            base_actions.append(("exec", str(2 * nr + r)))
        for r in range(nr):
            src_ep = ep_dst_a[r]
            ret_ch = 3 * nr + src_ep
            path = _shortest_cc_path(spec_data, src_ep, r, ret_ch)
            for u, v in zip(path, path[1:]):
                base_actions.append(("send", str(u), str(v), str(ret_ch)))
        for r in range(nr):
            base_actions.append(("exec", str(3 * nr + r)))

        # Reference: overlapped NVLink TP + dual IB EP (sends TP + EP_B first, then EP_A -> creates real port contention
        # that leaves headroom for prioritizing critical EP_A and using NVLink+direct-rail 2-hop detours!)
        ref_actions: list[tuple[str, ...]] = []
        for r in range(nr):
            ref_actions.append(("send", str(r), str(tp_peer[r]), str(r)))
            ref_actions.append(("send", str(r), str(ep_dst_b[r]), str(2 * nr + r)))
            ref_actions.append(("send", str(r), str(ep_dst_a[r]), str(nr + r)))
        for r in range(nr):
            ref_actions.append(("exec", str(r)))
            ref_actions.append(("exec", str(2 * nr + r)))
            ref_actions.append(("exec", str(nr + r)))
        for r in range(nr):
            src_ep = ep_dst_a[r]
            ret_ch = 3 * nr + src_ep
            path = _shortest_cc_path(spec_data, src_ep, r, ret_ch)
            for u, v in zip(path, path[1:]):
                ref_actions.append(("send", str(u), str(v), str(ret_ch)))
        for r in range(nr):
            ref_actions.append(("exec", str(3 * nr + r)))

        base_evs = _cc_list_schedule(spec_data, base_actions, overlapped=False)
        ref_evs = _cc_list_schedule(spec_data, ref_actions, overlapped=True)
        spec_data["max_events"] = min(1024, max(len(base_evs), len(ref_evs)) + 64)
        spec_data["max_makespan"] = max(ev["start_slot"] + ev["dur"] for ev in base_evs) + 100

        bok, bms, berr = _sim_cc(spec_data, base_evs)
        rok, rms, rerr = _sim_cc(spec_data, ref_evs)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        assert rms < bms, f"{cid}: ref {rms} >= base {bms}"
        lbs = _verify_cc_open_headroom(cid, spec_data, rms)

        inv_evs = ref_evs[:-1]
        iok, _, _ = _sim_cc(spec_data, inv_evs)
        assert not iok, f"{cid} invalid unexpectedly passed"

        mod = f"ml097_{cid.lower().replace('-', '_')}"
        cobj = _case_obj(
            cid, diff, tier, bms, rms, spec_data,
            f"{desc} Serialized TP-then-EP baseline makespan={bms}; overlapped reference makespan={rms} "
            f"(strictly above compute_area_lb={lbs['compute_lb']} and critical_path_lb={lbs['cp_lb']}). "
            "Open for 2-hop NVLink+rail detouring and joint TP/EP overlap scheduling.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_cc_sbean_v("ML097", 2, cid, f"{mod}_base", spec_data, base_evs, parent="none"),
            "reference_sbean": _render_cc_sbean_v("ML097", 2, cid, f"{mod}_ref", spec_data, ref_evs, parent="baseline"),
            "invalid_sbean": _render_cc_sbean_v("ML097", 2, cid, f"{mod}_bad", spec_data, inv_evs, parent="baseline"),
            "invalid_reason": "Dropped final TP+EP merge task leaves target_tasks incomplete; must be rejected by Lean.",
        })

    return {
        "race_id": "ML097",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "distributed_moe",
        "family_label": "Distributed MoE & Hybrid Parallelism",
        "impact_area": "faster_hybrid_tpep_cluster_overlap",
        "title": "Hierarchical NVLink and InfiniBand dual-source TP+EP overlap (v2)",
        "checker_family": "JointCommComputeSchedule",
        "lean_module": "RaceToZero.Families.JointCommComputeSchedule",
        "lean_theorem": "RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound",
        "alg_block": "comm_comp_schedule",
        "alg_submode": "hier_nvlink_ib_tpep",
        "work_unit": "Discrete-event schedule makespan (slots)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML097/v1/challenge.toml",
        "semantic_verifier_status": "tile_plan_only",
        "summary": "Co-schedule intra-node NVLink tensor-parallel shards and inter-node InfiniBand expert-parallel token batches with 1-slot/2-slot compute kernels across 6-, 8-, and 12-GPU clusters.",
        "executable_scope_note": (
            "Harder v2 successor to archived PROVEN_OPTIMAL ML097 v1 (v1 archived untouched; v1 was rank-0 star prefetch). "
            "Non-star dual-source hierarchical NVLink (lat=1,bw=1) + IB rail (lat=3,bw=2) + cross-rail (lat=4,bw=2) fabric "
            "across 2x3, 2x4, and 3x4 GPUs with port_limit=2, compute_slots=2; reference makespan strictly exceeds compute-area "
            "and critical-path lower bounds. Verified universally by checkCommCompSchedule_sound."
        ),
        "scope_disclaimer": "Discrete-event overlapped send/exec makespan model only; excludes floating-point kernel arithmetic and hardware cluster latency.",
        "equivalence_audit_note": "Strictly distinct from ML097 v1 (star prefetch), ML084 v2 (2D torus MoE), and ML087 v2 (chordal FSDP): ML097 v2 models 2-tier NVLink+IB hybrid TP+EP clusters up to 12 GPUs.",
        "unproved_obligations": [
            "Floating-point TP/EP numerics and real NVLink/InfiniBand wall-clock latency are outside this discrete-event contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 11 & 12. TropicalCircuit builders (ML240 min_plus, ML241 max_plus)
# ---------------------------------------------------------------------------

def _render_tropdag_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    semiring: str,
    ops: list[tuple[str, int, int]],
    out: list[int],
) -> str:
    def _ref(idx: int) -> str:
        return f"x{idx}" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  tropdag main(inputs: {n_in}, outputs: {n_out}, semiring: {semiring}) {{")
    for k, (kind, a, b) in enumerate(ops):
        if kind == "add":
            lines.append(f"    t{k} = add({_ref(a)}, {b});")
        else:
            lines.append(f"    t{k} = {kind}({_ref(a)}, {_ref(b)});")
    for oi, reg in enumerate(out):
        lines.append(f"    out[{oi}] = {_ref(reg)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _naive_trop_baseline(
    n_in: int,
    semiring: str,
    target_matrix: list[list[int | None]],
) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Unshared row-by-row tropical mat-vec evaluation."""
    comb = "min" if semiring == "min_plus" else "max"
    ops: list[tuple[str, int, int]] = []
    out: list[int] = []
    for row in target_matrix:
        terms: list[int] = []
        for j, w in enumerate(row):
            if w is None:
                continue
            if w == 0:
                terms.append(j)
            else:
                idx = n_in + len(ops)
                ops.append(("add", j, w))
                terms.append(idx)
        assert terms, "Target tropical row cannot be all-infinity"
        acc = terms[0]
        for nxt in terms[1:]:
            idx = n_in + len(ops)
            ops.append((comb, acc, nxt))
            acc = idx
        out.append(acc)
    return ops, out


def _build_ml240() -> dict[str, Any]:
    """ML240 (TropicalCircuit / min_plus): 12x12, 14x14, 16x16 Viterbi / beam-search DP circuits."""
    configs = [
        ("ML240-1", "INTERMEDIATE", "Tier 3", 12, 6, 2401, "12x12 2-step Viterbi beam-trellis min-plus DP operator."),
        ("ML240-2", "ADVANCED", "Tier 4", 14, 7, 2402, "14x14 2-step Viterbi beam-trellis min-plus DP operator."),
        ("ML240-3", "EXPERT", "Frontier", 16, 8, 2403, "16x16 2-step Viterbi beam-trellis min-plus DP operator."),
    ]
    checker = TropicalCircuitChecker()
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n, k_mid, seed, desc in configs:
        rng = random.Random(seed)
        # Construct structured factored reference DAG:
        # Layer 1: k_mid intermediate trellis beam states, each combining 3 inputs with positive weights
        # Layer 2: n output states, each combining 2 intermediate states + 1 direct skip transition!
        # Wait: ensure every output row has <= 7 finite entries so naive row-by-row baseline fits <= 256 ops!
        ops: list[tuple[str, int, int]] = []
        mid_regs: list[int] = []
        for m in range(k_mid):
            # Each intermediate beam state reads 3 cyclic-adjacent inputs
            srcs = [(2 * m + d) % n for d in range(3)]
            t_regs: list[int] = []
            for s in srcs:
                w = rng.randint(1, 9)
                idx = n + len(ops)
                ops.append(("add", s, w))
                t_regs.append(idx)
            acc = t_regs[0]
            for nxt in t_regs[1:]:
                idx = n + len(ops)
                ops.append(("min", acc, nxt))
                acc = idx
            mid_regs.append(acc)

        out: list[int] = []
        for i in range(n):
            m1 = (i // 2) % k_mid
            m2 = (m1 + 1) % k_mid
            w1 = rng.randint(1, 8)
            w2 = rng.randint(1, 8)
            r1 = n + len(ops); ops.append(("add", mid_regs[m1], w1))
            r2 = n + len(ops); ops.append(("add", mid_regs[m2], w2))
            comb_m = n + len(ops); ops.append(("min", r1, r2))
            # Direct skip transition from input (i + 3) % n
            skip_in = (i + 3) % n
            w_skip = rng.randint(2, 12)
            r_skip = n + len(ops); ops.append(("add", skip_in, w_skip))
            fin = n + len(ops); ops.append(("min", comb_m, r_skip))
            out.append(fin)

        target_matrix, ref_cost = evaluate_tropical_dag_symbolic(n, "min_plus", ops, out, max_ops=256)
        base_ops, base_out = _naive_trop_baseline(n, "min_plus", target_matrix)
        base_mat, base_cost = evaluate_tropical_dag_symbolic(n, "min_plus", base_ops, base_out, max_ops=256)
        assert base_mat == target_matrix
        assert ref_cost < base_cost <= 256, f"{cid}: ref={ref_cost} base={base_cost}"

        tcase = TropicalCircuitCase(
            race_id="ML240",
            case_id=cid,
            num_inputs=n,
            max_ops=256,
            semiring="min_plus",
            target_matrix=tuple(tuple(r) for r in target_matrix),
            max_const_abs=10000,
        )
        assert checker.verify_case(tcase, {"ops": list(base_ops), "out": base_out}).valid
        assert checker.verify_case(tcase, {"ops": list(ops), "out": out}).valid

        # Negative fixture: shift output 0 by +1
        inv_ops = list(ops) + [("add", out[0], 1)]
        inv_out = [n + len(ops)] + list(out[1:])
        assert not checker.verify_case(tcase, {"ops": inv_ops, "out": inv_out}).valid

        spec_data = {
            "num_inputs": n,
            "max_ops": 256,
            "max_const_abs": 10000,
            "semiring": "min_plus",
            "target_matrix": target_matrix,
        }
        nnz = sum(1 for row in target_matrix for v in row if v is not None)
        cobj = _case_obj(
            cid, diff, tier, base_cost, ref_cost, spec_data,
            f"{desc} ({nnz} finite transitions). Unshared row-wise baseline uses {base_cost} ops; "
            f"2-stage beam-trellis reference uses {ref_cost} ops. Open for deeper tropical biclique "
            "and constant-offset factorization discovery.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_tropdag_sbean("ML240", 1, cid, "none", n, n, "min_plus", base_ops, base_out),
            "reference_sbean": _render_tropdag_sbean("ML240", 1, cid, "baseline", n, n, "min_plus", ops, out),
            "invalid_sbean": _render_tropdag_sbean("ML240", 1, cid, "baseline", n, n, "min_plus", inv_ops, inv_out),
            "invalid_reason": "Shifting output 0 by +1 violates exact universal (min, +) impulse-matrix equivalence; must be rejected by Lean.",
        })

    return {
        "race_id": "ML240",
        "version": "v1",
        "spec_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "sequence_decoding_dp",
        "family_label": "Sequence Decoding & Dynamic Programming",
        "impact_area": "faster_viterbi_beam_decoding",
        "title": "High-rank Viterbi and beam-search dynamic programming min-plus circuits",
        "checker_family": "TropicalCircuit",
        "lean_module": "RaceToZero.Families.TropicalCircuit",
        "lean_theorem": "RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound",
        "alg_block": "tropdag",
        "alg_submode": "min_plus",
        "work_unit": "Tropical semiring operations",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ML240/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Factor large 12x12, 14x14, and 16x16 multi-step Viterbi beam-search dynamic programming (min, +) transition operators into minimum-operation tropical DAGs.",
        "executable_scope_note": (
            "Exact universal (min, +) tropical matrix-vector DAG synthesis over all integer input vectors Z^N "
            "at N=12, 14, and 16 (strictly larger than all prior 4..10-input TropicalCircuit races), modeling "
            "2-step Viterbi beam-trellis + skip-state transitions; verified universally by checkMinPlusDAG_sound."
        ),
        "scope_disclaimer": "Exact arbitrary-precision integer (min, +) semiring DAG op count only; excludes log-space floating-point underflow and GPU kernel timing.",
        "equivalence_audit_note": "Strictly larger (12x12, 14x14, 16x16) and structurally distinct from all existing TropicalCircuit races (max 10x10) and ML241 (max_plus).",
        "unproved_obligations": [
            "Floating-point log-probability beam decoding and hardware latency are outside this exact-integer (min, +) contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_ml241() -> dict[str, Any]:
    """ML241 (TropicalCircuit / max_plus): 12x12, 14x14, 16x16 multi-source longest-path & attention-max-pool circuits."""
    configs = [
        ("ML241-1", "INTERMEDIATE", "Tier 3", 12, 2411, "12x12 multi-scale attention-max-pool + sink max-plus operator."),
        ("ML241-2", "ADVANCED", "Tier 4", 14, 2412, "14x14 multi-scale attention-max-pool + sink max-plus operator."),
        ("ML241-3", "EXPERT", "Frontier", 16, 2413, "16x16 multi-scale attention-max-pool + sink max-plus operator."),
    ]
    checker = TropicalCircuitChecker()
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n, seed, desc in configs:
        rng = random.Random(seed)
        # Reference DAG: shared pairwise local-window maxes + shared global-sink max + output relative-bias shifts
        ops: list[tuple[str, int, int]] = []
        # Shared global sink pool over inputs 0 and 1 with biases
        g0 = n + len(ops); ops.append(("add", 0, rng.randint(2, 6)))
        g1 = n + len(ops); ops.append(("add", 1, rng.randint(2, 6)))
        sink = n + len(ops); ops.append(("max", g0, g1))

        # Shared adjacent-pair biased windows w_j = max(x_j + c_j, x_{j+1} + d_j)
        pair_regs: list[int] = []
        for j in range(n - 1):
            a = n + len(ops); ops.append(("add", j, rng.randint(-4, 6)))
            b = n + len(ops); ops.append(("add", j + 1, rng.randint(-4, 6)))
            m = n + len(ops); ops.append(("max", a, b))
            pair_regs.append(m)

        # Each output i takes max of two overlapping pairs (covering 3..4 local tokens) + shifted global sink!
        out: list[int] = []
        for i in range(n):
            p1 = min(i, n - 2)
            p2 = min(i + 2, n - 2) if i + 2 <= n - 2 else max(0, i - 2)
            r1 = n + len(ops); ops.append(("add", pair_regs[p1], rng.randint(1, 5)))
            r2 = n + len(ops); ops.append(("add", pair_regs[p2], rng.randint(1, 5)))
            loc = n + len(ops); ops.append(("max", r1, r2))
            sk = n + len(ops); ops.append(("add", sink, rng.randint(-3, 4)))
            fin = n + len(ops); ops.append(("max", loc, sk))
            out.append(fin)

        target_matrix, ref_cost = evaluate_tropical_dag_symbolic(n, "max_plus", ops, out, max_ops=256)
        base_ops, base_out = _naive_trop_baseline(n, "max_plus", target_matrix)
        base_mat, base_cost = evaluate_tropical_dag_symbolic(n, "max_plus", base_ops, base_out, max_ops=256)
        assert base_mat == target_matrix
        assert ref_cost < base_cost <= 256, f"{cid}: ref={ref_cost} base={base_cost}"

        tcase = TropicalCircuitCase(
            race_id="ML241",
            case_id=cid,
            num_inputs=n,
            max_ops=256,
            semiring="max_plus",
            target_matrix=tuple(tuple(r) for r in target_matrix),
            max_const_abs=10000,
        )
        assert checker.verify_case(tcase, {"ops": list(base_ops), "out": base_out}).valid
        assert checker.verify_case(tcase, {"ops": list(ops), "out": out}).valid

        inv_ops = list(ops) + [("add", out[0], 1)]
        inv_out = [n + len(ops)] + list(out[1:])
        assert not checker.verify_case(tcase, {"ops": inv_ops, "out": inv_out}).valid

        spec_data = {
            "num_inputs": n,
            "max_ops": 256,
            "max_const_abs": 10000,
            "semiring": "max_plus",
            "target_matrix": target_matrix,
        }
        nnz = sum(1 for row in target_matrix for v in row if v is not None)
        cobj = _case_obj(
            cid, diff, tier, base_cost, ref_cost, spec_data,
            f"{desc} ({nnz} finite entries). Unshared row-wise baseline uses {base_cost} ops; "
            f"shared-pair + sink reference uses {ref_cost} ops. Open for optimal multi-scale tropical max-plus CSE.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_tropdag_sbean("ML241", 1, cid, "none", n, n, "max_plus", base_ops, base_out),
            "reference_sbean": _render_tropdag_sbean("ML241", 1, cid, "baseline", n, n, "max_plus", ops, out),
            "invalid_sbean": _render_tropdag_sbean("ML241", 1, cid, "baseline", n, n, "max_plus", inv_ops, inv_out),
            "invalid_reason": "Shifting output 0 by +1 violates exact universal (max, +) impulse-matrix equivalence; must be rejected by Lean.",
        })

    return {
        "race_id": "ML241",
        "version": "v1",
        "spec_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "attention_and_routing",
        "family_label": "Attention & Longest-Path Routing",
        "impact_area": "faster_attention_max_pooling",
        "title": "Multi-source longest-path and attention-max-pool tropical max-plus circuits",
        "checker_family": "TropicalCircuit",
        "lean_module": "RaceToZero.Families.TropicalCircuit",
        "lean_theorem": "RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound",
        "alg_block": "tropdag",
        "alg_submode": "max_plus",
        "work_unit": "Tropical semiring operations",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ML241/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Factor large 12x12, 14x14, and 16x16 multi-source longest-path and attention-logit max-pooling (max, +) operators with global sinks and relative position biases into minimum-op tropical DAGs.",
        "executable_scope_note": (
            "Exact universal (max, +) tropical matrix-vector DAG synthesis over all integer input vectors Z^N "
            "at N=12, 14, and 16 (strictly larger than all prior 4..10-input TropicalCircuit races), modeling "
            "multi-scale attention max-logit windows + global sink tokens + relative biases; verified universally by checkMaxPlusDAG_sound."
        ),
        "scope_disclaimer": "Exact arbitrary-precision integer (max, +) semiring DAG op count only; excludes floating-point softmax/attention kernels and GPU runtime.",
        "equivalence_audit_note": "Strictly larger (12x12..16x16) than all existing TropicalCircuit races (max 10x10) and distinct semiring/structure from ML240 (min_plus Viterbi).",
        "unproved_obligations": [
            "Floating-point softmax normalization and GPU attention latency are outside this exact-integer (max, +) contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 13. CoupledHierarchySchedule builder (ML242)
# ---------------------------------------------------------------------------

def _render_hier_sbean_v(
    race_id: str,
    spec_version: int,
    case_id: str,
    mod_name: str,
    spec: dict[str, Any],
    instrs: list[tuple[str, int]],
    *,
    parent: str,
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    ar = "true" if spec["allow_recompute"] else "false"
    lines.append(
        f"  hier_schedule main(reg_capacity: {spec['reg_capacity']}, sram_capacity: {spec['sram_capacity']}, allow_recompute: {ar}) {{"
    )
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_ml242_mla_dag(n_q_groups: int) -> list[dict[str, Any]]:
    """Structured long-context GQA/MLA (Multi-head Latent Attention) 3-tier hierarchy DAG (18, 22, 26 nodes)."""
    nodes: list[dict[str, Any]] = []

    def add(deps: list[int], size: int, remat: int, *, is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append({
            "id": nid,
            "deps": sorted(set(deps)),
            "size": size,
            "recompute_cost": remat,
            "is_input": is_in,
            "is_output": is_out,
        })
        return nid

    # 5 shared projection / KV context inputs
    w_dkv = add([], 2, 0, is_in=True)
    w_uk = add([], 2, 0, is_in=True)
    w_uv = add([], 2, 0, is_in=True)
    w_rope = add([], 2, 0, is_in=True)
    kv_ctx = add([], 3, 0, is_in=True)
    qs = [add([], 2, 0, is_in=True) for _ in range(n_q_groups)]

    # Shared compressed MLA latent KV + decoupled RoPE branch (4 nodes)
    c_kv = add([kv_ctx, w_dkv], 2, 2)
    k_up = add([c_kv, w_uk], 3, 3)
    v_up = add([c_kv, w_uv], 3, 3)
    k_rope = add([kv_ctx, w_rope], 2, 2)

    # Per query-head group attention tiles (3 nodes per group)
    outs_g: list[int] = []
    for g in range(n_q_groups):
        s_g = add([qs[g], k_up, k_rope], 2, 3)
        p_g = add([s_g], 2, 2)
        o_g = add([p_g, v_up], 2, 3, is_out=True)
        outs_g.append(o_g)

    # Cross-group output merge (1 node: depends on last 2 groups + first group -> fits reg_cap)
    merge_deps = [outs_g[0], outs_g[-1]] if len(outs_g) >= 2 else [outs_g[0]]
    _final = add(merge_deps, 3, 3, is_out=True)
    # Total nodes: 5 + n_q_groups + 4 + 3*n_q_groups + 1 = 10 + 4*n_q_groups -> 18, 22, 26 for G=2,3,4!
    return nodes


def _build_ml242() -> dict[str, Any]:
    """ML242 (CoupledHierarchySchedule): 18/22/26-node long-context GQA/MLA 3-tier hierarchy."""
    configs = [
        ("ML242-1", "INTERMEDIATE", "Tier 3", 2, 11, 18, 14, 3, 4, 400, "2-group long-context MLA/GQA 3-tier hierarchy (18 nodes, reg=11, sram=18)."),
        ("ML242-2", "ADVANCED", "Tier 4", 3, 12, 20, 15, 3, 4, 500, "3-group long-context MLA/GQA 3-tier hierarchy (22 nodes, reg=12, sram=20)."),
        ("ML242-3", "EXPERT", "Frontier", 4, 12, 22, 16, 3, 5, 600, "4-group long-context MLA/GQA 3-tier hierarchy (26 nodes, reg=12, sram=22)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, ng, reg_c, sram_c, w_hbm, w_sram, w_remat, max_i, desc in configs:
        nodes = _make_ml242_mla_dag(ng)
        min_reg = max(nd["size"] + sum(nodes[d]["size"] for d in nd["deps"]) for nd in nodes)
        eff_reg = max(reg_c, min_reg)
        eff_sram = max(sram_c, eff_reg + 6)
        spec_data = {
            "num_nodes": len(nodes),
            "reg_capacity": eff_reg,
            "sram_capacity": eff_sram,
            "allow_recompute": True,
            "max_instrs": max_i,
            "w_hbm": w_hbm,
            "w_sram": w_sram,
            "w_remat": w_remat,
            "nodes": nodes,
        }
        base_instrs = _hier_naive_spill(spec_data)
        ref_instrs = _hier_smart_reuse(spec_data)
        spec_data["max_instrs"] = min(1024, max(max_i, len(base_instrs) + 32, len(ref_instrs) + 32))

        bok, bcost, berr = _sim_hier(spec_data, base_instrs)
        rok, rcost, rerr = _sim_hier(spec_data, ref_instrs)
        assert bok, f"{cid} base failed: {berr}"
        assert rok, f"{cid} ref failed: {rerr}"
        lb_hbm = _hier_mandatory_hbm_lb(spec_data)
        assert lb_hbm + 40 < rcost < bcost, f"{cid}: lb={lb_hbm} ref={rcost} base={bcost}"

        # Negative fixture: drop last hbm_store
        inv_instrs = list(ref_instrs)
        for idx in range(len(inv_instrs) - 1, -1, -1):
            if inv_instrs[idx][0] == "hbm_store":
                inv_instrs.pop(idx)
                break
        iok, _, _ = _sim_hier(spec_data, inv_instrs)
        assert not iok, f"{cid} invalid unexpectedly passed"

        mod = f"ml242_{cid.lower().replace('-', '_')}"
        cobj = _case_obj(
            cid, diff, tier, bcost, rcost, spec_data,
            f"{desc} Mandatory HBM-only floor={lb_hbm}. HBM-spill baseline costs {bcost}; "
            f"SRAM-cached reference costs {rcost} (gap_vs_hbm_floor={rcost - lb_hbm}). "
            "Open for joint 3-tier register/SRAM caching, topological reordering, and MLA latent rematerialization.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_hier_sbean_v("ML242", 1, cid, f"{mod}_base", spec_data, base_instrs, parent="none"),
            "reference_sbean": _render_hier_sbean_v("ML242", 1, cid, f"{mod}_ref", spec_data, ref_instrs, parent="baseline"),
            "invalid_sbean": _render_hier_sbean_v("ML242", 1, cid, f"{mod}_bad", spec_data, inv_instrs, parent="baseline"),
            "invalid_reason": "Dropped required output hbm_store(); incomplete HBM output residency must be rejected by Lean.",
        })

    return {
        "race_id": "ML242",
        "version": "v1",
        "spec_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "attention_kv_cache",
        "family_label": "Attention & KV Cache",
        "impact_area": "faster_long_context_mla_attention",
        "title": "Long-context GQA and Multi-Head Latent Attention 3-tier hierarchy scheduling",
        "checker_family": "CoupledHierarchySchedule",
        "lean_module": "RaceToZero.Families.CoupledHierarchySchedule",
        "lean_theorem": "RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound",
        "alg_block": "hier_schedule",
        "alg_submode": "long_ctx_gqa_mla_hier",
        "work_unit": "Weighted HBM + SRAM + recompute hierarchy cost",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML242/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Schedule 18-, 22-, and 26-node long-context Multi-Head Latent Attention (compressed KV latent + decoupled RoPE + multi-group QK/PV attention) across coupled HBM, SRAM, and register tiers.",
        "executable_scope_note": (
            "Large 18-, 22-, and 26-node CoupledHierarchySchedule DAGs (strictly larger than all prior 9..16-node races) "
            "modeling shared compressed KV-latent decompression, decoupled RoPE keys, and multi-group GQA attention "
            "under tight register (11..12) and SRAM (18..22) capacities; verified universally by checkHierSchedule_sound."
        ),
        "scope_disclaimer": "Discrete 3-tier HBM/SRAM/register capacity and weighted traffic/recompute scheduling abstraction only; excludes floating-point MLA numerics and GPU kernel latency.",
        "equivalence_audit_note": "Strictly larger (18/22/26 nodes) than all 12 existing CoupledHierarchySchedule races (max 16 nodes) and structurally models shared MLA KV-latent decompression across multiple query groups.",
        "unproved_obligations": [
            "Floating-point FlashMLA softmax numerics and hardware warp/TMA latency are outside this discrete 3-tier hierarchy contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 14 & 15. QuantizedLinear builders (ML243 BitNet ternary, ML244 INT2/INT4)
# ---------------------------------------------------------------------------

def _render_quant_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    mod_name: str,
    fn_name: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, int, int | None]],
    out_refs: list[int],
    *,
    parent: str,
) -> str:
    def _ref(idx: int) -> str:
        return f"x{idx}" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  quant_linear {fn_name}(inputs: {n_in}, outputs: {n_out}) {{")
    for k, (kind, a, b) in enumerate(ops):
        if kind == "neg":
            lines.append(f"    t{k} = neg({_ref(a)});")
        elif kind == "shl":
            lines.append(f"    t{k} = shl({_ref(a)}, {b});")
        else:
            assert b is not None
            lines.append(f"    t{k} = {kind}({_ref(a)}, {_ref(b)});")
    for oi, ref in enumerate(out_refs):
        lines.append(f"    out[{oi}] = {_ref(ref)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _synth_quant_naive(
    n_in: int,
    rows: list[list[tuple[int, int]]],
) -> tuple[list[tuple[str, int, int | None]], list[int]]:
    """Naive unshared per-row shift-add synthesis (no cross-row CSE, no shared shift bank)."""
    ops: list[tuple[str, int, int | None]] = []
    out_refs: list[int] = []

    def _emit_scaled_input(col: int, coeff: int) -> tuple[int, int]:
        """Return (reg_idx, sign +1/-1) computing |coeff|*x_col via binary decomposition."""
        sign = 1 if coeff > 0 else -1
        mag = abs(coeff)
        bits = [b for b in range(10) if (mag >> b) & 1]
        term_regs: list[int] = []
        for b in bits:
            if b == 0:
                term_regs.append(col)
            else:
                idx = n_in + len(ops)
                ops.append(("shl", col, b))
                term_regs.append(idx)
        acc = term_regs[0]
        for nxt in term_regs[1:]:
            idx = n_in + len(ops)
            ops.append(("add", acc, nxt))
            acc = idx
        return acc, sign

    for row in rows:
        assert row, "Empty target row disallowed"
        # Build balanced-ish accumulation starting from first positive term (or negating first term)
        pos_first = sorted(row, key=lambda ic: (0 if ic[1] > 0 else 1, ic[0]))
        c0, v0 = pos_first[0]
        r0, s0 = _emit_scaled_input(c0, v0)
        if s0 < 0:
            acc = n_in + len(ops)
            ops.append(("neg", r0, None))
        else:
            acc = r0
        for col, val in pos_first[1:]:
            ri, si = _emit_scaled_input(col, val)
            idx = n_in + len(ops)
            ops.append(("add" if si > 0 else "sub", acc, ri))
            acc = idx
        out_refs.append(acc)
    return ops, out_refs


def _synth_quant_cse(
    n_in: int,
    rows: list[list[tuple[int, int]]],
) -> tuple[list[tuple[str, int, int | None]], list[int]]:
    """Shared shift-bank + iterative greedy pair-CSE shift-add synthesis."""
    ops: list[tuple[str, int, int | None]] = []
    # 1. Shared bank for shifted inputs (col, shift) -> reg
    shift_bank: dict[tuple[int, int], int] = {(i, 0): i for i in range(n_in)}

    def _get_shifted(col: int, b: int) -> int:
        if (col, b) not in shift_bank:
            idx = n_in + len(ops)
            ops.append(("shl", col, b))
            shift_bank[(col, b)] = idx
        return shift_bank[(col, b)]

    # Expand every row into signed terms (reg_id, +1|-1) using minimal CSD/binary bits
    def _csd_bits(mag: int) -> list[tuple[int, int]]:
        # Compact signed-digit representation for small integers 1..31
        best: dict[int, list[tuple[int, int]]] = {
            1: [(0, 1)], 2: [(1, 1)], 3: [(2, 1), (0, -1)], 4: [(2, 1)],
            5: [(2, 1), (0, 1)], 6: [(3, 1), (1, -1)], 7: [(3, 1), (0, -1)],
            8: [(3, 1)], 9: [(3, 1), (0, 1)], 10: [(3, 1), (1, 1)],
            11: [(3, 1), (2, 1), (0, -1)], 12: [(4, 1), (2, -1)],
            13: [(4, 1), (2, -1), (0, 1)], 14: [(4, 1), (1, -1)],
            15: [(4, 1), (0, -1)],
        }
        if mag in best:
            return best[mag]
        return [(b, 1) for b in range(10) if (mag >> b) & 1]

    row_terms: list[dict[int, int]] = []
    for row in rows:
        d: dict[int, int] = {}
        for col, coeff in row:
            sgn = 1 if coeff > 0 else -1
            for b, bs in _csd_bits(abs(coeff)):
                reg = _get_shifted(col, b)
                d[reg] = d.get(reg, 0) + sgn * bs
                if d[reg] == 0:
                    del d[reg]
        row_terms.append(d)

    # 2. Iterative greedy pair-CSE across all rows!
    for _ in range(120):
        pair_counts: Counter[tuple[int, int, int]] = Counter()
        for d in row_terms:
            items = sorted((r, s) for r, s in d.items() if abs(s) == 1)
            for i in range(len(items)):
                r1, s1 = items[i]
                for j in range(i + 1, len(items)):
                    r2, s2 = items[j]
                    # Canonical pair: (r1, r2, rel_sign) where rel_sign = s1 * s2
                    pair_counts[(r1, r2, s1 * s2)] += 1
        if not pair_counts:
            break
        (r1, r2, rel), cnt = pair_counts.most_common(1)[0]
        if cnt < 2:
            break
        new_reg = n_in + len(ops)
        ops.append(("add" if rel > 0 else "sub", r1, r2))
        for d in row_terms:
            if r1 in d and r2 in d and abs(d[r1]) == 1 and abs(d[r2]) == 1 and d[r1] * d[r2] == rel:
                s1 = d[r1]
                del d[r1]
                del d[r2]
                d[new_reg] = d.get(new_reg, 0) + s1
                if d[new_reg] == 0:
                    del d[new_reg]

    # 3. Finish each row with balanced pairwise reduction (keeps circuit depth low!)
    out_refs: list[int] = []
    for d in row_terms:
        pos: list[int] = []
        neg: list[int] = []
        for reg, mult in sorted(d.items()):
            for _ in range(abs(mult)):
                if mult > 0:
                    pos.append(reg)
                else:
                    neg.append(reg)

        def _sum_tree(regs: list[int]) -> int:
            cur = list(regs)
            while len(cur) > 1:
                nxt: list[int] = []
                for i in range(0, len(cur), 2):
                    if i + 1 < len(cur):
                        idx = n_in + len(ops)
                        ops.append(("add", cur[i], cur[i + 1]))
                        nxt.append(idx)
                    else:
                        nxt.append(cur[i])
                cur = nxt
            return cur[0]

        if pos and neg:
            rp = _sum_tree(pos)
            rn = _sum_tree(neg)
            idx = n_in + len(ops)
            ops.append(("sub", rp, rn))
            out_refs.append(idx)
        elif pos:
            out_refs.append(_sum_tree(pos))
        else:
            rn = _sum_tree(neg)
            idx = n_in + len(ops)
            ops.append(("neg", rn, None))
            out_refs.append(idx)
    return ops, out_refs


def _build_ml243() -> dict[str, Any]:
    """ML243 (QuantizedLinear): High-width BitNet-b1.58 ternary {-1,0,1} multi-block operators."""
    configs = [
        ("ML243-1", "INTERMEDIATE", "Tier 3", 24, 18, 2431, "24x18 BitNet-b1.58 ternary multi-block linear operator."),
        ("ML243-2", "ADVANCED", "Tier 4", 32, 20, 2432, "32x20 BitNet-b1.58 ternary multi-block linear operator."),
        ("ML243-3", "EXPERT", "Frontier", 40, 22, 2433, "40x22 BitNet-b1.58 ternary multi-block linear operator."),
    ]
    checker = QuantizedLinearChecker()
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_in, n_out, seed, desc in configs:
        rng = random.Random(seed)
        # Generate structured multi-block ternary codebook patterns across 4-col groups + sparse perturbations
        # Keep nnz per row ~8..13 so naive baseline stays <= 360 ops (fast in Lean 4.14.0!)
        n_groups = n_in // 4
        # Per group, create 3 reusable 4-element ternary motifs (dense 2-3 nonzeros each)
        motifs: list[list[list[int]]] = []
        for _g in range(n_groups):
            gm: list[list[int]] = []
            for _m in range(3):
                vec = [0, 0, 0, 0]
                idxs = rng.sample(range(4), 3)
                for p in idxs:
                    vec[p] = rng.choice([-1, 1])
                gm.append(vec)
            motifs.append(gm)

        target_rows: list[list[tuple[int, int]]] = []
        seen_rows: set[tuple[tuple[int, int], ...]] = set()
        for r in range(n_out):
            while True:
                # Pick 3..4 active groups per row
                k_act = 3 if n_in <= 24 else 4
                act_g = sorted(rng.sample(range(n_groups), k_act))
                row_d: dict[int, int] = {}
                for g in act_g:
                    m = motifs[g][rng.randrange(3)]
                    sgn = rng.choice([-1, 1])
                    for off, val in enumerate(m):
                        if val != 0:
                            row_d[4 * g + off] = sgn * val
                # Add 1 sparse perturbation entry outside motifs for genuine non-triviality
                extra_col = rng.randrange(n_in)
                row_d[extra_col] = rng.choice([-1, 1])
                row_t = tuple(sorted(row_d.items()))
                if len(row_t) >= 6 and row_t not in seen_rows:
                    seen_rows.add(row_t)
                    target_rows.append(list(row_t))
                    break

        base_ops, base_out = _synth_quant_naive(n_in, target_rows)
        ref_ops, ref_out = _synth_quant_cse(n_in, target_rows)
        max_ops = min(1024, max(len(base_ops), len(ref_ops)) + 32)
        # Measure actual depths & L1 norms via loose case first
        probe_case = QuantizedLinearCase(
            race_id="ML243", case_id=cid, n_in=n_in, n_out=n_out,
            target_rows=tuple(tuple(r) for r in target_rows),
            max_ops=max_ops, max_depth=64, max_l1_norm=1024, max_shift=4,
        )
        bok, bcost, bdep, berr, _, bdet = simulate_quant_linear_dag(probe_case, base_ops, base_out)
        rok, rcost, rdep, rerr, _, rdet = simulate_quant_linear_dag(probe_case, ref_ops, ref_out)
        assert bok and rok and bcost is not None and rcost is not None, f"{cid}: base={berr} ref={rerr}"
        assert rcost < bcost, f"{cid}: ref {rcost} >= base {bcost}"

        max_depth = max(bdep, rdep, 16) + 4
        max_l1 = max(bdet["peak_l1_norm"], rdet["peak_l1_norm"]) + 8
        qcase = QuantizedLinearCase(
            race_id="ML243", case_id=cid, n_in=n_in, n_out=n_out,
            target_rows=tuple(tuple(r) for r in target_rows),
            max_ops=max_ops, max_depth=max_depth, max_l1_norm=max_l1, max_shift=4,
        )
        def _to_q_ops(ops_list: list[tuple[str, int, int | None]]) -> list[list[Any]]:
            return [[k, a] if k == "neg" else [k, a, b] for k, a, b in ops_list]

        assert checker.verify_case(qcase, {"inputs": n_in, "outputs": n_out, "ops": _to_q_ops(base_ops), "out": base_out}).valid
        assert checker.verify_case(qcase, {"inputs": n_in, "outputs": n_out, "ops": _to_q_ops(ref_ops), "out": ref_out}).valid

        inv_out = [ref_out[1], ref_out[0]] + list(ref_out[2:])
        assert not checker.verify_case(qcase, {"inputs": n_in, "outputs": n_out, "ops": _to_q_ops(ref_ops), "out": inv_out}).valid

        spec_data = {
            "verifier_family": "QuantizedLinear",
            "alg_block": "quant_linear",
            "n_in": n_in,
            "n_out": n_out,
            "target_rows": [[[i, c] for i, c in row] for row in target_rows],
            "max_ops": max_ops,
            "max_depth": max_depth,
            "max_l1_norm": max_l1,
            "max_shift": 4,
        }
        nnz = sum(len(r) for r in target_rows)
        mod = f"ml243_{cid.lower().replace('-', '_')}"
        fn = f"bitnet_ternary_{n_in}x{n_out}"
        cobj = _case_obj(
            cid, diff, tier, bcost, rcost, spec_data,
            f"{desc} ({nnz} ternary nonzeros, max_l1={max_l1}, max_depth={max_depth}). "
            f"Unshared baseline uses {bcost} ops; greedy pair-CSE reference uses {rcost} ops. "
            "Open for higher-order Mailman / hypergraph / SAT ternary CSE discovery.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_quant_sbean("ML243", 1, cid, f"{mod}_base", fn, n_in, n_out, base_ops, base_out, parent="none"),
            "reference_sbean": _render_quant_sbean("ML243", 1, cid, f"{mod}_ref", fn, n_in, n_out, ref_ops, ref_out, parent="baseline"),
            "invalid_sbean": _render_quant_sbean("ML243", 1, cid, f"{mod}_bad", fn, n_in, n_out, ref_ops, inv_out, parent="baseline"),
            "invalid_reason": "Swapped output rows 0 and 1 violate exact universal linear-operator equivalence; must be rejected by Lean.",
        })

    return {
        "race_id": "ML243",
        "version": "v1",
        "spec_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "quantisation_and_low_precision",
        "family_label": "Quantization & Low-Precision",
        "impact_area": "faster_bitnet_ternary_inference",
        "title": "High-width BitNet-b1.58 ternary multi-block shift-add linear operators",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": "bitnet_ternary_blocks",
        "work_unit": "Shift-add operations",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ML243/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Synthesize exact shift-add linear DAGs for high-width 24x18, 32x20, and 40x22 structured ternary ({-1, 0, +1}) BitNet-b1.58 multi-block operators with shared sub-expressions.",
        "executable_scope_note": (
            "Exact universal integer shift-add linear DAG synthesis for 24x18, 32x20, and 40x22 structured ternary "
            "({-1, 0, +1}) BitNet-b1.58 operators with bounded depth and bounded L1 intermediate register width; "
            "wider than all prior QuantizedLinear races. Verified universally by checkQuantLinearDAG_sound."
        ),
        "scope_disclaimer": "Exact integer shift-add operation count with bounded depth and L1 width; excludes floating-point activation scaling and hardware kernel latency.",
        "equivalence_audit_note": "Strictly wider (up to 40x22) and structurally distinct from ML108/ML126 and ML244 (INT2/INT4): ML243 models pure BitNet-b1.58 {-1,0,+1} multi-block ternary motifs.",
        "unproved_obligations": [
            "Floating-point activation quantization and GPU/CPU BitNet kernel timing are outside this exact-integer shift-add contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_ml244() -> dict[str, Any]:
    """ML244 (QuantizedLinear): High-width INT2/INT4 group-quantized weight-sharing projections."""
    configs = [
        ("ML244-1", "INTERMEDIATE", "Tier 3", 20, 16, 2441, "20x16 INT2/INT4 group-quantized weight-sharing projection."),
        ("ML244-2", "ADVANCED", "Tier 4", 28, 18, 2442, "28x18 INT2/INT4 group-quantized weight-sharing projection."),
        ("ML244-3", "EXPERT", "Frontier", 36, 20, 2443, "36x20 INT2/INT4 group-quantized weight-sharing projection."),
    ]
    checker = QuantizedLinearChecker()
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_in, n_out, seed, desc in configs:
        rng = random.Random(seed)
        # Signed INT4 group-quantized weights in {-14..+14} (non-zero) built from 4-col group scales * INT2 patterns
        n_groups = n_in // 4
        # Reusable 4-col INT2 base patterns in {-2, -1, 0, +1, +2}
        patterns: list[list[list[int]]] = []
        for _g in range(n_groups):
            gp: list[list[int]] = []
            for _m in range(3):
                vec = [0, 0, 0, 0]
                for p in rng.sample(range(4), 3):
                    vec[p] = rng.choice([-2, -1, 1, 2])
                gp.append(vec)
            patterns.append(gp)

        target_rows: list[list[tuple[int, int]]] = []
        seen_rows: set[tuple[tuple[int, int], ...]] = set()
        for _r in range(n_out):
            while True:
                k_act = 3 if n_in <= 28 else 3
                act_g = sorted(rng.sample(range(n_groups), k_act))
                row_d: dict[int, int] = {}
                for g in act_g:
                    pat = patterns[g][rng.randrange(3)]
                    # Per-group scale in {1, 2, 3, 4, 5, 6, 7} -> products in {-14..+14}
                    gscale = rng.choice([1, 2, 3, 4, 5, 6, 7])
                    gsgn = rng.choice([-1, 1])
                    for off, val in enumerate(pat):
                        if val != 0:
                            row_d[4 * g + off] = gsgn * gscale * val
                # Add 1 sparse INT4 residual entry
                ec = rng.randrange(n_in)
                row_d[ec] = rng.choice([-7, -5, -3, 3, 5, 7])
                row_t = tuple(sorted(row_d.items()))
                if len(row_t) >= 6 and row_t not in seen_rows:
                    seen_rows.add(row_t)
                    target_rows.append(list(row_t))
                    break

        base_ops, base_out = _synth_quant_naive(n_in, target_rows)
        ref_ops, ref_out = _synth_quant_cse(n_in, target_rows)
        max_ops = min(1024, max(len(base_ops), len(ref_ops)) + 32)
        probe_case = QuantizedLinearCase(
            race_id="ML244", case_id=cid, n_in=n_in, n_out=n_out,
            target_rows=tuple(tuple(r) for r in target_rows),
            max_ops=max_ops, max_depth=64, max_l1_norm=4096, max_shift=6,
        )
        bok, bcost, bdep, berr, _, bdet = simulate_quant_linear_dag(probe_case, base_ops, base_out)
        rok, rcost, rdep, rerr, _, rdet = simulate_quant_linear_dag(probe_case, ref_ops, ref_out)
        assert bok and rok and bcost is not None and rcost is not None, f"{cid}: base={berr} ref={rerr}"
        assert rcost < bcost, f"{cid}: ref {rcost} >= base {bcost}"

        max_depth = max(bdep, rdep, 18) + 4
        max_l1 = max(bdet["peak_l1_norm"], rdet["peak_l1_norm"]) + 16
        qcase = QuantizedLinearCase(
            race_id="ML244", case_id=cid, n_in=n_in, n_out=n_out,
            target_rows=tuple(tuple(r) for r in target_rows),
            max_ops=max_ops, max_depth=max_depth, max_l1_norm=max_l1, max_shift=6,
        )
        def _to_q_ops(ops_list: list[tuple[str, int, int | None]]) -> list[list[Any]]:
            return [[k, a] if k == "neg" else [k, a, b] for k, a, b in ops_list]

        assert checker.verify_case(qcase, {"inputs": n_in, "outputs": n_out, "ops": _to_q_ops(base_ops), "out": base_out}).valid
        assert checker.verify_case(qcase, {"inputs": n_in, "outputs": n_out, "ops": _to_q_ops(ref_ops), "out": ref_out}).valid

        inv_out = [ref_out[1], ref_out[0]] + list(ref_out[2:])
        assert not checker.verify_case(qcase, {"inputs": n_in, "outputs": n_out, "ops": _to_q_ops(ref_ops), "out": inv_out}).valid

        spec_data = {
            "verifier_family": "QuantizedLinear",
            "alg_block": "quant_linear",
            "n_in": n_in,
            "n_out": n_out,
            "target_rows": [[[i, c] for i, c in row] for row in target_rows],
            "max_ops": max_ops,
            "max_depth": max_depth,
            "max_l1_norm": max_l1,
            "max_shift": 6,
        }
        nnz = sum(len(r) for r in target_rows)
        mod = f"ml244_{cid.lower().replace('-', '_')}"
        fn = f"group_int4_proj_{n_in}x{n_out}"
        cobj = _case_obj(
            cid, diff, tier, bcost, rcost, spec_data,
            f"{desc} ({nnz} INT4 nonzeros, coeffs in [-14..14], max_l1={max_l1}, max_depth={max_depth}). "
            f"Unshared binary baseline uses {bcost} ops; shared-shift CSD+CSE reference uses {rcost} ops. "
            "Open for joint group-scale factoring and multi-constant signed-digit CSE discovery.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_quant_sbean("ML244", 1, cid, f"{mod}_base", fn, n_in, n_out, base_ops, base_out, parent="none"),
            "reference_sbean": _render_quant_sbean("ML244", 1, cid, f"{mod}_ref", fn, n_in, n_out, ref_ops, ref_out, parent="baseline"),
            "invalid_sbean": _render_quant_sbean("ML244", 1, cid, f"{mod}_bad", fn, n_in, n_out, ref_ops, inv_out, parent="baseline"),
            "invalid_reason": "Swapped output rows 0 and 1 violate exact universal INT4 linear-operator equivalence; must be rejected by Lean.",
        })

    return {
        "race_id": "ML244",
        "version": "v1",
        "spec_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "quantisation_and_low_precision",
        "family_label": "Quantization & Low-Precision",
        "impact_area": "faster_int4_group_quantized_gemv",
        "title": "High-width INT2/INT4 group-quantized weight-sharing projection operators",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": "group_int2_int4_proj",
        "work_unit": "Shift-add operations",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ML244/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Synthesize exact shift-add linear DAGs for high-width 20x16, 28x18, and 36x20 INT2/INT4 group-quantized weight-sharing projection operators with bounded depth and L1 width.",
        "executable_scope_note": (
            "Exact universal integer shift-add linear DAG synthesis for 20x16, 28x18, and 36x20 signed INT2/INT4 "
            "group-quantized projections (coefficients in [-14..14] with shared 4-element group scales) under bounded "
            "depth and L1 overflow norms; verified universally by checkQuantLinearDAG_sound."
        ),
        "scope_disclaimer": "Exact integer shift-add operation count with bounded depth and L1 width; excludes floating-point dequantization scales and hardware kernel latency.",
        "equivalence_audit_note": "Strictly distinct from ML243 (pure ternary {-1,0,+1}) and ML108/ML126 (smaller widths): ML244 combines signed INT2 motifs with shared group multipliers in [-14..+14] up to 36x20.",
        "unproved_obligations": [
            "Floating-point group-dequantization scales and hardware INT4 GEMV timing are outside this exact-integer shift-add contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# 16. PermutationCache builder (ML245)
# ---------------------------------------------------------------------------

def _render_perm_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    order: list[int],
) -> str:
    n = len(order)
    ord_str = ", ".join(str(x) for x in order)
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  perm row_order[{n}] = [{ord_str}];")
    lines.append(f"  schedule visit_rows(rows: {n}) {{")
    lines.append("    visit row_order;")
    lines.append("    restore identity;")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _greedy_lru_order(rows: list[list[int]], cap: int) -> list[int]:
    """Greedy 1-step LRU nearest-neighbor ordering (beats identity, leaves huge headroom for 2-opt/SA/beam)."""
    n = len(rows)
    rem = set(range(n))
    order: list[int] = [0]
    rem.remove(0)
    cache: list[int] = []
    for b in rows[0]:
        if b in cache:
            cache.remove(b)
            cache.insert(0, b)
        else:
            cache.insert(0, b)
            cache = cache[:cap]

    while rem:
        best_r = -1
        best_m = 10**9
        best_cache: list[int] = []
        for r in sorted(rem):
            c_try = list(cache)
            m = 0
            for b in rows[r]:
                if b in c_try:
                    c_try.remove(b)
                    c_try.insert(0, b)
                else:
                    m += 1
                    c_try.insert(0, b)
                    c_try = c_try[:cap]
            if m < best_m:
                best_m = m
                best_r = r
                best_cache = c_try
        order.append(best_r)
        rem.remove(best_r)
        cache = best_cache
    return order


def _build_ml245() -> dict[str, Any]:
    """ML245 (PermutationCache): Large n=48, 64, 80 MoE token-bucket / SpMV permutation cache ordering."""
    configs = [
        ("ML245-1", "INTERMEDIATE", "Tier 3", 48, 6, 2, 4, 12, 2451, "n=48 (48! > 10^61) MoE top-2 expert-bucket permutation cache (cap=6)."),
        ("ML245-2", "ADVANCED", "Tier 4", 64, 7, 3, 4, 16, 2452, "n=64 (64! > 10^89) MoE top-2 expert-bucket permutation cache (cap=7)."),
        ("ML245-3", "EXPERT", "Frontier", 80, 8, 4, 4, 20, 2453, "n=80 (80! > 10^118) MoE top-2 expert-bucket permutation cache (cap=8)."),
    ]
    checker = PermutationCacheChecker()
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n_rows, cap, ptb, rpb, n_exp, seed, desc in configs:
        rng = random.Random(seed)
        # Generate MoE top-2 expert-pair token-bucket rows with strong cluster overlap but interleaved identity order!
        # Each expert e owns 2 cache blocks: (2*e, 2*e + 1); plus a shared bridge block across adjacent expert pairs.
        # Group rows into (n_exp // 2) clusters of overlapping expert pairs, then stride-interleave rows so identity order thrashes!
        n_clusters = n_exp // 2
        cluster_rows: list[list[int]] = []
        for idx in range(n_rows):
            # Stride-interleave cluster assignment in identity order!
            cl = (idx * 5 + (idx // n_clusters)) % n_clusters
            e1 = 2 * cl
            e2 = (2 * cl + 1) % n_exp
            # 1 overlapping neighbor expert block + 1 router/bridge block for rich non-trivial TSP/LRU structure!
            e_nbr = (2 * ((cl + (idx % 2)) % n_clusters)) % n_exp
            bridge = 2 * n_exp + (cl % 3)
            row = [2 * e1, 2 * e1 + 1, 2 * e2, 2 * e2 + 1, 2 * e_nbr + (idx % 2)]
            if n_rows >= 64:
                row.append(bridge)
            # Deduplicate preserving order
            dedup: list[int] = []
            for b in row:
                if b not in dedup:
                    dedup.append(b)
            # Shuffle intra-row slightly by deterministic seed to make exact LRU recency non-trivial
            if rng.random() < 0.35:
                dedup[0], dedup[2] = dedup[2], dedup[0]
            cluster_rows.append(dedup)

        base_order = list(range(n_rows))
        ref_order = _greedy_lru_order(cluster_rows, cap)
        pcase = PermutationCacheCase(
            race_id="ML245",
            case_id=cid,
            num_rows=n_rows,
            cache_capacity=cap,
            perm_table_blocks=ptb,
            restore_rows_per_block=rpb,
            rows=tuple(tuple(r) for r in cluster_rows),
        )
        bres = checker.verify_case(pcase, base_order)
        rres = checker.verify_case(pcase, ref_order)
        assert bres.valid and rres.valid and bres.cost is not None and rres.cost is not None
        assert rres.cost < bres.cost, f"{cid}: ref {rres.cost} >= base {bres.cost}"

        # Negative fixture: duplicate row 0 (not a bijection!)
        inv_order = [0, 0] + list(ref_order[2:])
        assert not checker.verify_case(pcase, inv_order).valid

        spec_data = {
            "num_rows": n_rows,
            "cache_capacity": cap,
            "perm_table_blocks": ptb,
            "restore_rows_per_block": rpb,
            "rows": cluster_rows,
        }
        cobj = _case_obj(
            cid, diff, tier, int(bres.cost), int(rres.cost), spec_data,
            f"{desc} Identity baseline costs {bres.cost} block transfers; greedy 1-step LRU nearest-neighbor "
            f"reference costs {rres.cost} block transfers (including permutation table + output restore overhead). "
            "Open for 2-opt / Lin-Kernighan / beam-search / simulated-annealing LRU-aware permutation optimization.",
        )
        cases_wrapped.append({
            "case": cobj,
            "baseline_sbean": _render_perm_sbean("ML245", 1, cid, "none", base_order),
            "reference_sbean": _render_perm_sbean("ML245", 1, cid, "baseline", ref_order),
            "invalid_sbean": _render_perm_sbean("ML245", 1, cid, "baseline", inv_order),
            "invalid_reason": "Duplicate row index 0 violates permutation bijection (isPermutation = false); must be rejected by Lean.",
        })

    return {
        "race_id": "ML245",
        "version": "v1",
        "spec_version": 1,
        "source": "ml_frontier",
        "domain": "ml",
        "domain_key": "sparse_moe_routing",
        "family_label": "Sparse SpMV & MoE Token-Bucket Caching",
        "impact_area": "faster_moe_spmv_cache_locality",
        "title": "High-locality sparse SpMV and MoE token-bucket permutation cache ordering",
        "checker_family": "PermutationCache",
        "lean_module": "RaceToZero.Families.PermutationCache",
        "lean_theorem": "RaceToZero.Families.PermutationCache.checkPermCache_sound",
        "alg_block": "perm_schedule",
        "alg_submode": None,
        "work_unit": "Total modeled block transfers (LRU misses + permutation table + output restoration)",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML245/v1/challenge.toml",
        "semantic_verifier_status": "implemented",
        "summary": "Find cache-optimal row permutations for large n=48, 64, and 80 MoE top-2 expert-bucket sparse access schedules under exact fully-associative LRU caching plus reordering overhead.",
        "executable_scope_note": (
            "Large-scale PermutationCache ordering over n=48, 64, and 80 token buckets (n! > 10^61..10^118, completely "
            "defeating brute-force search) with overlapping top-2 expert weight blocks, bridge blocks, and explicit "
            "permutation-table + output-restoration overhead; verified universally for bijection and exact output restoration "
            "by checkPermCache_sound."
        ),
        "scope_disclaimer": "Exact fully-associative LRU miss + reordering block-transfer abstraction only; excludes floating-point SpMV/MoE arithmetic and GPU wall-clock runtime.",
        "equivalence_audit_note": "Distinct access topology (MoE top-2 expert-pair clusters + shared bridges at n=48, 64, 80) with zero structural overlap against N03 v2, ML028/ML093/ML094, or any classical PermutationCache race.",
        "unproved_obligations": [
            "Floating-point sparse GEMM/MoE arithmetic and hardware L2 cache set-associativity/timing are outside this discrete LRU contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Package rendering, deduplication, staged JSON export, and LIVE Lean replay
# ---------------------------------------------------------------------------

def build_all_families() -> list[dict[str, Any]]:
    return [
        # Part 1: 10 v2 successors
        _build_c05_v2(),
        _build_q05_v2(),
        _build_p02_v2(),
        _build_p03_v2(),
        _build_p04_v2(),
        _build_ml063_v2(),
        _build_ml086_v2(),
        _build_ml084_v2(),
        _build_ml087_v2(),
        _build_ml097_v2(),
        # Part 2: 6 brand-new races ML240..ML245
        _build_ml240(),
        _build_ml241(),
        _build_ml242(),
        _build_ml243(),
        _build_ml244(),
        _build_ml245(),
    ]


def _fingerprint_case_spec(checker_family: str, alg_submode: Any, spec_data: dict[str, Any]) -> str:
    return _sha256_json({
        "checker_family": checker_family,
        "alg_submode": alg_submode,
        "spec_data": spec_data,
    })


def check_unique_fingerprints(families: list[dict[str, Any]]) -> None:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    seen: dict[str, str] = {}
    for r in open_doc["races"]:
        for c in r.get("cases") or []:
            fp = _fingerprint_case_spec(str(r["checker_family"]), r.get("alg_submode"), c["spec_data"])
            seen[fp] = f"{r['race_id']} {r['version']} {c['case_id']}"
            # Also check family+spec_data ignoring alg_submode so submode rename cannot mask a duplicate!
            fp_nosub = _sha256_json({"checker_family": str(r["checker_family"]), "spec_data": c["spec_data"]})
            seen[f"nosub:{fp_nosub}"] = f"{r['race_id']} {r['version']} {c['case_id']}"

    # Also load frozen v1 directories for all 10 v2 successors
    for fam in families:
        if fam["spec_version"] > 1:
            v1_p = REPO_ROOT / "challenges" / fam["race_id"] / "v1" / "cases.json"
            if v1_p.is_file():
                v1_doc = json.loads(v1_p.read_text(encoding="utf-8"))
                for c in v1_doc.get("cases") or []:
                    fp = _fingerprint_case_spec(str(v1_doc["checker_family"]), v1_doc.get("alg_submode"), c["spec_data"])
                    seen[fp] = f"{fam['race_id']} v1 {c['case_id']}"
                    fp_nosub = _sha256_json({"checker_family": str(v1_doc["checker_family"]), "spec_data": c["spec_data"]})
                    seen[f"nosub:{fp_nosub}"] = f"{fam['race_id']} v1 {c['case_id']}"

    for fam in families:
        for cw in fam["cases"]:
            c = cw["case"]
            fp = _fingerprint_case_spec(fam["checker_family"], fam["alg_submode"], c["spec_data"])
            fp_nosub = _sha256_json({"checker_family": fam["checker_family"], "spec_data": c["spec_data"]})
            if fp in seen:
                raise RuntimeError(f"Duplicate spec fingerprint: {c['case_id']} collides with {seen[fp]}!")
            if f"nosub:{fp_nosub}" in seen:
                raise RuntimeError(f"Duplicate spec_data (ignoring submode): {c['case_id']} collides with {seen[f'nosub:{fp_nosub}']}!")
            seen[fp] = f"{fam['race_id']} {fam['version']} {c['case_id']}"
            seen[f"nosub:{fp_nosub}"] = f"{fam['race_id']} {fam['version']} {c['case_id']}"


def _render_challenge_toml(fam: dict[str, Any]) -> str:
    ver = fam["version"]
    sv = fam["spec_version"]
    kind_desc = "v2 successor" if sv > 1 else "new ML Frontier"
    lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_scalar(fam['race_id'])}",
        f"version = {_toml_scalar(ver)}",
        f"title = {_toml_scalar(fam['title'])}",
        f"domain = {_toml_scalar(fam['domain'])}",
        f"family = {_toml_scalar(fam['domain_key'])}",
        'activation_status = "review"',
        'lifecycle_state = "draft"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 3",
        'maturity_label = "FORMALISED"',
        "target_maturity_level = 4",
        'blockers = ["Staged by Anti-Saturation Stream B for atomic merge and activation."]',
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
        f"notes = {_toml_scalar('Clean-room Apache-2.0 ' + kind_desc + ' specification verified in ' + fam['lean_module'] + '.')}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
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
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, #@spec_version ' + str(sv) + ', block=' + fam['alg_block'] + ') verified in pure core Lean 4.14.0 (' + fam['lean_module'] + ').')}",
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
    _assert_pure_ascii(text, f"{fam['race_id']}/{ver}/challenge.toml")
    tomllib.loads(text)
    return text


def _render_readme(fam: dict[str, Any]) -> str:
    ver = fam["version"]
    sv = fam["spec_version"]
    status_note = (
        f"staged v2 successor to archived PROVEN_OPTIMAL `{fam['race_id']} v1`"
        if sv > 1
        else f"staged Anti-Saturation Stream B open race (`{fam['race_id']} v1`)"
    )
    rows = "\n".join(
        f"| `{cw['case']['case_id']}` | `{cw['case']['difficulty_tier']}` | `{cw['case']['baseline_cost']}` | `{cw['case']['reference_cost']}` |"
        for cw in fam["cases"]
    )
    text = (
        f"# {fam['race_id']} {ver} -- {fam['title']}\n\n"
        f"- **Status:** `review` / `draft` ({status_note})\n"
        f"- **Checker family:** `{fam['checker_family']}` (`{fam['lean_module']}.{fam['lean_theorem'].rsplit('.', 1)[-1]}`)\n"
        f"- **Contract classification:** `{fam['contract_classification']}`\n"
        f"- **Work unit:** {fam['work_unit']} (minimize)\n\n"
        f"## Scope\n\n{fam['executable_scope_note']}\n\n"
        f"## Cases\n\n| Case ID | Tier | Baseline | Reference |\n|---|---|---|---|\n{rows}\n\n"
        f"## Equivalence Audit\n\n{fam['equivalence_audit_note']}\n"
    )
    _assert_pure_ascii(text, f"{fam['race_id']}/{ver}/README.md")
    return text


def _render_agent_txt(fam: dict[str, Any]) -> str:
    ver = fam["version"]
    sv = fam["spec_version"]
    tag = "staged v2 successor" if sv > 1 else "staged new race"
    case_lines = "\n".join(
        f"  - {cw['case']['case_id']}: baseline={cw['case']['baseline_cost']} reference={cw['case']['reference_cost']} tier={cw['case']['difficulty_tier']}"
        for cw in fam["cases"]
    )
    text = (
        f"race_id: {fam['race_id']}\n"
        f"spec_version: {sv}\n"
        f"title: {fam['title']}\n"
        f"status: review ({tag})\n"
        f"checker_family: {fam['checker_family']}\n"
        f"lean_theorem: {fam['lean_theorem']}\n"
        f"alg_block: {fam['alg_block']}\n"
        f"work_unit: {fam['work_unit']}\n"
        f"direction: minimize\n"
        f"cases:\n{case_lines}\n"
        f"note: Submit #@sbean version=2 #@kind alg #@race {fam['race_id']} #@spec_version {sv} strictly beating reference_cost.\n"
    )
    _assert_pure_ascii(text, f"{fam['race_id']}/{ver}/agent.txt")
    return text


def build_staged_open_entry(fam: dict[str, Any]) -> dict[str, Any]:
    rid = fam["race_id"]
    ver = fam["version"]
    sv = fam["spec_version"]
    cases = [cw["case"] for cw in fam["cases"]]
    gen_digest = _sha256_json([c["spec_data"] for c in cases])
    open_cases = []
    for c in cases:
        oc = dict(c)
        oc["lifecycle_state"] = "open"
        oc["bot_eligible"] = True
        open_cases.append(oc)

    entry: dict[str, Any] = {
        "race_id": rid,
        "slug": f"{rid.lower()}-{ver}",
        "version": ver,
        "spec_version": sv,
        "title": fam["title"],
        "source": fam["source"],
        "domain": fam["domain"],
        "family": fam["family_label"],
        "package_path": f"challenges/{rid}/{ver}",
        "activation_status": "open",
        "lifecycle_state": "open",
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
        "summary": fam["summary"],
        "scope_disclaimer": fam["scope_disclaimer"],
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "baseline_total_cost": sum(int(c["baseline_cost"]) for c in cases),
        "reference_total_cost": sum(int(c["reference_cost"]) for c in cases),
        "headroom_status": "HEADROOM_UNKNOWN",
        "headroom_note": "Open for algorithmic discovery; Lean 4.14.0 verified reference strictly improves baseline.",
        "bot_eligible": True,
        "assignable_case_ids": [str(c["case_id"]) for c in cases],
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "optimality_gap_pct": None,
        "lower_bound_axioms": [],
        "lower_bound_replay_command": None,
        "cases": open_cases,
    }
    if sv > 1:
        entry["supersedes_version"] = sv - 1
    if fam["source"] == "ml_frontier":
        entry["ml_frontier"] = {
            "ml_id": rid,
            "generation": "antisat_stream_b",
            "priority": "A",
            "wave": "AS-B",
            "domain_key": fam["domain_key"],
            "impact_area": fam["impact_area"],
            "generator_digest": gen_digest,
        }
    return entry


def write_packages(families: list[dict[str, Any]]) -> None:
    staged_entries: list[dict[str, Any]] = []
    for fam in families:
        rid = fam["race_id"]
        ver = fam["version"]
        sv = fam["spec_version"]
        pkg_dir = REPO_ROOT / "challenges" / rid / ver
        pkg_dir.mkdir(parents=True, exist_ok=True)
        (pkg_dir / "baselines").mkdir(exist_ok=True)
        (pkg_dir / "examples").mkdir(exist_ok=True)
        (pkg_dir / "tests").mkdir(exist_ok=True)

        gen_digest = _sha256_json([cw["case"]["spec_data"] for cw in fam["cases"]])
        cases_doc: dict[str, Any] = {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": rid,
            "version": ver,
            "spec_version": sv,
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
            "headroom_status": "HEADROOM_UNKNOWN",
            "bot_eligible": False,
            "assignable_case_ids": [],
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "cases": [cw["case"] for cw in fam["cases"]],
        }
        if sv > 1:
            cases_doc["supersedes_version"] = sv - 1
        if fam["source"] == "ml_frontier":
            cases_doc["ml_frontier"] = {
                "ml_id": rid,
                "generation": "antisat_stream_b",
                "priority": "A",
                "wave": "AS-B",
                "domain_key": fam["domain_key"],
                "impact_area": fam["impact_area"],
                "generator_digest": gen_digest,
            }
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "challenge.toml").write_text(_render_challenge_toml(fam), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(fam), encoding="utf-8")
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(fam), encoding="utf-8")

        manifest_doc = {
            "schema_version": "rtz-challenge-manifest-v1",
            "race_id": rid,
            "version": ver,
            "spec_version": sv,
            "checker_family": fam["checker_family"],
            "lean_module": fam["lean_module"],
            "lean_theorem": fam["lean_theorem"],
            "alg_block": fam["alg_block"],
            "contract_classification": fam["contract_classification"],
            "executable_scope_note": fam["executable_scope_note"],
            "baseline": "baseline.sbean",
            "reference": "reference.sbean",
            "baselines": [f"baselines/baseline_{cw['case']['case_id']}.sbean" for cw in fam["cases"]],
            "references": [f"examples/reference_{cw['case']['case_id']}.sbean" for cw in fam["cases"]],
            "cases_file": "cases.json",
            "licence": "Apache-2.0",
        }
        _write_json(pkg_dir / "manifest.json", manifest_doc)

        for idx, cw in enumerate(fam["cases"]):
            cid = cw["case"]["case_id"]
            (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
            (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(cw["reference_sbean"], encoding="utf-8")
            if idx == 0:
                (pkg_dir / "baseline.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
                (pkg_dir / "reference.sbean").write_text(cw["reference_sbean"], encoding="utf-8")
                (pkg_dir / "tests" / "invalid_case1.sbean").write_text(cw["invalid_sbean"], encoding="utf-8")

        _write_json(
            pkg_dir / "tests" / "manifest.json",
            {
                "schema_version": "rtz-challenge-tests-v1",
                "race_id": rid,
                "version": ver,
                "positive_cases": [
                    f"baselines/baseline_{cw['case']['case_id']}.sbean" for cw in fam["cases"]
                ] + [
                    f"examples/reference_{cw['case']['case_id']}.sbean" for cw in fam["cases"]
                ],
                "negative_cases": [
                    {
                        "file": "tests/invalid_case1.sbean",
                        "expected": "reject",
                        "reason": fam["cases"][0]["invalid_reason"],
                    }
                ],
            },
        )
        staged_entries.append(build_staged_open_entry(fam))

    _write_json(STAGED_OUT_PATH, staged_entries)


def verify_lean_and_write_evidence(families: list[dict[str, Any]], *, write_evidence: bool, workers: int = 8) -> dict[str, Any]:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    replace_ids = {f["race_id"] for f in families}
    temp_races = [r for r in open_doc["races"] if r["race_id"] not in replace_ids]
    for fam in families:
        temp_races.append(build_staged_open_entry(fam))
    tmp_doc = dict(open_doc)
    tmp_doc["races"] = temp_races

    results: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="rtz_antisat_b_") as td:
        tmp_open = Path(td) / "open_races.json"
        tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")

        def _verify_one_family(fam: dict[str, Any]) -> tuple[str, dict[str, Any], list[str]]:
            rid = fam["race_id"]
            ver = fam["version"]
            pkg_dir = REPO_ROOT / "challenges" / rid / ver
            verified_cases: list[dict[str, Any]] = []
            logs = [f"=== Lean 4.14.0 verified {rid} {ver} ({fam['checker_family']}) ==="]
            for cw in fam["cases"]:
                cid = cw["case"]["case_id"]
                b_path = pkg_dir / "baselines" / f"baseline_{cid}.sbean"
                r_path = pkg_dir / "examples" / f"reference_{cid}.sbean"
                b_raw = b_path.read_text(encoding="utf-8")
                r_raw = r_path.read_text(encoding="utf-8")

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

                logs.append(
                    f"  {cid}: base={brec['cost']} ({b_dt}s) ref={rrec['cost']} ({r_dt}s) "
                    f"axioms={sorted(set(rrec.get('axioms') or []))}"
                )
                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": int(brec["cost"]),
                    "baseline_replay_s": b_dt,
                    "baseline_theorem": str(brec.get("theorem") or fam["lean_theorem"]),
                    "baseline_axioms": sorted(set(brec.get("axioms") or [])),
                    "baseline_sbean_sha256": _sha256_text(b_raw),
                    "reference_cost": int(rrec["cost"]),
                    "reference_replay_s": r_dt,
                    "reference_theorem": str(rrec.get("theorem") or fam["lean_theorem"]),
                    "reference_axioms": sorted(set(rrec.get("axioms") or [])),
                    "reference_sbean_sha256": _sha256_text(r_raw),
                })

            inv_path = pkg_dir / "tests" / "invalid_case1.sbean"
            inv_raw = inv_path.read_text(encoding="utf-8")
            t2 = time.monotonic()
            irec = replay.verify_sbean_bytes(inv_raw.encode("utf-8"), open_races_path=tmp_open)
            inv_dt = round(time.monotonic() - t2, 3)
            if irec.get("accepted") is not False:
                raise RuntimeError(f"{rid} negative fixture unexpectedly accepted: {irec}")
            logs.append(f"  {rid} negative: REJECTED ({inv_dt}s) cat={irec.get('rejection_category')}")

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
            return rid, ev_doc, logs

        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = [pool.submit(_verify_one_family, fam) for fam in families]
            for fut in as_completed(futs):
                rid, ev_doc, logs = fut.result()
                results[rid] = ev_doc
                for line in logs:
                    print(line, flush=True)
    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and Lean-verify Anti-Saturation Stream B (16 packages / 48 cases).")
    parser.add_argument("--check", action="store_true", help="Build in memory and verify deduplication + Python semantics.")
    parser.add_argument("--write", action="store_true", help="Write all 16 package directories and staged_antisat_stream_b.json.")
    parser.add_argument("--verify-lean", action="store_true", help="Run LIVE Lean 4.14.0 replay on all 96 positive + 16 negative .sbean files.")
    parser.add_argument("--write-evidence", action="store_true", help="Write evidence_record.json into each package directory.")
    args = parser.parse_args(argv)

    families = build_all_families()
    check_unique_fingerprints(families)
    print(f"Built {len(families)} packages ({sum(len(f['cases']) for f in families)} cases); ZERO duplicate fingerprints.", flush=True)
    for fam in families:
        cs = ", ".join(f"{cw['case']['case_id']}:{cw['case']['baseline_cost']}->{cw['case']['reference_cost']}" for cw in fam["cases"])
        print(f"  {fam['race_id']:6s} {fam['version']} ({fam['checker_family']:24s}): {cs}", flush=True)

    if args.write:
        write_packages(families)
        print(f"Wrote all {len(families)} packages and {STAGED_OUT_PATH.relative_to(REPO_ROOT)}.", flush=True)
    if args.verify_lean:
        verify_lean_and_write_evidence(families, write_evidence=bool(args.write_evidence))
        print("ALL 96 POSITIVE + 16 NEGATIVE ARTIFACTS VERIFIED IN LIVE LEAN 4.14.0!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
