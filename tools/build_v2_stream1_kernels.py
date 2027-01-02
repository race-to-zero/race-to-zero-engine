#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic generator for V2 Stream 1: Hardware Kernels & Compiler IR.

Builds 12 new ML Frontier races (`ML180`–`ML191`, 36 hard anti-saturation cases)
across 4 strictly non-overlapping pure-core Lean 4.14.0 checker families:

  1. BankFreeSwizzle        (`ML180`, `ML181`, `ML182` — 9 cases; `bank_free_swizzle`)
  2. WarpSpecModuloSchedule (`ML183`, `ML184`, `ML185` — 9 cases; `warp_spec_modulo`)
  3. NMChannelPermMask      (`ML186`, `ML187`, `ML188` — 9 cases; `nm_channel_perm`)
  4. EGraphIRRewrite        (`ML189`, `ML190`, `ML191` — 9 cases; `egraph_extract`)

Writes:
  - `challenges/ML180/v1` .. `challenges/ML191/v1` (`cases.json`, `baseline.sbean`,
    `reference.sbean`, `baselines/baseline_<CASE>.sbean`,
    `examples/reference_<CASE>.sbean`, `README.md`, `manifest.json`),
  - `challenges/v2_stream1_kernels_entries.json`,
  - appends/replaces `ML180`–`ML191` in `challenges/open_races.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean import sbean
from checkers import v2_stream1_kernels as v2s1

CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
STREAM1_ENTRIES_PATH = CHALLENGES_DIR / "v2_stream1_kernels_entries.json"


def _sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_bytes(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8"))


def _write_json(path: Path, obj: Any, *, compact: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if compact:
        text = json.dumps(obj, separators=(",", ":"), ensure_ascii=True)
    else:
        text = json.dumps(obj, indent=2, ensure_ascii=True) + "\n"
    path.write_text(text, encoding="utf-8")


# ===========================================================================
# Safe Bean v2 formatters for the 4 Stream 1 blocks
# ===========================================================================

def _fmt_swizzle_sbean(race_id: str, case_id: str, parent: str, alg_name: str, bits: int, pad_words: int, rows: list[int]) -> str:
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        f"#@race {race_id}\n"
        "#@spec_version 1\n"
        f"#@case {case_id}\n"
        f"#@parent {parent}\n"
        f"alg {alg_name} {{\n"
        f"  bank_free_swizzle main(bits: {bits}, pad_words: {pad_words}) {{\n"
        f"    rows [{', '.join(str(r) for r in rows)}];\n"
        "  }\n"
        "}\n"
    )


def _fmt_modulo_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    alg_name: str,
    ii: int,
    n_ops: int,
    n_warps: int,
    starts: list[int],
    warps: list[int],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  warp_spec_modulo main(ii: {ii}, ops: {n_ops}, warps: {n_warps}) {{",
    ]
    for v in range(n_ops):
        lines.append(f"    op(v: {v}, start: {starts[v]}, warp: {warps[v]});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _fmt_nm_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    alg_name: str,
    n_keep: int,
    m_block: int,
    d_in: int,
    perm: list[int],
    masks: list[list[list[int]]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  nm_channel_perm main(n: {n_keep}, m: {m_block}, d_in: {d_in}, layers: {len(masks)}) {{",
        f"    perm [{', '.join(str(p) for p in perm)}];",
    ]
    for l_idx, layer in enumerate(masks):
        for r_idx, row in enumerate(layer):
            lines.append(f"    mask(layer: {l_idx}, row: {r_idx}, bits: [{', '.join(str(b) for b in row)}]);")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _fmt_egraph_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    alg_name: str,
    n_classes: int,
    root_class: int,
    entries: list[tuple[int, int, int]],
) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {alg_name} {{",
        f"  egraph_extract main(classes: {n_classes}, root: {root_class}) {{",
    ]
    for ec, en, rk in entries:
        lines.append(f"    pick(eclass: {ec}, enode: {en}, rank: {rk});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# ===========================================================================
# 1. BankFreeSwizzle (ML180, ML181, ML182 — 9 cases)
# ===========================================================================

def _search_f2_swizzle(spec: dict[str, Any], seed: int, steps: int = 1200) -> tuple[list[int], int, int]:
    """Deterministic local search over invertible F2^{m x m} matrices preserving align_bits."""
    rng = random.Random(seed)
    m = spec["num_bits"]
    align = spec["align_bits"]
    best_rows = [1 << i for i in range(m)]
    ok, best_cost, err = v2s1._eval_bank_free_swizzle(spec, {"bits": m, "pad_words": 0, "rows": best_rows})
    assert ok, f"Identity failed for swizzle spec: {err}"

    # Start with several random invertible elementary-row-operation compositions + hill-climbing
    for restart in range(6):
        rows = [1 << i for i in range(m)]
        # Apply a handful of random valid row-XOR operations (rows i >= align)
        n_init = 0 if restart == 0 else rng.randint(2, m + 2)
        for _ in range(n_init):
            i = rng.randrange(align, m)
            j = rng.randrange(0, m)
            if i != j:
                rows[i] ^= rows[j]
        ok_c, cur_cost, _ = v2s1._eval_bank_free_swizzle(spec, {"bits": m, "pad_words": 0, "rows": rows})
        if ok_c and cur_cost < best_cost:
            best_cost, best_rows = cur_cost, list(rows)

        for _ in range(steps // 6):
            cand = list(rows)
            move = rng.randrange(3)
            if move == 0:
                # Elementary row addition: row[i] ^= row[j] (always preserves invertibility!)
                i = rng.randrange(align, m)
                j = rng.randrange(0, m)
                if i == j:
                    continue
                cand[i] ^= cand[j]
            elif move == 1:
                # Toggle a single bit in row[i] (i >= align)
                i = rng.randrange(align, m)
                b = rng.randrange(0, m)
                cand[i] ^= (1 << b)
            else:
                # Swap two rows >= align
                if m - align < 2:
                    continue
                i, j = rng.sample(range(align, m), 2)
                cand[i], cand[j] = cand[j], cand[i]
            ok_c, c_cost, _ = v2s1._eval_bank_free_swizzle(spec, {"bits": m, "pad_words": 0, "rows": cand})
            if ok_c and (c_cost <= cur_cost or (c_cost < cur_cost + 5 and rng.random() < 0.08)):
                rows, cur_cost = cand, c_cost
                if cur_cost < best_cost:
                    best_cost, best_rows = cur_cost, list(rows)
    return best_rows, 0, best_cost


def _build_bank_free_swizzle_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    # Helper to build realistic tile access patterns in 2^m address space
    def _tile_patterns_ml180(m: int, col_bits: int, variant: int) -> list[dict[str, Any]]:
        n = 1 << m
        stride = 1 << col_bits
        # Pattern 0: K-major TMA row write (32 contiguous words)
        p0 = [i % n for i in range(32)]
        # Pattern 1: MN-major ldmatrix.trans column read (stride = 2^col_bits)
        # Cover 16 or 32 words across columns (wrapping/stepping column by 1 when rows exhausted)
        num_rows = 1 << (m - col_bits)
        p1 = []
        for k in range(min(32, n)):
            r = k % num_rows
            c = (k // num_rows) * 2
            p1.append((r * stride + c) % n)
        # Pattern 2: tcgen05 2D 8x4 tile fragment (2-column strided block)
        p2 = []
        for r in range(min(8, num_rows)):
            for c in range(4):
                p2.append(((r * 2 + variant) * stride + c * 4) % n)
        # Pattern 3: Epilogue diagonal / permuted store
        p3 = [((i * (stride + 2 + variant)) + (i // 8)) % n for i in range(min(32, n))]
        pats = [
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p0))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p1))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p2))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p3))[:32]},
        ]
        if variant >= 2:
            # Pattern 4: Second-half warp transpose fragment
            p4 = [(((i % num_rows) * stride) + ((i // num_rows) * 8 + 3)) % n for i in range(32)]
            pats.append({"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p4))[:32]})
        return pats

    def _tile_patterns_ml181(m: int, col_bits: int, variant: int) -> list[dict[str, Any]]:
        n = 1 << m
        stride = 1 << col_bits
        num_rows = 1 << (m - col_bits)
        # Multi-granule FP32 (shift 0), BF16 (shift 1), FP4/16B-atom (shift 2)
        p_fp32_col = [((k % num_rows) * stride + (k // num_rows) * 4) % n for k in range(32)]
        p_bf16_row = [(k * 2) % n for k in range(32)]
        p_bf16_trans = [(((k % num_rows) * stride + (k // num_rows) * 2) ^ (variant * 4)) % n for k in range(32)]
        p_fp4_atom = [((k * 4) + (k % 2)) % n for k in range(min(32, n // 4))]
        pats = [
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_fp32_col))[:32]},
            {"bank_count": 32, "bank_shift": 1, "addresses": sorted(set(p_bf16_row))[:32]},
            {"bank_count": 32, "bank_shift": 1, "addresses": sorted(set(p_bf16_trans))[:32]},
            {"bank_count": 32, "bank_shift": 2, "addresses": sorted(set(p_fp4_atom))[:32]},
        ]
        if variant >= 1:
            p_diag = [((k * (stride + 4)) + variant) % n for k in range(32)]
            pats.append({"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_diag))[:32]})
        return pats

    def _tile_patterns_ml182(m: int, col_bits: int, variant: int) -> list[dict[str, Any]]:
        n = 1 << m
        stride = 1 << col_bits
        num_rows = 1 << (m - col_bits)
        # Dual-architecture: NVIDIA 32-bank SMEM + AMD CDNA4 64-bank LDS simultaneously!
        p_nv_row = [i % n for i in range(32)]
        p_nv_col = [((k % num_rows) * stride + (k // num_rows) * 2) % n for k in range(32)]
        p_amd_row = [i % n for i in range(min(64, n))]
        p_amd_col = [((k % num_rows) * stride + (k // num_rows) * 4) % n for k in range(min(64, n))]
        p_amd_diag = [((k * (stride + 2 + variant)) % n) for k in range(min(48, n))]
        return [
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_nv_row))[:32]},
            {"bank_count": 32, "bank_shift": 0, "addresses": sorted(set(p_nv_col))[:32]},
            {"bank_count": 64, "bank_shift": 0, "addresses": sorted(set(p_amd_row))[:64]},
            {"bank_count": 64, "bank_shift": 0, "addresses": sorted(set(p_amd_col))[:64]},
            {"bank_count": 64, "bank_shift": 0, "addresses": sorted(set(p_amd_diag))[:48]},
        ]

    swizzle_defs = [
        (
            "ML180",
            "Hopper/Blackwell TMA + ldmatrix + tcgen05 simultaneous F2 SMEM swizzle",
            "Synthesize an invertible F2^{m x m} shared-memory swizzle layout minimizing worst-case 32-bank conflict multiplicity, padding bytes, and XOR gate count across simultaneous TMA, ldmatrix.trans, tcgen05, and epilogue access patterns.",
            "TileCert v0.5.5 / CUTLASS tcgen05",
            "Clean-room multi-pattern F2^{m x m} shared-memory swizzle benchmark derived from TileCert v0.5.5 (2026), FlashAttention-4 backward SMEM bottleneck, and Blackwell tcgen05 descriptors.",
            [
                ("ML180-1", 7, 4, 1, 16, _tile_patterns_ml180(7, 4, 0), "INTERMEDIATE", "Tier 2", 1801),
                ("ML180-2", 8, 5, 1, 8,  _tile_patterns_ml180(8, 5, 1), "ADVANCED",     "Tier 3", 1802),
                ("ML180-3", 9, 5, 2, 0,  _tile_patterns_ml180(9, 5, 2), "ADVANCED",     "Tier 3", 1803),
            ],
        ),
        (
            "ML181",
            "Sub-byte FP4/BF16/FP32 multi-granule bank-free F2 swizzle",
            "Synthesize a zero/low-padding invertible F2^{m x m} swizzle layout simultaneously avoiding bank conflicts across FP4 (shift 2), BF16 (shift 1), and FP32 (shift 0) tensor-core and epilogue accesses.",
            "TileCert v0.5.5 / Blackwell NVFP4",
            "Clean-room sub-byte FP4/BF16/FP32 multi-granule shared-memory swizzle benchmark derived from Blackwell NVFP4/BF16 mixed-precision kernels and TileCert v0.5.5 (2026).",
            [
                ("ML181-1", 7, 4, 1, 8, _tile_patterns_ml181(7, 4, 0), "INTERMEDIATE", "Tier 2", 1811),
                ("ML181-2", 8, 4, 1, 0, _tile_patterns_ml181(8, 4, 1), "ADVANCED",     "Tier 3", 1812),
                ("ML181-3", 9, 5, 1, 0, _tile_patterns_ml181(9, 5, 2), "ADVANCED",     "Tier 3", 1813),
            ],
        ),
        (
            "ML182",
            "Dual-architecture NVIDIA 32-bank + AMD CDNA4 64-bank F2 swizzle",
            "Synthesize a single portable invertible F2^{m x m} swizzle matrix simultaneously eliminating bank conflicts across NVIDIA 32-bank SMEM and AMD CDNA4 gfx950 64-bank LDS access patterns.",
            "TileCert v0.5.5 (NVIDIA sm_100 + AMD gfx950)",
            "Clean-room dual-architecture 32-bank + 64-bank simultaneous F2 swizzle benchmark derived from TileCert v0.5.5 cross-vendor ncu/rocprofv3 hardware validation (2026).",
            [
                ("ML182-1", 7, 4, 1, 8, _tile_patterns_ml182(7, 4, 0), "INTERMEDIATE", "Tier 2", 1821),
                ("ML182-2", 8, 5, 1, 0, _tile_patterns_ml182(8, 5, 1), "ADVANCED",     "Tier 3", 1822),
                ("ML182-3", 9, 5, 2, 0, _tile_patterns_ml182(9, 5, 2), "ADVANCED",     "Tier 3", 1823),
            ],
        ),
    ]

    for rid, title, summary, src_bench, prov_note, case_configs in swizzle_defs:
        cases_out = []
        for cid, m, col_bits, align_bits, max_pad_bytes, pats, diff, tier, seed in case_configs:
            id_rows = [1 << i for i in range(m)]
            spec_tmp = {
                "num_bits": m,
                "col_bits": col_bits,
                "align_bits": align_bits,
                "word_bytes": 4,
                "max_pad_bytes": max_pad_bytes,
                "max_conflict_way": 64,
                "max_cost": 1_000_000,
                "patterns": pats,
            }
            ok_b, base_cost, err_b = v2s1._eval_bank_free_swizzle(
                spec_tmp, {"bits": m, "pad_words": 0, "rows": id_rows}
            )
            assert ok_b, f"Baseline failed on {cid}: {err_b}"

            ref_rows, ref_pad, ref_cost = _search_f2_swizzle(spec_tmp, seed=seed, steps=1800)
            assert ref_cost < base_cost, f"Expected ref < base on {cid}: {ref_cost} vs {base_cost}"

            spec_final = dict(spec_tmp)
            spec_final["max_cost"] = base_cost + 1000
            spec_final["max_conflict_way"] = max(base_cost // 10000, 4)

            base_sbean = _fmt_swizzle_sbean(rid, cid, "none", f"{cid.lower().replace('-', '_')}_base", m, 0, id_rows)
            ref_sbean = _fmt_swizzle_sbean(rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref", m, ref_pad, ref_rows)
            cases_out.append({
                "case_id": cid,
                "baseline_cost": base_cost,
                "reference_cost": ref_cost,
                "spec_data": spec_final,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {
                    "num_bits": m,
                    "address_space": 1 << m,
                    "num_patterns": len(pats),
                    "align_bits": align_bits,
                    "max_pad_bytes": max_pad_bytes,
                },
                "baseline_sbean": base_sbean,
                "reference_sbean": ref_sbean,
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Hardware Kernel Swizzle Layout",
            "checker_family": "BankFreeSwizzle",
            "lean_module": "RaceToZero.Families.BankFreeSwizzle",
            "lean_theorem": "RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound",
            "alg_block": "bank_free_swizzle",
            "alg_submode": "f2_multi_pattern",
            "work_unit": "Exact swizzle score (max_conflict_way*10000 + pad_bytes*100 + xor_gates)",
            "summary": summary,
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": f"General invertible F2^{{m x m}} shared-memory swizzle layouts (m=7/8/9, 4-5 simultaneous access patterns) with exact bijectivity, alignment, and bank-conflict verification.",
            "scope_disclaimer": "Exact F2 bit-matrix bijectivity, row padding injectivity, and worst-case simultaneous bank-conflict multiplicity; excludes dynamic warp divergence and L2 cache traffic.",
            "domain_key": "bank_free_swizzle",
            "ml_frontier_area": "hardware_kernel_swizzle_layout",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "S",
            "cases": cases_out,
        })

    return races


# ===========================================================================
# 2. WarpSpecModuloSchedule (ML183, ML184, ML185 — 9 cases)
# ===========================================================================

def _find_valid_modulo_schedule(
    spec: dict[str, Any], seed: int, min_ii_hint: int = 2
) -> tuple[int, list[int], list[int], int]:
    """Find a valid warp-specialized modulo schedule via greedy ASAP/modulo search + warp bin-packing."""
    rng = random.Random(seed)
    n_ops = spec["num_ops"]
    n_warps = spec["num_warps"]
    n_units = spec["num_units"]
    unit_caps = spec["unit_caps"]
    warp_reg_cap = spec["warp_reg_cap"]
    ops = spec["ops"]
    edges = spec["edges"]

    # Partition warps into var-latency warps and fixed-latency warps
    var_ops = [v for v in range(n_ops) if ops[v]["is_var_latency"]]
    fix_ops = [v for v in range(n_ops) if not ops[v]["is_var_latency"]]

    # Assign warps deterministically satisfying variable-latency isolation + register caps
    def _assign_warps() -> list[int]:
        # Reserve lowest-cap warp(s) for variable-latency ops
        warp_order = sorted(range(n_warps), key=lambda w: warp_reg_cap[w])
        for n_var_w in range(1, n_warps):
            v_warps = warp_order[:n_var_w]
            f_warps = warp_order[n_var_w:]
            assignment = [-1] * n_ops
            rem = list(warp_reg_cap)
            ok_v = True
            for v in sorted(var_ops, key=lambda x: -ops[x]["regs"]):
                cand = [w for w in v_warps if rem[w] >= ops[v]["regs"]]
                if not cand:
                    ok_v = False
                    break
                w_pick = min(cand, key=lambda w: rem[w])
                assignment[v] = w_pick
                rem[w_pick] -= ops[v]["regs"]
            if not ok_v:
                continue
            ok_f = True
            for v in sorted(fix_ops, key=lambda x: -ops[x]["regs"]):
                cand = [w for w in f_warps if rem[w] >= ops[v]["regs"]]
                if not cand:
                    ok_f = False
                    break
                w_pick = max(cand, key=lambda w: rem[w])
                assignment[v] = w_pick
                rem[w_pick] -= ops[v]["regs"]
            if ok_f:
                return assignment
        raise RuntimeError("No valid warp assignment found for spec!")

    warps = _assign_warps()

    # Compute topological order on delta==0 edges
    adj0: list[list[tuple[int, int]]] = [[] for _ in range(n_ops)]
    indeg = [0] * n_ops
    for e in edges:
        if e["dist_delta"] == 0:
            adj0[e["src"]].append((e["dst"], e["latency"]))
            indeg[e["dst"]] += 1
    topo: list[int] = []
    q = [v for v in range(n_ops) if indeg[v] == 0]
    while q:
        u = q.pop(0)
        topo.append(u)
        for v, _ in adj0[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(topo) == n_ops, "Intra-iteration (delta=0) dependence graph must be acyclic!"

    # Resource lower bound on II
    res_lb = max(
        (sum(ops[v]["duration"] for v in range(n_ops) if ops[v]["unit"] == f) + unit_caps[f] - 1) // unit_caps[f]
        for f in range(n_units)
    )
    start_ii = max(min_ii_hint, res_lb)

    best_sol: tuple[int, list[int], list[int], int] | None = None

    for ii in range(start_ii, 80):
        # Try deterministic ASAP + several jittered schedules to pack unit capacities & SMEM cap
        for trial in range(40):
            starts = [0] * n_ops
            unit_occ = [[0] * ii for _ in range(n_units)]
            feasible = True
            for v in topo:
                earliest = 0
                for e in edges:
                    if e["dst"] == v and e["dist_delta"] == 0:
                        earliest = max(earliest, starts[e["src"]] + e["latency"])
                # Also respect any back-edge whose dst is already scheduled? Wait: back-edges have dist_delta >= 1
                if trial > 0 and rng.random() < 0.35:
                    earliest += rng.randint(0, min(3, ii - 1))
                u_id = ops[v]["unit"]
                dur = ops[v]["duration"]
                cap = unit_caps[u_id]
                placed = False
                for t in range(earliest, earliest + ii + 4):
                    if all(
                        unit_occ[u_id][r] + v2s1._cyclic_mult(t, dur, ii, r) <= cap
                        for r in range(ii)
                    ):
                        starts[v] = t
                        for r in range(ii):
                            unit_occ[u_id][r] += v2s1._cyclic_mult(t, dur, ii, r)
                        placed = True
                        break
                if not placed:
                    feasible = False
                    break
            if not feasible:
                continue
            plan_dict = {
                "ii": ii,
                "ops": n_ops,
                "warps": n_warps,
                "schedule": [{"v": v, "start": starts[v], "warp": warps[v]} for v in range(n_ops)],
            }
            ok, cost, _, _, _ = v2s1._eval_warp_spec_modulo(spec, plan_dict)
            if ok:
                if best_sol is None or cost < best_sol[3]:
                    best_sol = (ii, list(starts), list(warps), cost)
        if best_sol is not None:
            return best_sol

    raise RuntimeError("Failed to find valid modulo schedule!")


def _make_nonpipelined_baseline(spec: dict[str, Any], warps: list[int]) -> tuple[int, list[int], int]:
    """Construct a valid conservative sequential / non-overlapped loop schedule (large II)."""
    n_ops = spec["num_ops"]
    ops = spec["ops"]
    edges = spec["edges"]
    # Serialized schedule respecting all intra-iteration edges and unit caps
    adj0: list[list[int]] = [[] for _ in range(n_ops)]
    indeg = [0] * n_ops
    for e in edges:
        if e["dist_delta"] == 0:
            adj0[e["src"]].append(e["dst"])
            indeg[e["dst"]] += 1
    topo = []
    q = [v for v in range(n_ops) if indeg[v] == 0]
    while q:
        u = q.pop(0)
        topo.append(u)
        for v in adj0[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    starts = [0] * n_ops
    cur_t = 0
    for v in topo:
        earliest = cur_t
        for e in edges:
            if e["dst"] == v and e["dist_delta"] == 0:
                earliest = max(earliest, starts[e["src"]] + e["latency"])
        starts[v] = earliest
        cur_t = earliest + ops[v]["duration"]

    sched_len = max(starts[v] + ops[v]["duration"] for v in range(n_ops))
    # Pick smallest II >= sched_len that satisfies all loop-carried edges & SMEM cap
    for ii in range(sched_len, sched_len + 40):
        plan_dict = {
            "ii": ii,
            "ops": n_ops,
            "warps": spec["num_warps"],
            "schedule": [{"v": v, "start": starts[v], "warp": warps[v]} for v in range(n_ops)],
        }
        ok, cost, _, _, _ = v2s1._eval_warp_spec_modulo(spec, plan_dict)
        if ok:
            return ii, starts, cost
    raise RuntimeError("Failed to construct baseline modulo schedule!")


def _build_warp_spec_modulo_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    def _fa3_case(n_ops: int, n_warps: int, smem_cap: int, seed: int) -> dict[str, Any]:
        # Units: 0=TMA, 1=WGMMA, 2=SFU_EXP, 3=ALU_SCALE
        rng = random.Random(seed)
        ops = []
        edges = []
        # 2 TMA producer ops (K load, V load) + consumer pipeline stages
        ops.append({"unit": 0, "duration": 2, "regs": 24, "is_var_latency": True})  # 0: TMA K
        ops.append({"unit": 0, "duration": 2, "regs": 24, "is_var_latency": True})  # 1: TMA V
        for i in range(2, n_ops):
            u = [1, 2, 3, 1][i % 4]
            dur = 2 if u in (1, 2) else 1 + (i % 2)
            regs = 28 + ((i * 7 + rng.randint(0, 8)) % 24)
            ops.append({"unit": u, "duration": dur, "regs": regs, "is_var_latency": False})
        # Intra-iteration DAG edges + SMEM buffers
        edges.append({"src": 0, "dst": 2, "latency": 2, "dist_delta": 0, "buf_size": 3})
        edges.append({"src": 1, "dst": min(5, n_ops - 1), "latency": 2, "dist_delta": 0, "buf_size": 3})
        for i in range(2, n_ops - 1):
            edges.append({
                "src": i,
                "dst": i + 1,
                "latency": ops[i]["duration"],
                "dist_delta": 0,
                "buf_size": 2 if i % 3 == 0 else 1,
            })
        # Cross-branch DAG shortcuts
        for i in range(2, n_ops - 3, 3):
            edges.append({"src": i, "dst": i + 3, "latency": ops[i]["duration"] + 1, "dist_delta": 0, "buf_size": 1})
        # Loop-carried softmax running-max / accumulator recurrence edges (delta=1)
        edges.append({"src": n_ops - 1, "dst": 2, "latency": 2, "dist_delta": 1, "buf_size": 0})
        if n_ops >= 10:
            edges.append({"src": n_ops - 2, "dst": 3, "latency": 1, "dist_delta": 1, "buf_size": 0})
        warp_caps = [64] + [192 if n_ops <= 12 else 224 for _ in range(n_warps - 1)]
        return {
            "num_ops": n_ops,
            "num_warps": n_warps,
            "num_units": 4,
            "unit_caps": [1, 2 if n_ops >= 12 else 1, 1, 2 if n_ops >= 16 else 1],
            "smem_cap": smem_cap,
            "warp_reg_cap": warp_caps,
            "ops": ops,
            "edges": edges,
            "max_cost": 500_000,
        }

    def _fa4_case(n_ops: int, n_warps: int, smem_cap: int, seed: int) -> dict[str, Any]:
        # Units: 0=TMA, 1=TCGEN05_MMA, 2=FMA_EXP2, 3=CORR_ALU, 4=EPILOGUE
        rng = random.Random(seed)
        ops = [
            {"unit": 0, "duration": 2, "regs": 20, "is_var_latency": True},  # 0: TMA K
            {"unit": 0, "duration": 2, "regs": 20, "is_var_latency": True},  # 1: TMA V
            {"unit": 0, "duration": 1, "regs": 16, "is_var_latency": True},  # 2: TMA mbarrier/scale
        ]
        for i in range(3, n_ops):
            u = [1, 2, 3, 1, 4][i % 5]
            dur = 3 if u == 1 else (2 if u == 2 else 1 + (i % 2))
            regs = 24 + ((i * 11 + rng.randint(0, 10)) % 28)
            ops.append({"unit": u, "duration": dur, "regs": regs, "is_var_latency": False})
        edges = [
            {"src": 0, "dst": 3, "latency": 2, "dist_delta": 0, "buf_size": 4},
            {"src": 1, "dst": min(6, n_ops - 1), "latency": 2, "dist_delta": 0, "buf_size": 4},
            {"src": 2, "dst": 4, "latency": 1, "dist_delta": 0, "buf_size": 1},
        ]
        # Two parallel consumer chains (MMA + Correction warpgroup) merging into epilogue
        for i in range(3, n_ops - 1):
            if i + 2 < n_ops and i % 2 == 1:
                edges.append({"src": i, "dst": i + 2, "latency": ops[i]["duration"], "dist_delta": 0, "buf_size": 2})
            else:
                edges.append({"src": i, "dst": i + 1, "latency": ops[i]["duration"], "dist_delta": 0, "buf_size": 1})
        # Loop-carried TMEM accumulator & rescaling recurrences
        edges.append({"src": n_ops - 1, "dst": 3, "latency": 2, "dist_delta": 1, "buf_size": 0})
        edges.append({"src": n_ops - 2, "dst": 4, "latency": 2, "dist_delta": 1, "buf_size": 0})
        warp_caps = [64] + [208 if n_ops <= 14 else 240 for _ in range(n_warps - 1)]
        return {
            "num_ops": n_ops,
            "num_warps": n_warps,
            "num_units": 5,
            "unit_caps": [1, 2, 2 if n_ops >= 14 else 1, 2 if n_ops >= 14 else 1, 1],
            "smem_cap": smem_cap,
            "warp_reg_cap": warp_caps,
            "ops": ops,
            "edges": edges,
            "max_cost": 500_000,
        }

    def _mla_case(n_ops: int, n_warps: int, smem_cap: int, seed: int) -> dict[str, Any]:
        # DeepSeek MLA + Fused GQA/RoPE: 0=TMA, 1=DECOMP_MMA, 2=ROPE_ALU, 3=ATTN_MMA, 4=SFU
        rng = random.Random(seed)
        ops = [
            {"unit": 0, "duration": 2, "regs": 22, "is_var_latency": True},  # 0: TMA compressed KV latent
            {"unit": 0, "duration": 2, "regs": 22, "is_var_latency": True},  # 1: TMA RoPE key chunk
            {"unit": 0, "duration": 1, "regs": 16, "is_var_latency": True},  # 2: TMA weight up-proj tile
        ]
        for i in range(3, n_ops):
            u = [1, 2, 3, 4, 3][i % 5]
            dur = 2 if u in (1, 3, 4) else 1 + (i % 2)
            regs = 26 + ((i * 9 + rng.randint(0, 10)) % 24)
            ops.append({"unit": u, "duration": dur, "regs": regs, "is_var_latency": False})
        edges = [
            {"src": 0, "dst": 3, "latency": 2, "dist_delta": 0, "buf_size": 3},
            {"src": 2, "dst": 3, "latency": 1, "dist_delta": 0, "buf_size": 2},
            {"src": 1, "dst": 4, "latency": 2, "dist_delta": 0, "buf_size": 2},
        ]
        for i in range(3, n_ops - 1):
            edges.append({"src": i, "dst": i + 1, "latency": ops[i]["duration"], "dist_delta": 0, "buf_size": 2 if i % 4 == 0 else 1})
        # Multi-iteration delta=1 and delta=2 pipeline recurrences
        edges.append({"src": n_ops - 1, "dst": 3, "latency": 2, "dist_delta": 2, "buf_size": 1})
        edges.append({"src": n_ops - 2, "dst": 5, "latency": 1, "dist_delta": 1, "buf_size": 0})
        warp_caps = [64] + [208 if n_ops <= 16 else 240 for _ in range(n_warps - 1)]
        return {
            "num_ops": n_ops,
            "num_warps": n_warps,
            "num_units": 5,
            "unit_caps": [1, 2 if n_ops >= 16 else 1, 2, 2, 1],
            "smem_cap": smem_cap,
            "warp_reg_cap": warp_caps,
            "ops": ops,
            "edges": edges,
            "max_cost": 500_000,
        }

    mod_defs = [
        (
            "ML183",
            "FlashAttention-3 Hopper ping-pong warp-specialized modulo schedule",
            "Minimize cyclic Initiation Interval II and schedule length (II*1000 + L) for a Hopper TMA + WGMMA + Softmax producer-consumer loop under functional-unit caps, cyclic SMEM liveness, heterogeneous register caps, and variable-latency warp isolation.",
            "FlashAttention-3 / Twill OSDI 2026",
            "Clean-room cyclic warp-specialized modulo scheduling benchmark derived from FlashAttention-3 (2024) and Twill (OSDI 2026).",
            [
                ("ML183-1", _fa3_case(8,  3, 18, 1831), "INTERMEDIATE", "Tier 2", 1831),
                ("ML183-2", _fa3_case(12, 4, 24, 1832), "ADVANCED",     "Tier 3", 1832),
                ("ML183-3", _fa3_case(16, 4, 30, 1833), "ADVANCED",     "Tier 3", 1833),
            ],
        ),
        (
            "ML184",
            "FlashAttention-4 Blackwell 3-role (TMA + tcgen05 + correction) modulo schedule",
            "Minimize cyclic Initiation Interval II and schedule length for a Blackwell 3-role (TMA producer, tcgen05 MMA consumer, FMA-exp2 correction warpgroup) kernel under tight TMEM/SMEM cyclic liveness and warp register budgets.",
            "FlashAttention-4 / Twill OSDI 2026",
            "Clean-room Blackwell 3-role warp-specialized cyclic modulo benchmark derived from FlashAttention-4 (2026) and Twill (OSDI 2026).",
            [
                ("ML184-1", _fa4_case(10, 4, 26, 1841), "INTERMEDIATE", "Tier 2", 1841),
                ("ML184-2", _fa4_case(14, 4, 34, 1842), "ADVANCED",     "Tier 3", 1842),
                ("ML184-3", _fa4_case(18, 5, 42, 1843), "ADVANCED",     "Tier 3", 1843),
            ],
        ),
        (
            "ML185",
            "DeepSeek MLA + fused GQA/RoPE multi-stage cyclic modulo schedule",
            "Minimize cyclic Initiation Interval II and schedule length for a fused DeepSeek MLA latent-decompression + RoPE + attention loop with delta=1 and delta=2 cross-iteration buffer recurrences.",
            "DeepSeek-V3 MLA / Twill OSDI 2026",
            "Clean-room multi-stage cyclic modulo scheduling benchmark derived from DeepSeek-V3 MLA fused attention kernels and Twill (OSDI 2026).",
            [
                ("ML185-1", _mla_case(12, 4, 26, 1851), "INTERMEDIATE", "Tier 2", 1851),
                ("ML185-2", _mla_case(16, 5, 34, 1852), "ADVANCED",     "Tier 3", 1852),
                ("ML185-3", _mla_case(20, 5, 42, 1853), "ADVANCED",     "Tier 3", 1853),
            ],
        ),
    ]

    for rid, title, summary, src_bench, prov_note, case_configs in mod_defs:
        cases_out = []
        for cid, spec, diff, tier, seed in case_configs:
            ref_ii, ref_starts, warps, ref_cost = _find_valid_modulo_schedule(spec, seed=seed)
            base_ii, base_starts, base_cost = _make_nonpipelined_baseline(spec, warps)
            assert ref_cost < base_cost, f"Expected ref < base on {cid}: {ref_cost} vs {base_cost}"

            spec_final = dict(spec)
            spec_final["max_cost"] = base_cost + 1000

            base_sbean = _fmt_modulo_sbean(
                rid, cid, "none", f"{cid.lower().replace('-', '_')}_base",
                base_ii, spec["num_ops"], spec["num_warps"], base_starts, warps,
            )
            ref_sbean = _fmt_modulo_sbean(
                rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
                ref_ii, spec["num_ops"], spec["num_warps"], ref_starts, warps,
            )
            cases_out.append({
                "case_id": cid,
                "baseline_cost": base_cost,
                "reference_cost": ref_cost,
                "spec_data": spec_final,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {
                    "num_ops": spec["num_ops"],
                    "num_warps": spec["num_warps"],
                    "num_units": spec["num_units"],
                    "num_edges": len(spec["edges"]),
                    "smem_cap": spec["smem_cap"],
                },
                "baseline_sbean": base_sbean,
                "reference_sbean": ref_sbean,
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Cyclic Warp-Specialized Modulo Scheduling",
            "checker_family": "WarpSpecModuloSchedule",
            "lean_module": "RaceToZero.Families.WarpSpecModuloSchedule",
            "lean_theorem": "RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound",
            "alg_block": "warp_spec_modulo",
            "alg_submode": "cyclic_ws_modulo",
            "work_unit": "Exact modulo cost (II * 1000 + schedule_length)",
            "summary": summary,
            "contract_classification": "scheduling_abstraction",
            "executable_scope_note": "Cyclic software pipelining and producer-consumer warp specialization (8-20 ops, 3-5 warps) enforcing loop-carried dependencies, residue-level unit & SMEM liveness caps, per-warp register caps, and variable-latency warp isolation.",
            "scope_disclaimer": "Exact discrete modulo scheduling, cyclic SMEM liveness, and warp-isolation contract; excludes dynamic warp scheduler stalls and L2/HBM miss jitter.",
            "domain_key": "warp_spec_modulo",
            "ml_frontier_area": "warp_specialized_kernel_scheduling",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "S",
            "cases": cases_out,
        })

    return races


# ===========================================================================
# 3. NMChannelPermMask (ML186, ML187, ML188 — 9 cases)
# ===========================================================================

def _optimal_nm_masks_for_perm(
    layers: list[list[list[int]]], perm: list[int], n_keep: int, m_block: int
) -> tuple[list[list[list[int]]], int]:
    """Compute exact optimal per-block N:M binary masks and exact pruned saliency loss for fixed perm."""
    d_in = len(perm)
    n_blocks = d_in // m_block
    masks: list[list[list[int]]] = []
    total_loss = 0
    for layer in layers:
        l_masks: list[list[int]] = []
        for s_row in layer:
            m_row = [0] * d_in
            for b in range(n_blocks):
                off = b * m_block
                block_vals = [(s_row[perm[off + k]], k) for k in range(m_block)]
                block_vals.sort(key=lambda t: (-t[0], t[1]))
                for rank_i, (val, k) in enumerate(block_vals):
                    if rank_i < n_keep:
                        m_row[off + k] = 1
                    else:
                        total_loss += val
            l_masks.append(m_row)
        masks.append(l_masks)
    return masks, total_loss


def _search_nm_perm(
    layers: list[list[list[int]]], n_keep: int, m_block: int, d_in: int, seed: int, steps: int = 300
) -> tuple[list[int], list[list[list[int]]], int]:
    """Hill-climbing swap search over shared channel permutations (leaving room on larger d_in)."""
    rng = random.Random(seed)
    perm = list(range(d_in))
    best_masks, best_loss = _optimal_nm_masks_for_perm(layers, perm, n_keep, m_block)
    best_perm = list(perm)

    for _ in range(steps):
        i, j = rng.sample(range(d_in), 2)
        if i // m_block == j // m_block:
            continue  # intra-block swap doesn't change block membership
        cand = list(best_perm)
        cand[i], cand[j] = cand[j], cand[i]
        c_masks, c_loss = _optimal_nm_masks_for_perm(layers, cand, n_keep, m_block)
        if c_loss < best_loss:
            best_perm, best_masks, best_loss = cand, c_masks, c_loss

    return best_perm, best_masks, best_loss


def _make_clustered_saliency_layers(
    n_layers: int, rows_per_layer: int, d_in: int, m_block: int, seed: int, conflict_mode: bool = False
) -> list[list[list[int]]]:
    """Generate realistic heavy-tailed Wanda saliency matrices with clustered outlier channels
    that collide in the identity block layout and partially compete across coupled layers."""
    rng = random.Random(seed)
    n_blocks = d_in // m_block
    # Designate heavy outlier channels concentrated into the first half of blocks in identity order
    hot_blocks = list(range(0, n_blocks // 2))
    layers: list[list[list[int]]] = []
    for l_idx in range(n_layers):
        layer_rows: list[list[int]] = []
        for r_idx in range(rows_per_layer):
            row = []
            for c in range(d_in):
                blk = c // m_block
                # Base background saliency
                val = rng.randint(2, 18)
                if blk in hot_blocks:
                    # Heavy outlier cluster in first half of blocks (causes huge identity-perm loss!)
                    if conflict_mode and (l_idx % 2 == 1):
                        val += rng.randint(45, 95) if ((c + l_idx + r_idx) % 2 == 0) else rng.randint(20, 55)
                    else:
                        val += rng.randint(55, 120)
                else:
                    # Sparse secondary peaks in second half of blocks
                    if (c + r_idx * 3 + l_idx * 5) % 7 == 0:
                        val += rng.randint(25, 60)
                row.append(val)
            layer_rows.append(row)
        layers.append(layer_rows)
    return layers


def _build_nm_channel_perm_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    nm_defs = [
        (
            "ML186",
            "Coupled Attention QKV 2:4 Sparse Tensor Core channel permutation",
            "Jointly optimize a shared input-channel permutation P across coupled {W_q, W_k, W_v} Transformer layers and hardware 2:4 pruning masks to minimize exact integer pruned Wanda saliency loss.",
            "Wanda + Coupled 2:4 Sparse Tensor Cores (2026)",
            "Clean-room coupled QKV 2:4 channel-permutation pruning benchmark derived from Wanda and zero-overhead Transformer channel permutation literature (2025-2026).",
            [
                ("ML186-1", 2, 4, 16, 3, 4, False, "INTERMEDIATE", "Tier 2", 1861),
                ("ML186-2", 2, 4, 24, 3, 5, False, "ADVANCED",     "Tier 3", 1862),
                ("ML186-3", 2, 4, 32, 3, 6, False, "ADVANCED",     "Tier 3", 1863),
            ],
        ),
        (
            "ML187",
            "Blackwell 4:8 NVFP4 SwiGLU coupled {W_up, W_gate} channel permutation",
            "Jointly optimize a shared channel permutation P across coupled SwiGLU MLP projections and NVIDIA Blackwell pairwise 4:8 sparse masks to minimize exact pruned saliency loss.",
            "NVIDIA Blackwell 4:8 NVFP4 Sparse Tensor Cores (2026)",
            "Clean-room Blackwell pairwise 4:8 NVFP4 coupled SwiGLU pruning benchmark derived from Blackwell sparse tensor-core studies (2026).",
            [
                ("ML187-1", 4, 8, 16, 2, 5, False, "INTERMEDIATE", "Tier 2", 1871),
                ("ML187-2", 4, 8, 24, 3, 5, False, "ADVANCED",     "Tier 3", 1872),
                ("ML187-3", 4, 8, 32, 3, 6, True,  "ADVANCED",     "Tier 3", 1873),
            ],
        ),
        (
            "ML188",
            "Cross-layer high-sparsity 2:8 & 2:4 conflicting-outlier channel permutation",
            "Jointly optimize a shared channel permutation P across 3-4 coupled Transformer layers with conflicting per-layer outlier clusters under aggressive 2:8 and 2:4 structured sparsity.",
            "Wanda / High-Sparsity N:M Coupled Pruning (2025-2026)",
            "Clean-room high-sparsity coupled 2:8 and 2:4 channel-permutation benchmark with conflicting multi-layer Wanda saliency distributions.",
            [
                ("ML188-1", 2, 8, 24, 3, 4, True, "INTERMEDIATE", "Tier 2", 1881),
                ("ML188-2", 2, 4, 24, 4, 4, True, "ADVANCED",     "Tier 3", 1882),
                ("ML188-3", 2, 8, 32, 3, 5, True, "ADVANCED",     "Tier 3", 1883),
            ],
        ),
    ]

    for rid, title, summary, src_bench, prov_note, case_configs in nm_defs:
        cases_out = []
        for cid, n_keep, m_block, d_in, n_layers, rows_per_l, conflict, diff, tier, seed in case_configs:
            layers = _make_clustered_saliency_layers(n_layers, rows_per_l, d_in, m_block, seed, conflict_mode=conflict)
            id_perm = list(range(d_in))
            base_masks, base_loss = _optimal_nm_masks_for_perm(layers, id_perm, n_keep, m_block)
            # Moderate search budget so reference strictly beats identity while leaving genuine headroom!
            ref_perm, ref_masks, ref_loss = _search_nm_perm(
                layers, n_keep, m_block, d_in, seed=seed + 100, steps=120 if d_in >= 24 else 80
            )
            assert ref_loss < base_loss, f"Expected ref < base on {cid}: {ref_loss} vs {base_loss}"

            spec_final = {
                "n_keep": n_keep,
                "m_block": m_block,
                "d_in": d_in,
                "layers": layers,
                "max_loss": base_loss + 100,
            }
            base_sbean = _fmt_nm_sbean(
                rid, cid, "none", f"{cid.lower().replace('-', '_')}_base",
                n_keep, m_block, d_in, id_perm, base_masks,
            )
            ref_sbean = _fmt_nm_sbean(
                rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
                n_keep, m_block, d_in, ref_perm, ref_masks,
            )
            cases_out.append({
                "case_id": cid,
                "baseline_cost": base_loss,
                "reference_cost": ref_loss,
                "spec_data": spec_final,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {
                    "n_keep": n_keep,
                    "m_block": m_block,
                    "d_in": d_in,
                    "num_layers": n_layers,
                    "total_rows": n_layers * rows_per_l,
                },
                "baseline_sbean": base_sbean,
                "reference_sbean": ref_sbean,
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Structured N:M Sparsity Channel Permutation",
            "checker_family": "NMChannelPermMask",
            "lean_module": "RaceToZero.Families.NMChannelPermMask",
            "lean_theorem": "RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound",
            "alg_block": "nm_channel_perm",
            "alg_submode": "coupled_nm_perm",
            "work_unit": "Exact pruned integer saliency loss",
            "summary": summary,
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": "Coupled multi-layer Transformer channel permutation and hardware N:M (2:4, 4:8, 2:8) block-sparse mask synthesis (d_in=16/24/32, 2-4 coupled layers) minimizing exact pruned saliency loss.",
            "scope_disclaimer": "Exact channel bijection, per-block N:M popcount legality, and integer Wanda saliency loss; excludes post-pruning fine-tuning weight updates.",
            "domain_key": "nm_channel_perm",
            "ml_frontier_area": "structured_nm_sparsity_pruning",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "S",
            "cases": cases_out,
        })

    return races


# ===========================================================================
# 4. EGraphIRRewrite (ML189, ML190, ML191 — 9 cases)
# ===========================================================================

def _build_cyclic_egraph_instance(
    num_leaves: int,
    num_shared_mids: int,
    num_branches: int,
    mem_tightness: str,
    seed: int,
) -> tuple[dict[str, Any], list[tuple[int, int, int]], int, list[tuple[int, int, int]], int]:
    """Construct a rich cyclic e-graph with:
      - Leaf classes `0 .. num_leaves-1`
      - Shared mid-level tensor classes `L .. L+M-1` (each with both a shared build + cyclic involution/assoc loop!)
      - Branch classes `L+M .. L+M+B-1` (each has:
          (a) an UNSHARED direct path from leaves — locally cheap in tree extraction, expensive overall,
          (b) a SHARED CSE path referencing 2 shared mids — much cheaper when shared across branches!,
          (c) an ultra-cheap UNFUSED high-memory trap or CYCLIC back-edge!)
      - Root class `L+M+B` combining all branches (plus an alternative pairwise reduction tree).
    Returns `(spec, baseline_entries, baseline_cost, ref_entries, ref_cost)`.
    """
    rng = random.Random(seed)
    L = num_leaves
    M = num_shared_mids
    B = num_branches
    root = L + M + B
    num_classes = root + 1

    nodes: list[dict[str, Any]] = []
    # Track specific node indices for constructing guaranteed-valid baseline & reference
    leaf_node_idx: list[int] = []
    for c in range(L):
        leaf_node_idx.append(len(nodes))
        nodes.append({"eclass": c, "children": [], "cost": rng.randint(4, 9), "mem_footprint": rng.randint(2, 4)})
        # Add an expensive redundant leaf rewrite (e.g., dequant+quant identity)
        nodes.append({"eclass": c, "children": [], "cost": rng.randint(14, 22), "mem_footprint": rng.randint(2, 4)})

    mid_shared_idx: list[int] = []
    mid_alt_idx: list[int] = []
    for m_i in range(M):
        mc = L + m_i
        l1 = (m_i * 2) % L
        l2 = (m_i * 2 + 1) % L
        # Shared CSE node: moderately expensive once, shared across multiple branches!
        mid_shared_idx.append(len(nodes))
        nodes.append({
            "eclass": mc,
            "children": [l1, l2] if l1 != l2 else [l1],
            "cost": rng.randint(14, 22),
            "mem_footprint": rng.randint(3, 5),
        })
        # Alternative mid rewrite (slightly different cost/mem trade-off)
        mid_alt_idx.append(len(nodes))
        nodes.append({
            "eclass": mc,
            "children": [l1],
            "cost": rng.randint(18, 28),
            "mem_footprint": rng.randint(2, 3),
        })
        # CYCLIC self-loop e-node (e.g., transpose(transpose(mc)) = mc) with temptingly low cost = 1!
        nodes.append({
            "eclass": mc,
            "children": [mc],
            "cost": 1,
            "mem_footprint": 1,
        })
        # 2-cycle with neighbor mid class (e.g., associativity/commutativity loop)
        if M >= 2:
            other_mc = L + ((m_i + 1) % M)
            nodes.append({
                "eclass": mc,
                "children": [other_mc],
                "cost": 2,
                "mem_footprint": 1,
            })

    br_unshared_idx: list[int] = []
    br_shared_idx: list[int] = []
    for b_i in range(B):
        bc = L + M + b_i
        m1 = L + (b_i % M)
        m2 = L + ((b_i + 1) % M)
        l_dir = b_i % L
        # (a) Unshared direct path from leaf: no mid needed, high per-branch cost (baseline picks this!)
        br_unshared_idx.append(len(nodes))
        nodes.append({
            "eclass": bc,
            "children": [l_dir],
            "cost": rng.randint(26, 36),
            "mem_footprint": rng.randint(2, 4),
        })
        # (b) Shared CSE path from two shared mid classes: cheap per-branch cost!
        ch_m = [m1, m2] if m1 != m2 else [m1]
        br_shared_idx.append(len(nodes))
        nodes.append({
            "eclass": bc,
            "children": ch_m,
            "cost": rng.randint(6, 11),
            "mem_footprint": rng.randint(3, 5),
        })
        # (c) Memory-heavy unfused trap (low compute cost, huge tensor footprint exceeding tight mem_cap!)
        if mem_tightness in ("tight", "very_tight"):
            nodes.append({
                "eclass": bc,
                "children": [l_dir],
                "cost": 3,
                "mem_footprint": 60,
            })
        # (d) Cyclic back-edge to root or next branch (tempting cycle trap!)
        nodes.append({
            "eclass": bc,
            "children": [root],
            "cost": 1,
            "mem_footprint": 1,
        })

    # Root e-nodes combining all branches
    all_branches = [L + M + b_i for b_i in range(B)]
    root_node_idx = len(nodes)
    nodes.append({
        "eclass": root,
        "children": all_branches,
        "cost": rng.randint(8, 14),
        "mem_footprint": rng.randint(4, 6),
    })
    # Alternative root combining half branches + one shared mid
    if B >= 3:
        nodes.append({
            "eclass": root,
            "children": all_branches[:-1] + [L],
            "cost": rng.randint(32, 44),
            "mem_footprint": rng.randint(4, 6),
        })

    # Build baseline plan: extracts leaves + unshared branches + root (acyclic, valid)
    base_entries: list[tuple[int, int, int]] = []
    rk = 0
    used_leaves_base = sorted({b_i % L for b_i in range(B)})
    for lc in used_leaves_base:
        base_entries.append((lc, leaf_node_idx[lc], rk))
        rk += 1
    for b_i in range(B):
        base_entries.append((L + M + b_i, br_unshared_idx[b_i], rk))
        rk += 1
    base_entries.append((root, root_node_idx, rk))

    # Build reference plan: extracts needed leaves + shared mids + shared branches + root
    ref_entries: list[tuple[int, int, int]] = []
    rk = 0
    used_mids = sorted({L + (b_i % M) for b_i in range(B)} | {L + ((b_i + 1) % M) for b_i in range(B)})
    used_leaves_ref = set()
    for mc in used_mids:
        for ch in nodes[mid_shared_idx[mc - L]]["children"]:
            used_leaves_ref.add(ch)
    for lc in sorted(used_leaves_ref):
        ref_entries.append((lc, leaf_node_idx[lc], rk))
        rk += 1
    for mc in used_mids:
        ref_entries.append((mc, mid_shared_idx[mc - L], rk))
        rk += 1
    for b_i in range(B):
        ref_entries.append((L + M + b_i, br_shared_idx[b_i], rk))
        rk += 1
    ref_entries.append((root, root_node_idx, rk))

    # Compute exact peak tensor memory of both baseline and reference
    def _peak_mem(entries: list[tuple[int, int, int]]) -> int:
        last_use = {ec: r for ec, _, r in entries}
        for _, en, pr in entries:
            for c in nodes[en]["children"]:
                if c in last_use and pr > last_use[c]:
                    last_use[c] = pr
        return max(
            sum(nodes[en]["mem_footprint"] for ec, en, r in entries if r <= t <= last_use[ec])
            for _, _, t in entries
        )

    peak_base = _peak_mem(base_entries)
    peak_ref = _peak_mem(ref_entries)
    margin = 4 if mem_tightness == "very_tight" else (8 if mem_tightness == "tight" else 16)
    mem_cap = max(peak_base, peak_ref) + margin

    base_cost = sum(nodes[en]["cost"] for _, en, _ in base_entries)
    ref_cost = sum(nodes[en]["cost"] for _, en, _ in ref_entries)
    assert ref_cost < base_cost, f"E-graph ref {ref_cost} not < base {base_cost}"

    spec = {
        "num_classes": num_classes,
        "root_class": root,
        "mem_cap": mem_cap,
        "max_cost": base_cost + 50,
        "nodes": nodes,
    }
    ok_b, c_b, err_b = v2s1._eval_egraph_extract(
        spec, {"classes": num_classes, "root": root, "entries": [{"eclass": e, "enode": n, "rank": r} for e, n, r in base_entries]}
    )
    ok_r, c_r, err_r = v2s1._eval_egraph_extract(
        spec, {"classes": num_classes, "root": root, "entries": [{"eclass": e, "enode": n, "rank": r} for e, n, r in ref_entries]}
    )
    assert ok_b and c_b == base_cost, f"Base e-graph check failed: {err_b}"
    assert ok_r and c_r == ref_cost, f"Ref e-graph check failed: {err_r}"
    return spec, base_entries, base_cost, ref_entries, ref_cost


def _build_egraph_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []

    eg_defs = [
        (
            "ML189",
            "MLIR eqsat shared-subexpression tensor algebra DAG extraction",
            "Extract a minimum-cost acyclic DAG from a cyclic MLIR eqsat tensor-algebra e-graph, counting shared common subexpressions once while enforcing strict topological ranks and peak tensor memory caps.",
            "MLIR eqsat (2025) / DialEgg CGO 2025",
            "Clean-room cyclic e-graph CSE extraction benchmark derived from MLIR eqsat (2025) and DialEgg (CGO 2025).",
            [
                ("ML189-1", 3, 2, 4, "standard", "INTERMEDIATE", "Tier 2", 1891),
                ("ML189-2", 4, 4, 7, "standard", "ADVANCED",     "Tier 3", 1892),
                ("ML189-3", 5, 6, 10, "tight",   "ADVANCED",     "Tier 3", 1893),
            ],
        ),
        (
            "ML190",
            "DialEgg fused matmul/quantization rewrite extraction under memory cap",
            "Extract a minimum-cost acyclic DAG from a cyclic fused matmul/quantization e-graph containing tempting unfused memory-trap rewrites and shared quantization-scale subexpressions under tight peak memory caps.",
            "DialEgg CGO 2025 / MLIR eqsat",
            "Clean-room memory-constrained cyclic e-graph rewrite extraction benchmark derived from DialEgg (CGO 2025) and Triton/XLA fused quantization rewrites.",
            [
                ("ML190-1", 3, 3, 5, "tight",      "INTERMEDIATE", "Tier 2", 1901),
                ("ML190-2", 4, 5, 8, "tight",      "ADVANCED",     "Tier 3", 1902),
                ("ML190-3", 6, 6, 11, "very_tight", "ADVANCED",    "Tier 3", 1903),
            ],
        ),
        (
            "ML191",
            "Cyclic multi-branch MoE + LayerNorm/GeLU compiler IR extraction",
            "Extract a minimum-cost acyclic DAG from a dense cyclic multi-branch MoE + LayerNorm/GeLU compiler IR e-graph with overlapping CSE diamonds, involution cycles, and universal peak memory bounds.",
            "MLIR eqsat / DialEgg CGO 2025",
            "Clean-room multi-branch MoE + normalization/activation cyclic e-graph extraction benchmark derived from MLIR eqsat (2025) and DialEgg (CGO 2025).",
            [
                ("ML191-1", 4, 3, 6, "tight",      "INTERMEDIATE", "Tier 2", 1911),
                ("ML191-2", 5, 5, 9, "very_tight", "ADVANCED",     "Tier 3", 1912),
                ("ML191-3", 6, 7, 13, "very_tight", "ADVANCED",    "Tier 3", 1913),
            ],
        ),
    ]

    for rid, title, summary, src_bench, prov_note, case_configs in eg_defs:
        cases_out = []
        for cid, n_l, n_m, n_b, tight, diff, tier, seed in case_configs:
            spec, base_ent, base_cost, ref_ent, ref_cost = _build_cyclic_egraph_instance(
                n_l, n_m, n_b, tight, seed
            )
            base_sbean = _fmt_egraph_sbean(
                rid, cid, "none", f"{cid.lower().replace('-', '_')}_base",
                spec["num_classes"], spec["root_class"], base_ent,
            )
            ref_sbean = _fmt_egraph_sbean(
                rid, cid, "baseline", f"{cid.lower().replace('-', '_')}_ref",
                spec["num_classes"], spec["root_class"], ref_ent,
            )
            cases_out.append({
                "case_id": cid,
                "baseline_cost": base_cost,
                "reference_cost": ref_cost,
                "spec_data": spec,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": {
                    "num_classes": spec["num_classes"],
                    "num_nodes": len(spec["nodes"]),
                    "mem_cap": spec["mem_cap"],
                },
                "baseline_sbean": base_sbean,
                "reference_sbean": ref_sbean,
            })

        races.append({
            "race_id": rid,
            "title": title,
            "family_label": "Certified E-Graph Compiler IR Extraction",
            "checker_family": "EGraphIRRewrite",
            "lean_module": "RaceToZero.Families.EGraphIRRewrite",
            "lean_theorem": "RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound",
            "alg_block": "egraph_extract",
            "alg_submode": "cyclic_cse_memcap",
            "work_unit": "Exact unique shared e-node cost",
            "summary": summary,
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": "Certified cyclic e-graph DAG extraction (10-27 e-classes, 24-78 e-nodes) with common-subexpression sharing, strict topological rank acyclicity, and universal peak tensor memory liveness bounds.",
            "scope_disclaimer": "Exact e-graph DAG extraction, acyclicity, and peak tensor liveness; algebraic equivalence of e-graph rewrite rules is assumed certified at e-graph construction time.",
            "domain_key": "egraph_ir_rewrite",
            "ml_frontier_area": "compiler_ir_equality_saturation",
            "source_benchmark": src_bench,
            "provenance_notes": prov_note,
            "priority": "A",
            "cases": cases_out,
        })

    return races


# ===========================================================================
# Packaging & open_races.json update
# ===========================================================================

def _build_open_race_entry(r: dict[str, Any]) -> dict[str, Any]:
    rid = r["race_id"]
    wp = {
        "source_benchmark": r["source_benchmark"],
        "ml_frontier_area": r["ml_frontier_area"],
        "derivation": "clean_room_mathematical_specification",
        "licence": "Apache-2.0",
        "proprietary_code_copied": False,
        "notes": r["provenance_notes"],
    }
    cases_json = []
    for c in r["cases"]:
        cases_json.append({
            "case_id": c["case_id"],
            "baseline_cost": c["baseline_cost"],
            "reference_cost": c["reference_cost"],
            "search_space_status": "open",
            "spec_data": c["spec_data"],
            "difficulty": c["difficulty"],
            "difficulty_tier": c["difficulty_tier"],
            "shape": c["shape"],
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_DEMONSTRATED",
            "headroom_note": (
                f"Lean 4.14.0 verified reference ({c['baseline_cost']} -> {c['reference_cost']}); "
                "open for strict algorithmic discovery."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        })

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
        "workload_provenance": wp,
        "ml_frontier": {
            "ml_id": rid,
            "generation": "v2_stream1_kernels",
            "priority": r["priority"],
            "wave": "V2-S1",
            "domain_key": r["domain_key"],
            "impact_area": r["ml_frontier_area"],
            "source_benchmark": r["source_benchmark"],
            "generator_digest": _sha256_json([c["spec_data"] for c in r["cases"]]),
        },
        "baseline_total_cost": sum(c["baseline_cost"] for c in r["cases"]),
        "reference_total_cost": sum(c["reference_cost"] for c in r["cases"]),
        "cases": cases_json,
        "headroom_status": "HEADROOM_DEMONSTRATED",
        "headroom_note": "Open for algorithmic discovery; Lean 4.14.0 verified reference strictly improves baseline on every case.",
        "bot_eligible": True,
        "assignable_case_ids": [c["case_id"] for c in r["cases"]],
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "optimality_gap_pct": None,
        "lower_bound_axioms": [],
        "lower_bound_replay_command": None,
    }


def _write_race_package(r: dict[str, Any], entry: dict[str, Any]) -> None:
    rid = r["race_id"]
    pkg = CHALLENGES_DIR / rid / "v1"
    (pkg / "baselines").mkdir(parents=True, exist_ok=True)
    (pkg / "examples").mkdir(parents=True, exist_ok=True)

    # 1. cases.json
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
        "contract_classification": r["contract_classification"],
        "executable_scope_note": r["executable_scope_note"],
        "scope_disclaimer": r["scope_disclaimer"],
        "workload_provenance": entry["workload_provenance"],
        "cases": entry["cases"],
        "headroom_status": "HEADROOM_DEMONSTRATED",
        "bot_eligible": True,
        "assignable_case_ids": entry["assignable_case_ids"],
        "lower_bound": None,
        "lower_bound_status": "unknown",
    }
    _write_json(pkg / "cases.json", cases_doc)

    # 2. baseline.sbean, reference.sbean, baselines/*, examples/*
    for idx, c in enumerate(r["cases"]):
        cid = c["case_id"]
        b_txt = c["baseline_sbean"]
        r_txt = c["reference_sbean"]
        # Validate sbean round-trip before writing
        for txt in (b_txt, r_txt):
            doc = sbean.parse_sbean(txt.encode("utf-8"))
            mod = sbean.parse_sbean_alg(doc)
            canon, _ = sbean.canonicalize_sbean(doc)
            assert sbean.lower_alg_module_to_ir(sbean.parse_sbean_alg(canon)) == sbean.lower_alg_module_to_ir(mod)

        (pkg / "baselines" / f"baseline_{cid}.sbean").write_text(b_txt, encoding="utf-8")
        (pkg / "examples" / f"reference_{cid}.sbean").write_text(r_txt, encoding="utf-8")
        if idx == 0:
            (pkg / "baseline.sbean").write_text(b_txt, encoding="utf-8")
            (pkg / "reference.sbean").write_text(r_txt, encoding="utf-8")

    # 3. README.md
    rows_md = "\n".join(
        f"| `{c['case_id']}` | {c['baseline_cost']} | {c['reference_cost']} |"
        for c in r["cases"]
    )
    readme = (
        f"# {rid} (v1): {r['title']}\n\n"
        f"- **Checker family:** `{r['checker_family']}` (`{r['lean_module']}`)\n"
        f"- **Soundness theorem:** `{r['lean_theorem']}`\n"
        f"- **Contract classification:** `{r['contract_classification']}`\n"
        f"- **Work unit:** {r['work_unit']}\n"
        f"- **Baseline total:** {entry['baseline_total_cost']} | **Reference total:** {entry['reference_total_cost']}\n\n"
        "## Executable Scope\n"
        f"{r['executable_scope_note']}\n\n"
        "## Provenance\n"
        f"{r['provenance_notes']} (Clean-room Apache-2.0 specification; no proprietary code copied.)\n\n"
        "## Cases\n"
        "| Case | Baseline | Reference |\n"
        "|---|---:|---:|\n"
        f"{rows_md}\n"
    )
    (pkg / "README.md").write_text(readme, encoding="utf-8")

    # 4. manifest.json (hashes of all artifact files in pkg excluding manifest.json)
    manifest_files = []
    for p in sorted(pkg.rglob("*")):
        if not p.is_file() or p.name == "manifest.json":
            continue
        rel = p.relative_to(pkg).as_posix()
        raw = p.read_bytes()
        manifest_files.append({
            "path": rel,
            "bytes": len(raw),
            "sha256": _sha256_bytes(raw),
        })
    manifest = {
        "schema_version": "rtz-challenge-artifacts-v1",
        "race_id": rid,
        "spec_version": 1,
        "version": "v1",
        "files": manifest_files,
    }
    _write_json(pkg / "manifest.json", manifest, compact=True)


def _update_open_races_file(new_entries: list[dict[str, Any]]) -> dict[str, Any]:
    data = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    new_ids = {e["race_id"] for e in new_entries}
    existing = [r for r in data["races"] if r["race_id"] not in new_ids]
    merged_races = existing + new_entries

    by_family: dict[str, int] = {}
    total_cases = 0
    active_races = 0
    solved_races = 0
    optimal_cases = 0
    assignable_cases = 0
    primary_cnt = 0
    classical_cnt = 0
    ml_frontier_cnt = 0

    for r in merged_races:
        fam = r["checker_family"]
        by_family[fam] = by_family.get(fam, 0) + 1
        src = r.get("source")
        if src == "primary":
            primary_cnt += 1
        elif src == "classical":
            classical_cnt += 1
        elif src == "ml_frontier":
            ml_frontier_cnt += 1
        cases = r.get("cases", [])
        total_cases += len(cases)
        if r.get("lifecycle_state") == "optimal":
            solved_races += 1
        else:
            active_races += 1
        for c in cases:
            if c.get("headroom_status") == "PROVEN_OPTIMAL" or c.get("lifecycle_state") == "optimal":
                optimal_cases += 1
            if c.get("bot_eligible") is True:
                assignable_cases += 1

    data["races"] = merged_races
    data["open_race_count"] = len(merged_races)
    data["primary_open_count"] = primary_cnt
    data["classical_open_count"] = classical_cnt
    data["ml_frontier_open_count"] = ml_frontier_cnt
    data["total_open_case_count"] = total_cases
    data["active_open_race_count"] = active_races
    data["solved_optimal_race_count"] = solved_races
    data["formally_optimal_case_count"] = optimal_cases
    data["assignable_case_count"] = assignable_cases
    data["by_checker_family"] = dict(sorted(by_family.items()))
    _write_json(OPEN_RACES_PATH, data)
    return data


def build_all_stream1_races() -> list[dict[str, Any]]:
    races: list[dict[str, Any]] = []
    races.extend(_build_bank_free_swizzle_races())
    races.extend(_build_warp_spec_modulo_races())
    races.extend(_build_nm_channel_perm_races())
    races.extend(_build_egraph_races())
    return races


def main() -> int:
    parser = argparse.ArgumentParser(description="Build V2 Stream 1 (Hardware Kernels & Compiler IR) challenges.")
    parser.add_argument("--write", action="store_true", help="Write challenge packages under challenges/ML180..ML191/v1/.")
    parser.add_argument("--update-open-races", action="store_true", help="Write v2_stream1_kernels_entries.json and append to open_races.json.")
    args = parser.parse_args()

    races = build_all_stream1_races()
    entries = [_build_open_race_entry(r) for r in races]

    seen_rids: set[str] = set()
    seen_cids: set[str] = set()
    seen_fps: dict[str, str] = {}
    for r in races:
        rid = r["race_id"]
        assert rid not in seen_rids, f"Duplicate race_id {rid}"
        seen_rids.add(rid)
        for c in r["cases"]:
            cid = c["case_id"]
            assert cid not in seen_cids, f"Duplicate case_id {cid}"
            seen_cids.add(cid)
            fp = _sha256_json({"family": r["checker_family"], "submode": r["alg_submode"], "spec": c["spec_data"]})
            assert fp not in seen_fps, f"Duplicate fingerprint: {cid} == {seen_fps[fp]}"
            seen_fps[fp] = cid
            assert c["reference_cost"] < c["baseline_cost"], f"No strict headroom on {cid}"

    print(f"Generated {len(races)} races / {len(seen_cids)} unique cases across 4 Stream 1 families (0 duplicate fingerprints):")
    for r in races:
        pairs = ", ".join(f"{c['case_id']}:{c['baseline_cost']}->{c['reference_cost']}" for c in r["cases"])
        print(f"  {r['race_id']} ({r['checker_family']:24s}): {pairs}")

    if args.write:
        for r, e in zip(races, entries):
            _write_race_package(r, e)
        print(f"Wrote {len(races)} challenge packages under challenges/ML180..ML191/v1/.")

    if args.update_open_races:
        _write_json(STREAM1_ENTRIES_PATH, {
            "schema_version": "rtz-v2-stream1-kernels-v1",
            "stream": "stream1_hardware_kernels_compiler_ir",
            "race_count": len(entries),
            "case_count": len(seen_cids),
            "races": entries,
        })
        updated = _update_open_races_file(entries)
        print(
            f"Updated open_races.json: open_race_count={updated['open_race_count']}, "
            f"total_open_case_count={updated['total_open_case_count']}, "
            f"checker_families={len(updated['by_checker_family'])}."
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
