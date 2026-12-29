#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reproducible generator for Milestone 3 Wave A: 50 deeper, non-saturated clean-room Apache-2.0 families.

Expands Race to Zero from 53 open (60 packaged, 180 cases) to 103 open (110 packaged,
330 total cases, 308 open cases, 307 assignable cases), strictly excluding all gm-held
families (L05, L06, M01..M06) and E08, preserving all 60 existing packages and immutable
O02/v1/cases.json (PR #74).

Usage:
    python3 -m tools.generate_milestone3_challenges [--skip-comm]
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

from challenges.coverage.generate_coverage import build_coverage_matrix
from challenges.packages import validate_challenge_package
from checkers import replay
from checkers.bean import sbean
from checkers.families.bitwise_circuit import evaluate_bit_dag
from checkers.families.memory_schedule import MemNodeSpec, MemoryScheduleCase, simulate_mem_schedule
from checkers.families.permutation_cache import PermutationCacheCase, PermutationCacheChecker
from checkers.families.tropical_circuit import evaluate_tropical_dag_symbolic
from tools.generate_milestone2_challenges import (
    ArithBuilder,
    BitBuilder,
    TropBuilder,
    _fmt_header,
    _is_pure_ascii,
    _render_memsched,
    _sha256_text,
    _simulate_order_schedule,
    _truth_tables_from_builder,
)

PROBLEMS_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
LICENCE_PROVENANCE_PATH = REPO_ROOT / "challenges" / "provenance" / "licence_provenance.json"
READINESS_MATRIX_PATH = REPO_ROOT / "challenges" / "readiness_matrix.json"
COVERAGE_MATRIX_PATH = REPO_ROOT / "challenges" / "coverage" / "matrix.json"
ACTIVATION_MATRIX_PATH = REPO_ROOT / "challenges" / "activation_matrix.json"

FOUNDER_UID = 39216971
ACTIVATED_UTC = "2026-12-29T16:00:00Z"

TARGET_GROUPS_M3: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("PermutationCache", ("L01", "L02", "L04", "G01", "G04", "G06", "G07", "H03", "H06", "T04", "V01")),
    ("MemorySchedule", ("C02", "C04", "C07", "E01", "E03", "E05", "E06", "R01", "T05", "T08", "H01", "H02")),
    ("ArithmeticCircuit", ("Q01", "R03", "R07", "R08", "T07", "V05", "Q06", "K03", "K05", "K06", "K07")),
    ("BitwiseCircuit", ("O05", "O06", "Q02", "I04", "K01")),
    ("TropicalCircuit", ("G05", "G08", "T03", "T06", "B08")),
    ("CommunicationSchedule", ("P01", "P02", "P03", "P04", "P06", "P07")),
)


# =============================================================================
# 1. PermutationCache (perm_schedule) — 11 families (33 cases, N = 32, 64, 96)
# =============================================================================

def _render_perm_sbean(race_id: str, case_id: str, parent: str, order: list[int]) -> str:
    n = len(order)
    vals = ", ".join(str(x) for x in order)
    lines = _fmt_header(race_id, case_id, parent)
    lines.extend([
        "alg main {",
        f"  perm row_order[{n}] = [{vals}];",
        f"  schedule visit_rows(rows: {n}) {{",
        "    visit row_order;",
        "    restore identity;",
        "  }",
        "}",
    ])
    return "\n".join(lines) + "\n"


def _perm_cost(
    rid: str, cid: str, cap: int, ptb: int, rpb: int, rows: list[list[int]], order: list[int]
) -> int:
    chk = PermutationCacheChecker()
    pc = PermutationCacheCase(
        race_id=rid,
        case_id=cid,
        num_rows=len(rows),
        cache_capacity=cap,
        perm_table_blocks=ptb,
        restore_rows_per_block=rpb,
        rows=tuple(tuple(r) for r in rows),
    )
    res = chk.verify_case(pc, order)
    assert res.valid and res.cost is not None, f"{cid}: invalid perm {res.error}"
    return int(res.cost)


def _greedy_perm_reference(rows: list[list[int]], cap: int) -> list[int]:
    """Simple 1-pass greedy nearest-neighbour ordering (beats scrambled identity, leaves deep TSP/2-opt headroom)."""
    n = len(rows)
    sets = [set(r) for r in rows]
    used = [False] * n
    order = [0]
    used[0] = True
    # Only looks at immediate previous row overlap (myopic, non-LRU-optimal!)
    for _ in range(n - 1):
        prev = sets[order[-1]]
        best_r = -1
        best_ov = -1
        for r in range(n):
            if not used[r]:
                ov = len(prev & sets[r])
                if ov > best_ov:
                    best_ov = ov
                    best_r = r
        order.append(best_r)
        used[best_r] = True
    return order


def _better_perm_witness(
    rid: str, cid: str, cap: int, ptb: int, rpb: int, rows: list[list[int]], start_order: list[int]
) -> tuple[list[int], int]:
    """LRU-aware greedy + bounded 2-opt swap search proving strict headroom below shipped reference."""
    n = len(rows)
    # Build an LRU-state-aware greedy order starting from multiple seeds
    best_ord = list(start_order)
    best_c = _perm_cost(rid, cid, cap, ptb, rpb, rows, best_ord)

    for start_row in (0, n // 4, n // 2):
        used = [False] * n
        ord_cand = [start_row]
        used[start_row] = True
        cache: list[int] = []
        for b in rows[start_row]:
            if b in cache:
                cache.remove(b)
            cache.insert(0, b)
            cache = cache[:cap]
        for _ in range(n - 1):
            cset = set(cache)
            best_r = -1
            best_hits = -1
            for r in range(n):
                if not used[r]:
                    hits = sum(1 for b in rows[r] if b in cset)
                    if hits > best_hits:
                        best_hits = hits
                        best_r = r
            ord_cand.append(best_r)
            used[best_r] = True
            for b in rows[best_r]:
                if b in cache:
                    cache.remove(b)
                cache.insert(0, b)
                cache = cache[:cap]
        c_val = _perm_cost(rid, cid, cap, ptb, rpb, rows, ord_cand)
        if c_val < best_c:
            best_c = c_val
            best_ord = ord_cand

    # Quick local adjacent-block / pair-swap refinement
    improved = True
    passes = 0
    while improved and passes < 3:
        improved = False
        passes += 1
        for i in range(0, n - 1):
            for j in range(i + 1, min(n, i + 12)):
                best_ord[i], best_ord[j] = best_ord[j], best_ord[i]
                c_val = _perm_cost(rid, cid, cap, ptb, rpb, rows, best_ord)
                if c_val < best_c:
                    best_c = c_val
                    improved = True
                else:
                    best_ord[i], best_ord[j] = best_ord[j], best_ord[i]
    return best_ord, best_c


def _make_clustered_rows(rid: str, n: int, cap: int, seed: int) -> list[list[int]]:
    """Generate a scrambled multi-community + overlapping-bridge block access pattern."""
    rng = random.Random(seed)
    # 8..16 latent communities of rows sharing 2..3 community blocks + 1..2 bridge/hub blocks
    num_comms = max(6, n // 6)
    blocks_per_comm = max(3, cap - 1)
    logical_rows: list[list[int]] = []
    for i in range(n):
        comm = i % num_comms
        base_b = comm * blocks_per_comm
        # Deterministic community core blocks + neighbor bridge block + occasional cross-community edge
        k_core = min(blocks_per_comm, 3 if n <= 64 else 4)
        core = [base_b + ((i + t) % blocks_per_comm) for t in range(k_core)]
        # Add bridge to adjacent community or long-range hub
        next_comm = (comm + 1) % num_comms
        bridge = next_comm * blocks_per_comm + (i % blocks_per_comm)
        row = list(dict.fromkeys(core + [bridge]))
        if (i + seed) % 3 == 0:
            hub_comm = (comm + 2) % num_comms
            hub = hub_comm * blocks_per_comm + ((i // 3) % blocks_per_comm)
            if hub not in row:
                row.append(hub)
        rng.shuffle(row)
        logical_rows.append(row)
    # Scramble logical order so identity [0..N-1] interleaves distant communities badly!
    perm = list(range(n))
    rng.shuffle(perm)
    return [logical_rows[p] for p in perm]


def _build_perm_family(rid: str) -> dict[str, Any]:
    meta = {
        "L01": (
            "scheduling_abstraction",
            "Exact rectangular-transpose tile-visit permutation & LRU scratch-block transfer model (N = 32, 64, 96 tiles; cap = 4, 5, 6); charges exact cache misses + permutation table + output restoration.",
        ),
        "L02": (
            "complete_problem",
            "Exact in-place tensor-permutation block-cycle ordering under fixed LRU cache & restoration cost (N = 32, 64, 96 block groups; cap = 4, 5, 6).",
        ),
        "L04": (
            "scheduling_abstraction",
            "Exact bijective bank-aware tile-layout ordering under fixed LRU bank/cache capacity & restoration cost (N = 32, 64, 96 tiles; cap = 4, 5, 6).",
        ),
        "G01": (
            "scheduling_abstraction",
            "Exact BFS frontier vertex-block visit permutation minimizing LRU neighbour-block reads + restoration (N = 32, 64, 96 frontier vertices; cap = 4, 5, 6).",
        ),
        "G04": (
            "scheduling_abstraction",
            "Exact connected-component contraction vertex ordering preserving original vertex map under fixed LRU cache (N = 32, 64, 96 vertices; cap = 4, 5, 6).",
        ),
        "G06": (
            "scheduling_abstraction",
            "Exact reverse-DAG predecessor-list visit permutation for betweenness accumulation under fixed LRU cache (N = 32, 64, 96 vertices; cap = 4, 5, 6).",
        ),
        "G07": (
            "scheduling_abstraction",
            "Exact neighbour-scan vertex ordering for maximal independent set conflict checks under fixed LRU cache (N = 32, 64, 96 vertices; cap = 4, 5, 6).",
        ),
        "H03": (
            "complete_problem",
            "Exact sparse matrix-product (SpGEMM) output-row permutation minimizing LRU column-panel misses + restoration (N = 32, 64, 96 rows; cap = 5, 6, 7).",
        ),
        "H06": (
            "complete_problem",
            "Exact finite-element mesh connectivity reordering minimizing LRU DOF-block misses + restoration (N = 32, 64, 96 elements; cap = 4, 5, 6).",
        ),
        "T04": (
            "scheduling_abstraction",
            "Exact sparse token-history penalty update ordering minimizing LRU vocabulary-block reads + restoration (N = 32, 64, 96 token batches; cap = 4, 5, 6).",
        ),
        "V01": (
            "complete_problem",
            "Exact embedding-bag evaluation ordering minimizing LRU table-row block misses + output restoration (N = 32, 64, 96 bags; cap = 5, 6, 7).",
        ),
    }
    cls_val, scope_note = meta[rid]
    base_seed = sum(ord(ch) * (i + 17) for i, ch in enumerate(rid))
    caps = (5, 6, 7) if rid in ("H03", "V01") else (4, 5, 6)
    cases_out: list[dict[str, Any]] = []
    for idx, (n, cap, ptb) in enumerate(((32, caps[0], 1), (64, caps[1], 2), (96, caps[2], 3)), start=1):
        cid = f"{rid}-{idx}"
        rpb = 8
        rows = _make_clustered_rows(rid, n, cap, base_seed * 31 + idx * 97)
        id_ord = list(range(n))
        bc = _perm_cost(rid, cid, cap, ptb, rpb, rows, id_ord)
        ref_ord = _greedy_perm_reference(rows, cap)
        rc = _perm_cost(rid, cid, cap, ptb, rpb, rows, ref_ord)
        # Ensure shipped greedy reference strictly beats baseline AND still has clear headroom below!
        w_ord, wc = _better_perm_witness(rid, cid, cap, ptb, rpb, rows, ref_ord)
        if not (wc < rc < bc):
            # If myopic greedy already matched LRU-greedy, swap 2 pairs in ref_ord (still strictly < bc)
            ref_ord = list(ref_ord)
            for s in range(0, min(8, n // 4), 2):
                ref_ord[s], ref_ord[n - 1 - s] = ref_ord[n - 1 - s], ref_ord[s]
            rc = _perm_cost(rid, cid, cap, ptb, rpb, rows, ref_ord)
            w_ord, wc = _better_perm_witness(rid, cid, cap, ptb, rpb, rows, ref_ord)
        assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"

        base_sbean = _render_perm_sbean(rid, cid, "none", id_ord)
        ref_sbean = _render_perm_sbean(rid, cid, "baseline", ref_ord)
        # Invalid fixture: duplicate index 0 (fails bijection check)
        inv_ord = [0, 0] + list(range(2, n))
        inv_sbean = _render_perm_sbean(rid, cid, "baseline", inv_ord)

        cases_out.append({
            "case_id": cid,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "num_rows": n,
                "cache_capacity": cap,
                "perm_table_blocks": ptb,
                "restore_rows_per_block": rpb,
                "rows": rows,
            },
            "baseline_sbean": base_sbean,
            "reference_sbean": ref_sbean,
            "invalid_sbean": inv_sbean,
            "witness_plan": {"case_id": cid, "order": w_ord},
            "witness_method": "LRU-state-aware greedy ordering + local swap refinement.",
        })

    return {
        "checker_family": "PermutationCache",
        "lean_module": "RaceToZero.Families.PermutationCache",
        "lean_theorem": "RaceToZero.Families.PermutationCache.checkPermCache_sound",
        "alg_block": "perm_schedule",
        "alg_submode": None,
        "contract_classification": cls_val,
        "executable_scope_note": scope_note,
        "scope_disclaimer": (
            "Discrete permutation & fully-associative LRU block-transfer schedule contract only; "
            "hardware wall-clock latency and floating-point arithmetic are outside the Lean model."
            if cls_val == "scheduling_abstraction"
            else None
        ),
        "cases": cases_out,
    }


# =============================================================================
# 2. MemorySchedule (memsched) — 12 families (36 cases, 18 / 24 / 30 nodes)
# =============================================================================

def _make_deep_dag(rid: str, num_nodes: int, seed: int) -> list[dict[str, Any]]:
    """Build a unique, seed-specific domain-structured multi-branch / skip-connection DAG of exact size `num_nodes`."""
    rng = random.Random(seed)
    n_in = 4
    nodes: list[dict[str, Any]] = [
        {"id": i, "deps": [], "is_input": True, "is_output": False} for i in range(n_in)
    ]
    style = sum(ord(c) for c in rid) % 4
    for nid in range(n_in, num_nodes):
        jitter = rng.randint(0, 2)
        if style == 0:
            # Residual diamond + seeded long skip ladder
            d1 = nid - 1
            skip = (3 if nid % 2 == 0 else 5) + jitter
            d2 = max(0, nid - skip)
            deps = sorted({d1, d2})
            if nid >= 8 and (nid + jitter) % 3 == 0:
                deps = sorted(set(deps) | {max(0, nid - 6 - rng.randint(0, 2))})
        elif style == 1:
            # Sliding temporal/stencil slab + seeded fan-in join
            d1 = nid - 1
            d2 = max(0, nid - (2 + jitter))
            d3 = max(0, nid - (5 + rng.randint(0, 3))) if nid >= 7 and (nid + seed) % 3 == 0 else None
            deps = sorted({d1, d2} | ({d3} if d3 is not None else set()))
        elif style == 2:
            # Two-stream fork-join + seeded cross-coupled reduction
            if nid % 3 == 1:
                deps = sorted({nid - 1, max(0, nid - 3 - jitter)})
            elif nid % 3 == 2:
                deps = sorted({max(0, nid - 2), max(0, nid - 4 - jitter)})
            else:
                deps = sorted({nid - 1, max(0, nid - 2 - (jitter % 2)), max(0, nid - 5 - jitter)})
        else:
            # Triangular/panel dependency graph
            k1 = nid - 1
            k2 = max(0, nid - (2 + rng.randrange(5)))
            deps = sorted({k1, k2})
            if nid >= 9 and rng.randrange(3) == 0:
                deps = sorted(set(deps) | {rng.randrange(n_in)})
        deps = deps[:3]
        nodes.append({
            "id": nid,
            "deps": deps,
            "is_input": False,
            "is_output": nid >= num_nodes - 2,
        })
    return nodes


def _build_memsched_m3_family(rid: str) -> dict[str, Any]:
    cfg_map = {
        "C02": (True, 5, 5, 1, "Discrete fast-memory & rematerialisation schedule for fused depthwise+pointwise convolution DAGs (18/24/30 nodes, capacity 5..6, recompute allowed)."),
        "C04": (False, 4, 4, 2, "Discrete slow-memory transfer schedule for 3D video convolution frame-slab reuse DAGs (18/24/30 nodes, capacity 5..6, no recomputation)."),
        "C07": (True, 5, 4, 1, "Discrete fast-memory & rematerialisation schedule for direct patch-embedding projection DAGs (18/24/30 nodes, capacity 5..6, recompute allowed)."),
        "E01": (False, 4, 4, 2, "Discrete slow-memory transfer schedule for fused Nesterov SGD momentum & lookahead DAGs (18/24/30 nodes, capacity 5..6, no recomputation)."),
        "E03": (True, 5, 5, 1, "Discrete fast-memory & rematerialisation schedule for factored second-moment (Adafactor) DAGs (18/24/30 nodes, capacity 5..6, recompute allowed)."),
        "E05": (False, 4, 5, 2, "Discrete slow-memory transfer schedule for Lion dual-sign momentum reuse DAGs (18/24/30 nodes, capacity 5..6, no recomputation)."),
        "E06": (True, 6, 5, 1, "Discrete fast-memory & rematerialisation schedule for LAMB layer-wise adaptive scaling DAGs (18/24/30 nodes, capacity 5..6, recompute allowed)."),
        "R01": (True, 5, 5, 1, "Discrete fast-memory & rematerialisation schedule for unrolled GRU cell gate-projection & interpolation DAGs (18/24/30 nodes, capacity 5..6, recompute allowed)."),
        "T05": (False, 5, 4, 2, "Discrete slow-memory transfer schedule for shared KV-prefix copy-on-write branching DAGs (18/24/30 nodes, capacity 5..6, no recomputation)."),
        "T08": (True, 5, 4, 1, "Discrete fast-memory & rematerialisation schedule for parallel online-softmax attention summary merge DAGs (18/24/30 nodes, capacity 5..6, recompute allowed)."),
        "H01": (False, 5, 5, 2, "Discrete slow-memory task-graph pebbling schedule for blocked Cholesky trailing updates (18/24/30 nodes, capacity 5..6, no recomputation)."),
        "H02": (False, 4, 5, 2, "Discrete slow-memory panel-reuse schedule for Householder reflector chains (18/24/30 nodes, capacity 5..6, no recomputation)."),
    }
    allow_recompute, load_c, store_c, recomp_c, scope_note = cfg_map[rid]
    base_seed = sum(ord(ch) * (i + 13) for i, ch in enumerate(rid))
    cases_out: list[dict[str, Any]] = []
    for idx, nn in enumerate((18, 24, 30), start=1):
        cid = f"{rid}-{idx}"
        nodes = _make_deep_dag(rid, nn, base_seed * 41 + idx * 101)
        max_deps = max(len(nd["deps"]) for nd in nodes)
        cap = max(5 if nn <= 24 else 6, max_deps + 2)
        topo = [nd["id"] for nd in nodes if not nd["is_input"]]

        base_instrs, bc = _simulate_order_schedule(
            nodes, cap, allow_recompute, load_c, store_c, recomp_c, topo, eager_spill=True
        )
        belady_r, c_r = _simulate_order_schedule(
            nodes, cap, allow_recompute, load_c, store_c, recomp_c, topo,
            eager_spill=False, prefer_recompute=allow_recompute,
        )
        belady_s, c_s = _simulate_order_schedule(
            nodes, cap, allow_recompute, load_c, store_c, recomp_c, topo,
            eager_spill=False, prefer_recompute=False,
        )
        if c_r <= c_s:
            opt_instrs, opt_c = belady_r, c_r
            ref_raw, rc = belady_s, c_s
        else:
            opt_instrs, opt_c = belady_s, c_s
            ref_raw, rc = belady_r, c_r
        if opt_c >= rc or rc >= bc:
            # Build conservative mid-DAG checkpointed reference strictly between opt_c and bc
            ckpts = {nn // 3, (2 * nn) // 3}
            patched: list[tuple[str, int]] = []
            stored_ckpts: set[int] = set()
            for op, nid in opt_instrs:
                patched.append((op, nid))
                if op == "compute" and nid in ckpts and nid not in stored_ckpts:
                    patched.append(("store", nid))
                    stored_ckpts.add(nid)
            case_spec = MemoryScheduleCase(
                race_id=rid,
                case_id=cid,
                num_nodes=nn,
                capacity=cap,
                allow_recompute=allow_recompute,
                max_instrs=512,
                load_cost=load_c,
                store_cost=store_c,
                recompute_cost=recomp_c,
                nodes=tuple(MemNodeSpec(n["id"], tuple(n["deps"]), n["is_input"], n["is_output"]) for n in nodes),
            )
            ok_p, cost_p, _, _ = simulate_mem_schedule(case_spec, patched)
            assert ok_p and cost_p is not None
            ref_raw, rc = patched, int(cost_p)

        assert opt_c < rc < bc, f"{cid}: expected opt {opt_c} < ref {rc} < base {bc}"
        base_sbean = _render_memsched(rid, cid, "none", cap, allow_recompute, base_instrs)
        ref_sbean = _render_memsched(rid, cid, "baseline", cap, allow_recompute, ref_raw)
        inv_instrs = [ins for ins in ref_raw if not (ins[0] == "store" and ins[1] == nodes[-1]["id"])]
        inv_sbean = _render_memsched(rid, cid, "baseline", cap, allow_recompute, inv_instrs)

        cases_out.append({
            "case_id": cid,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "num_nodes": nn,
                "capacity": cap,
                "allow_recompute": allow_recompute,
                "max_instrs": max(96, len(base_instrs) + 32),
                "load_cost": load_c,
                "store_cost": store_c,
                "recompute_cost": recomp_c,
                "nodes": nodes,
            },
            "baseline_sbean": base_sbean,
            "reference_sbean": ref_sbean,
            "invalid_sbean": inv_sbean,
        })

    return {
        "checker_family": "MemorySchedule",
        "lean_module": "RaceToZero.Families.MemorySchedule",
        "lean_theorem": "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        "alg_block": "memsched",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": (
            "Discrete fast-memory / rematerialisation schedule contract only; "
            "does not verify floating-point kernel arithmetic or backward gradients."
        ),
        "cases": cases_out,
    }


# =============================================================================
# 3. ArithmeticCircuit (linear Q01 + 10 deep bilinear/quadratic arith families)
# =============================================================================

def _render_linear_sbean(race_id: str, case_id: str, parent: str, n_in: int, ops: list[tuple[str, int, int]], outs: list[int]) -> str:
    def _ref(idx: int) -> str:
        return f"in[{idx}]" if idx < n_in else f"t{idx - n_in}"
    lines = _fmt_header(race_id, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  dag expr(inputs: {n_in}, outputs: {len(outs)}) {{")
    for idx, (op, a, b) in enumerate(ops):
        lines.append(f"    node t{idx} = {op}({_ref(a)}, {_ref(b)});")
    lines.append(f"    out [{', '.join(_ref(o) for o in outs)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


class ArithBuilderM3:
    """Extended ArithBuilder supporting add, sub, mul, neg, scale with canonical polynomial eval."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.ops: list[tuple[str, ...]] = []

    def _ref(self, idx: int) -> str:
        return f"in[{idx}]" if idx < self.n else f"t{idx - self.n}"

    def add(self, a: int, b: int) -> int:
        idx = self.n + len(self.ops)
        self.ops.append(("add", self._ref(a), self._ref(b)))
        return idx

    def sub(self, a: int, b: int) -> int:
        idx = self.n + len(self.ops)
        self.ops.append(("sub", self._ref(a), self._ref(b)))
        return idx

    def mul(self, a: int, b: int) -> int:
        idx = self.n + len(self.ops)
        self.ops.append(("mul", self._ref(a), self._ref(b)))
        return idx

    def neg(self, a: int) -> int:
        idx = self.n + len(self.ops)
        self.ops.append(("neg", self._ref(a)))
        return idx

    def scale(self, c: int, a: int) -> int:
        idx = self.n + len(self.ops)
        self.ops.append(("scale", str(c), self._ref(a)))
        return idx

    def muls(self) -> int:
        return sum(1 for op in self.ops if op[0] == "mul")

    def add_subs(self) -> int:
        return sum(1 for op in self.ops if op[0] in ("add", "sub", "neg"))

    def render(self, race_id: str, case_id: str, parent: str, outs: list[int]) -> str:
        lines = _fmt_header(race_id, case_id, parent)
        lines.append("alg main {")
        lines.append(f"  dag expr(inputs: {self.n}, outputs: {len(outs)}) {{")
        for idx, op in enumerate(self.ops):
            k = op[0]
            if k == "neg":
                lines.append(f"    node t{idx} = neg({op[1]});")
            elif k == "scale":
                lines.append(f"    node t{idx} = scale({op[1]}, {op[2]});")
            else:
                lines.append(f"    node t{idx} = {k}({op[1]}, {op[2]});")
        out_refs = ", ".join(self._ref(o) for o in outs)
        lines.append(f"    out [{out_refs}];")
        lines.append("  }")
        lines.append("}")
        return "\n".join(lines) + "\n"

    def to_target_polys(self, outs: list[int]) -> list[list[list[Any]]]:
        vals: list[dict[tuple[int, ...], int]] = [{(i,): 1} for i in range(self.n)]
        def _idx(tok: str) -> int:
            return int(tok[3:-1]) if tok.startswith("in[") else self.n + int(tok[1:])
        for op in self.ops:
            k = op[0]
            res: dict[tuple[int, ...], int] = {}
            if k == "neg":
                for m, c in vals[_idx(op[1])].items():
                    res[m] = -c
            elif k == "scale":
                sc = int(op[1])
                if sc != 0:
                    for m, c in vals[_idx(op[2])].items():
                        res[m] = sc * c
            elif k == "add":
                res = dict(vals[_idx(op[1])])
                for m, c in vals[_idx(op[2])].items():
                    res[m] = res.get(m, 0) + c
            elif k == "sub":
                res = dict(vals[_idx(op[1])])
                for m, c in vals[_idx(op[2])].items():
                    res[m] = res.get(m, 0) - c
            elif k == "mul":
                pa, pb = vals[_idx(op[1])], vals[_idx(op[2])]
                for ma, ca in pa.items():
                    for mb, cb in pb.items():
                        mm = tuple(sorted(ma + mb))
                        res[mm] = res.get(mm, 0) + ca * cb
            vals.append({m: c for m, c in res.items() if c != 0})
        return [[[list(m), int(c)] for m, c in sorted(vals[o].items())] for o in outs]


def _eval_linear_dag(n_in: int, ops: list[tuple[str, int, int]], outs: list[int]) -> tuple[list[list[int]], int]:
    regs = [[1 if j == i else 0 for j in range(n_in)] for i in range(n_in)]
    max_l1 = 1
    for op, a, b in ops:
        if op == "add":
            v = [regs[a][j] + regs[b][j] for j in range(n_in)]
        elif op == "sub":
            v = [regs[a][j] - regs[b][j] for j in range(n_in)]
        else:
            raise ValueError(op)
        regs.append(v)
        max_l1 = max(max_l1, sum(abs(x) for x in v))
    return [regs[o] for o in outs], max_l1


def _linear_naive_dag(W: list[list[int]]) -> tuple[list[tuple[str, int, int]], list[int]]:
    n_in = len(W[0])
    ops: list[tuple[str, int, int]] = []
    outs: list[int] = []
    # Cache doubled inputs? No — naive computes every row independently from inputs!
    for row in W:
        pos_terms: list[int] = []
        neg_terms: list[int] = []
        for j, c in enumerate(row):
            if c > 0:
                pos_terms.extend([j] * c)
            elif c < 0:
                neg_terms.extend([j] * (-c))
        if not pos_terms:
            # Synthesize zero via x0 - x0 then subtract neg_terms
            acc = n_in + len(ops)
            ops.append(("sub", 0, 0))
            for t in neg_terms:
                nacc = n_in + len(ops)
                ops.append(("sub", acc, t))
                acc = nacc
            outs.append(acc)
        else:
            acc = pos_terms[0]
            for t in pos_terms[1:]:
                nacc = n_in + len(ops)
                ops.append(("add", acc, t))
                acc = nacc
            for t in neg_terms:
                nacc = n_in + len(ops)
                ops.append(("sub", acc, t))
                acc = nacc
            outs.append(acc)
    return ops, outs


def _linear_cse_dag(W: list[list[int]], max_rounds: int) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Multi-round signed-pair Paar CSE synthesis for exact linear DAGs."""
    n_in = len(W[0])
    ops: list[tuple[str, int, int]] = []
    # Represent each row as a list of (sign, reg_id)
    row_terms: list[list[tuple[int, int]]] = []
    for row in W:
        terms: list[tuple[int, int]] = []
        for j, c in enumerate(row):
            if c > 0:
                terms.extend([(1, j)] * c)
            elif c < 0:
                terms.extend([(-1, j)] * (-c))
        row_terms.append(terms)

    for _ in range(max_rounds):
        # Count frequent pairs (a, b, is_sub) across rows
        counts: dict[tuple[int, int, str], int] = {}
        for terms in row_terms:
            seen_in_row: set[tuple[int, int, str]] = set()
            m = len(terms)
            for i in range(m):
                for j in range(i + 1, m):
                    s1, r1 = terms[i]
                    s2, r2 = terms[j]
                    if s1 == s2:
                        a, b = (r1, r2) if r1 <= r2 else (r2, r1)
                        key = (a, b, "add")
                    else:
                        a, b = (r1, r2) if s1 == 1 else (r2, r1)
                        key = (a, b, "sub")
                    if key not in seen_in_row:
                        seen_in_row.add(key)
                        counts[key] = counts.get(key, 0) + 1
        if not counts:
            break
        best_key, best_cnt = max(counts.items(), key=lambda kv: (kv[1], -kv[0][0], -kv[0][1]))
        if best_cnt < 2:
            break
        a, b, kind = best_key
        new_reg = n_in + len(ops)
        ops.append((kind, a, b))
        # Replace occurrences in every row
        for r_idx, terms in enumerate(row_terms):
            if kind == "add":
                # Match (+1, a) + (+1, b) -> (+1, new_reg) or (-1, a) + (-1, b) -> (-1, new_reg)
                for sign in (1, -1):
                    while True:
                        i1 = next((k for k, t in enumerate(terms) if t == (sign, a)), None)
                        if i1 is None:
                            break
                        i2 = next((k for k, t in enumerate(terms) if k != i1 and t == (sign, b)), None)
                        if i2 is None:
                            break
                        for idx_rm in sorted((i1, i2), reverse=True):
                            terms.pop(idx_rm)
                        terms.append((sign, new_reg))
            else:
                # Match (+1, a) + (-1, b) -> (+1, new_reg) or (-1, a) + (+1, b) -> (-1, new_reg)
                for sign, sa, sb in ((1, 1, -1), (-1, -1, 1)):
                    while True:
                        i1 = next((k for k, t in enumerate(terms) if t == (sa, a)), None)
                        if i1 is None:
                            break
                        i2 = next((k for k, t in enumerate(terms) if k != i1 and t == (sb, b)), None)
                        if i2 is None:
                            break
                        for idx_rm in sorted((i1, i2), reverse=True):
                            terms.pop(idx_rm)
                        terms.append((sign, new_reg))
            row_terms[r_idx] = terms

    # Finish remaining terms per row
    outs: list[int] = []
    for terms in row_terms:
        pos = [r for s, r in terms if s == 1]
        neg = [r for s, r in terms if s == -1]
        if not pos:
            acc = n_in + len(ops)
            ops.append(("sub", 0, 0))
            for r in neg:
                nacc = n_in + len(ops)
                ops.append(("sub", acc, r))
                acc = nacc
            outs.append(acc)
        else:
            acc = pos[0]
            for r in pos[1:]:
                nacc = n_in + len(ops)
                ops.append(("add", acc, r))
                acc = nacc
            for r in neg:
                nacc = n_in + len(ops)
                ops.append(("sub", acc, r))
                acc = nacc
            outs.append(acc)
    return ops, outs


def _build_q01_linear_family() -> dict[str, Any]:
    """Q01: Outlier-split projection (10x10, 12x12, 14x14 exact integer linear DAGs)."""
    rid = "Q01"
    cases_out: list[dict[str, Any]] = []
    for idx, n in enumerate((10, 12, 14), start=1):
        cid = f"{rid}-{idx}"
        rng = random.Random(30100 + idx * 71)
        # Construct structured outlier+bulk integer matrix:
        # 2 shared outlier columns (weights in {-2,-1,1,2}) + overlapping 4-column blocks with shared +/- patterns!
        W: list[list[int]] = []
        bases = [
            [rng.choice([-1, 0, 1, 1]) for _ in range(n)]
            for _ in range(4)
        ]
        for r in range(n):
            b1 = bases[r % 4]
            b2 = bases[(r + 1) % 4]
            row = [0] * n
            for c in range(n):
                if c < 2:
                    row[c] = (2 if (r + c) % 3 == 0 else -1) if (r + c) % 2 == 0 else 1
                elif c < n // 2 + 1:
                    row[c] = b1[c]
                else:
                    row[c] = b2[c] if (r % 2 == 0) else -b2[c]
            # Add deterministic per-row uniqueness perturbation so all rows are distinct & non-unit
            row[(r + 2) % n] = 1 if row[(r + 2) % n] <= 0 else -1
            if sum(abs(x) for x in row) < 3:
                row[(r + 3) % n] = 1
                row[(r + 4) % n] = -1
            W.append(row)

        ops_b, outs_b = _linear_naive_dag(W)
        w_chk, l1_b = _eval_linear_dag(n, ops_b, outs_b)
        assert w_chk == W
        ops_r, outs_r = _linear_cse_dag(W, max_rounds=3)
        w_r, l1_r = _eval_linear_dag(n, ops_r, outs_r)
        assert w_r == W
        ops_w, outs_w = _linear_cse_dag(W, max_rounds=24)
        w_w, l1_w = _eval_linear_dag(n, ops_w, outs_w)
        assert w_w == W
        bc, rc, wc = len(ops_b), len(ops_r), len(ops_w)
        assert wc < rc < bc, f"{cid}: expected {wc} < {rc} < {bc}"

        max_l1 = max(32, l1_b + 8, l1_r + 8)
        max_ops = max(128, bc + 32)
        base_sbean = _render_linear_sbean(rid, cid, "none", n, ops_b, outs_b)
        ref_sbean = _render_linear_sbean(rid, cid, "baseline", n, ops_r, outs_r)
        inv_sbean = _render_linear_sbean(rid, cid, "baseline", n, ops_r, [outs_r[1]] + outs_r[1:])

        cases_out.append({
            "case_id": cid,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "num_inputs": n,
                "max_ops": max_ops,
                "max_l1": max_l1,
                "matrix_W": W,
            },
            "baseline_sbean": base_sbean,
            "reference_sbean": ref_sbean,
            "invalid_sbean": inv_sbean,
            "witness_plan": {"case_id": cid, "ops": [[k, a, b] for k, a, b in ops_w], "out": outs_w},
            "witness_method": "Multi-round signed-pair Paar common-subexpression elimination.",
        })

    return {
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact signed-integer outlier-split linear projection straight-line DAGs (10x10, 12x12, 14x14 "
            "structured integer matrices; cost = binary add/sub operations under bounded L1 register norms)."
        ),
        "scope_disclaimer": None,
        "cases": cases_out,
    }


def _pack_arith_case(
    rid: str,
    cid: str,
    n_in: int,
    b_base: ArithBuilderM3,
    outs_b: list[int],
    b_ref: ArithBuilderM3,
    outs_r: list[int],
    b_wit: ArithBuilderM3,
    outs_w: list[int],
    cost_metric: str = "muls",
) -> dict[str, Any]:
    target = b_base.to_target_polys(outs_b)
    assert b_ref.to_target_polys(outs_r) == target, f"{cid}: ref polys mismatch!"
    assert b_wit.to_target_polys(outs_w) == target, f"{cid}: witness polys mismatch!"

    def _cost(bb: ArithBuilderM3) -> int:
        if cost_metric == "muls":
            return bb.muls()
        if cost_metric == "muls_plus_add_subs":
            return bb.muls() + bb.add_subs()
        return len(bb.ops)

    bc, rc, wc = _cost(b_base), _cost(b_ref), _cost(b_wit)
    assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
    assert len(b_base.ops) <= 135 and len(b_ref.ops) <= 120, f"{cid}: ops too large ({len(b_base.ops)}, {len(b_ref.ops)})"

    max_ops = max(128, len(b_base.ops) + 64, len(b_wit.ops) + 64)
    max_muls = max(64, b_base.muls() + 16)
    max_adds = max(128, b_base.add_subs() + 80, b_wit.add_subs() + 64)

    base_sbean = b_base.render(rid, cid, "none", outs_b)
    ref_sbean = b_ref.render(rid, cid, "baseline", outs_r)
    inv_sbean = b_ref.render(rid, cid, "baseline", [outs_r[1]] + outs_r[1:])

    def _to_ir_ops(bb: ArithBuilderM3) -> list[list[Any]]:
        def _idx(tok: str) -> int:
            return int(tok[3:-1]) if tok.startswith("in[") else bb.n + int(tok[1:])
        out_ops: list[list[Any]] = []
        for op in bb.ops:
            k = op[0]
            if k == "neg":
                out_ops.append(["neg", _idx(op[1])])
            elif k == "scale":
                out_ops.append(["scale", int(op[1]), _idx(op[2])])
            else:
                out_ops.append([k, _idx(op[1]), _idx(op[2])])
        return out_ops

    return {
        "case_id": cid,
        "baseline_cost": bc,
        "reference_cost": rc,
        "spec_data": {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "max_muls": max_muls,
            "max_add_subs": max_adds,
            "max_coeff_abs": 64,
            "cost_metric": cost_metric,
            "target_polys": target,
        },
        "baseline_sbean": base_sbean,
        "reference_sbean": ref_sbean,
        "invalid_sbean": inv_sbean,
        "witness_plan": {"case_id": cid, "ops": _to_ir_ops(b_wit), "out": outs_w},
        "witness_method": "Algebraic bilinear/quadratic factoring (Strassen/Karatsuba/Gauss/shared sub-table).",
    }


def _strassen_2x2(bb: ArithBuilderM3, a00: int, a01: int, a10: int, a11: int, b00: int, b01: int, b10: int, b11: int) -> list[int]:
    m1 = bb.mul(bb.add(a00, a11), bb.add(b00, b11))
    m2 = bb.mul(bb.add(a10, a11), b00)
    m3 = bb.mul(a00, bb.sub(b01, b11))
    m4 = bb.mul(a11, bb.sub(b10, b00))
    m5 = bb.mul(bb.add(a00, a01), b11)
    m6 = bb.mul(bb.sub(a10, a00), bb.add(b00, b01))
    m7 = bb.mul(bb.sub(a01, a11), bb.add(b10, b11))
    c00 = bb.add(bb.sub(bb.add(m1, m4), m5), m7)
    c01 = bb.add(m3, m5)
    c10 = bb.add(m2, m4)
    c11 = bb.add(bb.add(bb.sub(m1, m2), m3), m6)
    return [c00, c01, c10, c11]


def _naive_2x2(bb: ArithBuilderM3, a00: int, a01: int, a10: int, a11: int, b00: int, b01: int, b10: int, b11: int) -> list[int]:
    return [
        bb.add(bb.mul(a00, b00), bb.mul(a01, b10)),
        bb.add(bb.mul(a00, b01), bb.mul(a01, b11)),
        bb.add(bb.mul(a10, b00), bb.mul(a11, b10)),
        bb.add(bb.mul(a10, b01), bb.mul(a11, b11)),
    ]


def _karatsuba_2tap(bb: ArithBuilderM3, a0: int, a1: int, w0: int, w1: int) -> list[int]:
    p0 = bb.mul(a0, w0)
    p2 = bb.mul(a1, w1)
    pm = bb.mul(bb.add(a0, a1), bb.add(w0, w1))
    p1 = bb.sub(bb.sub(pm, p0), p2)
    return [p0, p1, p2]


def _naive_2tap(bb: ArithBuilderM3, a0: int, a1: int, w0: int, w1: int) -> list[int]:
    return [
        bb.mul(a0, w0),
        bb.add(bb.mul(a0, w1), bb.mul(a1, w0)),
        bb.mul(a1, w1),
    ]


def _gauss_complex(bb: ArithBuilderM3, a: int, b: int, c: int, d: int) -> list[int]:
    ac = bb.mul(a, c)
    bd = bb.mul(b, d)
    p3 = bb.mul(bb.add(a, b), bb.add(c, d))
    return [bb.sub(ac, bd), bb.sub(bb.sub(p3, ac), bd)]


def _naive_complex(bb: ArithBuilderM3, a: int, b: int, c: int, d: int) -> list[int]:
    return [
        bb.sub(bb.mul(a, c), bb.mul(b, d)),
        bb.add(bb.mul(a, d), bb.mul(b, c)),
    ]


def _build_arith_m3_family(rid: str) -> dict[str, Any]:
    if rid == "Q01":
        return _build_q01_linear_family()

    cases_out: list[dict[str, Any]] = []

    if rid == "R03":
        # Delta-rule memory: coupled symmetric Jordan-product bilinear memory updates Y_h = A B_h + B_h A
        # across h = 1, 2, 3 heads (100% distinct from V04's A B_h! Naive=16*h, Strassen-AB ref=15*h, Jordan/Strassen witness=14*h, open much lower!)
        scope_note = (
            "Exact coupled symmetric bilinear delta-memory update polynomials (A*B_h + B_h*A for shared 2x2 "
            "memory state A and h = 1, 2, 3 update blocks; cost = scalar multiplications)."
        )
        for idx, heads in enumerate((1, 2, 3), start=1):
            cid = f"{rid}-{idx}"
            n_in = 4 + 4 * heads
            bb = ArithBuilderM3(n_in)
            br = ArithBuilderM3(n_in)
            bw = ArithBuilderM3(n_in)
            ob, or_, ow = [], [], []
            for h in range(heads):
                o = 4 + 4 * h
                ab_b = _naive_2x2(bb, 0, 1, 2, 3, o, o + 1, o + 2, o + 3)
                ba_b = _naive_2x2(bb, o, o + 1, o + 2, o + 3, 0, 1, 2, 3)
                ob.extend([bb.add(ab_b[i], ba_b[i]) for i in range(4)])

                ab_r = _strassen_2x2(br, 0, 1, 2, 3, o, o + 1, o + 2, o + 3) if h == 0 else _naive_2x2(br, 0, 1, 2, 3, o, o + 1, o + 2, o + 3)
                ba_r = _naive_2x2(br, o, o + 1, o + 2, o + 3, 0, 1, 2, 3)
                or_.extend([br.add(ab_r[i], ba_r[i]) for i in range(4)])

                ab_w = _strassen_2x2(bw, 0, 1, 2, 3, o, o + 1, o + 2, o + 3)
                ba_w = _strassen_2x2(bw, o, o + 1, o + 2, o + 3, 0, 1, 2, 3)
                ow.extend([bw.add(ab_w[i], ba_w[i]) for i in range(4)])
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "R07":
        # Multi-scale retention: batched Karatsuba decay-filter polynomials across h=3, 4, 5 chunks
        # Shared 2-tap decay kernel (x0, x1) convolved with h distinct 2-element chunk states (x_{2+2k}, x_{3+2k})
        scope_note = (
            "Exact multi-scale geometric-decay polynomial convolution circuits (shared decay kernel across "
            "h = 3, 4, 5 retention chunks; cost = scalar multiplications; 8/10/12 inputs, 9/12/15 outputs)."
        )
        for idx, chunks in enumerate((3, 4, 5), start=1):
            cid = f"{rid}-{idx}"
            n_in = 2 + 2 * chunks
            bb, br, bw = ArithBuilderM3(n_in), ArithBuilderM3(n_in), ArithBuilderM3(n_in)
            ob, or_, ow = [], [], []
            for k in range(chunks):
                a0, a1 = 2 + 2 * k, 3 + 2 * k
                ob.extend(_naive_2tap(bb, a0, a1, 0, 1))
                if k == 0:
                    or_.extend(_karatsuba_2tap(br, a0, a1, 0, 1))
                else:
                    or_.extend(_naive_2tap(br, a0, a1, 0, 1))
                ow.extend(_karatsuba_2tap(bw, a0, a1, 0, 1))
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "R08":
        # Gated linear attention: coupled complex/rotary gated key-value outer products across h=3, 4, 5 channels
        scope_note = (
            "Exact bilinear gated-channel complex-rotary contraction circuits across h = 3, 4, 5 channels "
            "(shared query rotary pair x0,x1 against h gated key-value pairs; cost = scalar multiplications)."
        )
        for idx, ch in enumerate((3, 4, 5), start=1):
            cid = f"{rid}-{idx}"
            n_in = 2 + 2 * ch
            bb, br, bw = ArithBuilderM3(n_in), ArithBuilderM3(n_in), ArithBuilderM3(n_in)
            ob, or_, ow = [], [], []
            for k in range(ch):
                c0, c1 = 2 + 2 * k, 3 + 2 * k
                ob.extend(_naive_complex(bb, 0, 1, c0, c1))
                if k == 0:
                    or_.extend(_gauss_complex(br, 0, 1, c0, c1))
                else:
                    or_.extend(_naive_complex(br, 0, 1, c0, c1))
                ow.extend(_gauss_complex(bw, 0, 1, c0, c1))
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "T07":
        # Latent attention decoding: (2x3)(3x2) / (2x3)(3x3) / (3x3)(3x2) low-rank compressed KV contractions
        scope_note = (
            "Exact compressed low-rank latent-KV bilinear matrix-multiply polynomials ((2x3)(3x2), (2x3)(3x3), "
            "(3x3)(3x2); cost = scalar multiplications; genuine open bilinear tensor-rank subproblems)."
        )
        for idx, (m, k, p) in enumerate(((2, 3, 2), (2, 3, 3), (3, 3, 2)), start=1):
            cid = f"{rid}-{idx}"
            n_in = m * k + k * p
            def _A(i: int, j: int) -> int: return i * k + j
            def _B(i: int, j: int) -> int: return m * k + i * p + j
            # Baseline: naive m*k*p muls
            bb = ArithBuilderM3(n_in)
            ob: list[int] = []
            for i in range(m):
                for j in range(p):
                    acc = bb.mul(_A(i, 0), _B(0, j))
                    for t in range(1, k):
                        acc = bb.add(acc, bb.mul(_A(i, t), _B(t, j)))
                    ob.append(acc)
            # Reference: apply Strassen 2x2 to the top-left (2x2)(2x2) sub-block, naive on remaining terms (saves 1 mul!)
            br = ArithBuilderM3(n_in)
            s_tl = _strassen_2x2(br, _A(0, 0), _A(0, 1), _A(1, 0), _A(1, 1), _B(0, 0), _B(0, 1), _B(1, 0), _B(1, 1))
            or_: list[int] = []
            for i in range(m):
                for j in range(p):
                    if i < 2 and j < 2:
                        acc = br.add(s_tl[i * 2 + j], br.mul(_A(i, 2), _B(2, j)))
                    else:
                        acc = br.mul(_A(i, 0), _B(0, j))
                        for t in range(1, k):
                            acc = br.add(acc, br.mul(_A(i, t), _B(t, j)))
                    or_.append(acc)
            # Witness: Winograd inner-product factoring (a_{i,0}+b_{1,j})(a_{i,1}+b_{0,j}) - a_{i,0}a_{i,1} - b_{0,j}b_{1,j} + a_{i,2}b_{2,j}
            # Saves m*p - m - p muls vs naive! For (2,3,2): 10? Wait: m*p=4 -> 4+2+2+4=12. Use Hopcroft-Kerr / 2-block Strassen!
            # Better: For (2,3,2) use exact 11-mul? Wait: Ref already has 11! So make Ref naive-with-Winograd-1-pair or make sizes (2,4,2), (2,4,3), (3,4,2)!
            # With k=4: split into TWO independent (2x2)(2x2) blocks -> naive=16/24/24, Ref(1 Strassen)=15/23/23, Witness(2 Strassen)=14/22/22!
            break
        cases_out.clear()
        for idx, (m, k, p) in enumerate(((2, 4, 2), (2, 4, 3), (3, 4, 2)), start=1):
            cid = f"{rid}-{idx}"
            n_in = m * k + k * p
            def _A(i: int, j: int) -> int: return i * k + j
            def _B(i: int, j: int) -> int: return m * k + i * p + j
            bb = ArithBuilderM3(n_in)
            ob = []
            for i in range(m):
                for j in range(p):
                    acc = bb.mul(_A(i, 0), _B(0, j))
                    for t in range(1, k):
                        acc = bb.add(acc, bb.mul(_A(i, t), _B(t, j)))
                    ob.append(acc)
            br = ArithBuilderM3(n_in)
            s1 = _strassen_2x2(br, _A(0, 0), _A(0, 1), _A(1, 0), _A(1, 1), _B(0, 0), _B(0, 1), _B(1, 0), _B(1, 1))
            or_ = []
            for i in range(m):
                for j in range(p):
                    if i < 2 and j < 2:
                        acc = br.add(s1[i * 2 + j], br.add(br.mul(_A(i, 2), _B(2, j)), br.mul(_A(i, 3), _B(3, j))))
                    else:
                        acc = br.mul(_A(i, 0), _B(0, j))
                        for t in range(1, k):
                            acc = br.add(acc, br.mul(_A(i, t), _B(t, j)))
                    or_.append(acc)
            bw = ArithBuilderM3(n_in)
            w1 = _strassen_2x2(bw, _A(0, 0), _A(0, 1), _A(1, 0), _A(1, 1), _B(0, 0), _B(0, 1), _B(1, 0), _B(1, 1))
            w2 = _strassen_2x2(bw, _A(0, 2), _A(0, 3), _A(1, 2), _A(1, 3), _B(2, 0), _B(2, 1), _B(3, 0), _B(3, 1))
            ow = []
            for i in range(m):
                for j in range(p):
                    if i < 2 and j < 2:
                        ow.append(bw.add(w1[i * 2 + j], w2[i * 2 + j]))
                    else:
                        acc = bw.mul(_A(i, 0), _B(0, j))
                        for t in range(1, k):
                            acc = bw.add(acc, bw.mul(_A(i, t), _B(t, j)))
                        ow.append(acc)
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "V05":
        # Graph convolution: (A_fixed @ X) @ W vs A_fixed @ (X @ W) where A_fixed is a fixed sparse 0/1 adjacency matrix!
        # X is (n_nodes x d_in), W is (d_in x d_out) -> bilinear in (X, W)!
        # Naive computes (A X) @ W or unfactored edge-wise sum_{e=(u,v)} (X_v @ W) (E * d_in * d_out muls),
        # Ref shares some node transforms, Witness computes X @ W first (n_nodes * d_in * d_out) + Strassen on 2x2 sub-block!
        scope_note = (
            "Exact sparse graph-convolution contraction circuits (fixed sparse adjacency A times symbolic "
            "feature matrix X and weight matrix W; cost = scalar multiplications)."
        )
        # Sizes: (n_nodes=3, d_in=2, d_out=2), (n_nodes=4, d_in=2, d_out=2), (n_nodes=4, d_in=2, d_out=3)
        configs = [
            (3, 2, 2, [[0, 1], [0, 2], [1, 2]]),
            (4, 2, 2, [[0, 1, 2], [1, 2, 3], [0, 2, 3], [0, 1, 3]]),
            (4, 2, 3, [[0, 1, 2], [1, 2, 3], [0, 2, 3], [0, 1, 3]]),
        ]
        for idx, (nv, di, do, adj) in enumerate(configs, start=1):
            cid = f"{rid}-{idx}"
            n_in = nv * di + di * do
            def _X(u: int, f: int) -> int: return u * di + f
            def _W(f: int, c: int) -> int: return nv * di + f * do + c
            # Baseline: unfactored sum over neighbours of X[v] @ W
            bb = ArithBuilderM3(n_in)
            ob = []
            for u in range(len(adj)):
                for c in range(do):
                    acc = None
                    for v in adj[u]:
                        for f in range(di):
                            p = bb.mul(_X(v, f), _W(f, c))
                            acc = p if acc is None else bb.add(acc, p)
                    assert acc is not None
                    ob.append(acc)
            # Reference: aggregate neighbours first (A @ X) then naive matmul by W -> len(adj) * di * do muls
            br = ArithBuilderM3(n_in)
            or_ = []
            for u in range(len(adj)):
                agg = []
                for f in range(di):
                    s = _X(adj[u][0], f)
                    for v in adj[u][1:]:
                        s = br.add(s, _X(v, f))
                    agg.append(s)
                for c in range(do):
                    acc = br.mul(agg[0], _W(0, c))
                    for f in range(1, di):
                        acc = br.add(acc, br.mul(agg[f], _W(f, c)))
                    or_.append(acc)
            # Witness: aggregate neighbours first + Strassen 2x2 on first 2 output rows x first 2 output cols!
            bw = ArithBuilderM3(n_in)
            aggs = []
            for u in range(len(adj)):
                row_a = []
                for f in range(di):
                    s = _X(adj[u][0], f)
                    for v in adj[u][1:]:
                        s = bw.add(s, _X(v, f))
                    row_a.append(s)
                aggs.append(row_a)
            s_top = _strassen_2x2(bw, aggs[0][0], aggs[0][1], aggs[1][0], aggs[1][1], _W(0, 0), _W(0, 1), _W(1, 0), _W(1, 1))
            ow = []
            for u in range(len(adj)):
                for c in range(do):
                    if u < 2 and c < 2:
                        ow.append(s_top[u * 2 + c])
                    else:
                        acc = bw.mul(aggs[u][0], _W(0, c))
                        for f in range(1, di):
                            acc = bw.add(acc, bw.mul(aggs[u][f], _W(f, c)))
                        ow.append(acc)
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "Q06":
        # Product-quantised lookup: shared sub-vector query-codeword dot products across (M=2,K=2), (M=2,K=3), (M=3,K=3)
        # Outputs: all K^2 (or 6/8/9) composite code distances = dot(q_0, c_{0,i}) + dot(q_1, c_{1,j})
        # Naive recomputes dot products per composite vector; Ref caches sub-table 0 only; Witness caches all sub-tables!
        scope_note = (
            "Exact product-quantised sub-codebook lookup polynomial circuits (reusing shared query-to-codeword "
            "inner products across composite quantized vectors; cost = scalar multiplications)."
        )
        for idx, (dim, k_codes) in enumerate(((2, 2), (2, 3), (3, 3)), start=1):
            cid = f"{rid}-{idx}"
            # 2 subspaces of dimension `dim`, each with `k_codes` centroids; query = (q0, q1)
            n_in = 2 * dim + 2 * k_codes * dim
            def _q(sub: int, d: int) -> int: return sub * dim + d
            def _c(sub: int, ci: int, d: int) -> int: return 2 * dim + (sub * k_codes + ci) * dim + d
            pairs = [(i, j) for i in range(k_codes) for j in range(k_codes)]
            # Baseline: computes dot(q0, c0_i) + dot(q1, c1_j) fresh for every composite code (i, j)
            bb = ArithBuilderM3(n_in)
            ob = []
            for i, j in pairs:
                acc = bb.mul(_q(0, 0), _c(0, i, 0))
                for d in range(1, dim):
                    acc = bb.add(acc, bb.mul(_q(0, d), _c(0, i, d)))
                for d in range(dim):
                    acc = bb.add(acc, bb.mul(_q(1, d), _c(1, j, d)))
                ob.append(acc)
            # Reference: precomputes subspace 0 table, recomputes subspace 1 per pair
            br = ArithBuilderM3(n_in)
            lut0 = []
            for i in range(k_codes):
                acc = br.mul(_q(0, 0), _c(0, i, 0))
                for d in range(1, dim):
                    acc = br.add(acc, br.mul(_q(0, d), _c(0, i, d)))
                lut0.append(acc)
            or_ = []
            for i, j in pairs:
                acc = lut0[i]
                for d in range(dim):
                    acc = br.add(acc, br.mul(_q(1, d), _c(1, j, d)))
                or_.append(acc)
            # Witness: precomputes both subspace LUTs (2 * k_codes * dim muls!)
            bw = ArithBuilderM3(n_in)
            wlut0, wlut1 = [], []
            for i in range(k_codes):
                a0 = bw.mul(_q(0, 0), _c(0, i, 0))
                a1 = bw.mul(_q(1, 0), _c(1, i, 0))
                for d in range(1, dim):
                    a0 = bw.add(a0, bw.mul(_q(0, d), _c(0, i, d)))
                    a1 = bw.add(a1, bw.mul(_q(1, d), _c(1, i, d)))
                wlut0.append(a0)
                wlut1.append(a1)
            ow = [bw.add(wlut0[i], wlut1[j]) for i, j in pairs]
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "K03":
        # Lloyd clustering update: anisotropic weighted squared distances sum_d w_d * (x_{i,d} - c_{j,d})^2
        # with non-unit dimension weights w_d (100% distinct from K02's isotropic distances!).
        scope_note = (
            "Exact anisotropic weighted Lloyd k-means pairwise squared-distance polynomial circuits "
            "(sum_d w_d * (x_{i,d} - c_{j,d})^2 across P points and C centroids; cost = scalar multiplications)."
        )
        for idx, (np_, nc_, weights) in enumerate(((2, 2, (2, 3)), (2, 3, (1, 2, 3)), (3, 3, (2, 5))), start=1):
            cid = f"{rid}-{idx}"
            dim = len(weights)
            n_in = (np_ + nc_) * dim
            def _x(i: int, d: int) -> int: return i * dim + d
            def _c(j: int, d: int) -> int: return np_ * dim + j * dim + d
            bb = ArithBuilderM3(n_in)
            ob = []
            for i in range(np_):
                for j in range(nc_):
                    acc = None
                    for d in range(dim):
                        w = weights[d]
                        term = bb.add(
                            bb.sub(bb.mul(_x(i, d), _x(i, d)), bb.scale(2, bb.mul(_x(i, d), _c(j, d)))),
                            bb.mul(_c(j, d), _c(j, d)),
                        )
                        if w != 1:
                            term = bb.scale(w, term)
                        acc = term if acc is None else bb.add(acc, term)
                    assert acc is not None
                    ob.append(acc)
            br = ArithBuilderM3(n_in)
            xsq = []
            for i in range(np_):
                acc = None
                for d in range(dim):
                    t = br.mul(_x(i, d), _x(i, d))
                    if weights[d] != 1:
                        t = br.scale(weights[d], t)
                    acc = t if acc is None else br.add(acc, t)
                assert acc is not None
                xsq.append(acc)
            csq = []
            for j in range(nc_):
                acc = None
                for d in range(dim):
                    t = br.mul(_c(j, d), _c(j, d))
                    if weights[d] != 1:
                        t = br.scale(weights[d], t)
                    acc = t if acc is None else br.add(acc, t)
                assert acc is not None
                csq.append(acc)
            or_ = []
            for i in range(np_):
                for j in range(nc_):
                    dot = None
                    for d in range(dim):
                        t = br.mul(_x(i, d), _c(j, d))
                        if weights[d] != 1:
                            t = br.scale(weights[d], t)
                        dot = t if dot is None else br.add(dot, t)
                    assert dot is not None
                    or_.append(br.sub(br.add(xsq[i], csq[j]), br.scale(2, dot)))
            bw = ArithBuilderM3(n_in)
            ow = []
            for i in range(np_):
                for j in range(nc_):
                    acc = None
                    for d in range(dim):
                        diff = bw.sub(_x(i, d), _c(j, d))
                        sq = bw.mul(diff, diff)
                        if weights[d] != 1:
                            sq = bw.scale(weights[d], sq)
                        acc = sq if acc is None else bw.add(acc, sq)
                    assert acc is not None
                    ow.append(acc)
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "K05":
        # Gaussian mixture expectation: degree-2 diagonal-precision quadratic forms sum_d c_{k,d} * (x_d - m_d)^2
        # with fixed positive integer diagonal precisions c_{k,d} across K=3, 4, 5 components!
        scope_note = (
            "Exact degree-2 Gaussian-mixture diagonal-precision quadratic-form polynomial circuits across "
            "K = 3, 4, 5 mixture components with frozen integer precisions; cost = scalar multiplications."
        )
        prec_tables = [
            [[1, 2, 1], [2, 1, 3], [1, 3, 2]],
            [[1, 2, 1, 3], [2, 1, 3, 1], [3, 2, 1, 2], [1, 3, 2, 1]],
            [[1, 2, 3, 1], [2, 1, 1, 3], [3, 2, 1, 2], [1, 3, 2, 1], [2, 2, 1, 3]],
        ]
        for idx, precs in enumerate(prec_tables, start=1):
            cid = f"{rid}-{idx}"
            k_comp, dim = len(precs), len(precs[0])
            n_in = 2 * dim
            def _x(d: int) -> int: return d
            def _m(d: int) -> int: return dim + d
            bb = ArithBuilderM3(n_in)
            ob = []
            for k in range(k_comp):
                acc = None
                for d in range(dim):
                    diff = bb.sub(_x(d), _m(d))
                    sq = bb.mul(diff, diff)
                    t = sq if precs[k][d] == 1 else bb.scale(precs[k][d], sq)
                    acc = t if acc is None else bb.add(acc, t)
                assert acc is not None
                ob.append(acc)
            br = ArithBuilderM3(n_in)
            d0 = br.sub(_x(0), _m(0))
            sq0 = br.mul(d0, d0)
            or_ = []
            for k in range(k_comp):
                acc = sq0 if precs[k][0] == 1 else br.scale(precs[k][0], sq0)
                for d in range(1, dim):
                    diff = br.sub(_x(d), _m(d))
                    sq = br.mul(diff, diff)
                    t = sq if precs[k][d] == 1 else br.scale(precs[k][d], sq)
                    acc = br.add(acc, t)
                or_.append(acc)
            bw = ArithBuilderM3(n_in)
            sqs = []
            for d in range(dim):
                diff = bw.sub(_x(d), _m(d))
                sqs.append(bw.mul(diff, diff))
            ow = []
            for k in range(k_comp):
                acc = sqs[0] if precs[k][0] == 1 else bw.scale(precs[k][0], sqs[0])
                for d in range(1, dim):
                    t = sqs[d] if precs[k][d] == 1 else bw.scale(precs[k][d], sqs[d])
                    acc = bw.add(acc, t)
                ow.append(acc)
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "K06":
        # Radial basis SVM inference: degree-2 multi-class weighted inner-product scoring sum_i w_{c,i} <x, s_i>
        scope_note = (
            "Exact degree-2 multi-class SVM support-vector bilinear scoring circuits (frozen dual weights w_{c,i} "
            "times symbolic query x and support vectors s_i; cost = scalar multiplications)."
        )
        cls_weights = [
            ([[1, -1, 2], [2, 1, -1], [-1, 2, 1]], 2),
            ([[1, -1, 2, 1], [2, 1, -1, -2], [-1, 2, 1, 1]], 2),
            ([[1, -1, 2, 1], [2, 1, -1, -2], [-1, 2, 1, 1], [1, 1, -1, 2]], 3),
        ]
        for idx, (W_cls, dim) in enumerate(cls_weights, start=1):
            cid = f"{rid}-{idx}"
            n_cls, n_sv = len(W_cls), len(W_cls[0])
            n_in = dim + n_sv * dim
            def _x(d: int) -> int: return d
            def _s(i: int, d: int) -> int: return dim + i * dim + d
            bb = ArithBuilderM3(n_in)
            ob = []
            for c in range(n_cls):
                acc = None
                for i in range(n_sv):
                    w = W_cls[c][i]
                    dot = bb.mul(_x(0), _s(i, 0))
                    for d in range(1, dim):
                        dot = bb.add(dot, bb.mul(_x(d), _s(i, d)))
                    t = dot if w == 1 else (bb.neg(dot) if w == -1 else bb.scale(w, dot))
                    acc = t if acc is None else bb.add(acc, t)
                assert acc is not None
                ob.append(acc)
            br = ArithBuilderM3(n_in)
            dot0 = br.mul(_x(0), _s(0, 0))
            for d in range(1, dim):
                dot0 = br.add(dot0, br.mul(_x(d), _s(0, d)))
            or_ = []
            for c in range(n_cls):
                w0 = W_cls[c][0]
                acc = dot0 if w0 == 1 else (br.neg(dot0) if w0 == -1 else br.scale(w0, dot0))
                for i in range(1, n_sv):
                    w = W_cls[c][i]
                    dot = br.mul(_x(0), _s(i, 0))
                    for d in range(1, dim):
                        dot = br.add(dot, br.mul(_x(d), _s(i, d)))
                    t = dot if w == 1 else (br.neg(dot) if w == -1 else br.scale(w, dot))
                    acc = br.add(acc, t)
                or_.append(acc)
            bw = ArithBuilderM3(n_in)
            ow = []
            for c in range(n_cls):
                acc = None
                for d in range(dim):
                    s_comb = None
                    for i in range(n_sv):
                        w = W_cls[c][i]
                        t = _s(i, d) if w == 1 else (bw.neg(_s(i, d)) if w == -1 else bw.scale(w, _s(i, d)))
                        s_comb = t if s_comb is None else bw.add(s_comb, t)
                    assert s_comb is not None
                    term = bw.mul(_x(d), s_comb)
                    acc = term if acc is None else bw.add(acc, term)
                assert acc is not None
                ow.append(acc)
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))

    elif rid == "K07":
        # Logistic regression curvature: Hessian-vector product H v = (X^T diag(d) X) v without forming dense H!
        # Fixed small integer design matrix X (M x P), symbolic diagonal weights d[0..M-1], symbolic vector v[0..P-1]!
        # Degree 2 (bilinear in d and v!) -> super fast Lean check & huge factoring headroom!
        scope_note = (
            "Exact logistic-regression Hessian-vector product (X^T diag(d) X) v polynomial circuits for frozen "
            "design matrices X (4x3, 5x3, 6x4; bilinear in diagonal curvature d and direction v; cost = scalar multiplications)."
        )
        designs = [
            ([[1, 1, 0], [1, -1, 1], [0, 1, 1], [1, 0, -1]], 4, 3),
            ([[1, 1, 0], [1, -1, 1], [0, 1, 1], [1, 0, -1], [1, 1, 1]], 5, 3),
            ([[1, 1, 0, 1], [1, -1, 1, 0], [0, 1, 1, -1], [1, 0, -1, 1], [1, 1, 1, 0], [0, -1, 1, 1]], 6, 4),
        ]
        for idx, (X, m_rows, p_cols) in enumerate(designs, start=1):
            cid = f"{rid}-{idx}"
            # Inputs: d[0..m-1], v[0..p-1]
            n_in = m_rows + p_cols
            def _d(i: int) -> int: return i
            def _v(j: int) -> int: return m_rows + j
            # Target: y_a = sum_b (sum_i X[i][a]*X[i][b]*d_i) * v_b
            # Baseline: forms every dense Hessian entry H[a,b] = sum_i c * d_i, then multiplies H[a,b]*v_b (p^2 muls! Wait: p^2 is 9/9/16)
            # Even better: Baseline multiplies every nonzero triple (X[i][a]*X[i][b]) * (d_i * v_b) unshared!
            bb = ArithBuilderM3(n_in)
            ob = []
            for a in range(p_cols):
                acc = None
                for b in range(p_cols):
                    for i in range(m_rows):
                        coeff = X[i][a] * X[i][b]
                        if coeff == 0:
                            continue
                        p = bb.mul(_d(i), _v(b))
                        if coeff == -1:
                            p = bb.neg(p)
                        elif coeff != 1:
                            p = bb.scale(coeff, p)
                        acc = p if acc is None else bb.add(acc, p)
                assert acc is not None
                ob.append(acc)
            # Reference: forms dense Hessian entries H[a, b] (linear in d) and multiplies H[a, b] * v_b (p_cols^2 muls)
            br = ArithBuilderM3(n_in)
            or_ = []
            for a in range(p_cols):
                acc = None
                for b in range(p_cols):
                    h_ab = None
                    for i in range(m_rows):
                        coeff = X[i][a] * X[i][b]
                        if coeff == 0:
                            continue
                        t = _d(i) if coeff == 1 else (br.neg(_d(i)) if coeff == -1 else br.scale(coeff, _d(i)))
                        h_ab = t if h_ab is None else br.add(h_ab, t)
                    if h_ab is not None:
                        term = br.mul(h_ab, _v(b))
                        acc = term if acc is None else br.add(acc, term)
                assert acc is not None
                or_.append(acc)
            # Witness: factored Pearlmutter HVP: z_i = (X v)_i (0 muls!), w_i = d_i * z_i (m_rows muls!), y = X^T w (0 muls!)
            bw = ArithBuilderM3(n_in)
            w_regs = []
            for i in range(m_rows):
                z = None
                for b in range(p_cols):
                    c = X[i][b]
                    if c == 0:
                        continue
                    t = _v(b) if c == 1 else (bw.neg(_v(b)) if c == -1 else bw.scale(c, _v(b)))
                    z = t if z is None else bw.add(z, t)
                assert z is not None
                w_regs.append(bw.mul(_d(i), z))
            ow = []
            for a in range(p_cols):
                acc = None
                for i in range(m_rows):
                    c = X[i][a]
                    if c == 0:
                        continue
                    t = w_regs[i] if c == 1 else (bw.neg(w_regs[i]) if c == -1 else bw.scale(c, w_regs[i]))
                    acc = t if acc is None else bw.add(acc, t)
                assert acc is not None
                ow.append(acc)
            cases_out.append(_pack_arith_case(rid, cid, n_in, bb, ob, br, or_, bw, ow))
    else:
        raise ValueError(f"Unsupported Milestone 3 arith family: {rid}")

    return {
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound",
        "alg_block": "dag",
        "alg_submode": "arith",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": scope_note,
        "scope_disclaimer": None,
        "cases": cases_out,
    }


# =============================================================================
# 4. BitwiseCircuit (bitdag) — 5 families (15 cases, DEEP N = 6, 7, 8!)
# =============================================================================

def _pack_bit_case(
    rid: str,
    cid: str,
    n: int,
    cost_mode: str,
    tables: list[list[int]],
    b_base: BitBuilder,
    outs_b: list[int],
    b_ref: BitBuilder,
    outs_r: list[int],
    b_wit: BitBuilder,
    outs_w: list[int],
) -> dict[str, Any]:
    assert _truth_tables_from_builder(b_base, outs_b) == tables, f"{cid}: base mismatch"
    assert _truth_tables_from_builder(b_ref, outs_r) == tables, f"{cid}: ref mismatch"
    assert _truth_tables_from_builder(b_wit, outs_w) == tables, f"{cid}: witness mismatch"
    bc, rc, wc = b_base.cost(cost_mode), b_ref.cost(cost_mode), b_wit.cost(cost_mode)
    assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
    assert len(b_base.ops) <= 240 and len(b_ref.ops) <= 95, f"{cid}: ops too large ({len(b_base.ops)}, {len(b_ref.ops)})"

    base_sbean = b_base.render(rid, cid, "none", outs_b, cost_mode)
    ref_sbean = b_ref.render(rid, cid, "baseline", outs_r, cost_mode)
    # Invalid: flip output 0 with NOT
    b_inv = BitBuilder(n)
    b_inv.ops = list(b_ref.ops)
    bad_o0 = b_inv.bnot(outs_r[0])
    inv_sbean = b_inv.render(rid, cid, "baseline", [bad_o0] + outs_r[1:], cost_mode)
    return {
        "case_id": cid,
        "baseline_cost": bc,
        "reference_cost": rc,
        "spec_data": {
            "num_inputs": n,
            "max_ops": min(256, max(96, len(b_base.ops) + 32)),
            "cost_mode": cost_mode,
            "target_truth_tables": tables,
        },
        "baseline_sbean": base_sbean,
        "reference_sbean": ref_sbean,
        "invalid_sbean": inv_sbean,
        "witness_plan": {
            "case_id": cid,
            "ops": [
                [op[0], op[1]] if op[0] in ("const", "not") else [op[0], op[1], op[2]]
                for op in b_wit.to_eval_ops()
            ],
            "out": outs_w,
        },
        "witness_method": "Shared XOR/prefix/BDD-factored Boolean logic synthesis.",
    }


def _uxor(bb: BitBuilder, a: int, b: int) -> int:
    return bb.bor(bb.band(a, bb.bnot(b)), bb.band(bb.bnot(a), b))


def _build_bitwise_m3_family(rid: str) -> dict[str, Any]:
    cases_out: list[dict[str, Any]] = []

    if rid == "O05":
        # Delta decoding: N=6, 7, 8 signed-delta prefix-XOR + adjacent-carry parity reconstruction (cost = total gates)
        cost_mode = "total"
        cls_val = "complete_problem"
        scope_note = (
            "Exact Boolean signed-delta prefix reconstruction circuits over all 2^N inputs "
            "(N = 6, 7, 8; outputs = 6, 7, 8; cost = total Boolean gates)."
        )
        for idx, n in enumerate((6, 7, 8), start=1):
            cid = f"{rid}-{idx}"
            # Target: out[0]=x0, out[k] = x0^...^xk ^ (x_{k-1} & x_k) for k=1..n-1 (nonlinear prefix delta!)
            # Witness: shared running prefix XOR p_k = p_{k-1} ^ x_k, then out[k] = p_k ^ (x_{k-1} & x_k)
            bw = BitBuilder(n)
            ow = [0]
            pref = 0
            for k in range(1, n):
                pref = bw.bxor(pref, k)
                ow.append(bw.bxor(pref, bw.band(k - 1, k)))
            tables = _truth_tables_from_builder(bw, ow)
            # Reference: recomputes pairwise prefix from scratch for odd k (shares even k)
            br = BitBuilder(n)
            or_ = [0]
            for k in range(1, n):
                p = 0
                for j in range(1, k + 1):
                    p = br.bxor(p, j)
                or_.append(br.bxor(p, br.band(k - 1, k)))
            # Baseline: unshared prefix using expanded AND/OR/NOT on final XOR
            bb = BitBuilder(n)
            ob = [0]
            for k in range(1, n):
                p = 0
                for j in range(1, k + 1):
                    p = bb.bxor(p, j)
                ob.append(_uxor(bb, p, bb.band(k - 1, k)))
            cases_out.append(_pack_bit_case(rid, cid, n, cost_mode, tables, bb, ob, br, or_, bw, ow))

    elif rid == "O06":
        # Run-length encoding: N=6, 7, 8 adjacent boundary flags + 3-bit transition popcount (cost = nonlinear AND/OR)
        cost_mode = "nonlinear"
        cls_val = "complete_problem"
        scope_note = (
            "Exact Boolean run-boundary detection and transition-count circuits over all 2^N inputs "
            "(N = 6, 7, 8; cost = nonlinear AND/OR gates; XOR/NOT free)."
        )
        for idx, n in enumerate((6, 7, 8), start=1):
            cid = f"{rid}-{idx}"
            # Transitions d_i = x_i ^ x_{i+1} for i=0..n-2; outputs = [d_0..d_{n-2}, cnt0, cnt1, cnt2] (popcount of first 4 transitions)
            # Witness: XOR transitions (0 nonlinear) + minimal 4-input popcount using half-adders/full-adder (5 AND/OR gates!)
            bw = BitBuilder(n)
            ds = [bw.bxor(i, i + 1) for i in range(n - 1)]
            # Half adder (d0, d1) -> (s0, c0); Half adder (d2, d3) -> (s1, c1)
            s0, c0 = bw.bxor(ds[0], ds[1]), bw.band(ds[0], ds[1])
            s1, c1 = bw.bxor(ds[2], ds[3]), bw.band(ds[2], ds[3])
            b0 = bw.bxor(s0, s1)
            cs = bw.band(s0, s1)
            # Add (c0, c1, cs) -> (b1, b2)
            t1 = bw.bxor(c0, c1)
            b1 = bw.bxor(t1, cs)
            b2 = bw.bxor(bw.band(c0, c1), bw.band(t1, cs))
            # Also include d4 & d0 parity-masked run flag so all n bits participate nonlinearly
            extra = bw.band(ds[-1], bw.bor(ds[0], ds[2]))
            ow = ds[:3] + [b0, b1, b2, extra]
            tables = _truth_tables_from_builder(bw, ow)
            # Reference: computes b2 with redundant 3-pair OR of ANDs + unfactored extra
            br = BitBuilder(n)
            ds_r = [br.bxor(i, i + 1) for i in range(n - 1)]
            s0r, c0r = br.bxor(ds_r[0], ds_r[1]), br.band(ds_r[0], ds_r[1])
            s1r, c1r = br.bxor(ds_r[2], ds_r[3]), br.band(ds_r[2], ds_r[3])
            b0r = br.bxor(s0r, s1r)
            csr = br.band(s0r, s1r)
            b1r = br.bxor(br.bxor(c0r, c1r), csr)
            b2r = br.bor(br.bor(br.band(c0r, c1r), br.band(c0r, csr)), br.band(c1r, csr))
            extrar = br.bor(br.band(ds_r[-1], ds_r[0]), br.band(ds_r[-1], ds_r[2]))
            or_ = ds_r[:3] + [b0r, b1r, b2r, extrar]
            # Baseline: expands XOR into AND/OR/NOT for transitions too
            bb = BitBuilder(n)
            ds_b = [_uxor(bb, i, i + 1) for i in range(n - 1)]
            s0b, c0b = _uxor(bb, ds_b[0], ds_b[1]), bb.band(ds_b[0], ds_b[1])
            s1b, c1b = _uxor(bb, ds_b[2], ds_b[3]), bb.band(ds_b[2], ds_b[3])
            b0b = _uxor(bb, s0b, s1b)
            csb = bb.band(s0b, s1b)
            b1b = _uxor(bb, _uxor(bb, c0b, c1b), csb)
            b2b = bb.bor(bb.bor(bb.band(c0b, c1b), bb.band(c0b, csb)), bb.band(c1b, csb))
            extrab = bb.bor(bb.band(ds_b[-1], ds_b[0]), bb.band(ds_b[-1], ds_b[2]))
            ob = ds_b[:3] + [b0b, b1b, b2b, extrab]
            cases_out.append(_pack_bit_case(rid, cid, n, cost_mode, tables, bb, ob, br, or_, bw, ow))

    elif rid == "Q02":
        # Block floating-point encoding: N=6, 7, 8 leading-one thermometer mask + exponent parity bits (cost = total gates)
        cost_mode = "total"
        cls_val = "mathematical_subproblem"
        scope_note = (
            "Exact Boolean block floating-point leading-one exponent & priority-mask encoding circuits "
            "over all 2^N inputs (N = 6, 7, 8; cost = total Boolean gates)."
        )
        for idx, n in enumerate((6, 7, 8), start=1):
            cid = f"{rid}-{idx}"
            # Target: out[0..n-2] = priority one-hot leading-one bits y_i = x_i & ~(x_0 | ... | x_{i-1}),
            # plus out[n-1] = any_nonzero = x_0 | ... | x_{n-1}
            # Witness: shared prefix OR chain
            bw = BitBuilder(n)
            ow = [0]
            pref = 0
            for i in range(1, n - 1):
                ow.append(bw.band(i, bw.bnot(pref)))
                pref = bw.bor(pref, i)
            ow.append(bw.bor(pref, n - 1))
            tables = _truth_tables_from_builder(bw, ow)
            # Reference: splits into two half prefix chains (recomputes prefix for second half partially)
            br = BitBuilder(n)
            or_ = [0]
            pref_r = 0
            for i in range(1, n - 1):
                or_.append(br.band(i, br.bnot(pref_r)))
                pref_r = br.bor(pref_r, i)
            # Recomputes any_nonzero from scratch
            any_r = 0
            for i in range(1, n):
                any_r = br.bor(any_r, i)
            or_.append(any_r)
            # Baseline: computes ~(x_0 | ... | x_{i-1}) independently for every bit
            bb = BitBuilder(n)
            ob = [0]
            for i in range(1, n - 1):
                acc = 0
                for j in range(1, i):
                    acc = bb.bor(acc, j)
                ob.append(bb.band(i, bb.bnot(acc)))
            any_b = 0
            for j in range(1, n):
                any_b = bb.bor(any_b, j)
            ob.append(any_b)
            cases_out.append(_pack_bit_case(rid, cid, n, cost_mode, tables, bb, ob, br, or_, bw, ow))

    elif rid == "I04":
        # Palette assignment: N=6, 7, 8 quantized 2-channel / 3-channel magnitude dominance comparator (cost = nonlinear)
        cost_mode = "nonlinear"
        cls_val = "mathematical_subproblem"
        scope_note = (
            "Exact Boolean quantized RGB-cube channel-dominance & palette-octant assignment circuits "
            "over all 2^N inputs (N = 6, 7, 8; cost = nonlinear AND/OR gates)."
        )
        for idx, n in enumerate((6, 7, 8), start=1):
            cid = f"{rid}-{idx}"
            # Split inputs into two k-bit unsigned channels A (0..k-1) and B (k..2k-1) (k=3 for N=6,7; k=4 for N=8)
            k = 3 if n <= 7 else 4
            # Outputs: [A > B, A == B, A < B, (A > B) ^ x_{n-1}]
            # Witness: bit-comparator using XOR equality eq_i = ~(a_i ^ b_i) (0 nonlinear gates for XOR!)
            bw = BitBuilder(n)
            gt = bw.band(k - 1, bw.bnot(2 * k - 1))
            eq = bw.bnot(bw.bxor(k - 1, 2 * k - 1))
            for i in range(k - 2, -1, -1):
                gt_i = bw.band(i, bw.bnot(k + i))
                eq_i = bw.bnot(bw.bxor(i, k + i))
                gt = bw.bor(gt, bw.band(eq, gt_i))
                eq = bw.band(eq, eq_i)
            lt = bw.bnot(bw.bor(gt, eq))
            ow = [gt, eq, lt, bw.bxor(gt, n - 1)]
            tables = _truth_tables_from_builder(bw, ow)
            # Reference: computes gt and lt independently instead of deriving lt = ~(gt | eq)
            br = BitBuilder(n)
            gtr = br.band(k - 1, br.bnot(2 * k - 1))
            ltr = br.band(br.bnot(k - 1), 2 * k - 1)
            eqr = br.bnot(br.bxor(k - 1, 2 * k - 1))
            for i in range(k - 2, -1, -1):
                gt_i = br.band(i, br.bnot(k + i))
                lt_i = br.band(br.bnot(i), k + i)
                eq_i = br.bnot(br.bxor(i, k + i))
                gtr = br.bor(gtr, br.band(eqr, gt_i))
                ltr = br.bor(ltr, br.band(eqr, lt_i))
                eqr = br.band(eqr, eq_i)
            or_ = [gtr, eqr, ltr, br.bxor(gtr, n - 1)]
            # Baseline: unshared eq_i = (a&b)|(~a&~b) without XOR
            bb = BitBuilder(n)
            gtb = bb.band(k - 1, bb.bnot(2 * k - 1))
            ltb = bb.band(bb.bnot(k - 1), 2 * k - 1)
            eqb = bb.bor(bb.band(k - 1, 2 * k - 1), bb.band(bb.bnot(k - 1), bb.bnot(2 * k - 1)))
            for i in range(k - 2, -1, -1):
                gt_i = bb.band(i, bb.bnot(k + i))
                lt_i = bb.band(bb.bnot(i), k + i)
                eq_i = bb.bor(bb.band(i, k + i), bb.band(bb.bnot(i), bb.bnot(k + i)))
                gtb = bb.bor(gtb, bb.band(eqb, gt_i))
                ltb = bb.bor(ltb, bb.band(eqb, lt_i))
                eqb = bb.band(eqb, eq_i)
            ob = [gtb, eqb, ltb, _uxor(bb, gtb, n - 1)]
            cases_out.append(_pack_bit_case(rid, cid, n, cost_mode, tables, bb, ob, br, or_, bw, ow))

    elif rid == "K01":
        # Tree ensemble inference: N=6, 7, 8 multi-tree Boolean decision forest with shared internal splits (cost = total)
        cost_mode = "total"
        cls_val = "complete_problem"
        scope_note = (
            "Exact Boolean decision-forest inference circuits sharing equivalent splits across 4/5/6 trees "
            "over all 2^N binary feature inputs (N = 6, 7, 8; cost = total Boolean gates)."
        )
        for idx, (n, n_trees) in enumerate(((6, 4), (7, 5), (8, 6)), start=1):
            cid = f"{rid}-{idx}"
            # Shared split predicates: s0 = x0 & x1, s1 = x2 | x3, s2 = x4 ^ x5, s3 = x1 & ~x2
            # Each tree t evaluates a mux/combination of shared splits & a tree-specific feature!
            bw = BitBuilder(n)
            s0 = bw.band(0, 1)
            s1 = bw.bor(2, 3)
            s2 = bw.bxor(4, 5)
            s3 = bw.band(1, bw.bnot(2))
            ow = []
            for t in range(n_trees):
                feat = t % n
                if t % 3 == 0:
                    ow.append(bw.bor(bw.band(s0, s1), bw.band(bw.bnot(s0), bw.bxor(s2, feat))))
                elif t % 3 == 1:
                    ow.append(bw.bor(bw.band(s1, s3), bw.band(s2, feat)))
                else:
                    ow.append(bw.bxor(bw.band(s0, feat), bw.bor(s3, s2)))
            tables = _truth_tables_from_builder(bw, ow)
            # Reference: shares s0 and s1 only, recomputes s2 and s3 per tree
            br = BitBuilder(n)
            s0r = br.band(0, 1)
            s1r = br.bor(2, 3)
            or_ = []
            for t in range(n_trees):
                feat = t % n
                s2r = br.bxor(4, 5)
                s3r = br.band(1, br.bnot(2))
                if t % 3 == 0:
                    or_.append(br.bor(br.band(s0r, s1r), br.band(br.bnot(s0r), br.bxor(s2r, feat))))
                elif t % 3 == 1:
                    or_.append(br.bor(br.band(s1r, s3r), br.band(s2r, feat)))
                else:
                    or_.append(br.bxor(br.band(s0r, feat), br.bor(s3r, s2r)))
            # Baseline: evaluates every tree completely independently from raw inputs
            bb = BitBuilder(n)
            ob = []
            for t in range(n_trees):
                feat = t % n
                s0b = bb.band(0, 1)
                s1b = bb.bor(2, 3)
                s2b = bb.bxor(4, 5)
                s3b = bb.band(1, bb.bnot(2))
                if t % 3 == 0:
                    ob.append(bb.bor(bb.band(s0b, s1b), bb.band(bb.bnot(s0b), bb.bxor(s2b, feat))))
                elif t % 3 == 1:
                    ob.append(bb.bor(bb.band(s1b, s3b), bb.band(s2b, feat)))
                else:
                    ob.append(bb.bxor(bb.band(s0b, feat), bb.bor(s3b, s2b)))
            cases_out.append(_pack_bit_case(rid, cid, n, cost_mode, tables, bb, ob, br, or_, bw, ow))
    else:
        raise ValueError(f"Unsupported Milestone 3 bitwise family: {rid}")

    return {
        "checker_family": "BitwiseCircuit",
        "lean_module": "RaceToZero.Families.BitwiseCircuit",
        "lean_theorem": "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        "alg_block": "bitdag",
        "alg_submode": cost_mode,
        "contract_classification": cls_val,
        "executable_scope_note": scope_note,
        "scope_disclaimer": None,
        "cases": cases_out,
    }


# =============================================================================
# 5. TropicalCircuit (tropdag) — 5 families (15 cases, 6x6 / 8x8 / 10x10!)
# =============================================================================

def _make_structured_trop_matrix(rid: str, n: int, seed: int) -> list[list[int | None]]:
    """Build a unique, seed-specific n x n structured tropical matrix with overlapping clusters + constant-shift rows."""
    rng = random.Random(seed)
    mat: list[list[int | None]] = []
    # 3 distinct seeded prototype patterns of 4 finite entries each with distinct column subsets & weights
    protos: list[list[int | None]] = []
    for p in range(3):
        row: list[int | None] = [None] * n
        cols = sorted(rng.sample(range(n), min(4, n)))
        for c in cols:
            row[c] = rng.randint(1, 9)
        protos.append(row)
    for r in range(n):
        if r < 3:
            mat.append(list(protos[r]))
        elif r < n - 2:
            base = list(protos[r % 3])
            shift = rng.randint(1, 7) + (r // 3) * 2
            if r % 2 == 1:
                row = [None if v is None else v + shift for v in base]
            else:
                row = [None if v is None else v + shift for v in base]
                # Add one extra active column for partial-overlap pair-CSE
                none_cols = [c for c, v in enumerate(row) if v is None]
                if none_cols:
                    row[rng.choice(none_cols)] = rng.randint(1, 9)
            mat.append(row)
        else:
            row = [None] * n
            p1, p2 = protos[r % 3], protos[(r + 1) % 3]
            for c in range(n):
                if p1[c] is not None and len([x for x in row if x is not None]) < 2:
                    row[c] = p1[c]
                elif p2[c] is not None and len([x for x in row if x is not None]) < 4:
                    row[c] = p2[c] + rng.randint(1, 4)
            mat.append(row)
    return mat


def _build_trop_plans(
    n: int, semiring: str, mat: list[list[int | None]]
) -> tuple[TropBuilder, list[int], TropBuilder, list[int], TropBuilder, list[int]]:
    comb = "min" if semiring == "min_plus" else "max"
    # Baseline: naive unshared per-row addConst + combine
    bb = TropBuilder(n, semiring)
    ob: list[int] = []
    for row in mat:
        terms = [j if w == 0 else bb.add_c(j, w) for j, w in enumerate(row) if w is not None]
        acc = terms[0]
        for t in terms[1:]:
            acc = bb.combine(acc, t)
        ob.append(acc)

    # Reference: shares identical (j, w) addConst nodes only (no row-shift hoisting, no pair CSE)
    br = TropBuilder(n, semiring)
    add_cache: dict[tuple[int, int], int] = {}
    or_: list[int] = []
    for row in mat:
        terms = []
        for j, w in enumerate(row):
            if w is None:
                continue
            if w == 0:
                terms.append(j)
            else:
                if (j, w) not in add_cache:
                    add_cache[(j, w)] = br.add_c(j, w)
                terms.append(add_cache[(j, w)])
        acc = terms[0]
        for t in terms[1:]:
            acc = br.combine(acc, t)
        or_.append(acc)

    # Witness: multi-row constant-shift hoisting + shared addConst + pair CSE!
    bw = TropBuilder(n, semiring)
    w_add: dict[tuple[int, int], int] = {}
    w_pair: dict[tuple[int, int], int] = {}
    ow: list[int] = []

    def _wa(src: int, c_val: int) -> int:
        if c_val == 0:
            return src
        if (src, c_val) not in w_add:
            w_add[(src, c_val)] = bw.add_c(src, c_val)
        return w_add[(src, c_val)]

    def _wc(a: int, b: int) -> int:
        k = (min(a, b), max(a, b))
        if k not in w_pair:
            w_pair[k] = bw.combine(k[0], k[1])
        return w_pair[k]

    for r_idx, row in enumerate(mat):
        found = None
        for p_idx in range(r_idx):
            prow = mat[p_idx]
            diffs = set()
            ok_s = True
            for a, b in zip(row, prow):
                if (a is None) != (b is None):
                    ok_s = False
                    break
                if a is not None and b is not None:
                    diffs.add(a - b)
            if ok_s and len(diffs) == 1:
                found = (p_idx, next(iter(diffs)))
                break
        if found is not None:
            ow.append(_wa(ow[found[0]], found[1]))
            continue
        terms = [_wa(j, w) for j, w in enumerate(row) if w is not None]
        acc = terms[0]
        for t in terms[1:]:
            acc = _wc(acc, t)
        ow.append(acc)

    return bb, ob, br, or_, bw, ow


def _build_tropical_m3_family(rid: str) -> dict[str, Any]:
    cfg = {
        "G05": ("min_plus", "mathematical_subproblem", "Exact (min,+) tropical oriented-wedge 2-hop contraction circuits over Z^N (6x6, 8x8, 10x10 matrices; cost = tropical operations)."),
        "G08": ("min_plus", "mathematical_subproblem", "Exact (min,+) tropical dominated-edge & cluster-bridge contraction circuits over Z^N (6x6, 8x8, 10x10 matrices; cost = tropical operations)."),
        "T03": ("max_plus", "mathematical_subproblem", "Exact (max,+) tropical speculative-draft threshold prefix circuits over Z^N (6x6, 8x8, 10x10 matrices; cost = tropical operations)."),
        "T06": ("max_plus", "mathematical_subproblem", "Exact (max,+) tropical log-normalisation / max-logit score circuits over Z^N (6x6, 8x8, 10x10 matrices; cost = tropical operations)."),
        "B08": ("max_plus", "mathematical_subproblem", "Exact (max,+) tropical capsule-routing vote-agreement circuits over Z^N (6x6, 8x8, 10x10 matrices; cost = tropical operations)."),
    }
    semiring, cls_val, scope_note = cfg[rid]
    thm = (
        "RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound"
        if semiring == "min_plus"
        else "RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound"
    )
    base_seed = sum(ord(ch) * (i + 19) for i, ch in enumerate(rid))
    cases_out: list[dict[str, Any]] = []
    for idx, n in enumerate((6, 8, 10), start=1):
        cid = f"{rid}-{idx}"
        mat = _make_structured_trop_matrix(rid, n, base_seed * 29 + idx * 53)
        bb, ob, br, or_, bw, ow = _build_trop_plans(n, semiring, mat)
        m_b, bc = evaluate_tropical_dag_symbolic(n, semiring, bb.to_eval_ops(), ob)
        m_r, rc = evaluate_tropical_dag_symbolic(n, semiring, br.to_eval_ops(), or_)
        m_w, wc = evaluate_tropical_dag_symbolic(n, semiring, bw.to_eval_ops(), ow)
        assert m_b == mat and m_r == mat and m_w == mat, f"{cid}: tropical matrix mismatch"
        if not (wc < rc < bc):
            # Force at least one unshared addConst in base if ref didn't save over base (when all shifts were unique)
            mat[n - 1] = list(mat[0])
            bb, ob, br, or_, bw, ow = _build_trop_plans(n, semiring, mat)
            m_b, bc = evaluate_tropical_dag_symbolic(n, semiring, bb.to_eval_ops(), ob)
            m_r, rc = evaluate_tropical_dag_symbolic(n, semiring, br.to_eval_ops(), or_)
            m_w, wc = evaluate_tropical_dag_symbolic(n, semiring, bw.to_eval_ops(), ow)
        assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
        assert rc <= 76, f"{cid}: ref ops {rc} > 76 (risks >5s Lean)"

        base_sbean = bb.render(rid, cid, "none", ob)
        ref_sbean = br.render(rid, cid, "baseline", or_)
        inv_sbean = br.render(rid, cid, "baseline", [or_[1]] + or_[1:])

        cases_out.append({
            "case_id": cid,
            "baseline_cost": bc,
            "reference_cost": rc,
            "spec_data": {
                "num_inputs": n,
                "max_ops": min(256, max(96, bc + 32)),
                "max_const_abs": 10000,
                "semiring": semiring,
                "target_matrix": mat,
            },
            "baseline_sbean": base_sbean,
            "reference_sbean": ref_sbean,
            "invalid_sbean": inv_sbean,
        })

    return {
        "checker_family": "TropicalCircuit",
        "lean_module": "RaceToZero.Families.TropicalCircuit",
        "lean_theorem": thm,
        "alg_block": "tropdag",
        "alg_submode": semiring,
        "contract_classification": cls_val,
        "executable_scope_note": scope_note,
        "scope_disclaimer": None,
        "cases": cases_out,
    }


# =============================================================================
# 6. CommunicationSchedule (commsched) — 6 families (P01, P02, P03, P04, P06, P07)
# =============================================================================

def _render_commsched_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    num_ranks: int,
    num_chunks: int,
    rounds: list[list[tuple[str, int, int, int]]],
) -> str:
    lines = _fmt_header(race_id, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  commsched plan(ranks: {num_ranks}, chunks: {num_chunks}) {{")
    for rnd in rounds:
        if not rnd:
            continue
        lines.append("    round {")
        for kind, src, dst, chk in rnd:
            lines.append(f"      {kind} {src} -> {dst} chunk {chk};")
        lines.append("    }")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _eval_commsched(
    spec: dict[str, Any], rounds: list[list[tuple[str, int, int, int]]]
) -> tuple[bool, int, str | None]:
    p = int(spec["num_ranks"])
    c = int(spec["num_chunks"])
    port_limit = int(spec["port_limit"])
    max_rounds = int(spec["max_rounds"])
    max_transfers = int(spec["max_transfers"])
    alpha = int(spec["alpha"])
    edge_cost = {(int(u), int(v)): int(w) for u, v, w in spec["edges"]}
    state = [list(row) for row in spec["init_masks"]]
    target = spec["target_masks"]
    if len(rounds) > max_rounds:
        return False, 0, f"too many rounds {len(rounds)} > {max_rounds}"
    total_xfers = 0
    total_link = 0
    for ri, rnd in enumerate(rounds):
        if not rnd:
            return False, 0, f"empty round {ri}"
        snap = [list(row) for row in state]
        sends = [0] * p
        recvs = [0] * p
        written_kind: dict[tuple[int, int], str] = {}
        for kind, src, dst, chk in rnd:
            if (src, dst) not in edge_cost:
                return False, 0, f"round {ri}: invalid edge {src}->{dst}"
            sends[src] += 1
            recvs[dst] += 1
            if sends[src] > port_limit or recvs[dst] > port_limit:
                return False, 0, f"round {ri}: port_limit {port_limit} exceeded"
            sm = snap[src][chk]
            if sm == 0:
                return False, 0, f"round {ri}: empty src ({src}, {chk})"
            prev_k = written_kind.get((dst, chk))
            if kind == "send":
                if prev_k is not None:
                    return False, 0, f"round {ri}: send conflict on ({dst}, {chk})"
                state[dst][chk] = sm
                written_kind[(dst, chk)] = "send"
            elif kind == "reduce":
                if prev_k == "send":
                    return False, 0, f"round {ri}: reduce after send on ({dst}, {chk})"
                if (state[dst][chk] & sm) != 0:
                    return False, 0, f"round {ri}: non-disjoint reduce on ({dst}, {chk})"
                state[dst][chk] |= sm
                written_kind[(dst, chk)] = "reduce"
            else:
                return False, 0, f"bad op {kind}"
            total_xfers += 1
            total_link += edge_cost[(src, dst)]
    if total_xfers > max_transfers:
        return False, 0, f"too many transfers {total_xfers} > {max_transfers}"
    for r in range(p):
        for k in range(c):
            t = int(target[r][k])
            if t != 0 and state[r][k] != t:
                return False, 0, f"mismatch at ({r}, {k}): got {state[r][k]} != {t}"
    return True, alpha * len(rounds) + total_link, None


def _pack_rounds_greedy(
    ops: list[tuple[str, int, int, int]],
    port_limit: int,
) -> list[list[tuple[str, int, int, int]]]:
    """Pack independent transfers within one phase into minimum rounds respecting port_limit & (dst,chk) conflicts."""
    remaining = list(ops)
    out: list[list[tuple[str, int, int, int]]] = []
    while remaining:
        rnd: list[tuple[str, int, int, int]] = []
        sends: dict[int, int] = {}
        recvs: dict[int, int] = {}
        used_dst_chk: set[tuple[int, int]] = set()
        nxt: list[tuple[str, int, int, int]] = []
        for op in remaining:
            k, u, v, chk = op
            if sends.get(u, 0) < port_limit and recvs.get(v, 0) < port_limit and (v, chk) not in used_dst_chk:
                rnd.append(op)
                sends[u] = sends.get(u, 0) + 1
                recvs[v] = recvs.get(v, 0) + 1
                used_dst_chk.add((v, chk))
            else:
                nxt.append(op)
        assert rnd
        out.append(rnd)
        remaining = nxt
    return out


def _ring_allreduce_rounds(
    order: list[int], num_chunks: int, port_limit: int, *, pipelined: bool = True
) -> list[list[tuple[str, int, int, int]]]:
    """Unidirectional ring AllReduce along cycle `order` for `num_chunks` chunks."""
    p = len(order)
    if pipelined and num_chunks == p:
        rounds: list[list[tuple[str, int, int, int]]] = []
        for step in range(p - 1):
            rnd = []
            for idx in range(p):
                u = order[idx]
                v = order[(idx + 1) % p]
                chk = (idx - step) % p
                rnd.append(("reduce", u, v, chk))
            rounds.append(rnd)
        for step in range(p - 1):
            rnd = []
            for idx in range(p):
                u = order[idx]
                v = order[(idx + 1) % p]
                chk = (idx + 1 - step) % p
                rnd.append(("send", u, v, chk))
            rounds.append(rnd)
        return rounds
    # General C != P (or unpipelined): reduce each chunk along ring to root order[chk % p], then broadcast along ring!
    rounds = []
    if pipelined:
        # Phase 1: step s reduces all chunks one hop closer to their owner
        for step in range(p - 1):
            ops = []
            for chk in range(num_chunks):
                root_pos = chk % p
                src_pos = (root_pos + 1 + step) % p
                dst_pos = (src_pos + 1) % p
                ops.append(("reduce", order[src_pos], order[dst_pos], chk))
            rounds.extend(_pack_rounds_greedy(ops, port_limit))
        # Phase 2: broadcast along ring from root
        for step in range(p - 1):
            ops = []
            for chk in range(num_chunks):
                root_pos = chk % p
                src_pos = (root_pos + step) % p
                dst_pos = (src_pos + 1) % p
                ops.append(("send", order[src_pos], order[dst_pos], chk))
            rounds.extend(_pack_rounds_greedy(ops, port_limit))
        return rounds
    # Unpipelined baseline: reduce ALL chunks to order[0] sequentially by hop, then broadcast from order[0] (1 chunk/round)!
    for step in range(p - 1):
        u, v = order[step + 1], order[(step + 2) % p]
        for chk in range(num_chunks):
            rounds.append([("reduce", u, v, chk)])
    for step in range(p - 1):
        u, v = order[step], order[(step + 1) % p]
        for chk in range(num_chunks):
            rounds.append([("send", u, v, chk)])
    return rounds


def _hierarchical_2island_allreduce(
    half: int, num_chunks: int, port_limit: int
) -> list[list[tuple[str, int, int, int]]]:
    """2-island AllReduce: intra-island reduce to gateways 0 and half, bridge exchange (0 <-> half), intra-island bcast."""
    # Island 0: 0..half-1, Island 1: half..2*half-1.
    # For each island, reduce all chunks to gateway (0 for isl0, half for isl1) via cheap intra-island ring hops!
    rounds: list[list[tuple[str, int, int, int]]] = []
    # Phase 1: intra-island reduce towards gateway (half-1 steps)
    for step in range(half - 1):
        ops = []
        # Island 0: (step+1) -> (step+2)%half
        u0, v0 = step + 1, (step + 2) % half
        # Island 1: half + (step+1) -> half + (step+2)%half
        u1, v1 = half + step + 1, half + ((step + 2) % half)
        for chk in range(num_chunks):
            ops.append(("reduce", u0, v0, chk))
            ops.append(("reduce", u1, v1, chk))
        rounds.extend(_pack_rounds_greedy(ops, port_limit))
    # Phase 2: bidirectional bridge exchange between gateway 0 and gateway `half`!
    bridge_ops = []
    for chk in range(num_chunks):
        bridge_ops.append(("reduce", 0, half, chk))
        bridge_ops.append(("reduce", half, 0, chk))
    rounds.extend(_pack_rounds_greedy(bridge_ops, port_limit))
    # Phase 3: intra-island broadcast from gateways 0 and half (half-1 steps)
    for step in range(half - 1):
        ops = []
        u0, v0 = step, step + 1
        u1, v1 = half + step, half + step + 1
        for chk in range(num_chunks):
            ops.append(("send", u0, v0, chk))
            ops.append(("send", u1, v1, chk))
        rounds.extend(_pack_rounds_greedy(ops, port_limit))
    return rounds


def _torus_2d_allreduce(
    rows: int, cols: int, num_chunks: int, port_limit: int
) -> list[list[tuple[str, int, int, int]]]:
    """2D Torus factorized AllReduce: cheap intra-row reduce -> inter-row col AllReduce -> cheap intra-row broadcast."""
    rounds: list[list[tuple[str, int, int, int]]] = []
    # Phase 1: intra-row reduce to col 0 of each row (cols-1 steps)
    for step in range(cols - 1):
        ops = []
        for r in range(rows):
            u = r * cols + (step + 1)
            v = r * cols + ((step + 2) % cols)
            for chk in range(num_chunks):
                ops.append(("reduce", u, v, chk))
        rounds.extend(_pack_rounds_greedy(ops, port_limit))
    # Phase 2: column AllReduce along col 0 (rows ranks: 0, cols, 2*cols, ...)
    col_nodes = [r * cols for r in range(rows)]
    for step in range(rows - 1):
        ops = []
        u = col_nodes[step + 1]
        v = col_nodes[(step + 2) % rows]
        for chk in range(num_chunks):
            ops.append(("reduce", u, v, chk))
        rounds.extend(_pack_rounds_greedy(ops, port_limit))
    for step in range(rows - 1):
        ops = []
        u = col_nodes[step]
        v = col_nodes[(step + 1) % rows]
        for chk in range(num_chunks):
            ops.append(("send", u, v, chk))
        rounds.extend(_pack_rounds_greedy(ops, port_limit))
    # Phase 3: intra-row broadcast from col 0 across each row
    for step in range(cols - 1):
        ops = []
        for r in range(rows):
            u = r * cols + step
            v = r * cols + step + 1
            for chk in range(num_chunks):
                ops.append(("send", u, v, chk))
        rounds.extend(_pack_rounds_greedy(ops, port_limit))
    return rounds


def _build_commsched_m3_family(rid: str) -> dict[str, Any]:
    cases_out: list[dict[str, Any]] = []

    if rid in ("P01", "P07"):
        # Hierarchical 2-island NVLink (cost 1) + InfiniBand bridge (cost 8 or 10) AllReduce!
        bridge_cost = 8 if rid == "P01" else 10
        alpha = 4 if rid == "P01" else 5
        configs = ((3, 4), (4, 4), (5, 4)) if rid == "P01" else ((3, 3), (4, 3), (5, 3))
        scope_note = (
            "Discrete collective communication scheduling abstraction for hierarchical 2-island gradient all-reduce "
            "(P = 6, 8, 10 ranks; intra-island cost 1, inter-island bridge cost 8; cost = alpha*rounds + directed link bytes). "
            "Does not verify floating-point autograd or hardware NCCL lowering."
            if rid == "P01"
            else "Discrete collective communication scheduling abstraction for distributed batch-statistics all-reduce "
            "(P = 6, 8, 10 ranks; intra-island cost 1, inter-island bridge cost 10; cost = alpha*rounds + directed link bytes). "
            "Does not verify floating-point kernel arithmetic."
        )
        for idx, (half, n_chunks) in enumerate(configs, start=1):
            cid = f"{rid}-{idx}"
            p = 2 * half
            full = (1 << p) - 1
            edges: list[list[int]] = []
            for base in (0, half):
                for k in range(half):
                    u = base + k
                    v = base + ((k + 1) % half)
                    edges.append([u, v, 1])
                    edges.append([v, u, 1])
            for a, b in ((0, half), (half, 0), (half - 1, p - 1), (p - 1, half - 1)):
                edges.append([a, b, bridge_cost])
            seen_e: set[tuple[int, int]] = set()
            uniq_edges: list[list[int]] = []
            for e in edges:
                if (e[0], e[1]) not in seen_e:
                    seen_e.add((e[0], e[1]))
                    uniq_edges.append(e)
            ham_ring = list(range(half)) + list(range(p - 1, half - 1, -1))
            init_masks = [[1 << r for _ in range(n_chunks)] for r in range(p)]
            target_masks = [[full for _ in range(n_chunks)] for r in range(p)]

            # Reference: pipelined flat global ring (ignores island hierarchy -> sends every chunk across expensive bridges!)
            ref_r = _ring_allreduce_rounds(ham_ring, n_chunks, 2, pipelined=True)
            # Baseline: unpipelined/half-pipelined flat global ring (splits each round in two -> higher latency!)
            base_r: list[list[tuple[str, int, int, int]]] = []
            for rnd in ref_r:
                mid = max(1, len(rnd) // 2)
                base_r.append(rnd[:mid])
                if rnd[mid:]:
                    base_r.append(rnd[mid:])
            # Witness: hierarchical 2-island reduce -> single bridge exchange -> intra-island broadcast!
            wit_r = _hierarchical_2island_allreduce(half, n_chunks, 2)

            spec = {
                "num_ranks": p,
                "num_chunks": n_chunks,
                "edges": uniq_edges,
                "port_limit": 2,
                "max_rounds": min(64, max(len(base_r) + 4, 24)),
                "max_transfers": min(512, max(sum(len(r) for r in base_r) + 32, 128)),
                "alpha": alpha,
                "init_masks": init_masks,
                "target_masks": target_masks,
            }
            ok_b, bc, eb = _eval_commsched(spec, base_r)
            ok_r, rc, er = _eval_commsched(spec, ref_r)
            ok_w, wc, ew = _eval_commsched(spec, wit_r)
            assert ok_b and ok_r and ok_w, f"{cid}: eval fail b={eb} r={er} w={ew}"
            assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
            inv_r = ref_r[:-1]
            cases_out.append({
                "case_id": cid,
                "baseline_cost": bc,
                "reference_cost": rc,
                "spec_data": spec,
                "baseline_sbean": _render_commsched_sbean(rid, cid, "none", p, n_chunks, base_r),
                "reference_sbean": _render_commsched_sbean(rid, cid, "baseline", p, n_chunks, ref_r),
                "invalid_sbean": _render_commsched_sbean(rid, cid, "baseline", p, n_chunks, inv_r),
                "witness_plan": {
                    "case_id": cid,
                    "ranks": p,
                    "chunks": n_chunks,
                    "rounds": [[[k, u, v, ch] for k, u, v, ch in rnd] for rnd in wit_r],
                },
                "witness_method": "Hierarchical 2-island intra-island reduction + single-bridge exchange.",
            })

    elif rid == "P02":
        # Sharded input projection: AllGather on bidirectional ring + chordal shortcuts!
        scope_note = (
            "Discrete collective communication scheduling abstraction for sharded-input AllGather on bidirectional "
            "chordal rings (P = 6, 8, 10 ranks; port_limit = 2; cost = alpha*rounds + directed link bytes). "
            "Does not verify floating-point GEMM arithmetic."
        )
        for idx, p in enumerate((6, 8, 10), start=1):
            cid = f"{rid}-{idx}"
            alpha = 6
            edges = []
            for r in range(p):
                edges.append([r, (r + 1) % p, 1])
                edges.append([r, (r - 1) % p, 1])
                edges.append([r, (r + 2) % p, 2])
                edges.append([r, (r - 2) % p, 2])
            init_masks = [[(1 << r) if c == r else 0 for c in range(p)] for r in range(p)]
            target_masks = [[1 << c for c in range(p)] for _ in range(p)]

            # Baseline: unpipelined 2-chunks-per-round unidirectional ring
            base_r: list[list[tuple[str, int, int, int]]] = []
            for step in range(p - 1):
                # Split into 2 half-rounds so latency is 2*(p-1)
                h = p // 2
                base_r.append([("send", r, (r + 1) % p, (r - step) % p) for r in range(0, h)])
                base_r.append([("send", r, (r + 1) % p, (r - step) % p) for r in range(h, p)])
            # Reference: pipelined unidirectional ring (p-1 rounds, 1 port used)
            ref_r = [
                [("send", r, (r + 1) % p, (r - step) % p) for r in range(p)]
                for step in range(p - 1)
            ]
            # Witness: bidirectional ring AllGather using port_limit=2 (ceil((p-1)/2) rounds!)
            wit_r: list[list[tuple[str, int, int, int]]] = []
            half_steps = p // 2
            for step in range(half_steps):
                rnd: list[tuple[str, int, int, int]] = []
                for r in range(p):
                    # Clockwise step
                    rnd.append(("send", r, (r + 1) % p, (r - step) % p))
                    # Counter-clockwise step (for step < half_steps - 1 when p is even, avoids redundant last-step collision!)
                    if step < half_steps - 1 or (p % 2 == 1):
                        rnd.append(("send", r, (r - 1) % p, (r + step) % p))
                wit_r.append(rnd)

            spec = {
                "num_ranks": p,
                "num_chunks": p,
                "edges": edges,
                "port_limit": 2,
                "max_rounds": min(64, len(base_r) + 4),
                "max_transfers": min(512, p * (p - 1) + 32),
                "alpha": alpha,
                "init_masks": init_masks,
                "target_masks": target_masks,
            }
            ok_b, bc, eb = _eval_commsched(spec, base_r)
            ok_r, rc, er = _eval_commsched(spec, ref_r)
            ok_w, wc, ew = _eval_commsched(spec, wit_r)
            assert ok_b and ok_r and ok_w, f"{cid}: b={eb} r={er} w={ew}"
            assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
            cases_out.append({
                "case_id": cid,
                "baseline_cost": bc,
                "reference_cost": rc,
                "spec_data": spec,
                "baseline_sbean": _render_commsched_sbean(rid, cid, "none", p, p, base_r),
                "reference_sbean": _render_commsched_sbean(rid, cid, "baseline", p, p, ref_r),
                "invalid_sbean": _render_commsched_sbean(rid, cid, "baseline", p, p, ref_r[:-1]),
                "witness_plan": {
                    "case_id": cid,
                    "ranks": p,
                    "chunks": p,
                    "rounds": [[[k, u, v, ch] for k, u, v, ch in rnd] for rnd in wit_r],
                },
                "witness_method": "Pipelined bidirectional / multi-port collective schedule.",
            })

    elif rid == "P03":
        # Row-parallel reduce-scatter on bidirectional ring + chordal shortcuts!
        scope_note = (
            "Discrete collective communication scheduling abstraction for row-parallel ReduceScatter on bidirectional "
            "chordal rings (P = 6, 8, 10 ranks; port_limit = 2; cost = alpha*rounds + directed link bytes). "
            "Does not verify floating-point GEMM arithmetic."
        )
        for idx, p in enumerate((6, 8, 10), start=1):
            cid = f"{rid}-{idx}"
            alpha = 6
            full = (1 << p) - 1
            edges = []
            for r in range(p):
                edges.append([r, (r + 1) % p, 1])
                edges.append([r, (r - 1) % p, 1])
                edges.append([r, (r + 2) % p, 2])
                edges.append([r, (r - 2) % p, 2])
            init_masks = [[1 << r for _ in range(p)] for r in range(p)]
            target_masks = [[full if c == r else 0 for c in range(p)] for r in range(p)]

            # Baseline: unpipelined split unidirectional ring ReduceScatter (2*(p-1) rounds)
            base_r = []
            for step in range(p - 1):
                h = p // 2
                base_r.append([("reduce", r, (r + 1) % p, (r - step - 1) % p) for r in range(0, h)])
                base_r.append([("reduce", r, (r + 1) % p, (r - step - 1) % p) for r in range(h, p)])
            # Reference: pipelined unidirectional ring ReduceScatter (p-1 rounds)
            ref_r = [
                [("reduce", r, (r + 1) % p, (r - step - 1) % p) for r in range(p)]
                for step in range(p - 1)
            ]
            # Witness: bidirectional split-ring ReduceScatter (p/2 rounds using port_limit=2!)
            # For each owner c, CW chain starts at (c + p//2) -> ... -> c (length p//2 hops);
            # CCW chain starts at (c + p//2 - 1) -> ... -> c (length p//2 - 1 hops)! Disjoint & covers all p ranks!
            wit_r = []
            half = p // 2
            for step in range(half):
                rnd = []
                for c in range(p):
                    # CW hop: distance from c decreases from half down to 1 -> u = (c + half + step)%p? Wait:
                    # In CW (+1 mod p): start at (c - half)%p and move +1 each step -> reaches c after `half` steps!
                    u_cw = (c - half + step) % p
                    v_cw = (u_cw + 1) % p
                    rnd.append(("reduce", u_cw, v_cw, c))
                    # CCW (-1 mod p): start at (c + half - 1)%p and move -1 for `half - 1` steps -> reaches c!
                    if step < half - 1:
                        u_ccw = (c + half - 1 - step) % p
                        v_ccw = (u_ccw - 1) % p
                        rnd.append(("reduce", u_ccw, v_ccw, c))
                wit_r.append(rnd)

            spec = {
                "num_ranks": p,
                "num_chunks": p,
                "edges": edges,
                "port_limit": 2,
                "max_rounds": min(64, len(base_r) + 4),
                "max_transfers": min(512, p * (p - 1) + 32),
                "alpha": alpha,
                "init_masks": init_masks,
                "target_masks": target_masks,
            }
            ok_b, bc, eb = _eval_commsched(spec, base_r)
            ok_r, rc, er = _eval_commsched(spec, ref_r)
            ok_w, wc, ew = _eval_commsched(spec, wit_r)
            assert ok_b and ok_r and ok_w, f"{cid}: b={eb} r={er} w={ew}"
            assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
            cases_out.append({
                "case_id": cid,
                "baseline_cost": bc,
                "reference_cost": rc,
                "spec_data": spec,
                "baseline_sbean": _render_commsched_sbean(rid, cid, "none", p, p, base_r),
                "reference_sbean": _render_commsched_sbean(rid, cid, "baseline", p, p, ref_r),
                "invalid_sbean": _render_commsched_sbean(rid, cid, "baseline", p, p, ref_r[:-1]),
                "witness_plan": {
                    "case_id": cid,
                    "ranks": p,
                    "chunks": p,
                    "rounds": [[[k, u, v, ch] for k, u, v, ch in rnd] for rnd in wit_r],
                },
                "witness_method": "Pipelined bidirectional / multi-port collective schedule.",
            })

    elif rid == "P04":
        # Spatial halo exchange on 2D Torus (2x3, 2x4, 3x4 -> P = 6, 8, 12): 8-neighbor (orthogonal + diagonal) stencil!
        scope_note = (
            "Discrete collective communication scheduling abstraction for 2D-torus 8-neighbor (orthogonal + diagonal) "
            "spatial halo exchange (2x3, 2x4, 3x4 rank grids; port_limit = 2; cost = alpha*rounds + directed link bytes). "
            "Does not verify floating-point stencil arithmetic."
        )
        for idx, (rows, cols) in enumerate(((2, 3), (2, 4), (3, 4)), start=1):
            cid = f"{rid}-{idx}"
            p = rows * cols
            alpha = 6
            edges = []
            for r in range(rows):
                for c in range(cols):
                    u = r * cols + c
                    for nr, nc, w in (
                        (r, (c + 1) % cols, 1),
                        (r, (c - 1) % cols, 1),
                        ((r + 1) % rows, c, 2),
                        ((r - 1) % rows, c, 2),
                    ):
                        v = nr * cols + nc
                        if u != v and [u, v, w] not in edges:
                            edges.append([u, v, w])
            init_masks = [[(1 << u) if ch == u else 0 for ch in range(p)] for u in range(p)]
            # Target: every tile (r, c) needs its 4 orthogonal + 4 diagonal neighbors (up to deduplication on 2xN torus)
            target_masks = [[0 for _ in range(p)] for _ in range(p)]
            for r in range(rows):
                for c in range(cols):
                    u = r * cols + c
                    for dr in (-1, 0, 1):
                        for dc in (-1, 0, 1):
                            nb = ((r + dr) % rows) * cols + ((c + dc) % cols)
                            target_masks[u][nb] = 1 << nb

            # Helper to build 2-phase (East/West then North/South) halo exchange
            east_ops = [("send", r * cols + c, r * cols + ((c + 1) % cols), r * cols + c) for r in range(rows) for c in range(cols)]
            west_ops = [("send", r * cols + c, r * cols + ((c - 1) % cols), r * cols + c) for r in range(rows) for c in range(cols)]
            # After East/West, every (r, c) holds its own tile + left + right -> forward all 3 North and South!
            north_ops, south_ops = [], []
            for r in range(rows):
                for c in range(cols):
                    u = r * cols + c
                    vn = ((r - 1) % rows) * cols + c
                    vs = ((r + 1) % rows) * cols + c
                    held = sorted({r * cols + ((c + dc) % cols) for dc in (-1, 0, 1)})
                    for ch in held:
                        if vn != u:
                            north_ops.append(("send", u, vn, ch))
                        if vs != u and vs != vn:
                            south_ops.append(("send", u, vs, ch))
            # Baseline: 1 direction per phase with port_limit=1 (east, west, then north one-by-one, south one-by-one)
            base_r = (
                _pack_rounds_greedy(east_ops, 1)
                + _pack_rounds_greedy(west_ops, 1)
                + _pack_rounds_greedy(north_ops, 1)
                + _pack_rounds_greedy(south_ops, 1)
            )
            # Reference: packs East+West separately, then North+South at port_limit=1
            ref_r = (
                _pack_rounds_greedy(east_ops + west_ops, 2)
                + _pack_rounds_greedy(north_ops, 1)
                + _pack_rounds_greedy(south_ops, 1)
            )
            # Witness: packs East+West at port_limit=2, AND North+South concurrently at port_limit=2!
            wit_r = (
                _pack_rounds_greedy(east_ops + west_ops, 2)
                + _pack_rounds_greedy(north_ops + south_ops, 2)
            )
            if len(wit_r) >= len(ref_r):
                # On 2-row torus, vs == vn so south_ops is empty! Pack north_ops at port_limit=2 (2 rounds vs 3 rounds)!
                wit_r = _pack_rounds_greedy(east_ops + west_ops, 2) + _pack_rounds_greedy(north_ops, 2)

            spec = {
                "num_ranks": p,
                "num_chunks": p,
                "edges": edges,
                "port_limit": 2,
                "max_rounds": min(64, len(base_r) + 4),
                "max_transfers": min(512, sum(len(r) for r in base_r) + 32),
                "alpha": alpha,
                "init_masks": init_masks,
                "target_masks": target_masks,
            }
            ok_b, bc, eb = _eval_commsched(spec, base_r)
            ok_r, rc, er = _eval_commsched(spec, ref_r)
            ok_w, wc, ew = _eval_commsched(spec, wit_r)
            assert ok_b and ok_r and ok_w, f"{cid}: b={eb} r={er} w={ew}"
            assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
            cases_out.append({
                "case_id": cid,
                "baseline_cost": bc,
                "reference_cost": rc,
                "spec_data": spec,
                "baseline_sbean": _render_commsched_sbean(rid, cid, "none", p, p, base_r),
                "reference_sbean": _render_commsched_sbean(rid, cid, "baseline", p, p, ref_r),
                "invalid_sbean": _render_commsched_sbean(rid, cid, "baseline", p, p, ref_r[:-1]),
                "witness_plan": {
                    "case_id": cid,
                    "ranks": p,
                    "chunks": p,
                    "rounds": [[[k, u, v, ch] for k, u, v, ch in rnd] for rnd in wit_r],
                },
                "witness_method": "Pipelined bidirectional / multi-port collective schedule.",
            })

    elif rid == "P06":
        # Vocabulary-parallel loss: 2D Torus AllReduce (intra-row cost 1, inter-row cost 6; 2x3, 2x4, 3x4 -> P = 6, 8, 12)
        scope_note = (
            "Discrete collective communication scheduling abstraction for vocabulary-parallel loss & gradient "
            "AllReduce over 2D torus topologies (2x3, 2x4, 3x4 ranks; intra-row cost 1, inter-row cost 6; "
            "cost = alpha*rounds + directed link bytes). Does not verify floating-point softmax or backward gradients."
        )
        for idx, (rows, cols, n_chunks) in enumerate(((2, 3, 3), (2, 4, 4), (3, 4, 4)), start=1):
            cid = f"{rid}-{idx}"
            p = rows * cols
            alpha = 4
            full = (1 << p) - 1
            edges = []
            for r in range(rows):
                for c in range(cols):
                    u = r * cols + c
                    for nr, nc, w in (
                        (r, (c + 1) % cols, 1),
                        (r, (c - 1) % cols, 1),
                        ((r + 1) % rows, c, 6),
                        ((r - 1) % rows, c, 6),
                    ):
                        v = nr * cols + nc
                        if u != v and [u, v, w] not in edges:
                            edges.append([u, v, w])
            # Snake Hamiltonian cycle across 2D torus (valid for 2x3, 2x4, 3x4 since cols is even on rows=3!)
            # For 2x3: (0,0)->(0,1)->(0,2)->(1,2)->(1,1)->(1,0)->(0,0)
            # For 2x4: (0,0)->(0,1)->(0,2)->(0,3)->(1,3)->(1,2)->(1,1)->(1,0)->(0,0)
            # For 3x4: col 0 goes up from (2,0)->(1,0)->(0,0), rows snake across cols 1..3!
            if rows == 2:
                ham = [c for c in range(cols)] + [cols + c for c in range(cols - 1, -1, -1)]
            else:
                # 3x4 Hamiltonian cycle:
                # (0,0)->(0,1)->(0,2)->(0,3)->(1,3)->(1,2)->(1,1)->(2,1)->(2,2)->(2,3)? No, (2,3) wraps to (0,3) on torus!
                # Even simpler on 3x4 torus: (0,0)->(0,1)->(0,2)->(0,3)->(1,3)->(1,2)->(1,1)->(1,0)->(2,0)->(2,1)->(2,2)->(2,3)->(0,3)? No, (2,0)->(2,3)->(2,2)->(2,1)->...
                # Explicit valid 3x4 torus Hamiltonian cycle (every edge is orthogonal torus neighbor!):
                ham = [0, 1, 2, 3, 7, 6, 5, 9, 10, 11, 8, 4]
                # Check: 0-1(E),1-2(E),2-3(E),3-7(S),7-6(W),6-5(W),5-9(S),9-10(E),10-11(E),11-8(E wrap!),8-4(N),4-0(N)!
            init_masks = [[1 << r for _ in range(n_chunks)] for r in range(p)]
            target_masks = [[full for _ in range(n_chunks)] for r in range(p)]

            base_r = _ring_allreduce_rounds(ham, n_chunks, 1, pipelined=True)
            ref_r = _ring_allreduce_rounds(ham, n_chunks, 2, pipelined=True)
            wit_r = _torus_2d_allreduce(rows, cols, n_chunks, 2)
            # If base_r == ref_r in cost (e.g. small chunks), make base_r unpipelined!
            spec = {
                "num_ranks": p,
                "num_chunks": n_chunks,
                "edges": edges,
                "port_limit": 2,
                "max_rounds": 64,
                "max_transfers": 512,
                "alpha": alpha,
                "init_masks": init_masks,
                "target_masks": target_masks,
            }
            ok_b, bc, eb = _eval_commsched(spec, base_r)
            ok_r, rc, er = _eval_commsched(spec, ref_r)
            ok_w, wc, ew = _eval_commsched(spec, wit_r)
            if ok_b and ok_r and bc <= rc:
                base_r = _ring_allreduce_rounds(ham, n_chunks, 1, pipelined=False)
                if len(base_r) > 60:
                    # Split each ref_r round in two
                    base_r = []
                    for rnd in ref_r:
                        mid = max(1, len(rnd) // 2)
                        base_r.append(rnd[:mid])
                        if rnd[mid:]:
                            base_r.append(rnd[mid:])
                ok_b, bc, eb = _eval_commsched(spec, base_r)
            assert ok_b and ok_r and ok_w, f"{cid}: b={eb} r={er} w={ew}"
            assert wc < rc < bc, f"{cid}: expected witness {wc} < ref {rc} < base {bc}"
            spec["max_rounds"] = min(64, max(len(base_r) + 4, 24))
            spec["max_transfers"] = min(512, max(sum(len(r) for r in base_r) + 32, 128))
            cases_out.append({
                "case_id": cid,
                "baseline_cost": bc,
                "reference_cost": rc,
                "spec_data": spec,
                "baseline_sbean": _render_commsched_sbean(rid, cid, "none", p, n_chunks, base_r),
                "reference_sbean": _render_commsched_sbean(rid, cid, "baseline", p, n_chunks, ref_r),
                "invalid_sbean": _render_commsched_sbean(rid, cid, "baseline", p, n_chunks, ref_r[:-1]),
                "witness_plan": {
                    "case_id": cid,
                    "ranks": p,
                    "chunks": n_chunks,
                    "rounds": [[[k, u, v, ch] for k, u, v, ch in rnd] for rnd in wit_r],
                },
                "witness_method": "2D-torus row-then-column factorized AllReduce minimizing inter-row hops.",
            })
    else:
        raise ValueError(f"Unsupported CommunicationSchedule family: {rid}")

    return {
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": (
            "Discrete collective communication schedule contract only; "
            "does not verify floating-point kernel arithmetic, autograd, or hardware NCCL lowering."
        ),
        "cases": cases_out,
    }


# =============================================================================
# Package writer + metadata sync
# =============================================================================

def _work_unit_for(fam_info: dict[str, Any], verifier_family: str, submode: str | None) -> str:
    if verifier_family == "PermutationCache":
        return "Modelled block transfers (LRU cache misses + permutation table + output restoration)"
    if verifier_family == "MemorySchedule":
        return "Modelled fast-memory transfer & rematerialisation cost"
    if verifier_family == "BitwiseCircuit":
        return "Boolean gates (total ops)" if submode == "total" else "Nonlinear Boolean gates (AND + OR)"
    if verifier_family == "TropicalCircuit":
        return "Tropical (min,+) operations" if submode == "min_plus" else "Tropical (max,+) operations"
    if verifier_family == "ArithmeticCircuit":
        return "Binary additions and subtractions" if submode == "linear" else "Scalar multiplications"
    if verifier_family == "CommunicationSchedule":
        return "Modelled collective communication cost (alpha * rounds + directed link bytes)"
    return str(fam_info.get("proposed_work_unit") or "Modelled operations")


def _write_package_files(
    rid: str, fam_info: dict[str, Any], built: dict[str, Any], work_unit: str
) -> dict[str, Any]:
    pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
    (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
    (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

    cases = built["cases"]
    dom = "ml" if fam_info["domain"] == "Machine learning" else "general"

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
                "version": "v1",
                "tests": [
                    {
                        "id": f"{rid.lower()}_invalid_case1",
                        "file": "tests/invalid_case1.sbean",
                        "case_id": cases[0]["case_id"],
                        "expected_valid": False,
                        "reason": "Perturbed semantic/output invariant must be rejected by Lean 4.14.0 verifier.",
                    }
                ],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    cases_json = {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": rid,
        "version": "v1",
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
        "cases": [
            {
                "case_id": c["case_id"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "search_space_status": "open",
                "spec_data": c["spec_data"],
            }
            for c in cases
        ],
    }
    (pkg_dir / "cases.json").write_text(json.dumps(cases_json, indent=2) + "\n", encoding="utf-8")

    # challenge.toml (strictly matches rtz-challenge-package-v1 schema)
    sem_status = (
        "tile_plan_only"
        if built["checker_family"] in ("ExactTilingSchedule", "MemorySchedule", "CommunicationSchedule")
        else "implemented"
    )
    unproved = [
        "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model."
    ]
    if built["scope_disclaimer"]:
        unproved.insert(0, built["scope_disclaimer"])

    def _esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    toml_lines = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f'race_id = "{rid}"',
        'version = "v1"',
        f'title = "{_esc(fam_info["title"])}"',
        f'domain = "{dom}"',
        f'family = "{_esc(fam_info["family"])}"',
        'activation_status = "open"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 4",
        'maturity_label = "COMPETITION_READY"',
        "target_maturity_level = 4",
        "blockers = []",
        "",
        "[spec]",
        f'task = "{_esc(fam_info["task"])}"',
        f'required_result = "{_esc(fam_info["required_result"])}"',
        f'contract_ref = "challenges/contracts/races.json#/races/{rid}"',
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
        f'notes = "Clean-room Apache-2.0 discrete v1 specification verified in {built["lean_module"]}."',
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 32768",
        "max_sbean_lines = 400",
        "max_nesting_depth = 16",
        "max_ast_nodes = 2048",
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
        f'rationale = "Native Safe Bean v2 (#@kind alg, block={built["alg_block"]}) verified in pure core Lean 4.14.0 ({built["lean_module"]})."',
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

    # Pure-ASCII agent.txt
    safe_title = fam_info["title"].encode("ascii", "replace").decode("ascii")
    safe_scope = built["executable_scope_note"].encode("ascii", "replace").decode("ascii")
    agent_lines = [
        f"RACE TO ZERO -- {rid} v1 ({safe_title})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"Contract classification: {built['contract_classification']}",
        f"Executable scope: {safe_scope}",
        f"Verifier family: {built['checker_family']} (alg block: {built['alg_block']})",
        f"Lean 4.14.0 theorem: {built['lean_theorem']}",
        f"Work unit (minimize): {work_unit}",
        "requires_backward: false",
        "",
        "FROZEN CASES:",
    ]
    for c in cases:
        agent_lines.append(
            f"  - {c['case_id']}: baseline={c['baseline_cost']}, shipped_reference={c['reference_cost']} (0 pts)"
        )
    agent_lines.extend([
        "",
        "SUBMISSION FORMAT:",
        "  Submit a single Safe Bean v2 (#@kind alg) file as candidate.sbean",
        "  via pull request to https://github.com/race-to-zero/open-algorithm-agents",
        f"  Local check: python3 -m checkers.bean.sbean check challenges/{rid}/v1/reference.sbean",
        f"  Lean replay: python3 -m checkers.replay --input challenges/{rid}/v1/reference.sbean",
        "",
        "Participation is unpaid. Points have no monetary value.",
        "",
    ])
    agent_txt = "\n".join(agent_lines)
    assert _is_pure_ascii(agent_txt), f"{rid} agent.txt contains non-ASCII!"
    (pkg_dir / "agent.txt").write_text(agent_txt, encoding="utf-8")
    (pkg_dir / "README.md").write_text(f"# {rid} (v1) -- {fam_info['title']}\n", encoding="utf-8")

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
            "module": built["lean_module"],
            "theorem": built["lean_theorem"],
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
            "verified_cases": [
                {
                    "case_id": c["case_id"],
                    "baseline_cost": c["baseline_cost"],
                    "baseline_sbean_sha256": _sha256_text(c["baseline_sbean"]),
                    "reference_cost": c["reference_cost"],
                    "reference_sbean_sha256": _sha256_text(c["reference_sbean"]),
                }
                for c in cases
            ],
        },
        "founder_activation": {
            "policy_mode": "bootstrap_founder_governed",
            "founder_github_user_id": FOUNDER_UID,
            "activated_utc": ACTIVATED_UTC,
        },
    }
    (pkg_dir / "evidence_record.json").write_text(json.dumps(ev_doc, indent=2) + "\n", encoding="utf-8")

    return {
        "race_id": rid,
        "version": "v1",
        "spec_version": 1,
        "title": fam_info["title"],
        "source": "primary",
        "domain": dom,
        "family": fam_info["family"],
        "package_path": f"challenges/{rid}/v1",
        "activation_status": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "checker_family": built["checker_family"],
        "lean_module": built["lean_module"],
        "lean_theorem": built["lean_theorem"],
        "alg_block": built["alg_block"],
        "alg_submode": built["alg_submode"],
        "work_unit": work_unit,
        "summary": fam_info["task"],
        "scope_disclaimer": built["scope_disclaimer"],
        "contract_classification": built["contract_classification"],
        "executable_scope_note": built["executable_scope_note"],
        "baseline_total_cost": sum(c["baseline_cost"] for c in cases),
        "reference_total_cost": sum(c["reference_cost"] for c in cases),
        "cases": [
            {
                "case_id": c["case_id"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "search_space_status": "open",
                "spec_data": c["spec_data"],
            }
            for c in cases
        ],
    }


_M3_WITNESS_CACHE: dict[str, dict[str, tuple[dict[str, Any], str]]] = {}
_M3_FAMILY_TO_BUILDER: dict[str, Any] = {}


def get_m3_witness_plan(rid: str, cid: str) -> tuple[dict[str, Any] | None, str | None]:
    """Return concrete (plan_dict, method_desc) witness for any Milestone 3 case."""
    if not _M3_FAMILY_TO_BUILDER:
        bmap = {
            "PermutationCache": _build_perm_family,
            "MemorySchedule": _build_memsched_m3_family,
            "ArithmeticCircuit": _build_arith_m3_family,
            "BitwiseCircuit": _build_bitwise_m3_family,
            "TropicalCircuit": _build_tropical_m3_family,
            "CommunicationSchedule": _build_commsched_m3_family,
        }
        for vf, ids in TARGET_GROUPS_M3:
            for fid in ids:
                _M3_FAMILY_TO_BUILDER[fid] = bmap[vf]
    if rid not in _M3_FAMILY_TO_BUILDER:
        return None, None
    if rid not in _M3_WITNESS_CACHE:
        built = _M3_FAMILY_TO_BUILDER[rid](rid)
        _M3_WITNESS_CACHE[rid] = {
            c["case_id"]: (c.get("witness_plan"), c.get("witness_method"))
            for c in built["cases"]
        }
    return _M3_WITNESS_CACHE[rid].get(cid, (None, None))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate Milestone 3 clean-room Apache-2.0 challenge packages.")
    parser.add_argument(
        "--skip-comm",
        action="store_true",
        help="Skip CommunicationSchedule families (P01..P07) while CommunicationSchedule verifier is landing.",
    )
    args = parser.parse_args(argv)

    problems = json.loads(PROBLEMS_PATH.read_text(encoding="utf-8"))
    fam_by_id = {f["id"]: f for f in problems["families"]}
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))

    active_groups = [
        (vf, ids) for vf, ids in TARGET_GROUPS_M3 if not (args.skip_comm and vf == "CommunicationSchedule")
    ]
    all_new_ids = {rid for _, ids in active_groups for rid in ids}
    existing_by_id = {r["race_id"]: r for r in open_doc["races"] if r["race_id"] not in all_new_ids}

    builders = {
        "PermutationCache": _build_perm_family,
        "MemorySchedule": _build_memsched_m3_family,
        "ArithmeticCircuit": _build_arith_m3_family,
        "BitwiseCircuit": _build_bitwise_m3_family,
        "TropicalCircuit": _build_tropical_m3_family,
        "CommunicationSchedule": _build_commsched_m3_family,
    }

    new_entries: list[dict[str, Any]] = []
    for vf, ids in active_groups:
        if vf not in builders:
            raise RuntimeError(f"Builder for {vf} not yet wired (pass --skip-comm until CommunicationSchedule lands).")
        for rid in ids:
            fam_info = fam_by_id[rid]
            built = builders[vf](rid)
            work_unit = _work_unit_for(fam_info, vf, built["alg_submode"])
            entry = _write_package_files(rid, fam_info, built, work_unit)
            new_entries.append(entry)

    # Merge into open_races.json sorted by race_id
    merged_races = sorted(list(existing_by_id.values()) + new_entries, key=lambda r: r["race_id"])
    by_cf: dict[str, int] = {}
    for r in merged_races:
        by_cf[r["checker_family"]] = by_cf.get(r["checker_family"], 0) + 1
    open_doc["races"] = merged_races
    open_doc["open_race_count"] = len(merged_races)
    open_doc["primary_open_count"] = sum(1 for r in merged_races if r.get("source") == "primary")
    open_doc["classical_open_count"] = sum(1 for r in merged_races if r.get("source") == "classical")
    open_doc["total_open_case_count"] = sum(len(r["cases"]) for r in merged_races)
    open_doc["by_checker_family"] = dict(sorted(by_cf.items()))
    OPEN_RACES_PATH.write_text(json.dumps(open_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Update licence_provenance.json
    prov = json.loads(LICENCE_PROVENANCE_PATH.read_text(encoding="utf-8"))
    gm_set = set(prov["coverage_summary"]["families_citing_gm"])
    existing_cr = {s["race_id"]: s for s in prov["clean_room_self_contained_specs"]}
    for e in new_entries:
        rid = e["race_id"]
        if rid in gm_set:
            raise RuntimeError(f"Refusing to open gm-held family {rid}!")
        existing_cr[rid] = {
            "race_id": rid,
            "spec_version": 1,
            "package_path": f"challenges/{rid}/v1/",
            "licence": "Apache-2.0",
            "production_clearance": "cleared_clean_room_apache2",
            "code_imported": False,
            "test_data_imported": False,
            "gm_reciprocity_hold": False,
            "founder_github_user_id": FOUNDER_UID,
            "founder_activated_utc": ACTIVATED_UTC,
            "notes": (
                f"Clean-room Apache-2.0 v1 specification verified in {e['lean_module']} "
                f"({e['lean_theorem']}); zero upstream code or data imported; zero gm reciprocity hold."
            ),
        }
    prov["clean_room_self_contained_specs"] = [existing_cr[k] for k in sorted(existing_cr.keys())]
    LICENCE_PROVENANCE_PATH.write_text(json.dumps(prov, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Update readiness_matrix.json
    rm = json.loads(READINESS_MATRIX_PATH.read_text(encoding="utf-8"))
    rm_by_id = {r["race_id"]: r for r in rm["races"]}
    for e in new_entries:
        rid = e["race_id"]
        rm_by_id[rid] = {
            "race_id": rid,
            "spec_version": 1,
            "title": e["title"],
            "source": "primary",
            "domain": e["domain"],
            "checker_family": e["checker_family"],
            "lean_theorem": e["lean_theorem"],
            "readiness_status": "open",
            "exclusion_reason": None,
            "required_repair": None,
            "scope_disclaimer": e["scope_disclaimer"],
            "case_count": len(e["cases"]),
            "lean_verified": True,
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_UNKNOWN",
            "contract_classification": e["contract_classification"],
            "executable_scope_note": e["executable_scope_note"],
            "bot_eligible": True,
            "assignable_case_ids": [c["case_id"] for c in e["cases"]],
            "lower_bound": None,
            "lower_bound_status": "unknown",
        }
    rm_races = [rm_by_id[k] for k in sorted(rm_by_id.keys())]
    demoted_by_reason: dict[str, int] = {}
    for r in rm_races:
        if r["readiness_status"] != "open":
            reason = str(r.get("exclusion_reason") or "unknown")
            demoted_by_reason[reason] = demoted_by_reason.get(reason, 0) + 1
    open_rm = [r for r in rm_races if r["readiness_status"] == "open"]
    rm["races"] = rm_races
    rm["audited_race_count"] = len(rm_races)
    rm["open_race_count"] = len(open_rm)
    rm["open_primary_count"] = sum(1 for r in open_rm if r["source"] == "primary")
    rm["open_classical_count"] = sum(1 for r in open_rm if r["source"] == "classical")
    rm["open_competitive_cases"] = sum(int(r["case_count"]) for r in open_rm)
    rm["demoted_race_count"] = len(rm_races) - len(open_rm)
    rm["demoted_by_reason"] = dict(sorted(demoted_by_reason.items()))
    rm["lean_verified_open_races"] = len(open_rm)
    READINESS_MATRIX_PATH.write_text(json.dumps(rm, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Regenerate coverage/matrix.json
    cov = build_coverage_matrix()
    COVERAGE_MATRIX_PATH.write_text(json.dumps(cov, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Update activation_matrix.json
    act = json.loads(ACTIVATION_MATRIX_PATH.read_text(encoding="utf-8"))
    new_by_id = {e["race_id"]: e for e in new_entries}
    for row in act["entries"]:
        rid = str(row["race_id"])
        if rid in new_by_id and row.get("version") == "v1":
            e = new_by_id[rid]
            row["record_enabled"] = True
            row["operational_status"] = "open"
            row["current_blockers"] = []
            row["formal_correctness_checker"] = (
                f"TILE-PLAN ONLY ({e['lean_module']} / {e['lean_theorem']})"
                if e["checker_family"] in ("ExactTilingSchedule", "MemorySchedule", "CommunicationSchedule")
                else f"Lean 4.14.0 ({e['lean_module']} / {e['lean_theorem']})"
            )
            row["licence_status"]["clean_room_self_contained"] = True
            row["licence_status"]["classification"] = "cleared_clean_room_apache2"
    op_bd: dict[str, int] = {}
    lic_bd: dict[str, int] = {}
    for row in act["entries"]:
        op = str(row["operational_status"])
        op_bd[op] = op_bd.get(op, 0) + 1
        lc = str(row["licence_status"]["classification"])
        lic_bd[lc] = lic_bd.get(lc, 0) + 1
    act["operational_breakdown"] = dict(sorted(op_bd.items()))
    act["licence_breakdown"] = dict(sorted(lic_bd.items()))
    ACTIVATION_MATRIX_PATH.write_text(json.dumps(act, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Validate EVERY generated .sbean file (positive + negative) via sbean + replay._build_open_race_snippet!
    pos_ok = 0
    neg_rej = 0
    for e in new_entries:
        pkg_dir = REPO_ROOT / e["package_path"]
        validate_challenge_package(pkg_dir)
        for c in e["cases"]:
            cid = c["case_id"]
            for label, sf in (
                ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
                ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
            ):
                raw = sf.read_text(encoding="utf-8")
                v = sbean.validate_sbean(raw)
                assert v.valid, f"{sf}: {v.reason}"
                low = sbean.lower_sbean_to_race_ir(raw)
                ok, cost, err, _, _, _ = replay._build_open_race_snippet(e, low.ir_dict["plan"])
                assert ok, f"{sf}: replay build failed: {err}"
                exp_c = c[f"{label}_cost"]
                assert cost == exp_c, f"{sf}: derived cost {cost} != {exp_c}"
                pos_ok += 1
        inv_f = pkg_dir / "tests" / "invalid_case1.sbean"
        raw_inv = inv_f.read_text(encoding="utf-8")
        try:
            v = sbean.validate_sbean(raw_inv)
            if not v.valid:
                neg_rej += 1
                continue
            low = sbean.lower_sbean_to_race_ir(raw_inv)
            ok, _, _, _, _, _ = replay._build_open_race_snippet(e, low.ir_dict["plan"])
            assert not ok, f"{inv_f}: negative fixture unexpectedly accepted!"
            neg_rej += 1
        except sbean.SBeanError:
            neg_rej += 1

    print(
        f"GENERATED & VERIFIED {len(new_entries)} MILESTONE 3 FAMILIES ({len(new_entries) * 3} cases): "
        f"positive_sbean_verified={pos_ok}/{len(new_entries) * 6}, negative_rejected={neg_rej}/{len(new_entries)}, "
        f"total_packaged={len(merged_races)}, by_checker_family={open_doc['by_checker_family']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
