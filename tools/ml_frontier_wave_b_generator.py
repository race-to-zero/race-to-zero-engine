#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Milestone 5 ML Frontier Wave B generator (20 families / 60 cases).

Checker families covered (all pure core Lean 4.14.0, standard axioms only):
  - FusionRematDAG (11):        ML017, ML018, ML019, ML020, ML027, ML049, ML051, ML052, ML054, ML058, ML059
  - BilinearTensor (2):         ML004, ML015
  - QuantizedLinear (2):        ML010, ML041
  - ArithmeticCircuit (1):      ML042
  - DynamicMaskCover (2):       ML025, ML026
  - CommunicationSchedule (1):  ML048
  - PermutationCache (1):       ML028

Preserves the 144-family primary registry in challenges/registry/problems.json untouched.
Usage:
    python3 -m tools.ml_frontier_wave_b_generator --check
    python3 -m tools.ml_frontier_wave_b_generator --write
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

from checkers.families.dynamic_mask_cover import (
    DynamicMaskCoverCase,
    MaskTileSpec,
    active_cells,
    check_dynamic_mask_cover,
)
from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    simulate_fusion_remat_dag,
)
from checkers.families.permutation_cache import compute_reordering_cost, simulate_lru_misses
from tools.generate_milestone2_challenges import _is_pure_ascii
from tools.ml_frontier_generator import (
    _canonical_digest,
    _fmt_hdr,
    _naive_bilinear_terms,
    _render_bilin_sbean,
    _strassen_222_terms,
    _verify_bilinear_terms,
)

GENERATOR_ID = "ml_frontier_wave_b_generator"
GENERATOR_VERSION = "1.0.0"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"

WAVE_B_OPEN_IDS: tuple[str, ...] = (
    "ML004",
    "ML010",
    "ML015",
    "ML017",
    "ML018",
    "ML019",
    "ML020",
    "ML025",
    "ML026",
    "ML027",
    "ML028",
    "ML041",
    "ML042",
    "ML048",
    "ML049",
    "ML051",
    "ML052",
    "ML054",
    "ML058",
    "ML059",
)


# =============================================================================
# 1. FusionRematDAG helpers & 11 builders
# =============================================================================

def _make_node(
    nid: int,
    deps: list[int],
    size: int,
    recompute_cost: int,
    *,
    is_input: bool = False,
    is_output: bool = False,
) -> dict[str, Any]:
    assert all(0 <= d < nid for d in deps), f"Node {nid} invalid deps {deps}"
    assert size >= 1 and recompute_cost >= 0
    return {
        "id": nid,
        "deps": deps,
        "size": size,
        "recompute_cost": recompute_cost,
        "is_input": is_input,
        "is_output": is_output,
    }


def _sim_fusion_instrs(
    nodes: list[dict[str, Any]],
    capacity: int,
    load_unit_cost: int,
    store_unit_cost: int,
    instrs: list[tuple[str, int]],
    *,
    allow_recompute: bool = True,
    max_instrs: int = 512,
) -> int:
    fcase = FusionRematDAGCase(
        race_id="CHK",
        case_id="CHK-1",
        num_nodes=len(nodes),
        capacity=capacity,
        allow_recompute=allow_recompute,
        max_instrs=max_instrs,
        load_unit_cost=load_unit_cost,
        store_unit_cost=store_unit_cost,
        nodes=tuple(
            FusionNodeSpec(n["id"], tuple(n["deps"]), n["size"], n["recompute_cost"], n["is_input"], n["is_output"])
            for n in nodes
        ),
    )
    ok, cost, err, _det = simulate_fusion_remat_dag(fcase, instrs)
    assert ok and cost is not None, f"FusionRematDAG sim failed: {err}"
    return cost


def _schedule_fusion_smart(
    nodes: list[dict[str, Any]],
    capacity: int,
    *,
    spill_non_outputs: bool,
    load_unit_cost: int = 2,
    store_unit_cost: int = 2,
) -> list[tuple[str, int]]:
    """Deterministic weighted-SRAM scheduler.

    - spill_non_outputs=True: naive eager baseline that stores every computed node
      to HBM immediately (and evicts LRU/farthest-use) to model unfused materialization.
    - spill_non_outputs=False: fused/checkpoint reference that never spills non-output
      tensors unless strictly required by SRAM capacity, preferring to evict nodes whose
      cheapest recovery is recompute or that have zero remaining consumers.
    """
    n = len(nodes)
    remaining_uses: dict[int, set[int]] = {i: set() for i in range(n)}
    for nd in nodes:
        for d in nd["deps"]:
            remaining_uses[d].add(nd["id"])

    resident: list[int] = []
    res_bytes = 0
    in_slow: set[int] = {nd["id"] for nd in nodes if nd["is_input"]}
    computed: set[int] = set()
    stored: set[int] = set()
    instrs: list[tuple[str, int]] = []

    def _evict_one(protected: set[int], cur_target: int) -> None:
        nonlocal res_bytes
        cands = [x for x in resident if x not in protected]
        assert cands, f"Cannot evict to fit node {cur_target} (cap={capacity}, res={resident}, prot={protected})"
        # Dead nodes first, then outputs already stored, then largest cheap-to-recompute/reusable.
        def _score(x: int) -> tuple[int, int, int, int]:
            nd = nodes[x]
            need_out = nd["is_output"] and x not in stored
            has_use = bool(remaining_uses[x])
            if not has_use and not need_out:
                return (0, -nd["size"], 0, x)
            if x in in_slow and not need_out:
                return (1, -nd["size"], 0, x)
            if nd["is_input"]:
                return (2, -nd["size"], 0, x)
            if not need_out and nd["recompute_cost"] < (load_unit_cost + store_unit_cost) * nd["size"]:
                return (3, nd["recompute_cost"], -nd["size"], x)
            return (4, nd["size"], nd["recompute_cost"], x)

        victim = min(cands, key=_score)
        vnd = nodes[victim]
        # If it still has future uses and isn't in slow mem and is too expensive to recompute (or must be stored as output), store it.
        if (vnd["is_output"] and victim not in stored) or (
            remaining_uses[victim]
            and victim not in in_slow
            and (spill_non_outputs or vnd["recompute_cost"] >= (load_unit_cost + store_unit_cost) * vnd["size"])
        ):
            instrs.append(("store", victim))
            in_slow.add(victim)
            stored.add(victim)
        instrs.append(("evict", victim))
        resident.remove(victim)
        res_bytes -= vnd["size"]

    def _ensure_resident(nid: int, protected: set[int]) -> None:
        nonlocal res_bytes
        if nid in resident:
            return
        nd = nodes[nid]
        if nd["size"] > capacity:
            raise AssertionError(f"Node {nid} size {nd['size']} > capacity {capacity}")
        if nid in in_slow:
            while res_bytes + nd["size"] > capacity:
                _evict_one(protected, nid)
            instrs.append(("load", nid))
            resident.append(nid)
            res_bytes += nd["size"]
            return
        # Rematerialize recursively.
        sub_prot = set(protected)
        for d in nd["deps"]:
            _ensure_resident(d, sub_prot)
            sub_prot.add(d)
        while res_bytes + nd["size"] > capacity:
            _evict_one(sub_prot, nid)
        instrs.append(("compute", nid))
        resident.append(nid)
        res_bytes += nd["size"]
        computed.add(nid)

    # Order nodes: baseline walks strictly by ID; fused walks by consumer-aware DFS-ish order
    # (simply topological ID works cleanly when we construct DAGs tile-by-tile, and avoids extra deps spills).
    order = list(range(n))
    for nid in order:
        nd = nodes[nid]
        if nd["is_input"]:
            continue
        if nid in computed and (not nd["is_output"] or nid in stored):
            continue
        prot: set[int] = set()
        for d in nd["deps"]:
            _ensure_resident(d, prot)
            prot.add(d)
        if nid not in resident:
            while res_bytes + nd["size"] > capacity:
                _evict_one(prot, nid)
            instrs.append(("compute", nid))
            resident.append(nid)
            res_bytes += nd["size"]
            computed.add(nid)
        for d in nd["deps"]:
            remaining_uses[d].discard(nid)
        if nd["is_output"] and nid not in stored:
            instrs.append(("store", nid))
            in_slow.add(nid)
            stored.add(nid)
        elif spill_non_outputs and nid not in in_slow:
            instrs.append(("store", nid))
            in_slow.add(nid)
            stored.add(nid)
            # Evict eagerly in baseline to model separate unfused kernels writing/reading HBM.
            instrs.append(("evict", nid))
            resident.remove(nid)
            res_bytes -= nd["size"]
        if spill_non_outputs:
            for d in list(resident):
                if nodes[d]["is_input"]:
                    instrs.append(("evict", d))
                    resident.remove(d)
                    res_bytes -= nodes[d]["size"]

    # Flush any unstored outputs.
    for nd in nodes:
        if nd["is_output"] and nd["id"] not in stored:
            _ensure_resident(nd["id"], set())
            instrs.append(("store", nd["id"]))
            stored.add(nd["id"])

    return instrs


def _render_fusion_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    capacity: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    ar_s = "true" if allow_recompute else "false"
    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  fusion_remat_dag plan(capacity: {capacity}, allow_recompute: {ar_s}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_sdpa_bwd_dag(n_q: int, n_kv: int) -> list[dict[str, Any]]:
    """ML017: SDPA backward DAG with Q/dO/L tiles, shared K/V tiles, heavy S/P/dP/dS tiles."""
    nodes: list[dict[str, Any]] = []
    q_id = list(range(n_q))
    do_id = [n_q + i for i in range(n_q)]
    l_id = [2 * n_q + i for i in range(n_q)]
    k_id = [3 * n_q + j for j in range(n_kv)]
    v_id = [3 * n_q + n_kv + j for j in range(n_kv)]
    for _ in range(2 * n_q):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    for _ in range(n_q):
        nodes.append(_make_node(len(nodes), [], 1, 0, is_input=True))
    for _ in range(2 * n_kv):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    dq_acc: list[int | None] = [None] * n_q
    dk_acc: list[int | None] = [None] * n_kv
    dv_acc: list[int | None] = [None] * n_kv
    for i in range(n_q):
        for j in range(n_kv):
            s = len(nodes); nodes.append(_make_node(s, [q_id[i], k_id[j]], 3, 1))
            p = len(nodes); nodes.append(_make_node(p, [s, l_id[i]], 3, 1))
            dp = len(nodes); nodes.append(_make_node(dp, [do_id[i], v_id[j]], 3, 1))
            ds = len(nodes); nodes.append(_make_node(ds, [p, dp], 3, 1))
            dq_deps = [ds, k_id[j]] + ([] if dq_acc[i] is None else [dq_acc[i]])
            dq = len(nodes); nodes.append(_make_node(dq, dq_deps, 2, 2, is_output=(j == n_kv - 1)))
            dq_acc[i] = dq
            dk_deps = [ds, q_id[i]] + ([] if dk_acc[j] is None else [dk_acc[j]])
            dk = len(nodes); nodes.append(_make_node(dk, dk_deps, 2, 2, is_output=(i == n_q - 1)))
            dk_acc[j] = dk
            dv_deps = [p, do_id[i]] + ([] if dv_acc[j] is None else [dv_acc[j]])
            dv = len(nodes); nodes.append(_make_node(dv, dv_deps, 2, 2, is_output=(i == n_q - 1)))
            dv_acc[j] = dv
    return nodes


def _make_joint_sdpa_dag(n_q: int, n_kv: int) -> list[dict[str, Any]]:
    """ML018: Joint SDPA forward+backward DAG choosing saved stats vs recomputation."""
    nodes: list[dict[str, Any]] = []
    q_id = list(range(n_q))
    do_id = [n_q + i for i in range(n_q)]
    k_id = [2 * n_q + j for j in range(n_kv)]
    v_id = [2 * n_q + n_kv + j for j in range(n_kv)]
    for _ in range(2 * n_q + 2 * n_kv):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    p_nodes: dict[tuple[int, int], int] = {}
    o_acc: list[int | None] = [None] * n_q
    for i in range(n_q):
        for j in range(n_kv):
            s = len(nodes); nodes.append(_make_node(s, [q_id[i], k_id[j]], 3, 1))
            p = len(nodes); nodes.append(_make_node(p, [s], 3, 1))
            p_nodes[(i, j)] = p
            o_deps = [p, v_id[j]] + ([] if o_acc[i] is None else [o_acc[i]])
            o = len(nodes); nodes.append(_make_node(o, o_deps, 2, 2, is_output=(j == n_kv - 1)))
            o_acc[i] = o
    dq_acc: list[int | None] = [None] * n_q
    dk_acc: list[int | None] = [None] * n_kv
    for i in range(n_q):
        for j in range(n_kv):
            dp = len(nodes); nodes.append(_make_node(dp, [do_id[i], v_id[j]], 3, 1))
            ds = len(nodes); nodes.append(_make_node(ds, [p_nodes[(i, j)], dp], 3, 1))
            dq = len(nodes); nodes.append(_make_node(dq, [ds, k_id[j]] + ([] if dq_acc[i] is None else [dq_acc[i]]), 2, 2, is_output=(j == n_kv - 1)))
            dq_acc[i] = dq
            dk = len(nodes); nodes.append(_make_node(dk, [ds, q_id[i]] + ([] if dk_acc[j] is None else [dk_acc[j]]), 2, 2, is_output=(i == n_q - 1)))
            dk_acc[j] = dk
    return nodes


def _make_gqa_fwd_dag(n_groups: int, n_kv: int) -> list[dict[str, Any]]:
    """ML019: GQA forward where G=2 query heads share each KV tile."""
    nodes: list[dict[str, Any]] = []
    k_id = list(range(n_kv))
    v_id = [n_kv + j for j in range(n_kv)]
    q_id = [[2 * n_kv + g * 2 + h for h in range(2)] for g in range(n_groups)]
    for _ in range(2 * n_kv + 2 * n_groups):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    for g in range(n_groups):
        for h in range(2):
            acc: int | None = None
            for j in range(n_kv):
                s = len(nodes); nodes.append(_make_node(s, [q_id[g][h], k_id[j]], 3, 1))
                p = len(nodes); nodes.append(_make_node(p, [s], 3, 1))
                o = len(nodes); nodes.append(_make_node(o, [p, v_id[j]] + ([] if acc is None else [acc]), 2, 2, is_output=(j == n_kv - 1)))
                acc = o
    return nodes


def _make_gqa_bwd_dag(n_kv: int) -> list[dict[str, Any]]:
    """ML020: GQA backward reducing dK, dV across 2 query heads sharing KV."""
    nodes: list[dict[str, Any]] = []
    k_id = list(range(n_kv))
    v_id = [n_kv + j for j in range(n_kv)]
    q_id = [2 * n_kv + h for h in range(2)]
    do_id = [2 * n_kv + 2 + h for h in range(2)]
    for _ in range(2 * n_kv + 4):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    for j in range(n_kv):
        dk_acc: int | None = None
        dv_acc: int | None = None
        for h in range(2):
            s = len(nodes); nodes.append(_make_node(s, [q_id[h], k_id[j]], 3, 1))
            p = len(nodes); nodes.append(_make_node(p, [s], 3, 1))
            ds = len(nodes); nodes.append(_make_node(ds, [p, do_id[h], v_id[j]], 3, 2))
            dk = len(nodes); nodes.append(_make_node(dk, [ds, q_id[h]] + ([] if dk_acc is None else [dk_acc]), 2, 2, is_output=(h == 1)))
            dk_acc = dk
            dv = len(nodes); nodes.append(_make_node(dv, [p, do_id[h]] + ([] if dv_acc is None else [dv_acc]), 2, 2, is_output=(h == 1)))
            dv_acc = dv
    return nodes


def _make_shared_prefix_dag(n_prefix: int, n_branches: int) -> list[dict[str, Any]]:
    """ML027: Shared-prefix attention reusing prefix KV tiles across suffix branches."""
    nodes: list[dict[str, Any]] = []
    pk = list(range(n_prefix))
    pv = [n_prefix + i for i in range(n_prefix)]
    bq = [2 * n_prefix + b for b in range(n_branches)]
    bk = [2 * n_prefix + n_branches + b for b in range(n_branches)]
    for _ in range(2 * n_prefix + 2 * n_branches):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    for b in range(n_branches):
        acc: int | None = None
        for p in range(n_prefix):
            sc = len(nodes); nodes.append(_make_node(sc, [bq[b], pk[p]], 3, 1))
            ac = len(nodes); nodes.append(_make_node(ac, [sc, pv[p]] + ([] if acc is None else [acc]), 2, 2))
            acc = ac
        fin = len(nodes); nodes.append(_make_node(fin, [bq[b], bk[b], acc], 2, 2, is_output=True))
    return nodes


def _make_swiglu_dag(n_tiles: int) -> list[dict[str, Any]]:
    """ML049: Fused SwiGLU forward+backward across token tiles with shared weights."""
    nodes: list[dict[str, Any]] = []
    wg, wu, wd = 0, 1, 2
    for _ in range(3):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    xs = []
    dos = []
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); xs.append(tid)
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); dos.append(tid)
    for i in range(n_tiles):
        g = len(nodes); nodes.append(_make_node(g, [xs[i], wg], 3, 1))
        u = len(nodes); nodes.append(_make_node(u, [xs[i], wu], 3, 1))
        act = len(nodes); nodes.append(_make_node(act, [g, u], 3, 1))
        y = len(nodes); nodes.append(_make_node(y, [act, wd], 2, 2, is_output=True))
        da = len(nodes); nodes.append(_make_node(da, [dos[i], wd], 3, 1))
        dg = len(nodes); nodes.append(_make_node(dg, [da, u, g], 2, 2))
        du = len(nodes); nodes.append(_make_node(du, [da, g], 2, 2))
        dx = len(nodes); nodes.append(_make_node(dx, [dg, du, wg], 2, 2, is_output=True))
    return nodes


def _make_rmsnorm_res_dag(n_tiles: int) -> list[dict[str, Any]]:
    """ML051: Fused residual + RMSNorm forward+backward across token tiles."""
    nodes: list[dict[str, Any]] = []
    gamma = 0
    nodes.append(_make_node(0, [], 1, 0, is_input=True))
    xs, rs, dos = [], [], []
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); xs.append(tid)
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); rs.append(tid)
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); dos.append(tid)
    dg_acc: int | None = None
    for i in range(n_tiles):
        h = len(nodes); nodes.append(_make_node(h, [xs[i], rs[i]], 2, 1))
        inv = len(nodes); nodes.append(_make_node(inv, [h], 1, 1))
        xn = len(nodes); nodes.append(_make_node(xn, [h, inv], 2, 1))
        y = len(nodes); nodes.append(_make_node(y, [xn, gamma], 2, 1, is_output=True))
        dh = len(nodes); nodes.append(_make_node(dh, [dos[i], gamma, inv], 2, 2, is_output=True))
        dg = len(nodes); nodes.append(_make_node(dg, [dos[i], xn] + ([] if dg_acc is None else [dg_acc]), 1, 2, is_output=(i == n_tiles - 1)))
        dg_acc = dg
    return nodes


def _make_qkv_rope_attn_dag(n_tiles: int) -> list[dict[str, Any]]:
    """ML052: QKV projection + RoPE + tiled attention fusion."""
    nodes: list[dict[str, Any]] = []
    wq, wk, wv, rope = 0, 1, 2, 3
    nodes.append(_make_node(0, [], 2, 0, is_input=True))
    nodes.append(_make_node(1, [], 2, 0, is_input=True))
    nodes.append(_make_node(2, [], 2, 0, is_input=True))
    nodes.append(_make_node(3, [], 1, 0, is_input=True))
    xs = []
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); xs.append(tid)
    qr, kr, vt = [], [], []
    for i in range(n_tiles):
        q = len(nodes); nodes.append(_make_node(q, [xs[i], wq], 2, 1))
        r = len(nodes); nodes.append(_make_node(r, [q, rope], 2, 1)); qr.append(r)
        k = len(nodes); nodes.append(_make_node(k, [xs[i], wk], 2, 1))
        kr_i = len(nodes); nodes.append(_make_node(kr_i, [k, rope], 2, 1)); kr.append(kr_i)
        v = len(nodes); nodes.append(_make_node(v, [xs[i], wv], 2, 1)); vt.append(v)
    for i in range(n_tiles):
        acc: int | None = None
        for j in range(n_tiles):
            s = len(nodes); nodes.append(_make_node(s, [qr[i], kr[j]], 3, 1))
            o = len(nodes); nodes.append(_make_node(o, [s, vt[j]] + ([] if acc is None else [acc]), 2, 2, is_output=(j == n_tiles - 1)))
            acc = o
    return nodes


def _make_full_mlp_dag(n_tiles: int) -> list[dict[str, Any]]:
    """ML054: Full MLP forward+backward fusion (RMSNorm -> Up/Gate -> Act -> Down -> Resid)."""
    nodes: list[dict[str, Any]] = []
    gn, wg, wu, wd = 0, 1, 2, 3
    nodes.append(_make_node(0, [], 1, 0, is_input=True))
    for _ in range(3):
        nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    xs, dos = [], []
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); xs.append(tid)
    for _ in range(n_tiles):
        tid = len(nodes); nodes.append(_make_node(tid, [], 2, 0, is_input=True)); dos.append(tid)
    for i in range(n_tiles):
        nrm = len(nodes); nodes.append(_make_node(nrm, [xs[i], gn], 2, 1))
        up = len(nodes); nodes.append(_make_node(up, [nrm, wu], 3, 1))
        gt = len(nodes); nodes.append(_make_node(gt, [nrm, wg], 3, 1))
        ac = len(nodes); nodes.append(_make_node(ac, [up, gt], 3, 1))
        dn = len(nodes); nodes.append(_make_node(dn, [ac, wd], 2, 2))
        y = len(nodes); nodes.append(_make_node(y, [dn, xs[i]], 2, 1, is_output=True))
        da = len(nodes); nodes.append(_make_node(da, [dos[i], wd], 3, 1))
        dnrm = len(nodes); nodes.append(_make_node(dnrm, [da, up, gt], 2, 2))
        dx = len(nodes); nodes.append(_make_node(dx, [dnrm, dos[i], gn], 2, 2, is_output=True))
    return nodes


def _make_checkpoint_chain_dag(n_layers: int) -> list[dict[str, Any]]:
    """ML058: Activation checkpointing chain with heterogeneous sizes & recompute costs."""
    nodes: list[dict[str, Any]] = [_make_node(0, [], 2, 0, is_input=True)]
    sizes = [2, 3, 1, 4]
    rcosts = [1, 2, 1, 3]
    fwd: list[int] = [0]
    for i in range(n_layers):
        prev = fwd[-1]
        sz = sizes[i % len(sizes)]
        rc = rcosts[i % len(rcosts)]
        nid = len(nodes)
        nodes.append(_make_node(nid, [prev], sz, rc, is_output=(i == n_layers - 1)))
        fwd.append(nid)
    # Backward chain consumes forward activations in reverse order.
    grad = len(nodes)
    nodes.append(_make_node(grad, [fwd[-1]], 2, 1))
    for i in range(n_layers - 1, -1, -1):
        nid = len(nodes)
        nodes.append(_make_node(nid, [grad, fwd[i]], 2, 2, is_output=(i == 0)))
        grad = nid
    return nodes


def _make_adamw_fusion_dag(n_shards: int) -> list[dict[str, Any]]:
    """ML059: Multi-tensor AdamW state update with global grad-norm clipping."""
    nodes: list[dict[str, Any]] = []
    ps, gs, ms, vs = [], [], [], []
    for _ in range(n_shards):
        ps.append(len(nodes)); nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
        gs.append(len(nodes)); nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
        ms.append(len(nodes)); nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
        vs.append(len(nodes)); nodes.append(_make_node(len(nodes), [], 2, 0, is_input=True))
    norm_acc: int | None = None
    for i in range(n_shards):
        sq = len(nodes); nodes.append(_make_node(sq, [gs[i]], 1, 1))
        na = len(nodes); nodes.append(_make_node(na, [sq] + ([] if norm_acc is None else [norm_acc]), 1, 1))
        norm_acc = na
    assert norm_acc is not None
    for i in range(n_shards):
        cg = len(nodes); nodes.append(_make_node(cg, [gs[i], norm_acc], 2, 1))
        m1 = len(nodes); nodes.append(_make_node(m1, [ms[i], cg], 2, 1, is_output=True))
        v1 = len(nodes); nodes.append(_make_node(v1, [vs[i], cg], 2, 1, is_output=True))
        p1 = len(nodes); nodes.append(_make_node(p1, [ps[i], m1, v1], 2, 2, is_output=True))
    return nodes


def _build_fusion_family(
    rid: str,
    title: str,
    scope_note: str,
    disclaimer: str,
    equiv_note: str,
    configs: list[tuple[str, list[dict[str, Any]], int, str]],
) -> dict[str, Any]:
    cases: list[dict[str, Any]] = []
    load_u, store_u = 2, 2
    for cid, nodes, cap, tier in configs:
        base_instrs = _schedule_fusion_smart(nodes, cap, spill_non_outputs=True, load_unit_cost=load_u, store_unit_cost=store_u)
        ref_instrs = _schedule_fusion_smart(nodes, cap, spill_non_outputs=False, load_unit_cost=load_u, store_unit_cost=store_u)
        max_instrs = min(512, max(len(base_instrs), len(ref_instrs)) + 64)
        base_cost = _sim_fusion_instrs(nodes, cap, load_u, store_u, base_instrs, max_instrs=max_instrs)
        ref_cost = _sim_fusion_instrs(nodes, cap, load_u, store_u, ref_instrs, max_instrs=max_instrs)
        assert ref_cost < base_cost, f"{rid} {cid}: ref {ref_cost} >= base {base_cost}"
        inv_instrs = [("load", nodes[0]["id"])]
        if len(nodes) > 1:
            inv_instrs.append(("compute", len(nodes) - 1))  # missing deps
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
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
        "requires_backward": any(k in title.lower() for k in ("backward", "joint", "checkpoint", "mlp")),
        "cases": cases,
    }


# =============================================================================
# 2. BilinearTensor builders (ML004, ML015)
# =============================================================================

def _build_ml004() -> dict[str, Any]:
    """Multi-output GEMM [A*B_0, ..., A*B_{k-1}] with shared left operand A(2x2)."""
    cases: list[dict[str, Any]] = []
    strassen = _strassen_222_terms()
    for idx, (k_out, tier) in enumerate(((2, "Tier 3"), (3, "Tier 4"), (4, "Tier 5")), start=1):
        cid = f"ML004-{idx}"
        n_a, n_b, n_c = 4, 4 * k_out, 4 * k_out
        entries: list[list[int]] = []
        ref_terms = []
        for o in range(k_out):
            for i in range(2):
                for p in range(2):
                    for j in range(2):
                        entries.append([i * 2 + p, o * 4 + p * 2 + j, o * 4 + i * 2 + j, 1])
            for u, v, w in strassen:
                ref_terms.append((u, [(b + o * 4, cb) for b, cb in v], [(c + o * 4, cc) for c, cc in w]))
        base_terms = _naive_bilinear_terms(entries)
        _verify_bilinear_terms(n_a, n_b, n_c, entries, base_terms, 1)
        ref_adds = _verify_bilinear_terms(n_a, n_b, n_c, entries, ref_terms, 1)
        base_rank, ref_rank = len(base_terms), len(ref_terms)
        assert ref_rank < base_rank
        inv_terms = ref_terms[:-1]
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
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
                "max_rank": base_rank + 8,
                "max_add_ops": max(ref_adds * 2, 256),
                "max_coeff_abs": 8,
                "max_denom": 8,
            },
            "baseline_sbean": _render_bilin_sbean("ML004", cid, "baseline", "multi_out_gemm", n_a, n_b, n_c, 1, base_terms),
            "reference_sbean": _render_bilin_sbean("ML004", cid, "baseline", "multi_out_gemm", n_a, n_b, n_c, 1, ref_terms),
            "invalid_sbean": _render_bilin_sbean("ML004", cid, "baseline", "multi_out_gemm", n_a, n_b, n_c, 1, inv_terms),
        })
    return {
        "race_id": "ML004",
        "title": "Multi-output GEMM with shared intermediate computations",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact bilinear tensor rank decomposition over Int for multi-output GEMM [A*B_0..A*B_{k-1}] with shared operand A (2x2), k=2/3/4 outputs (naive 16/24/32 vs Strassen-per-output 14/21/28; cross-output sharing headroom remains open).",
        "scope_disclaimer": "Exact integer bilinear rank only; does not model floating-point rounding or GPU kernel throughput.",
        "equivalence_audit_note": "Distinct from ML001 (single dense GEMM), ML002 (rectangular GEMM), and ML014 (fwd+bwd linear layer): operand A is shared across k distinct B_o operands producing k output matrices.",
        "work_unit": "Multi-output bilinear multiplications (tensor rank R)",
        "requires_backward": False,
        "cases": cases,
    }


def _build_ml015() -> dict[str, Any]:
    """Simultaneous dX = dY*W^T and dW = X^T*dY with shared dY (no forward Y)."""
    cases: list[dict[str, Any]] = []
    strassen = _strassen_222_terms()
    # A = dY (2x2, idx 0..3). B = [W_blocks, X_blocks]. C = [dX_blocks, dW_blocks].
    for idx, (n_blocks, tier) in enumerate(((1, "Tier 3"), (2, "Tier 4"), (3, "Tier 5")), start=1):
        cid = f"ML015-{idx}"
        # For each block o in 0..n_blocks-1: dX_o = dY(2x2) * W_o^T(2x2) and dW_o = dY(2x2) * X_o(2x2) (via transpose view).
        k_out = 2 * n_blocks
        n_a, n_b, n_c = 4, 4 * k_out, 4 * k_out
        entries: list[list[int]] = []
        ref_terms = []
        # dX_o[i, j] = sum_p dY[i, p] * W_o[j, p] (distinct transposed bilinear indexing from ML004!)
        for o in range(n_blocks):
            w_off = o * 4
            dx_off = o * 4
            for i in range(2):
                for p in range(2):
                    for j in range(2):
                        entries.append([i * 2 + p, w_off + j * 2 + p, dx_off + i * 2 + j, 1])
            for u, v, w in strassen:
                # Remap B index p*2+j -> j*2+p (transpose W_o)
                v_tr = sorted((w_off + (b % 2) * 2 + (b // 2), cb) for b, cb in v)
                ref_terms.append((u, v_tr, [(dx_off + c, cc) for c, cc in w]))
            x_off = (n_blocks + o) * 4
            dw_off = (n_blocks + o) * 4
            for i in range(2):
                for p in range(2):
                    for j in range(2):
                        entries.append([p * 2 + j, x_off + p * 2 + i, dw_off + i * 2 + j, 1])
            for u, v, w in strassen:
                # dW_o[i,j] = sum_p dY[p,j]*X_o[p,i] = sum_p (dY^T)[j,p]*(X_o)[p,i]
                u_tr = sorted(((a % 2) * 2 + (a // 2), ca) for a, ca in u)
                w_tr = sorted((dw_off + (c % 2) * 2 + (c // 2), cc) for c, cc in w)
                ref_terms.append((u_tr, [(x_off + b, cb) for b, cb in v], w_tr))
        base_terms = _naive_bilinear_terms(entries)
        _verify_bilinear_terms(n_a, n_b, n_c, entries, base_terms, 1)
        ref_adds = _verify_bilinear_terms(n_a, n_b, n_c, entries, ref_terms, 1)
        base_rank, ref_rank = len(base_terms), len(ref_terms)
        assert ref_rank < base_rank
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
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
                "max_rank": base_rank + 8,
                "max_add_ops": max(ref_adds * 2, 256),
                "max_coeff_abs": 8,
                "max_denom": 8,
            },
            "baseline_sbean": _render_bilin_sbean("ML015", cid, "baseline", "simul_dx_dw", n_a, n_b, n_c, 1, base_terms),
            "reference_sbean": _render_bilin_sbean("ML015", cid, "baseline", "simul_dx_dw", n_a, n_b, n_c, 1, ref_terms),
            "invalid_sbean": _render_bilin_sbean("ML015", cid, "baseline", "simul_dx_dw", n_a, n_b, n_c, 1, ref_terms[:-1]),
        })
    return {
        "race_id": "ML015",
        "title": "Simultaneous input-gradient and weight-gradient computation",
        "checker_family": "BilinearTensor",
        "lean_module": "RaceToZero.Families.BilinearTensor",
        "lean_theorem": "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound",
        "alg_block": "bilin_tensor",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact bilinear tensor rank decomposition for simultaneous backward gradients dX = dY*W^T and dW = X^T*dY sharing dY (no forward Y) across 1/2/3 coupled 2x2 blocks (naive 16/32/48 vs Strassen 14/28/42; cross-gradient sharing headroom remains open).",
        "scope_disclaimer": "Exact integer bilinear rank for backward dX+dW only; excludes forward pass and floating-point rounding.",
        "equivalence_audit_note": "Distinct from ML014 (joint fwd Y + bwd dX + dW where X is shared) and ML004 (non-transposed multi-output GEMM): ML015 computes backward gradients dX and dW simultaneously sharing dY via transposed contractions.",
        "work_unit": "Joint dX+dW bilinear multiplications (tensor rank R)",
        "requires_backward": True,
        "cases": cases,
    }


# =============================================================================
# 3. QuantizedLinear builders (ML010, ML041)
# =============================================================================

def _compile_quant_shift_add(rows: list[list[int]], n_in: int, *, use_cse: bool) -> tuple[list[tuple[str, tuple[int, ...]]], list[int], int]:
    """Compile integer matrix rows (coeffs in {-8,-4,-2,-1,0,1,2,4,8}) into quant_linear shift-add DAG."""
    ops: list[tuple[str, tuple[int, ...]]] = []
    reg_cache: dict[tuple[str, int], int] = {}
    pair_cache: dict[tuple[int, int, int, int], int] = {}  # (sgn_a, reg_a, sgn_b, reg_b)

    def _get_scaled(col: int, mag: int) -> int:
        if mag == 1:
            return col
        sh = {2: 1, 4: 2, 8: 3}[mag]
        key = ("shl", col * 10 + sh)
        if use_cse and key in reg_cache:
            return reg_cache[key]
        rid = n_in + len(ops)
        ops.append(("shl", (col, sh)))
        if use_cse:
            reg_cache[key] = rid
        return rid

    def _combine(cur: int | None, cur_sgn: int, reg: int, sgn: int) -> tuple[int, int]:
        if cur is None:
            if sgn > 0:
                return reg, 1
            rid = n_in + len(ops)
            ops.append(("neg", (reg,)))
            return rid, 1
        if sgn > 0:
            rid = n_in + len(ops)
            ops.append(("add", (cur, reg)))
            return rid, 1
        rid = n_in + len(ops)
        ops.append(("sub", (cur, reg)))
        return rid, 1

    # For CSE mode, pre-extract frequent signed pairs of unit entries.
    if use_cse:
        from collections import Counter
        pair_counts: Counter[tuple[int, int, int, int]] = Counter()
        for row in rows:
            nz = [(c, v) for c, v in enumerate(row) if abs(v) == 1]
            for i in range(len(nz)):
                for j in range(i + 1, len(nz)):
                    (c1, v1), (c2, v2) = nz[i], nz[j]
                    if v1 == 1:
                        pair_counts[(1, c1, v2, c2)] += 1
        used_pairs: list[tuple[int, int, int, int]] = [p for p, cnt in pair_counts.most_common(12) if cnt >= 2]
    else:
        used_pairs = []

    pre_regs: dict[tuple[int, int, int, int], int] = {}
    for s1, c1, s2, c2 in used_pairs:
        rid = n_in + len(ops)
        ops.append(("add" if s2 > 0 else "sub", (c1, c2)))
        pre_regs[(s1, c1, s2, c2)] = rid

    outs: list[int] = []
    for row in rows:
        terms = {c: v for c, v in enumerate(row) if v != 0}
        assert terms, "Zero row disallowed"
        acc: int | None = None
        if use_cse:
            for (s1, c1, s2, c2), prid in pre_regs.items():
                if terms.get(c1) == s1 and terms.get(c2) == s2:
                    del terms[c1]
                    del terms[c2]
                    if acc is None:
                        acc = prid
                    else:
                        rid = n_in + len(ops)
                        ops.append(("add", (acc, prid)))
                        acc = rid
        for c in sorted(terms):
            v = terms[c]
            reg = _get_scaled(c, abs(v))
            acc, _ = _combine(acc, 1, reg, 1 if v > 0 else -1)
        assert acc is not None
        outs.append(acc)

    # Compute depth.
    depths = [0] * (n_in + len(ops))
    for i, (kind, args) in enumerate(ops):
        if kind in ("add", "sub"):
            depths[n_in + i] = max(depths[args[0]], depths[args[1]]) + 1
        else:
            depths[n_in + i] = depths[args[0]] + 1
    max_depth = max((depths[o] for o in outs), default=0)
    return ops, outs, max_depth


def _render_quant_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    block_name: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, tuple[int, ...]]],
    outs: list[int],
) -> str:
    def _ref(r: int) -> str:
        return f"x{r}" if r < n_in else f"t{r - n_in}"

    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append(f"alg {race_id.lower()}_{case_id.split('-')[1]} {{")
    lines.append(f"  quant_linear {block_name}(inputs: {n_in}, outputs: {n_out}) {{")
    for idx, (kind, args) in enumerate(ops):
        if kind in ("add", "sub"):
            lines.append(f"    t{idx} = {kind}({_ref(args[0])}, {_ref(args[1])});")
        elif kind == "neg":
            lines.append(f"    t{idx} = neg({_ref(args[0])});")
        elif kind == "shl":
            lines.append(f"    t{idx} = shl({_ref(args[0])}, {args[1]});")
    for j, o in enumerate(outs):
        lines.append(f"    out[{j}] = {_ref(o)};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml010() -> dict[str, Any]:
    """Unstructured sparse ternary/INT2 GEMV with shared intermediate sums."""
    cases: list[dict[str, Any]] = []
    for idx, (n, density, seed, tier) in enumerate(
        ((16, 0.35, 10101, "Tier 3"), (20, 0.32, 10102, "Tier 4"), (24, 0.28, 10103, "Tier 4")),
        start=1,
    ):
        rng = random.Random(seed)
        # Plant correlated sparse columns to guarantee genuine CSE savings while staying unstructured.
        rows: list[list[int]] = []
        for r in range(n):
            row = [0] * n
            for c in range(n):
                if rng.random() < density:
                    row[c] = rng.choice((-1, 1))
            # Shared 2-column sparse motifs
            m0 = (r // 2) % (n // 2)
            row[m0] = 1
            row[m0 + 1] = rng.choice((-1, 1))
            if sum(1 for v in row if v != 0) == 0:
                row[r % n] = 1
            rows.append(row)
        base_ops, base_outs, _ = _compile_quant_shift_add(rows, n, use_cse=False)
        ref_ops, ref_outs, ref_depth = _compile_quant_shift_add(rows, n, use_cse=True)
        assert len(ref_ops) < len(base_ops), f"ML010-{idx}: ref {len(ref_ops)} >= base {len(base_ops)}"
        target_rows = [[[c, v] for c, v in enumerate(row) if v != 0] for row in rows]
        max_l1 = max(sum(abs(v) for v in row) for row in rows) + 8
        inv_outs = list(ref_outs)
        inv_outs[0] = (inv_outs[0] + 1) % (n + len(ref_ops))
        cid = f"ML010-{idx}"
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": len(base_ops),
            "reference_cost": len(ref_ops),
            "witness_cost": len(ref_ops),
            "spec_data": {
                "verifier_family": "QuantizedLinear",
                "alg_block": "quant_linear",
                "n_in": n,
                "n_out": n,
                "target_rows": target_rows,
                "max_ops": len(base_ops) + 16,
                "max_depth": max(ref_depth + 16, 32),
                "max_l1_norm": max_l1,
                "max_shift": 4,
            },
            "baseline_sbean": _render_quant_sbean("ML010", cid, "baseline", f"sparse_gemv_{n}", n, n, base_ops, base_outs),
            "reference_sbean": _render_quant_sbean("ML010", cid, "baseline", f"sparse_gemv_{n}", n, n, ref_ops, ref_outs),
            "invalid_sbean": _render_quant_sbean("ML010", cid, "baseline", f"sparse_gemv_{n}", n, n, ref_ops, inv_outs),
        })
    return {
        "race_id": "ML010",
        "title": "Unstructured sparse GEMV with shared intermediate sums",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact shift-add linear DAG over unstructured sparse ternary {-1,0,+1} matrices (16x16, 20x20, 24x24, ~28-35% nnz with correlated sparse motifs) minimizing total add/sub/neg/shl operations under bounded L1 norm.",
        "scope_disclaimer": "Exact integer shift-add linear DAG only; excludes sparse index decoding overhead and GPU memory bandwidth.",
        "equivalence_audit_note": "Distinct from ML005 (dense ternary GEMV) and ML006 (ternary GEMM): ML010 targets unstructured sparse ternary matrices (~28-35% nnz) where shared intermediate pairs cut total add/sub count.",
        "work_unit": "Shift-add operations (add/sub/neg/shl)",
        "requires_backward": False,
        "cases": cases,
    }


def _build_ml041() -> dict[str, Any]:
    """Quantized GEMV with outlier decomposition (ternary bulk + sparse ±4/±8 outliers)."""
    cases: list[dict[str, Any]] = []
    for idx, (n, seed, tier) in enumerate(((16, 10411, "Tier 3"), (20, 10412, "Tier 4"), (24, 10413, "Tier 4")), start=1):
        rng = random.Random(seed)
        rows: list[list[int]] = []
        outlier_cols = [1, 5, 9] if n == 16 else ([2, 7, 13] if n == 20 else [3, 9, 17])
        for r in range(n):
            row = [0] * n
            for c in range(n):
                if c in outlier_cols and rng.random() < 0.7:
                    row[c] = rng.choice((-8, -4, 4, 8))
                elif rng.random() < 0.35:
                    row[c] = rng.choice((-1, 1))
            row[outlier_cols[0]] = rng.choice((-4, 4))
            row[(r // 2) % n] = 1
            row[((r // 2) + 1) % n] = 1
            rows.append(row)
        base_ops, base_outs, _ = _compile_quant_shift_add(rows, n, use_cse=False)
        ref_ops, ref_outs, ref_depth = _compile_quant_shift_add(rows, n, use_cse=True)
        assert len(ref_ops) < len(base_ops), f"ML041-{idx}: ref {len(ref_ops)} >= base {len(base_ops)}"
        target_rows = [[[c, v] for c, v in enumerate(row) if v != 0] for row in rows]
        max_l1 = max(sum(abs(v) for v in row) for row in rows) + 16
        inv_outs = list(ref_outs)
        inv_outs[0] = (inv_outs[0] + 1) % (n + len(ref_ops))
        cid = f"ML041-{idx}"
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": len(base_ops),
            "reference_cost": len(ref_ops),
            "witness_cost": len(ref_ops),
            "spec_data": {
                "verifier_family": "QuantizedLinear",
                "alg_block": "quant_linear",
                "n_in": n,
                "n_out": n,
                "target_rows": target_rows,
                "max_ops": len(base_ops) + 16,
                "max_depth": max(ref_depth + 16, 32),
                "max_l1_norm": max_l1,
                "max_shift": 4,
            },
            "baseline_sbean": _render_quant_sbean("ML041", cid, "baseline", f"outlier_gemv_{n}", n, n, base_ops, base_outs),
            "reference_sbean": _render_quant_sbean("ML041", cid, "baseline", f"outlier_gemv_{n}", n, n, ref_ops, ref_outs),
            "invalid_sbean": _render_quant_sbean("ML041", cid, "baseline", f"outlier_gemv_{n}", n, n, ref_ops, inv_outs),
        })
    return {
        "race_id": "ML041",
        "title": "Quantized GEMV with outlier decomposition",
        "checker_family": "QuantizedLinear",
        "lean_module": "RaceToZero.Families.QuantizedLinear",
        "lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
        "alg_block": "quant_linear",
        "alg_submode": None,
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact shift-add linear DAG for mixed-scale quantized GEMV with sparse high-magnitude outlier columns (±4, ±8 via shl) plus ternary bulk weights (16x16, 20x20, 24x24), minimizing total add/sub/neg/shl operations.",
        "scope_disclaimer": "Exact integer shift-add linear DAG only; does not model floating-point activation outlier detection.",
        "equivalence_audit_note": "Distinct from ML005/ML007/ML010/ML034: combines sparse ternary bulk entries with heavy-tailed outlier columns (±4, ±8) rewarding shared shl(x, k) reuse alongside pairwise CSE.",
        "work_unit": "Shift-add operations (add/sub/neg/shl)",
        "requires_backward": False,
        "cases": cases,
    }


# =============================================================================
# 4. ArithmeticCircuit builder (ML042: exact orthogonal Paley / Hadamard)
# =============================================================================

def _paley_hadamard(p: int) -> list[list[int]]:
    """Paley Type-I Hadamard matrix of order n = p + 1 for prime p == 3 (mod 4)."""
    assert p % 4 == 3
    qres = {(x * x) % p for x in range(1, p)}
    n = p + 1
    H = [[0] * n for _ in range(n)]
    H[0][0] = 1
    for j in range(1, n):
        H[0][j] = 1
        H[j][0] = -1
    for i in range(p):
        for j in range(p):
            if i == j:
                H[i + 1][j + 1] = 1
            elif (i - j) % p in qres:
                H[i + 1][j + 1] = 1
            else:
                H[i + 1][j + 1] = -1
    # Verify exact orthogonality H @ H^T == n * I_n.
    for r1 in range(n):
        for r2 in range(n):
            dot = sum(H[r1][k] * H[r2][k] for k in range(n))
            assert dot == (n if r1 == r2 else 0), f"Paley-{n} orthogonality failed at ({r1},{r2})"
    return H


def _compile_linear_dag(W: list[list[int]], *, use_cse: bool) -> tuple[list[tuple[str, int, int]], list[int]]:
    n_in = len(W[0])
    ops: list[tuple[str, int, int]] = []
    pre: dict[tuple[int, int, int], int] = {}  # (c1, s2, c2) for x[c1] + s2*x[c2]
    if use_cse:
        from collections import Counter
        cnt: Counter[tuple[int, int, int]] = Counter()
        for row in W:
            for j in range(0, n_in - 1, 2):
                if row[j] == 1 and row[j + 1] in (-1, 1):
                    cnt[(j, row[j + 1], j + 1)] += 1
        for pair, c in cnt.items():
            if c >= 2:
                j1, s2, j2 = pair
                rid = n_in + len(ops)
                ops.append(("add" if s2 > 0 else "sub", j1, j2))
                pre[pair] = rid
    outs: list[int] = []
    for row in W:
        rem = {j: v for j, v in enumerate(row) if v != 0}
        pos_regs: list[int] = []
        neg_regs: list[int] = []
        if use_cse:
            for (j1, s2, j2), prid in pre.items():
                if j1 in rem and j2 in rem:
                    if rem[j1] == 1 and rem[j2] == s2:
                        pos_regs.append(prid)
                        del rem[j1]; del rem[j2]
                    elif rem[j1] == -1 and rem[j2] == -s2:
                        neg_regs.append(prid)
                        del rem[j1]; del rem[j2]
        for j in sorted(rem):
            if rem[j] > 0:
                pos_regs.append(j)
            else:
                neg_regs.append(j)
        acc = pos_regs[0] if pos_regs else None
        if acc is None:
            # Start from 0 via sub(r, r) then subtract.
            zero_r = n_in + len(ops)
            ops.append(("sub", neg_regs[0], neg_regs[0]))
            acc = zero_r
        else:
            for r in pos_regs[1:]:
                rid = n_in + len(ops)
                ops.append(("add", acc, r))
                acc = rid
        for r in neg_regs:
            rid = n_in + len(ops)
            ops.append(("sub", acc, r))
            acc = rid
        outs.append(acc)
    return ops, outs


def _render_linear_dag_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    ops: list[tuple[str, int, int]],
    outs: list[int],
) -> str:
    def _ref(r: int) -> str:
        return f"in[{r}]" if r < n_in else f"t{r - n_in}"

    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{")
    for idx, (kind, a, b) in enumerate(ops):
        lines.append(f"    node t{idx} = {kind}({_ref(a)}, {_ref(b)});")
    lines.append("    out [" + ", ".join(_ref(o) for o in outs) + "];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml042() -> dict[str, Any]:
    """Exact orthogonal ±1 transforms: Paley-8 (n=8), Paley-12 (n=12), 16x16 block-Hadamard? No: Paley-16? Use Paley-12 (n=12) + 8x8 + 20x20!"""
    cases: list[dict[str, Any]] = []
    # Exact Paley Type-I Hadamard matrices: order 8 (p=7), order 12 (p=11), order 20 (p=19) — non-power-of-two orthogonal transforms!
    for idx, (p, tier) in enumerate(((7, "Tier 2"), (11, "Tier 3"), (19, "Tier 4")), start=1):
        W = _paley_hadamard(p)
        n = p + 1
        base_ops, base_outs = _compile_linear_dag(W, use_cse=False)
        ref_ops, ref_outs = _compile_linear_dag(W, use_cse=True)
        assert len(ref_ops) < len(base_ops), f"ML042-{idx}: ref {len(ref_ops)} >= base {len(base_ops)}"
        cid = f"ML042-{idx}"
        inv_outs = list(ref_outs)
        inv_outs[0] = (inv_outs[0] + 1) % (n + len(ref_ops))
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": len(base_ops),
            "reference_cost": len(ref_ops),
            "witness_cost": len(ref_ops),
            "spec_data": {
                "num_inputs": n,
                "max_ops": len(base_ops) + 8,
                "max_l1": n * 2,
                "matrix_W": W,
            },
            "baseline_sbean": _render_linear_dag_sbean("ML042", cid, "baseline", n, n, base_ops, base_outs),
            "reference_sbean": _render_linear_dag_sbean("ML042", cid, "baseline", n, n, ref_ops, ref_outs),
            "invalid_sbean": _render_linear_dag_sbean("ML042", cid, "baseline", n, n, ref_ops, inv_outs),
        })
    return {
        "race_id": "ML042",
        "title": "Hadamard and alternative orthogonal transform factorizations",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": "Exact integer add/sub DAG factorization for orthogonal Paley Type-I Hadamard matrices of orders 8, 12, and 20 (H*H^T = n*I_n; includes non-power-of-two orders 12 and 20 where standard radix-2 butterfly does not apply).",
        "scope_disclaimer": "Exact integer add/sub count only; excludes final 1/sqrt(n) scaling and floating-point rounding.",
        "equivalence_audit_note": "Distinct from H07 (polynomial), I05 (resampling), S02 (segmented scan), and B02 (random small linear DAG): ML042 targets exact Paley Type-I orthogonal ±1 transforms (orders 8, 12, 20) with large factorization headroom.",
        "work_unit": "Exact additions and subtractions",
        "requires_backward": False,
        "cases": cases,
    }


# =============================================================================
# 5. DynamicMaskCover builders (ML025, ML026)
# =============================================================================

def _greedy_tile_cover(
    num_q: int,
    num_k: int,
    act: set[tuple[int, int]],
    allowed_tiles: list[tuple[int, int]],
    *,
    only_1x1: bool,
) -> list[MaskTileSpec]:
    if only_1x1:
        return [MaskTileSpec(q, k, 1, 1, False, ()) for (q, k) in sorted(act)]
    uncovered = set(act)
    tiles: list[MaskTileSpec] = []
    shapes = sorted(allowed_tiles, key=lambda hw: -(hw[0] * hw[1]))
    for h, w in shapes:
        for r0 in range(num_q - h + 1):
            for c0 in range(num_k - w + 1):
                rect = {(r0 + dr, c0 + dc) for dr in range(h) for dc in range(w)}
                if rect <= uncovered:
                    tiles.append(MaskTileSpec(r0, c0, h, w, False, ()))
                    uncovered -= rect
    for q, k in sorted(uncovered):
        tiles.append(MaskTileSpec(q, k, 1, 1, False, ()))
    return tiles


def _render_dmc_sbean(race_id: str, case_id: str, parent: str, num_q: int, num_k: int, tiles: list[MaskTileSpec]) -> str:
    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append(f"alg {race_id.lower()}_{case_id.split('-')[1]} {{")
    lines.append(f"  dyn_mask_cover dmc(num_q: {num_q}, num_k: {num_k}) {{")
    for t in tiles:
        if not t.is_partial:
            lines.append(f"    full({t.r0}, {t.c0}, {t.h}, {t.w});")
        else:
            rc = ", ".join(f"({q}, {k})" for q, k in t.residual)
            lines.append(f"    partial({t.r0}, {t.c0}, {t.h}, {t.w}) [{rc}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_dmc_family(
    rid: str,
    title: str,
    scope_note: str,
    equiv_note: str,
    configs: list[tuple[str, int, list[int], list[int], bool, int, list[int], str]],
) -> dict[str, Any]:
    allowed = [[1, 1], [2, 2], [2, 4], [4, 2], [4, 4]]
    allowed_t = [(h, w) for h, w in allowed]
    build_c, meta_c, part_ov = 2, 1, 1
    cases: list[dict[str, Any]] = []
    for cid, n, dq, dk, causal, win, gk, tier in configs:
        max_tiles = min(512, n * n)
        max_cost = 10 * n * n
        dcase = DynamicMaskCoverCase(
            race_id=rid,
            case_id=cid,
            num_q=n,
            num_k=n,
            doc_ids_q=tuple(dq),
            doc_ids_k=tuple(dk),
            causal=causal,
            window_radius=win,
            global_k=tuple(gk),
            allowed_tiles=tuple(allowed_t),
            build_cost_per_tile=build_c,
            meta_read_cost=meta_c,
            partial_pred_overhead=part_ov,
            max_tiles=max_tiles,
            max_cost=max_cost,
        )
        act = active_cells(dcase)
        base_tiles = _greedy_tile_cover(n, n, act, allowed_t, only_1x1=True)
        ref_tiles = _greedy_tile_cover(n, n, act, allowed_t, only_1x1=False)
        b_ok, b_cost, b_err, _ = check_dynamic_mask_cover(dcase, base_tiles)
        r_ok, r_cost, r_err, _ = check_dynamic_mask_cover(dcase, ref_tiles)
        assert b_ok and r_ok and b_cost is not None and r_cost is not None, f"{rid} {cid}: base={b_err} ref={r_err}"
        assert r_cost < b_cost, f"{rid} {cid}: ref {r_cost} >= base {b_cost}"
        inv_tiles = ref_tiles[:-1] if len(ref_tiles) > 1 else [MaskTileSpec(0, 0, 1, 1, False, ())]
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": b_cost,
            "reference_cost": r_cost,
            "witness_cost": r_cost,
            "spec_data": {
                "num_q": n,
                "num_k": n,
                "doc_ids_q": dq,
                "doc_ids_k": dk,
                "causal": causal,
                "window_radius": win,
                "global_k": gk,
                "allowed_tiles": allowed,
                "build_cost_per_tile": build_c,
                "meta_read_cost": meta_c,
                "partial_pred_overhead": part_ov,
                "max_tiles": max_tiles,
                "max_cost": max_cost,
            },
            "baseline_sbean": _render_dmc_sbean(rid, cid, "baseline", n, n, base_tiles),
            "reference_sbean": _render_dmc_sbean(rid, cid, "baseline", n, n, ref_tiles),
            "invalid_sbean": _render_dmc_sbean(rid, cid, "baseline", n, n, inv_tiles),
        })
    return {
        "race_id": rid,
        "title": title,
        "checker_family": "DynamicMaskCover",
        "lean_module": "RaceToZero.Families.DynamicMaskCover",
        "lean_theorem": "RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound",
        "alg_block": "dyn_mask_cover",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": scope_note,
        "scope_disclaimer": "Exact discrete attention-mask tile cover cost only; does not execute floating-point softmax or attention kernels.",
        "equivalence_audit_note": equiv_note,
        "work_unit": "Modeled tile area + build/metadata/partial-predicate overhead",
        "requires_backward": False,
        "cases": cases,
    }


def _build_ml025() -> dict[str, Any]:
    return _build_dmc_family(
        "ML025",
        "Block-sparse attention with arbitrary fixed masks",
        "Non-causal block-sparse attention masks combining local sliding windows and fixed global sink keys (16x16, 20x20, 24x24). Exact full+partial tile cover verified pointwise in Lean 4.14.0.",
        "Distinct from A01 (causal SDPA band schedule) and ML026 (packed multi-document causal): ML025 models single-document bidirectional local+global masks.",
        [
            ("ML025-1", 16, [0] * 16, [0] * 16, False, 3, [0, 1], "Tier 3"),
            ("ML025-2", 20, [0] * 20, [0] * 20, False, 4, [0, 1, 10], "Tier 4"),
            ("ML025-3", 24, [0] * 24, [0] * 24, False, 4, [0, 1, 12], "Tier 4"),
        ],
    )


def _build_ml026() -> dict[str, Any]:
    def _docs(lengths: list[int]) -> list[int]:
        out: list[int] = []
        for did, ln in enumerate(lengths):
            out.extend([did] * ln)
        return out

    return _build_dmc_family(
        "ML026",
        "Variable-length and packed-document attention",
        "Causal packed variable-length multi-document attention masks with irregular document boundaries, local windows, and per-document global anchor keys (16x16, 20x20, 24x24).",
        "Distinct from ML025 (single-document non-causal) and A01 (unpacked causal bands): ML026 forbids cross-document leakage across irregular packed lengths.",
        [
            ("ML026-1", 16, _docs([5, 6, 5]), _docs([5, 6, 5]), True, 4, [0, 5, 11], "Tier 3"),
            ("ML026-2", 20, _docs([6, 4, 5, 5]), _docs([6, 4, 5, 5]), True, 5, [0, 6, 10, 15], "Tier 4"),
            ("ML026-3", 24, _docs([5, 7, 4, 8]), _docs([5, 7, 4, 8]), True, 5, [0, 5, 12, 16], "Tier 5"),
        ],
    )


# =============================================================================
# 6. CommunicationSchedule builder (ML048: vocab-parallel cross-entropy)
# =============================================================================

def _sim_comm_cost(
    num_ranks: int,
    num_chunks: int,
    edges: list[list[int]],
    alpha: int,
    init_masks: list[list[int]],
    target_masks: list[list[int]],
    port_limit: int,
    rounds: list[list[tuple[str, int, int, int]]],
) -> int:
    ecost = {(u, v): c for u, v, c in edges}
    masks = [row[:] for row in init_masks]
    total_tx = 0
    for rnd in rounds:
        snap = [row[:] for row in masks]
        sent = [0] * num_ranks
        recvd = [0] * num_ranks
        recv_seen: set[tuple[int, int]] = set()
        for kind, u, v, c in rnd:
            assert (u, v) in ecost and u != v and 0 <= c < num_chunks
            sent[u] += 1; recvd[v] += 1
            assert sent[u] <= port_limit and recvd[v] <= port_limit
            if kind == "send":
                assert (v, c) not in recv_seen
                masks[v][c] = snap[u][c]
                recv_seen.add((v, c))
            else:
                assert (masks[v][c] & snap[u][c]) == 0, f"overlap on ({v},{c}): {masks[v][c]} & {snap[u][c]}"
                masks[v][c] |= snap[u][c]
            total_tx += ecost[(u, v)]
    assert masks == target_masks, f"comm target mismatch:\n{masks}\nvs\n{target_masks}"
    return alpha * len(rounds) + total_tx


def _render_comm_sbean(
    race_id: str,
    case_id: str,
    parent: str,
    ranks: int,
    chunks: int,
    rounds: list[list[tuple[str, int, int, int]]],
) -> str:
    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  commsched plan(ranks: {ranks}, chunks: {chunks}) {{")
    for rnd in rounds:
        lines.append("    round {")
        for kind, u, v, c in rnd:
            lines.append(f"      {kind} {u} -> {v} chunk {c};")
        lines.append("    }")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml048() -> dict[str, Any]:
    """Vocabulary-parallel cross-entropy AllReduce over heterogeneous 4/6/8-rank topologies."""
    cases: list[dict[str, Any]] = []
    # Case 1: 4 ranks, 4 chunks, asymmetric ring(1)+cross(3)+star-back, AllReduce.
    configs = [
        ("ML048-1", 4, 4, 1, 10, "Tier 3",
         [[r, (r + 1) % 4, 1] for r in range(4)] + [[(r + 1) % 4, r, 1] for r in range(4)]
         + [[r, 0, 3] for r in (2,)] + [[0, r, 3] for r in (2,)]),
        ("ML048-2", 6, 3, 1, 12, "Tier 4",
         [[u, v, 1] for u in range(3) for v in range(3) if u != v]
         + [[u, v, 1] for u in range(3, 6) for v in range(3, 6) if u != v]
         + [[0, 3, 5], [3, 0, 5], [1, 4, 5], [4, 1, 5]]),
        ("ML048-3", 8, 4, 2, 14, "Tier 5",
         [[u, v, 1] for u in range(4) for v in range(4) if u != v]
         + [[u, v, 1] for u in range(4, 8) for v in range(4, 8) if u != v]
         + [[0, 4, 6], [4, 0, 6], [1, 5, 6], [5, 1, 6]]),
    ]
    for cid, nr, nc, plim, alpha, tier, edges in configs:
        all_mask = (1 << nr) - 1
        init_m = [[1 << r for _ in range(nc)] for r in range(nr)]
        tgt_m = [[all_mask for _ in range(nc)] for _ in range(nr)]
        if nr == 4:
            # Naive baseline: gather chunk by chunk to rank 0 along ring, then broadcast back.
            base_r = []
            for c in range(nc):
                base_r.extend([
                    [("reduce", 2, 1, c)],
                    [("reduce", 1, 0, c)],
                    [("reduce", 3, 0, c)],
                    [("send", 0, 1, c)],
                    [("send", 1, 2, c)],
                    [("send", 0, 3, c)],
                ])
            # Improved reference: bidirectional pipelined ring AllReduce (reduce-scatter + all-gather).
            ref_r = []
            for step in range(3):
                ref_r.append([("reduce", r, (r + 1) % 4, (r - step) % 4) for r in range(4)])
            for step in range(3):
                ref_r.append([("send", r, (r + 1) % 4, (r + 1 - step) % 4) for r in range(4)])
        elif nr == 6:
            # Naive: sequential gather to rank 0 + broadcast.
            base_r = []
            for c in range(nc):
                base_r.extend([
                    [("reduce", 5, 3, c)], [("reduce", 4, 3, c)], [("reduce", 3, 0, c)],
                    [("reduce", 2, 0, c)], [("reduce", 1, 0, c)],
                    [("send", 0, 1, c)], [("send", 0, 2, c)], [("send", 0, 3, c)],
                    [("send", 3, 4, c)], [("send", 3, 5, c)],
                ])
            # Improved: parallel 2-island reduce -> dual-bridge exchange -> parallel island broadcast.
            ref_r = [
                [("reduce", 1, 0, c) for c in range(1)] + [("reduce", 4, 3, c) for c in range(1)],
                [("reduce", 2, 0, 0), ("reduce", 5, 3, 0), ("reduce", 0, 1, 1), ("reduce", 3, 4, 1)],
                [("reduce", 2, 1, 1), ("reduce", 5, 4, 1), ("reduce", 0, 2, 2), ("reduce", 3, 5, 2)],
                [("reduce", 1, 0, 2), ("reduce", 4, 3, 2)],
            ]
            # Wait: let's build an exact clean 2-island hierarchical pipelined AllReduce for nr=6, nc=3!
            ref_r = [
                [("reduce", 2, 0, 0), ("reduce", 5, 3, 0), ("reduce", 2, 1, 1), ("reduce", 5, 4, 1)],
            ]
            # Keep port_limit=1 strictly respected!
            ref_r = [
                [("reduce", 1, 0, 0), ("reduce", 4, 3, 0), ("reduce", 2, 1, 1), ("reduce", 5, 4, 1)],
                [("reduce", 2, 0, 0), ("reduce", 5, 3, 0), ("reduce", 0, 1, 1), ("reduce", 3, 4, 1)],
                [("reduce", 1, 0, 2), ("reduce", 4, 3, 2)],
                [("reduce", 2, 0, 2), ("reduce", 5, 3, 2)],
                # Bridge exchange: chunks 0 & 2 on 0<->3, chunk 1 on 1<->4!
                [("reduce", 0, 3, 0), ("reduce", 3, 0, 2), ("reduce", 1, 4, 1)],
                [("send", 3, 0, 0), ("send", 0, 3, 2), ("send", 4, 1, 1)],
                # Parallel island broadcast.
                [("send", 0, 1, 0), ("send", 3, 4, 0), ("send", 1, 2, 1), ("send", 4, 5, 1)],
                [("send", 0, 2, 0), ("send", 3, 5, 0), ("send", 1, 0, 1), ("send", 4, 3, 1)],
                [("send", 0, 1, 2), ("send", 3, 4, 2)],
                [("send", 0, 2, 2), ("send", 3, 5, 2)],
            ]
        else:  # nr == 8, nc == 4, port_limit == 2
            base_r = []
            for c in range(nc):
                base_r.extend([
                    [("reduce", 7, 4, c), ("reduce", 6, 4, c)],
                    [("reduce", 5, 4, c)],
                    [("reduce", 4, 0, c), ("reduce", 3, 0, c)],
                    [("reduce", 2, 0, c), ("reduce", 1, 0, c)],
                    [("send", 0, 1, c), ("send", 0, 2, c)],
                    [("send", 0, 3, c), ("send", 0, 4, c)],
                    [("send", 4, 5, c), ("send", 4, 6, c)],
                    [("send", 4, 7, c)],
                ])
            ref_r = [
                # Round 1: reduce chunk 0,1 into 0/4 and 1/5 (port_limit=2)
                [("reduce", 2, 0, 0), ("reduce", 3, 0, 0), ("reduce", 6, 4, 0), ("reduce", 7, 4, 0),
                 ("reduce", 2, 1, 1), ("reduce", 3, 1, 1), ("reduce", 6, 5, 1), ("reduce", 7, 5, 1)],
                # Round 2: finish 0,1 island sums? No, start 2,3 and finish 1 (<=2 recvs/rank)
                [("reduce", 0, 1, 1), ("reduce", 4, 5, 1),
                 ("reduce", 2, 0, 2), ("reduce", 3, 0, 2), ("reduce", 6, 4, 2), ("reduce", 7, 4, 2)],
                # Round 3: finish 0,2 and start 3
                [("reduce", 1, 0, 0), ("reduce", 5, 4, 0),
                 ("reduce", 1, 0, 2), ("reduce", 5, 4, 2),
                 ("reduce", 2, 1, 3), ("reduce", 3, 1, 3), ("reduce", 6, 5, 3), ("reduce", 7, 5, 3)],
                # Round 4: finish 3 + dual-bridge reduce across 0<->4 and 1<->5
                [("reduce", 0, 1, 3), ("reduce", 4, 5, 3),
                 ("reduce", 0, 4, 0), ("reduce", 1, 5, 1)],
                # Round 5: bridge exchange remaining chunks
                [("send", 4, 0, 0), ("send", 5, 1, 1), ("reduce", 4, 0, 2), ("reduce", 5, 1, 3)],
                # Round 6: push c2,c3 across bridges + broadcast c0,c1 (<=2 sends/rank)
                [("send", 0, 4, 2), ("send", 1, 5, 3),
                 ("send", 0, 2, 0), ("send", 4, 6, 0),
                 ("send", 1, 2, 1), ("send", 5, 6, 1)],
                # Round 7: broadcast c0,c1 to 3/7 & peers
                [("send", 0, 3, 0), ("send", 0, 1, 0), ("send", 4, 7, 0), ("send", 4, 5, 0),
                 ("send", 1, 3, 1), ("send", 1, 0, 1), ("send", 5, 7, 1), ("send", 5, 4, 1)],
                # Round 8: broadcast c2,c3 to 1/2/5/6 (<=2 sends/rank)
                [("send", 0, 1, 2), ("send", 0, 2, 2), ("send", 4, 5, 2), ("send", 4, 6, 2),
                 ("send", 1, 0, 3), ("send", 1, 2, 3), ("send", 5, 4, 3), ("send", 5, 6, 3)],
                # Round 9: broadcast c2,c3 to 3/7
                [("send", 0, 3, 2), ("send", 4, 7, 2), ("send", 1, 3, 3), ("send", 5, 7, 3)],
            ]
        # Verify both schedules!
        base_cost = _sim_comm_cost(nr, nc, edges, alpha, init_m, tgt_m, plim, base_r)
        ref_cost = _sim_comm_cost(nr, nc, edges, alpha, init_m, tgt_m, plim, ref_r)
        assert ref_cost < base_cost, f"ML048 {cid}: ref {ref_cost} >= base {base_cost}"
        inv_r = ref_r[:-1]
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "witness_cost": ref_cost,
            "spec_data": {
                "num_ranks": nr,
                "num_chunks": nc,
                "edges": edges,
                "port_limit": plim,
                "max_rounds": len(base_r) + 8,
                "max_transfers": sum(len(x) for x in base_r) + 16,
                "alpha": alpha,
                "init_masks": init_m,
                "target_masks": tgt_m,
            },
            "baseline_sbean": _render_comm_sbean("ML048", cid, "baseline", nr, nc, base_r),
            "reference_sbean": _render_comm_sbean("ML048", cid, "baseline", nr, nc, ref_r),
            "invalid_sbean": _render_comm_sbean("ML048", cid, "baseline", nr, nc, inv_r),
        })
    return {
        "race_id": "ML048",
        "title": "Vocabulary-parallel cross-entropy",
        "checker_family": "CommunicationSchedule",
        "lean_module": "RaceToZero.Families.CommunicationSchedule",
        "lean_theorem": "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        "alg_block": "commsched",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact BSP AllReduce communication schedule for vocabulary-parallel cross-entropy logsumexp/gradient reductions across 4/6/8 ranks on heterogeneous intra-island and cross-island bridge links (cost = alpha*rounds + directed link traffic).",
        "scope_disclaimer": "Discrete BSP collective schedule abstraction only; does not verify floating-point cross-entropy arithmetic or hardware NCCL timing.",
        "equivalence_audit_note": "Distinct from P01 (2-island cost 8 bridges) and CL04: ML048 uses asymmetric 4-rank ring+chord, 6-rank 3-chunk dual-bridge, and 8-rank 2-port vocab-shard reduction topologies.",
        "work_unit": "Modeled alpha-beta latency + bandwidth transfer cost",
        "requires_backward": False,
        "cases": cases,
    }


# =============================================================================
# 7. PermutationCache builder (ML028: paged KV-cache access scheduling)
# =============================================================================

def _greedy_prefix_order(rows: list[list[int]]) -> list[int]:
    """Greedy overlap-clustering request order."""
    n = len(rows)
    sets = [set(r) for r in rows]
    unused = set(range(n))
    cur = 0
    order = [cur]
    unused.remove(cur)
    while unused:
        nxt = max(unused, key=lambda j: (len(sets[cur] & sets[j]), -j))
        order.append(nxt)
        unused.remove(nxt)
        cur = nxt
    return order


def _render_perm_sbean(race_id: str, case_id: str, parent: str, perm: list[int]) -> str:
    n = len(perm)
    lines = _fmt_hdr(race_id, 1, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  perm row_order[{n}] = [" + ", ".join(str(x) for x in perm) + "];")
    lines.append(f"  schedule visit_rows(rows: {n}) {{")
    lines.append("    visit row_order;")
    lines.append("    restore identity;")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml028() -> dict[str, Any]:
    """Paged KV-cache request scheduling with shared prefix pages under LRU cache."""
    cases: list[dict[str, Any]] = []
    for idx, (n_req, cap, n_clusters, seed, tier) in enumerate(
        ((16, 5, 4, 10281, "Tier 3"), (24, 6, 4, 10282, "Tier 4"), (32, 6, 5, 10283, "Tier 4")),
        start=1,
    ):
        rng = random.Random(seed)
        rows: list[list[int]] = []
        for i in range(n_req):
            cl = i % n_clusters
            prefix = [cl * 3, cl * 3 + 1, cl * 3 + 2]
            extra = n_clusters * 3 + rng.randrange(0, 6)
            rows.append(prefix + [extra])
        ident = list(range(n_req))
        ref_perm = _greedy_prefix_order(rows)
        ptab, rrb = 1, 4
        base_cost = simulate_lru_misses(rows, ident, cap) + compute_reordering_cost(ident, ptab, rrb)[1]
        ref_cost = simulate_lru_misses(rows, ref_perm, cap) + compute_reordering_cost(ref_perm, ptab, rrb)[1]
        assert ref_cost < base_cost, f"ML028-{idx}: ref {ref_cost} >= base {base_cost}"
        inv_perm = list(ref_perm)
        inv_perm[-1] = inv_perm[0]  # duplicate invalidates permutation
        cid = f"ML028-{idx}"
        cases.append({
            "case_id": cid,
            "difficulty_tier": tier,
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
            "baseline_sbean": _render_perm_sbean("ML028", cid, "baseline", ident),
            "reference_sbean": _render_perm_sbean("ML028", cid, "baseline", ref_perm),
            "invalid_sbean": _render_perm_sbean("ML028", cid, "baseline", inv_perm),
        })
    return {
        "race_id": "ML028",
        "title": "Paged KV-cache allocation and access scheduling",
        "checker_family": "PermutationCache",
        "lean_module": "RaceToZero.Families.PermutationCache",
        "lean_theorem": "RaceToZero.Families.PermutationCache.checkPermCache_sound",
        "alg_block": "perm_schedule",
        "alg_submode": None,
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": "Exact paged KV-cache request reordering schedule over 16/24/32 requests sharing 4/5 multi-page system prefixes under an associative LRU page cache (capacity 5/6/6), including permutation-table and output-restoration block overhead.",
        "scope_disclaimer": "Discrete LRU page-cache miss model only; does not execute attention kernels or dynamic page-table allocation on GPU.",
        "equivalence_audit_note": "Distinct from N03 v2 (sparse matrix row reordering) and B05: ML028 models paged KV-cache prefix-sharing request traces with 3-page coherent prefix groups and unique decode suffix pages.",
        "work_unit": "Paged KV-cache block misses + reordering overhead",
        "requires_backward": False,
        "cases": cases,
    }


# =============================================================================
# Registry of all 20 Wave B builders & package writer
# =============================================================================

WAVE_B_BUILDERS: dict[str, Any] = {
    "ML004": _build_ml004,
    "ML010": _build_ml010,
    "ML015": _build_ml015,
    "ML017": lambda: _build_fusion_family(
        "ML017",
        "Exact SDPA backward IO minimization",
        "Weighted-SRAM SDPA backward IO schedule (Q/dO/K/V size 2, L size 1, S/P/dP/dS size 3, recompute cost 1..2) for 2x2, 2x2-wide/3x3, and 3x3 tiled blocks contrasting materialized activations against fused recomputation.",
        "Discrete weighted-SRAM SDPA backward HBM-IO schedule abstraction only; does not verify floating-point softmax arithmetic.",
        "Distinct from ML016 (forward-only unit-slot MemorySchedule) and A01 (causal band slots): ML017 uses heterogeneous FusionRematDAG tensor sizes for backward dQ/dK/dV.",
        [
            ("ML017-1", _make_sdpa_bwd_dag(2, 2), 15, "Tier 3"),
            ("ML017-2", _make_sdpa_bwd_dag(2, 3), 17, "Tier 4"),
            ("ML017-3", _make_sdpa_bwd_dag(2, 4), 22, "Tier 5"),
        ],
    ),
    "ML018": lambda: _build_fusion_family(
        "ML018",
        "Joint SDPA forward/backward recomputation optimization",
        "Weighted-SRAM joint SDPA forward+backward DAG coupling forward P/O generation with backward dP/dS/dQ/dK reduction across 2x2, 2x3, and 2x4 tiles.",
        "Discrete joint fwd+bwd HBM-IO schedule abstraction only; does not verify floating-point softmax arithmetic.",
        "Distinct from ML016 (fwd only), ML017 (bwd only), and A01 (band slot count): ML018 optimizes joint forward+backward P retention vs rematerialization.",
        [
            ("ML018-1", _make_joint_sdpa_dag(2, 2), 14, "Tier 4"),
            ("ML018-2", _make_joint_sdpa_dag(2, 3), 16, "Tier 4"),
            ("ML018-3", _make_joint_sdpa_dag(2, 4), 18, "Tier 5"),
        ],
    ),
    "ML019": lambda: _build_fusion_family(
        "ML019",
        "GQA forward with shared KV computation",
        "Weighted-SRAM GQA forward DAG (G=2 query heads sharing each KV tile) across 1x2, 2x3, and 2x4 group/KV configurations.",
        "Discrete GQA forward HBM-IO schedule abstraction only; does not verify floating-point softmax arithmetic.",
        "Distinct from ML016 (MHA forward) and A02 (GQA backward): ML019 schedules shared KV-tile loads across grouped query heads in forward pass.",
        [
            ("ML019-1", _make_gqa_fwd_dag(1, 3), 10, "Tier 3"),
            ("ML019-2", _make_gqa_fwd_dag(2, 3), 11, "Tier 4"),
            ("ML019-3", _make_gqa_fwd_dag(2, 4), 12, "Tier 4"),
        ],
    ),
    "ML020": lambda: _build_fusion_family(
        "ML020",
        "GQA backward with shared gradient computation",
        "Weighted-SRAM GQA backward DAG accumulating shared dK and dV across 2 query heads per KV tile (3, 4, and 5 KV blocks).",
        "Discrete GQA backward HBM-IO schedule abstraction only; does not verify floating-point attention arithmetic.",
        "Distinct from ML019 (GQA forward) and A02 (unit-slot GQA): ML020 uses heterogeneous FusionRematDAG tensor sizes for shared dK/dV reductions.",
        [
            ("ML020-1", _make_gqa_bwd_dag(3), 14, "Tier 3"),
            ("ML020-2", _make_gqa_bwd_dag(4), 14, "Tier 4"),
            ("ML020-3", _make_gqa_bwd_dag(5), 14, "Tier 5"),
        ],
    ),
    "ML025": _build_ml025,
    "ML026": _build_ml026,
    "ML027": lambda: _build_fusion_family(
        "ML027",
        "Attention with shared prefixes",
        "Weighted-SRAM shared-prefix attention DAG reusing common prefix KV tiles across 2/3/4 divergent query branches (prefix lengths 2, 3, 4).",
        "Discrete shared-prefix HBM-IO schedule abstraction only; does not verify floating-point attention arithmetic.",
        "Distinct from ML028 (LRU page-cache permutation) and ML016 (single-query SDPA): ML027 schedules SRAM retention of shared prefix KV tiles across suffix branches.",
        [
            ("ML027-1", _make_shared_prefix_dag(2, 2), 10, "Tier 3"),
            ("ML027-2", _make_shared_prefix_dag(3, 3), 11, "Tier 4"),
            ("ML027-3", _make_shared_prefix_dag(4, 3), 12, "Tier 4"),
        ],
    ),
    "ML028": _build_ml028,
    "ML041": _build_ml041,
    "ML042": _build_ml042,
    "ML048": _build_ml048,
    "ML049": lambda: _build_fusion_family(
        "ML049",
        "Fused SwiGLU forward and backward",
        "Weighted-SRAM fused SwiGLU forward+backward DAG across 2, 3, and 4 token tiles sharing W_gate, W_up, and W_down (size-3 intermediates, size-2 inputs/outputs).",
        "Discrete SwiGLU fwd+bwd HBM-IO schedule abstraction only; does not verify floating-point SiLU or GEMM arithmetic.",
        "Distinct from F02 (SwiGLU projection arithmetic) and ML054 (full MLP with RMSNorm+residual): ML049 isolates SwiGLU gate/up/act/down fwd+bwd fusion.",
        [
            ("ML049-1", _make_swiglu_dag(2), 13, "Tier 3"),
            ("ML049-2", _make_swiglu_dag(3), 13, "Tier 4"),
            ("ML049-3", _make_swiglu_dag(4), 13, "Tier 4"),
        ],
    ),
    "ML051": lambda: _build_fusion_family(
        "ML051",
        "Residual plus RMSNorm forward and backward",
        "Weighted-SRAM fused residual+RMSNorm forward+backward DAG across 3, 4, and 5 token tiles sharing gamma and accumulating dgamma.",
        "Discrete residual+RMSNorm fwd+bwd HBM-IO schedule abstraction only; does not verify floating-point reduction accuracy.",
        "Distinct from F01 (residual+RMSNorm arithmetic abstraction) and ML055 (full transformer layer): ML051 models byte-weighted SRAM fusion of norm + residual + dgamma reduction.",
        [
            ("ML051-1", _make_rmsnorm_res_dag(3), 10, "Tier 2"),
            ("ML051-2", _make_rmsnorm_res_dag(4), 11, "Tier 3"),
            ("ML051-3", _make_rmsnorm_res_dag(5), 12, "Tier 3"),
        ],
    ),
    "ML052": lambda: _build_fusion_family(
        "ML052",
        "QKV projection, rotary embeddings and attention fusion",
        "Weighted-SRAM QKV+RoPE+attention fusion DAG across 2, 3, and 4 sequence tiles sharing W_q, W_k, W_v, and RoPE tables (size 1).",
        "Discrete QKV+RoPE+attention HBM-IO schedule abstraction only; does not verify floating-point trigonometric or GEMM arithmetic.",
        "Distinct from ML016/ML017 (attention without projections/RoPE): ML052 fuses Q/K/V projection and rotary embedding directly into attention scoring.",
        [
            ("ML052-1", _make_qkv_rope_attn_dag(2), 14, "Tier 3"),
            ("ML052-2", _make_qkv_rope_attn_dag(3), 15, "Tier 4"),
            ("ML052-3", _make_qkv_rope_attn_dag(4), 24, "Tier 5"),
        ],
    ),
    "ML054": lambda: _build_fusion_family(
        "ML054",
        "Full MLP forward/backward fusion",
        "Weighted-SRAM full MLP block forward+backward DAG (RMSNorm -> Up/Gate -> Act -> Down -> Residual -> backward grads) across 2, 3, and 4 token tiles.",
        "Discrete full-MLP fwd+bwd HBM-IO schedule abstraction only; does not verify floating-point kernel arithmetic.",
        "Distinct from ML049 (SwiGLU only) and ML055 (full transformer layer with attention): ML054 models the complete normalized residual MLP block.",
        [
            ("ML054-1", _make_full_mlp_dag(2), 13, "Tier 3"),
            ("ML054-2", _make_full_mlp_dag(3), 13, "Tier 4"),
            ("ML054-3", _make_full_mlp_dag(4), 13, "Tier 5"),
        ],
    ),
    "ML058": lambda: _build_fusion_family(
        "ML058",
        "Activation checkpointing and rematerialization",
        "Weighted-SRAM deep residual checkpointing chain (8, 12, and 16 forward layers + reverse backward pass) with heterogeneous tensor sizes [2,3,1,4] and recompute costs [1,2,1,3].",
        "Discrete checkpointing/rematerialization schedule abstraction only; does not verify floating-point autograd.",
        "Distinct from ML018/ML055 (operator-level graphs): ML058 is a pure heterogeneous deep-chain activation checkpointing problem modeling Revolve-style trade-offs.",
        [
            ("ML058-1", _make_checkpoint_chain_dag(8), 11, "Tier 3"),
            ("ML058-2", _make_checkpoint_chain_dag(12), 12, "Tier 4"),
            ("ML058-3", _make_checkpoint_chain_dag(16), 13, "Tier 5"),
        ],
    ),
    "ML059": lambda: _build_fusion_family(
        "ML059",
        "AdamW state update and data movement",
        "Weighted-SRAM multi-tensor AdamW optimizer update DAG (2, 3, and 4 parameter shards) fusing global gradient-norm clipping with momentum/variance/parameter updates.",
        "Discrete optimizer state-traffic schedule abstraction only; does not verify floating-point AdamW rounding.",
        "Distinct from F06 (single-tensor AdamW abstraction): ML059 models multi-tensor shard coupling through global norm reduction under tight SRAM capacity.",
        [
            ("ML059-1", _make_adamw_fusion_dag(2), 10, "Tier 2"),
            ("ML059-2", _make_adamw_fusion_dag(3), 11, "Tier 3"),
            ("ML059-3", _make_adamw_fusion_dag(4), 12, "Tier 3"),
        ],
    ),
}


def write_wave_b_package(built: dict[str, Any], roadmap_entry: dict[str, Any]) -> dict[str, Any]:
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
            "difficulty_tier": c["difficulty_tier"],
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
        "equivalence_audit_note": built["equivalence_audit_note"],
        "ml_frontier": {
            "ml_id": rid,
            "priority": roadmap_entry["priority"],
            "wave": "B",
            "domain_key": roadmap_entry["domain_key"],
            "impact_area": roadmap_entry["impact_area"],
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

    sem_status = "tile_plan_only" if built["checker_family"] in ("FusionRematDAG", "DynamicMaskCover") else "implemented"
    unproved = [
        built["scope_disclaimer"],
        "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model.",
    ]
    req_bwd = bool(built["requires_backward"])
    req_grads = ["dX", "dW"] if rid == "ML015" else (["grad"] if req_bwd else [])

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
        'activation_status = "open"',
        'lifecycle_state = "open"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        "maturity_level = 4",
        'maturity_label = "COMPETITION_READY"',
        "target_maturity_level = 4",
        "blockers = []",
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
        f'notes = "Clean-room Apache-2.0 ML Frontier Wave B specification verified in {built["lean_module"]}."',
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

    safe_title = title.encode("ascii", "replace").decode("ascii")
    safe_scope = built["executable_scope_note"].encode("ascii", "replace").decode("ascii")
    safe_equiv = built["equivalence_audit_note"].encode("ascii", "replace").decode("ascii")
    agent_lines = [
        f"RACE TO ZERO -- {rid} v1 ({safe_title})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"ML Frontier Impact Area: {roadmap_entry['impact_area']} (Priority {roadmap_entry['priority']}, Wave B)",
        f"Contract classification: {built['contract_classification']}",
        f"Executable scope: {safe_scope}",
        f"Equivalence audit: {safe_equiv}",
        f"Verifier family: {built['checker_family']} (alg block: {built['alg_block']})",
        f"Lean 4.14.0 theorem: {built['lean_theorem']}",
        f"Work unit (minimize): {work_unit}",
        "spec_version: 1",
        f"requires_backward: {'true' if req_bwd else 'false'}",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for c in cases:
        agent_lines.append(
            f"  - {c['case_id']} ({c['difficulty_tier']}): baseline={c['baseline_cost']}, shipped_reference={c['reference_cost']} (0 pts)"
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
        f"# {rid} (v1) — {title}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **ML Frontier domain / impact:** `{roadmap_entry['domain_key']}` / `{roadmap_entry['impact_area']}` (Priority `{roadmap_entry['priority']}`, Wave `B`)",
        f"- **Contract classification:** `{built['contract_classification']}`",
        f"- **Executable scope:** {built['executable_scope_note']}",
        f"- **Equivalence audit:** {built['equivalence_audit_note']}",
        f"- **Verifier theorem:** `{built['lean_theorem']}` (pure-core Lean `4.14.0`, standard axioms only)",
        f"- **Generator digest (SHA-256):** `{gen_digest}`",
        "",
        "## Frozen Executable Cases",
        "",
        f"| Case | Tier | Baseline (`{work_unit}`) | Shipped Reference (`0` pts) |",
        "|---|---|---:|---:|",
    ]
    for c in cases:
        readme_lines.append(f"| `{c['case_id']}` | `{c['difficulty_tier']}` | `{c['baseline_cost']}` | `{c['reference_cost']}` |")
    readme_lines.extend([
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
        "checker_family": built["checker_family"],
        "generator_digest": gen_digest,
        "cases": [
            {"case_id": c["case_id"], "tier": c["difficulty_tier"], "baseline_cost": c["baseline_cost"], "reference_cost": c["reference_cost"]}
            for c in cases
        ],
    }


def generate_wave_b(*, write: bool = False) -> dict[str, Any]:
    roadmap = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))
    by_id = {e["ml_id"]: e for e in roadmap["families"]}
    summaries = []
    for rid in WAVE_B_OPEN_IDS:
        built = WAVE_B_BUILDERS[rid]()
        if write:
            summaries.append(write_wave_b_package(built, by_id[rid]))
        else:
            summaries.append({
                "race_id": rid,
                "checker_family": built["checker_family"],
                "cases": [
                    {"case_id": c["case_id"], "tier": c["difficulty_tier"], "baseline_cost": c["baseline_cost"], "reference_cost": c["reference_cost"]}
                    for c in built["cases"]
                ],
            })
    return {
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "wave": "B",
        "generated_packages": len(summaries),
        "total_cases": sum(len(s["cases"]) for s in summaries),
        "packages": summaries,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate ML Frontier Wave B (20 families / 60 cases).")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--check", action="store_true")
    grp.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)
    print(json.dumps(generate_wave_b(write=bool(args.write)), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
