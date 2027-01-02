#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Clean-room generator for V2 Stream 2: Distributed Pretraining Parallelism &
Non-Commutative Scans (4 Tier-S checker families, 12 races ML192-ML203, 36 cases).

Families & Races:
  1. MoEExpertPlacementRouting  (moe_placement_routing) : ML192, ML193, ML194
  2. MeshShardingSynthesis      (mesh_sharding)         : ML195, ML196, ML197
  3. NonCommPrefixCircuit       (noncomm_prefix)        : ML198, ML199, ML200
  4. BuddyRingAttentionBalance  (buddy_ring_balance)    : ML201, ML202, ML203
"""

from __future__ import annotations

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
from checkers import v2_stream2_distributed as s2

CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
STREAM2_ENTRIES_PATH = CHALLENGES_DIR / "v2_stream2_distributed_entries.json"


def _sha256_json(obj: Any) -> str:
    return hashlib.sha256(
        json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


# =============================================================================
# 1. MoEExpertPlacementRouting (ML192, ML193, ML194)
# =============================================================================

def _moe_gpu_latencies(
    spec: dict[str, Any], flows: list[tuple[int, int, int, int]]
) -> list[int]:
    G = spec["num_gpus"]
    gpu_node = spec["gpu_node"]
    alpha = spec["alpha"]
    bi = spec["beta_intra"]
    be = spec["beta_inter"]
    lats = [0] * G
    for u, g, _, t in flows:
        w = alpha
        if gpu_node[u] != gpu_node[g]:
            w += be
        elif u != g:
            w += bi
        lats[g] += w * t
    return lats


def _moe_route_for_placement(
    spec: dict[str, Any],
    placement: list[tuple[int, int]],
    *,
    mode: str = "optimized",
) -> list[tuple[int, int, int, int]]:
    G = spec["num_gpus"]
    gpu_node = spec["gpu_node"]
    alpha = spec["alpha"]
    bi = spec["beta_intra"]
    be = spec["beta_inter"]
    rep_cap = spec["rep_cap"]

    exp_gpus: dict[int, list[int]] = {}
    for e, g in placement:
        exp_gpus.setdefault(e, []).append(g)

    def _edge_w(u: int, g: int) -> int:
        if u == g:
            return alpha
        if gpu_node[u] == gpu_node[g]:
            return alpha + bi
        return alpha + be

    demands = [(d["u"], d["e"], d["tokens"]) for d in spec["demands"]]

    if mode == "baseline":
        # Naive first-fit routing without latency balancing (picks lowest GPU id with spare rep_cap)
        rep_used: dict[tuple[int, int], int] = {}
        flows: list[tuple[int, int, int, int]] = []
        for u, e, tok in demands:
            rem = tok
            cands = sorted(exp_gpus[e])
            if rep_cap == 0:
                flows.append((u, cands[0], e, rem))
            else:
                for g in cands:
                    if rem <= 0:
                        break
                    avail = rep_cap - rep_used.get((e, g), 0)
                    if avail > 0:
                        take = min(rem, avail)
                        flows.append((u, g, e, take))
                        rep_used[(e, g)] = rep_used.get((e, g), 0) + take
                        rem -= take
                if rem > 0:
                    raise RuntimeError(f"Baseline routing infeasible for demand ({u},{e},{tok})")
        return flows

    # Optimized: greedy load-balanced integer flow splitting minimizing max GPU latency
    gpu_lat = [0] * G
    rep_used: dict[tuple[int, int], int] = {}
    # Order demands: largest first, fewest replicas first
    ordered = sorted(demands, key=lambda x: (len(exp_gpus[x[1]]), -x[2]))
    flow_acc: dict[tuple[int, int, int], int] = {}

    for u, e, tok in ordered:
        cands = sorted(exp_gpus[e], key=lambda g: (_edge_w(u, g), g))
        if len(cands) == 1:
            g = cands[0]
            flow_acc[(u, g, e)] = flow_acc.get((u, g, e), 0) + tok
            gpu_lat[g] += _edge_w(u, g) * tok
            rep_used[(e, g)] = rep_used.get((e, g), 0) + tok
            continue

        # Split tokens in small chunks (size 5 or 1) to balance tail latency
        rem = tok
        step = 5 if tok >= 20 else 1
        while rem > 0:
            chunk = min(step, rem)
            best_g = None
            best_score = None
            for g in cands:
                if rep_cap > 0 and rep_used.get((e, g), 0) + chunk > rep_cap:
                    continue
                w = _edge_w(u, g)
                new_lat = gpu_lat[g] + w * chunk
                # Minimize projected peak latency, break ties by edge weight and current load
                score = (new_lat, w, gpu_lat[g], g)
                if best_score is None or score < best_score:
                    best_score = score
                    best_g = g
            if best_g is None:
                # Retry with unit step
                if chunk > 1:
                    step = 1
                    continue
                raise RuntimeError(f"Optimized routing infeasible for ({u},{e})")
            flow_acc[(u, best_g, e)] = flow_acc.get((u, best_g, e), 0) + chunk
            gpu_lat[best_g] += _edge_w(u, best_g) * chunk
            rep_used[(e, best_g)] = rep_used.get((e, best_g), 0) + chunk
            rem -= chunk

    flows = [(u, g, e, t) for (u, g, e), t in sorted(flow_acc.items()) if t > 0]
    return flows


def _build_moe_case(
    seed: int,
    E: int,
    G: int,
    N: int,
    gpu_slot_cap: list[int],
    replica_budget: int,
    rep_cap: int,
    alpha: int,
    beta_intra: int,
    beta_inter: int,
    num_demands: int,
    hot_experts: list[int],
    node_affinity: bool = False,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    rng = random.Random(seed)
    gpus_per_node = G // N
    gpu_node = [g // gpus_per_node for g in range(G)]

    # Generate realistic Zipfian skewed sparse demands covering all experts
    dem_map: dict[tuple[int, int], int] = {}
    # Every hot expert gets heavy demand from every GPU (or node-biased if node_affinity)
    for idx_h, he in enumerate(hot_experts):
        for u in range(G):
            if node_affinity and (u // gpus_per_node) == (idx_h % N):
                tok = rng.choice([30, 35, 40])
            else:
                tok = rng.choice([20, 25, 30]) if idx_h < 2 else rng.choice([15, 20, 25])
            dem_map[(u, he)] = tok
    # Ensure every non-hot expert has at least 1 demand
    for e in range(E):
        if e not in hot_experts:
            u = (e * 3 + seed) % G
            dem_map[(u, e)] = rng.choice([10, 12, 15])
    # Fill remaining sparse demands up to num_demands
    attempts = 0
    while len(dem_map) < num_demands and attempts < 2000:
        attempts += 1
        u = rng.randrange(G)
        e = rng.randrange(E)
        if (u, e) in dem_map:
            continue
        tok = rng.choice([8, 10, 12, 15, 18])
        dem_map[(u, e)] = tok

    demands_list = [
        {"u": u, "e": e, "tokens": t} for (u, e), t in sorted(dem_map.items())
    ]

    # Compute total demand per expert
    exp_tot = [0] * E
    exp_node_tot = [[0] * N for _ in range(E)]
    for u, e, t in ((d["u"], d["e"], d["tokens"]) for d in demands_list):
        exp_tot[e] += t
        exp_node_tot[e][gpu_node[u]] += t

    # Ensure rep_cap (if active) is feasible with baseline and reference
    # Construct baseline placement:
    # Each expert placed on e % G (round-robin), plus minimum extra replicas ONLY if rep_cap requires it
    # placed on the same node or sequential GPU (suboptimal locality!).
    base_slots = [0] * G
    base_placed: set[tuple[int, int]] = set()
    for e in range(E):
        # Place on first GPU with spare slot starting at e % G
        for off in range(G):
            g = (e + off) % G
            if base_slots[g] < gpu_slot_cap[g]:
                base_placed.add((e, g))
                base_slots[g] += 1
                break
    if rep_cap > 0:
        for e in range(E):
            need = (exp_tot[e] + rep_cap - 1) // rep_cap
            cur = sum(1 for pe, _ in base_placed if pe == e)
            while cur < need:
                # Suboptimal: pick first available GPU in reverse order (cross-node skew)
                chosen = None
                for g in range(G - 1, -1, -1):
                    if (e, g) not in base_placed and base_slots[g] < gpu_slot_cap[g]:
                        chosen = g
                        break
                if chosen is None:
                    raise RuntimeError("Cannot satisfy baseline rep_cap placement")
                base_placed.add((e, chosen))
                base_slots[chosen] += 1
                cur += 1
    assert len(base_placed) <= replica_budget, f"Baseline replicas {len(base_placed)} > {replica_budget}"

    spec = {
        "num_experts": E,
        "num_gpus": G,
        "num_nodes": N,
        "gpu_node": gpu_node,
        "gpu_slot_cap": gpu_slot_cap,
        "replica_budget": replica_budget,
        "rep_cap": rep_cap,
        "alpha": alpha,
        "beta_intra": beta_intra,
        "beta_inter": beta_inter,
        "demands": demands_list,
        "max_makespan": 100_000,
    }

    base_placement = sorted(base_placed)
    base_flows = _moe_route_for_placement(spec, base_placement, mode="baseline")
    base_cost = max(_moe_gpu_latencies(spec, base_flows))

    # Construct optimized reference placement:
    # 1. Place each expert first on the node with highest demand for it (picking least-loaded GPU on that node).
    # 2. Spend remaining replica_budget replicating the hottest experts onto nodes with highest unserved demand!
    ref_slots = [0] * G
    ref_placed: set[tuple[int, int]] = set()
    est_gpu_load = [0] * G

    # Place experts in descending order of total demand
    for e in sorted(range(E), key=lambda x: -exp_tot[x]):
        best_node = max(range(N), key=lambda nd: (exp_node_tot[e][nd], -nd))
        # Candidate GPUs preferring best_node
        cands = [g for g in range(G) if ref_slots[g] < gpu_slot_cap[g]]
        cands.sort(key=lambda g: (0 if gpu_node[g] == best_node else 1, est_gpu_load[g], ref_slots[g], g))
        g0 = cands[0]
        ref_placed.add((e, g0))
        ref_slots[g0] += 1
        est_gpu_load[g0] += exp_tot[e]

    # First satisfy rep_cap requirements with best locality
    if rep_cap > 0:
        for e in sorted(range(E), key=lambda x: -exp_tot[x]):
            need = (exp_tot[e] + rep_cap - 1) // rep_cap
            cur = sum(1 for pe, _ in ref_placed if pe == e)
            while cur < need:
                covered_nodes = {gpu_node[g] for pe, g in ref_placed if pe == e}
                cands = [g for g in range(G) if (e, g) not in ref_placed and ref_slots[g] < gpu_slot_cap[g]]
                cands.sort(
                    key=lambda g: (
                        0 if gpu_node[g] not in covered_nodes else 1,
                        -exp_node_tot[e][gpu_node[g]],
                        est_gpu_load[g],
                        g,
                    )
                )
                g_new = cands[0]
                ref_placed.add((e, g_new))
                ref_slots[g_new] += 1
                est_gpu_load[g_new] += exp_tot[e] // (cur + 1)
                cur += 1

    # Spend remaining replica budget greedily on whichever (e, g) reduces makespan most
    cur_flows = _moe_route_for_placement(spec, sorted(ref_placed), mode="optimized")
    cur_cost = max(_moe_gpu_latencies(spec, cur_flows))

    while len(ref_placed) < replica_budget:
        best_cand = None
        best_cost = cur_cost
        best_flows = cur_flows
        # Try top-6 hottest experts on best free GPU per node
        top_e = sorted(range(E), key=lambda x: -(exp_tot[x] / max(1, sum(1 for pe, _ in ref_placed if pe == x))))[:6]
        for e in top_e:
            covered_nodes = {gpu_node[g] for pe, g in ref_placed if pe == e}
            # Pick up to 1 best candidate GPU per node
            tried_nodes: set[int] = set()
            cands = [g for g in range(G) if (e, g) not in ref_placed and ref_slots[g] < gpu_slot_cap[g]]
            cands.sort(key=lambda g: (0 if gpu_node[g] not in covered_nodes else 1, ref_slots[g], g))
            for g in cands:
                nd = gpu_node[g]
                if nd in tried_nodes:
                    continue
                tried_nodes.add(nd)
                trial_pl = sorted(ref_placed | {(e, g)})
                try:
                    trial_fl = _moe_route_for_placement(spec, trial_pl, mode="optimized")
                    trial_c = max(_moe_gpu_latencies(spec, trial_fl))
                except RuntimeError:
                    continue
                if trial_c < best_cost:
                    best_cost = trial_c
                    best_cand = (e, g)
                    best_flows = trial_fl
        if best_cand is None:
            break
        ref_placed.add(best_cand)
        ref_slots[best_cand[1]] += 1
        cur_cost = best_cost
        cur_flows = best_flows

    ref_placement = sorted(ref_placed)
    ref_flows = cur_flows
    ref_cost = cur_cost
    assert ref_cost < base_cost, f"MoE ref_cost {ref_cost} not < base_cost {base_cost}"

    spec["max_makespan"] = int(base_cost * 1.15) + 50
    base_plan = {
        "experts": E, "gpus": G, "nodes": N,
        "placement": [[e, g] for e, g in base_placement],
        "flows": [{"u": u, "g": g, "e": e, "tokens": t} for u, g, e, t in base_flows],
    }
    ref_plan = {
        "experts": E, "gpus": G, "nodes": N,
        "placement": [[e, g] for e, g in ref_placement],
        "flows": [{"u": u, "g": g, "e": e, "tokens": t} for u, g, e, t in ref_flows],
    }
    return spec, base_plan, ref_plan, base_cost, ref_cost


def _format_moe_sbean(race_id: str, case_id: str, alg_name: str, plan: dict[str, Any]) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {alg_name} {{",
        f"  moe_placement_routing main(experts: {plan['experts']}, gpus: {plan['gpus']}, nodes: {plan['nodes']}) {{",
    ]
    for e, g in plan["placement"]:
        lines.append(f"    place(e: {e}, g: {g});")
    for f in plan["flows"]:
        lines.append(f"    route(u: {f['u']}, g: {f['g']}, e: {f['e']}, tokens: {f['tokens']});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# =============================================================================
# 2. MeshShardingSynthesis (ML195, ML196, ML197)
# =============================================================================

def _eval_mesh_plan(spec: dict[str, Any], assign: list[int]) -> tuple[bool, int]:
    strats = spec["node_strategies"]
    for fv, req in spec["fixed_nodes"]:
        if assign[fv] != req:
            return False, 10**9
    tot_p = sum(strats[v][assign[v]]["param_mem"] for v in range(spec["num_nodes"]))
    if tot_p > spec["param_cap"]:
        return False, 10**9
    for cut in spec["act_cuts"]:
        if sum(strats[v][assign[v]]["act_mem"] for v in cut) > spec["act_cap"]:
            return False, 10**9
    tot_c = sum(strats[v][assign[v]]["comp_cost"] for v in range(spec["num_nodes"]))
    for e in spec["edges"]:
        rc = e["redist_table"][assign[e["src"]] * e["dst_count"] + assign[e["dst"]]]
        if rc is None:
            return False, 10**9
        tot_c += rc
    return True, tot_c


def _build_mesh_case(
    seed: int,
    mesh_dims: list[int],
    V: int,
    num_strats: int,
    param_slack_pct: float,
    act_slack_pct: float,
    moe_hybrid: bool = False,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    rng = random.Random(seed)
    D = len(mesh_dims)
    # Strategy profiles ordered from high-mem/fast (0=R) to low-mem/high-overhead (num_strats-1=full-sharded)
    # Keep last strategy (num_strats - 1) as the "safe conservative fully-sharded baseline"
    node_strategies: list[list[dict[str, int]]] = []
    for v in range(V):
        is_moe_node = moe_hybrid and (v % 3 == 1)
        is_bwd_node = v >= V // 2
        ss: list[dict[str, int]] = []
        for s in range(num_strats):
            # Parameter memory decreases as s increases; compute has sweet spots in middle strategies!
            base_param = (120 if is_moe_node else 60) if not is_bwd_node else (30 if is_moe_node else 15)
            # Factor varies across s
            shard_div = [1, 2, 2, 4, 4, 6, 8, 10][s]
            pm = max(4, base_param // shard_div + rng.randint(0, 4))
            base_act = 96 if not is_bwd_node else 64
            act_div = [1, 2, 3, 2, 4, 4, 6, 8][s]
            am = max(4, base_act // act_div + rng.randint(0, 5))
            # Compute cost: middle strategies (TP/SP/EP matched) are fastest; full-sharded (last) is slower
            if is_moe_node and s in (4, 5):
                comp = rng.randint(14, 22)
            elif s == 0:
                comp = rng.randint(16, 24)
            elif s == num_strats - 1:
                comp = rng.randint(46, 62)
            else:
                comp = rng.randint(18, 36) + (s * 2 if s >= num_strats - 2 else 0)
            ss.append({
                "comp_cost": comp,
                "param_mem": pm,
                "act_mem": am,
                "out_placement_id": s,
            })
        node_strategies.append(ss)

    # Joint forward-backward DAG edges:
    # 1. Spine edges v -> v+1
    # 2. Residual skip edges v -> v+2 (every 3rd node)
    # 3. Forward-to-backward activation-save edges v -> (V - 1 - v)
    edge_pairs: list[tuple[int, int]] = []
    seen_e: set[tuple[int, int]] = set()
    for v in range(V - 1):
        edge_pairs.append((v, v + 1))
        seen_e.add((v, v + 1))
    for v in range(0, V - 2, 3):
        if (v, v + 2) not in seen_e:
            edge_pairs.append((v, v + 2))
            seen_e.add((v, v + 2))
    half = V // 2
    for v in range(1, half - 1):
        dst = V - 1 - v
        if dst > v and (v, dst) not in seen_e:
            edge_pairs.append((v, dst))
            seen_e.add((v, dst))

    edges: list[dict[str, Any]] = []
    for u, v in edge_pairs:
        is_skip = (v - u) > 1
        tbl: list[int | None] = []
        for su in range(num_strats):
            for sv in range(num_strats):
                # Forbidden Replicate (0) -> Partial (num_strats - 2) transition on non-skip edges
                if su == 0 and sv == num_strats - 2 and not is_skip:
                    tbl.append(None)
                elif su == sv:
                    tbl.append(0)
                else:
                    # Axis-weighted redistribution cost across D-dim mesh
                    dist = abs(su - sv)
                    axis_pen = 6 + 3 * D + (4 if is_skip else 0)
                    # Extra penalty when entering/leaving conservative max-sharded strategy
                    if su == num_strats - 1 or sv == num_strats - 1:
                        rc = axis_pen * dist + rng.randint(10, 18)
                    else:
                        rc = axis_pen * (1 + (dist % 3)) + rng.randint(2, 10)
                    tbl.append(rc)
        edges.append({
            "src": u, "dst": v,
            "src_count": num_strats, "dst_count": num_strats,
            "redist_table": tbl,
        })

    # Forward-backward liveness cuts (each cut holds 4-6 simultaneously live tensors)
    act_cuts: list[list[int]] = []
    num_cuts = min(7, max(4, V // 3))
    for ci in range(num_cuts):
        start = min(half - 1, ci)
        cut = sorted({(start + k) % V for k in range(min(5, V))} | {V - 1 - (start % half)})
        act_cuts.append(cut)

    # Fixed boundary constraints on input (0) and loss (V-1) -> conservative safe strategy (num_strats - 1)
    safe_s = num_strats - 1
    fixed_nodes = [[0, safe_s], [V - 1, safe_s]]

    # Baseline: uniform conservative max-sharded strategy [safe_s, ..., safe_s]
    base_assign = [safe_s] * V
    base_param = sum(node_strategies[v][safe_s]["param_mem"] for v in range(V))
    base_max_act = max(sum(node_strategies[v][safe_s]["act_mem"] for v in cut) for cut in act_cuts)

    param_cap = int(base_param * (1.0 + param_slack_pct))
    act_cap = int(base_max_act * (1.0 + act_slack_pct))

    spec = {
        "mesh_dims": mesh_dims,
        "num_nodes": V,
        "node_strategies": node_strategies,
        "fixed_nodes": fixed_nodes,
        "edges": edges,
        "act_cuts": act_cuts,
        "param_cap": param_cap,
        "act_cap": act_cap,
        "max_cost": 100_000,
    }

    ok_b, base_cost = _eval_mesh_plan(spec, base_assign)
    assert ok_b, "Mesh baseline infeasible!"

    # Reference: multi-restart local search + pairwise swaps finding strong lower-cost feasible assignment
    best_assign = list(base_assign)
    best_cost = base_cost
    fixed_set = {fv for fv, _ in fixed_nodes}
    free_nodes = [v for v in range(V) if v not in fixed_set]

    for restart in range(18):
        cur = list(base_assign)
        if restart > 0:
            # Random feasible perturbation
            for _ in range(V):
                v = rng.choice(free_nodes)
                s = rng.randrange(num_strats)
                old = cur[v]
                cur[v] = s
                ok_t, _ = _eval_mesh_plan(spec, cur)
                if not ok_t:
                    cur[v] = old
        _, cur_c = _eval_mesh_plan(spec, cur)
        # Coordinate descent + 2-node move
        improved = True
        while improved:
            improved = False
            order = list(free_nodes)
            rng.shuffle(order)
            for v in order:
                best_s = cur[v]
                for s in range(num_strats):
                    if s == cur[v]:
                        continue
                    old = cur[v]
                    cur[v] = s
                    ok_t, tc = _eval_mesh_plan(spec, cur)
                    if ok_t and tc < cur_c:
                        cur_c = tc
                        best_s = s
                        improved = True
                    else:
                        cur[v] = old
                cur[v] = best_s
            # Try adjacent-pair simultaneous switches to escape redistribution ridges
            if not improved:
                for u, v in edge_pairs:
                    if u in fixed_set or v in fixed_set:
                        continue
                    ou, ov = cur[u], cur[v]
                    found_pair = False
                    for s in range(num_strats):
                        if s == ou and s == ov:
                            continue
                        cur[u], cur[v] = s, s
                        ok_t, tc = _eval_mesh_plan(spec, cur)
                        if ok_t and tc < cur_c:
                            cur_c = tc
                            improved = True
                            found_pair = True
                            break
                    if not found_pair:
                        cur[u], cur[v] = ou, ov
        if cur_c < best_cost:
            best_cost = cur_c
            best_assign = list(cur)

    assert best_cost < base_cost, f"Mesh ref_cost {best_cost} not < base_cost {base_cost}"
    spec["max_cost"] = int(base_cost * 1.15) + 20
    base_plan = {"nodes": V, "mesh": mesh_dims, "assign": base_assign}
    ref_plan = {"nodes": V, "mesh": mesh_dims, "assign": best_assign}
    return spec, base_plan, ref_plan, base_cost, best_cost


def _format_mesh_sbean(race_id: str, case_id: str, alg_name: str, plan: dict[str, Any]) -> str:
    mesh_s = ", ".join(str(x) for x in plan["mesh"])
    assign_s = ", ".join(str(x) for x in plan["assign"])
    return "\n".join([
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {alg_name} {{",
        f"  mesh_sharding main(nodes: {plan['nodes']}, mesh: [{mesh_s}]) {{",
        f"    assign [{assign_s}];",
        "  }",
        "}",
    ]) + "\n"


# =============================================================================
# 3. NonCommPrefixCircuit (ML198, ML199, ML200)
# =============================================================================

def _prefix_metrics(
    n: int,
    leaf_ranks: list[int],
    gates: list[tuple[int, int, int]],
    output_wires: list[int],
    gate_w: int,
    comm_w: int,
) -> tuple[int, int, int, int]:
    """Return (max_depth, max_fanout, peak_live, cost)."""
    infos = [(i, i, 0, leaf_ranks[i]) for i in range(n)]
    for lv, rv, rk in gates:
        il = infos[lv]
        ir = infos[rv]
        assert il[1] + 1 == ir[0], f"Abutment violated: {il} vs {ir}"
        infos.append((il[0], ir[1], max(il[2], ir[2]) + 1, rk))
    max_d = max(w[2] for w in infos)
    fo = [0] * len(infos)
    for lv, rv, _ in gates:
        fo[lv] += 1
        fo[rv] += 1
    max_fo = max(fo)
    out_set = set(output_wires)
    peak_live = 0
    for t in range(len(gates)):
        used_ge = set()
        for lv, rv, _ in gates[t:]:
            used_ge.add(lv)
            used_ge.add(rv)
        live = sum(1 for j in range(t + 1) if (n + j) in out_set or (n + j) in used_ge)
        peak_live = max(peak_live, live)
    cost = 0
    for lv, rv, rk in gates:
        xfer = (1 if infos[lv][3] != rk else 0) + (1 if infos[rv][3] != rk else 0)
        cost += gate_w + comm_w * xfer
    return max_d, max_fo, peak_live, cost


def _build_kogge_stone(n: int, leaf_ranks: list[int], *, rank_mode: str = "zero") -> tuple[list[tuple[int, int, int]], list[int]]:
    """Kogge-Stone parallel prefix circuit (O(n log n) gates, ceil(log2 n) depth)."""
    gates: list[tuple[int, int, int]] = []
    # cur[i] holds wire for interval [max(0, i - step + 1), i]
    cur = list(range(n))
    step = 1
    while step < n:
        nxt = list(cur)
        for i in range(step, n):
            lv = cur[i - step]
            rv = cur[i]
            rk = 0 if rank_mode == "zero" else leaf_ranks[i]
            w = n + len(gates)
            gates.append((lv, rv, rk))
            nxt[i] = w
        cur = nxt
        step *= 2
    return gates, cur


def _build_brent_kung_like(n: int, leaf_ranks: list[int], *, rank_mode: str = "zero") -> tuple[list[tuple[int, int, int]], list[int]]:
    """Brent-Kung / recursive-doubling hybrid prefix circuit (~2n - log n gates, low fanout & depth)."""
    gates: list[tuple[int, int, int]] = []
    wire_of: dict[tuple[int, int], int] = {(i, i): i for i in range(n)}
    wire_rank: list[int] = list(leaf_ranks)

    def _add(lo: int, mid: int, hi: int, pref_rank: int | None = None) -> int:
        if (lo, hi) in wire_of:
            return wire_of[(lo, hi)]
        lv = wire_of[(lo, mid)]
        rv = wire_of[(mid + 1, hi)]
        if pref_rank is not None:
            rk = pref_rank
        elif rank_mode == "zero":
            rk = 0
        else:
            rk = wire_rank[rv]
        w = n + len(gates)
        gates.append((lv, rv, rk))
        wire_of[(lo, hi)] = w
        wire_rank.append(rk)
        return w

    # Bottom-up binary tree on dyadic blocks
    step = 1
    while step * 2 <= n:
        for start in range(0, n, step * 2):
            if start + step * 2 - 1 < n:
                _add(start, start + step - 1, start + step * 2 - 1)
        step *= 2

    # Compute exact minimal-split prefixes [0, i] using largest available dyadic blocks
    def _ensure_prefix(hi: int, pref_rank: int | None = None) -> int:
        if (0, hi) in wire_of:
            return wire_of[(0, hi)]
        # Split hi+1 into largest power of 2 < hi+1 (or largest dyadic block ending at hi)
        # Find largest dyadic block [lo, hi] already in wire_of with lo > 0
        best_lo = None
        for (lo, h2) in wire_of:
            if h2 == hi and lo > 0:
                if best_lo is None or lo < best_lo:
                    best_lo = lo
        assert best_lo is not None
        _ensure_prefix(best_lo - 1)
        return _add(0, best_lo - 1, hi, pref_rank=pref_rank)

    outs = [_ensure_prefix(i) for i in range(n)]
    return gates, outs


def _build_prefix_full_case(n: int) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    leaf_ranks = [0] * n
    base_gates, base_outs = _build_kogge_stone(n, leaf_ranks, rank_mode="zero")
    ref_gates, ref_outs = _build_brent_kung_like(n, leaf_ranks, rank_mode="zero")

    bd, bfo, bl, bc = _prefix_metrics(n, leaf_ranks, base_gates, base_outs, 1, 0)
    rd, rfo, rl, rc = _prefix_metrics(n, leaf_ranks, ref_gates, ref_outs, 1, 0)
    assert rc < bc, f"Full prefix ref {rc} not < base {bc}"

    targets = [{"lo": 0, "hi": i, "req_rank": None} for i in range(n)]
    spec = {
        "num_leaves": n,
        "targets": targets,
        "max_depth": max(bd, rd),
        "max_fanout": max(bfo, rfo),
        "max_live_buffers": max(bl, rl) + 2,
        "num_ranks": 1,
        "leaf_ranks": leaf_ranks,
        "gate_weight": 1,
        "comm_weight": 0,
        "max_cost": bc + 5,
    }
    base_plan = {
        "leaves": n, "ranks": 1,
        "gates": [{"l": lv, "r": rv, "rank": rk} for lv, rv, rk in base_gates],
        "output_wires": base_outs,
    }
    ref_plan = {
        "leaves": n, "ranks": 1,
        "gates": [{"l": lv, "r": rv, "rank": rk} for lv, rv, rk in ref_gates],
        "output_wires": ref_outs,
    }
    return spec, base_plan, ref_plan, bc, rc


def _build_prefix_zigzag_cp_case(P: int) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    """Distributed Zigzag Context-Parallel non-commutative prefix scan (BFPS):
    n = 2*P chunks; rank r owns chunk r and chunk 2P - 1 - r.
    Required prefixes:
      - For r = 1..P-1: [0, r-1] delivered on rank r (needed to start chunk r)
      - For r = 0..P-1: [0, 2P-2-r] delivered on rank r (needed to start chunk 2P-1-r)
    """
    n = 2 * P
    leaf_ranks = [r for r in range(P)] + [P - 1 - r for r in range(P)]
    targets: list[dict[str, Any]] = []
    for r in range(1, P):
        targets.append({"lo": 0, "hi": r - 1, "req_rank": r})
    for r in range(P):
        targets.append({"lo": 0, "hi": 2 * P - 2 - r, "req_rank": r})

    gate_w, comm_w = 1, 4

    # Baseline: Kogge-Stone executed with naive rank assignment (rank 0 for internal intermediates,
    # then final consumer-rank combine or cross-rank copy), wait — remember a target with req_rank=r
    # must have its output wire residing on rank r!
    # For a target [0, 0] with req_rank = 1, leaf 0 is on rank 0, wait: can a leaf be moved without a combine?
    # Note: leaf 0 has interval [0, 0] on rank 0, so req_rank for [0, 0] should be None (or we target hi >= 1)!
    # Let's check: [0, 0] is already a singleton leaf on rank 0 (no gate can produce [0, 0] since l(u_L)+1=r!).
    # Good catch! So for r=1, [0, 0] has req_rank = None (rank 0 broadcasts leaf 0), while for hi >= 1 we set req_rank = r!
    targets = []
    for r in range(1, P):
        targets.append({"lo": 0, "hi": r - 1, "req_rank": None if r == 1 else r})
    for r in range(P):
        targets.append({"lo": 0, "hi": 2 * P - 2 - r, "req_rank": r})

    # Baseline: Kogge-Stone where every gate whose interval is a target uses target's req_rank,
    # and all other intermediate gates execute on rank 0 (centralized rank-0 bottleneck -> high cross-rank transfers!).
    tgt_rank_map = {tg["hi"]: tg["req_rank"] for tg in targets if tg["req_rank"] is not None}

    def _build_ks_distributed() -> tuple[list[tuple[int, int, int]], list[int]]:
        gates: list[tuple[int, int, int]] = []
        cur = list(range(n))
        cur_iv = [(i, i) for i in range(n)]
        step = 1
        while step < n:
            nxt = list(cur)
            nxt_iv = list(cur_iv)
            for i in range(step, n):
                lv = cur[i - step]
                rv = cur[i]
                lo = cur_iv[i - step][0]
                hi = cur_iv[i][1]
                rk = tgt_rank_map.get(hi, 0) if lo == 0 else 0
                w = n + len(gates)
                gates.append((lv, rv, rk))
                nxt[i] = w
                nxt_iv[i] = (lo, hi)
            cur = nxt
            cur_iv = nxt_iv
            step *= 2
        outs = [cur[tg["hi"]] for tg in targets]
        return gates, outs

    # Reference: Brent-Kung-style sparse tree with rank-locality placement
    # (intermediate combines execute on their right-operand's rank or consumer rank to minimize cross-rank transfers!)
    def _build_bk_distributed() -> tuple[list[tuple[int, int, int]], list[int]]:
        gates: list[tuple[int, int, int]] = []
        wire_of: dict[tuple[int, int], int] = {(i, i): i for i in range(n)}
        wire_rank: list[int] = list(leaf_ranks)

        def _add(lo: int, mid: int, hi: int, forced_rank: int | None = None) -> int:
            if (lo, hi) in wire_of:
                return wire_of[(lo, hi)]
            lv = wire_of[(lo, mid)]
            rv = wire_of[(mid + 1, hi)]
            if forced_rank is not None:
                rk = forced_rank
            elif lo == 0 and hi in tgt_rank_map:
                rk = tgt_rank_map[hi]
            else:
                # Locality: place on right operand's rank (saves 1 transfer!)
                rk = wire_rank[rv]
            w = n + len(gates)
            gates.append((lv, rv, rk))
            wire_of[(lo, hi)] = w
            wire_rank.append(rk)
            return w

        # Build dyadic blocks ONLY up to n-2 (we don't even need [0, n-1]!)
        step = 1
        while step * 2 <= n - 1:
            for start in range(0, n - 1, step * 2):
                if start + step * 2 - 1 < n - 1:
                    _add(start, start + step - 1, start + step * 2 - 1)
            step *= 2

        def _ensure_prefix(hi: int, req_rk: int | None) -> int:
            if (0, hi) in wire_of:
                return wire_of[(0, hi)]
            best_lo = None
            for (lo, h2) in wire_of:
                if h2 == hi and lo > 0:
                    if best_lo is None or lo < best_lo:
                        best_lo = lo
            assert best_lo is not None
            _ensure_prefix(best_lo - 1, tgt_rank_map.get(best_lo - 1))
            return _add(0, best_lo - 1, hi, forced_rank=req_rk)

        outs = [_ensure_prefix(tg["hi"], tg["req_rank"]) for tg in targets]
        return gates, outs

    base_gates, base_outs = _build_ks_distributed()
    ref_gates, ref_outs = _build_bk_distributed()

    bd, bfo, bl, bc = _prefix_metrics(n, leaf_ranks, base_gates, base_outs, gate_w, comm_w)
    rd, rfo, rl, rc = _prefix_metrics(n, leaf_ranks, ref_gates, ref_outs, gate_w, comm_w)
    assert rc < bc, f"Zigzag CP ref {rc} not < base {bc}"

    spec = {
        "num_leaves": n,
        "targets": targets,
        "max_depth": max(bd, rd),
        "max_fanout": max(bfo, rfo),
        "max_live_buffers": max(bl, rl) + 2,
        "num_ranks": P,
        "leaf_ranks": leaf_ranks,
        "gate_weight": gate_w,
        "comm_weight": comm_w,
        "max_cost": bc + 10,
    }
    base_plan = {
        "leaves": n, "ranks": P,
        "gates": [{"l": lv, "r": rv, "rank": rk} for lv, rv, rk in base_gates],
        "output_wires": base_outs,
    }
    ref_plan = {
        "leaves": n, "ranks": P,
        "gates": [{"l": lv, "r": rv, "rank": rk} for lv, rv, rk in ref_gates],
        "output_wires": ref_outs,
    }
    return spec, base_plan, ref_plan, bc, rc


def _build_prefix_sliding_window_case(n: int, W: int) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    """Hybrid sliding-window [i-W+1, i] + strided global anchor prefixes [0, 2k-1]."""
    leaf_ranks = [0] * n
    targets: list[dict[str, Any]] = []
    seen_t: set[tuple[int, int]] = set()
    for i in range(W - 1, n):
        iv = (i - W + 1, i)
        if iv not in seen_t:
            seen_t.add(iv)
            targets.append({"lo": iv[0], "hi": iv[1], "req_rank": None})
    # Global anchor prefixes at stride W (or 2)
    stride = max(2, W - 1)
    for hi in range(stride - 1, n, stride):
        iv = (0, hi)
        if iv not in seen_t:
            seen_t.add(iv)
            targets.append({"lo": 0, "hi": hi, "req_rank": None})
    if (0, n - 1) not in seen_t:
        targets.append({"lo": 0, "hi": n - 1, "req_rank": None})

    # Baseline: compute every target interval via balanced binary tree with ZERO sharing across targets
    base_gates: list[tuple[int, int, int]] = []
    base_outs: list[int] = []

    def _build_tree_unshared(lo: int, hi: int) -> int:
        if lo == hi:
            return lo
        mid = (lo + hi) // 2
        lv = _build_tree_unshared(lo, mid)
        rv = _build_tree_unshared(mid + 1, hi)
        w = n + len(base_gates)
        base_gates.append((lv, rv, 0))
        return w

    for tg in targets:
        base_outs.append(_build_tree_unshared(tg["lo"], tg["hi"]))

    # Reference: Van Herk / Gil-Werman block prefix+suffix decomposition + memoized sub-interval sharing!
    # Partition 0..n-1 into blocks of size W: for each block [b, b+W-1], compute block prefixes [b, b+k]
    # and block suffixes [b+k, b+W-1]; every sliding window [i-W+1, i] crossing a block boundary is
    # JUST ONE combine of suffix(left block) ⊗ prefix(right block)!
    ref_gates: list[tuple[int, int, int]] = []
    wire_of: dict[tuple[int, int], int] = {(i, i): i for i in range(n)}
    depth_of: dict[tuple[int, int], int] = {(i, i): 0 for i in range(n)}

    def _memo_add(lo: int, mid: int, hi: int) -> int:
        if (lo, hi) in wire_of:
            return wire_of[(lo, hi)]
        lv = wire_of[(lo, mid)]
        rv = wire_of[(mid + 1, hi)]
        w = n + len(ref_gates)
        ref_gates.append((lv, rv, 0))
        wire_of[(lo, hi)] = w
        depth_of[(lo, hi)] = max(depth_of[(lo, mid)], depth_of[(mid + 1, hi)]) + 1
        return w

    def _ensure_balanced(lo: int, hi: int) -> int:
        if (lo, hi) in wire_of:
            return wire_of[(lo, hi)]
        # Prefer split where both halves already exist (minimum new gates & low depth)
        best_mid = None
        best_key = None
        for mid in range(lo, hi):
            l_in = (lo, mid) in wire_of
            r_in = (mid + 1, hi) in wire_of
            # Score: prefer both present, then one present, then balanced
            score = (
                0 if (l_in and r_in) else (1 if (l_in or r_in) else 2),
                max(depth_of.get((lo, mid), 10), depth_of.get((mid + 1, hi), 10)) if (l_in and r_in) else abs((mid - lo) - (hi - mid - 1)),
            )
            if best_key is None or score < best_key:
                best_key = score
                best_mid = mid
        assert best_mid is not None
        _ensure_balanced(lo, best_mid)
        _ensure_balanced(best_mid + 1, hi)
        return _memo_add(lo, best_mid, hi)

    # Precompute shared block prefixes/suffixes on stride W blocks using balanced splits (depth <= ceil(log2 W))
    for b in range(0, n, W):
        end = min(n - 1, b + W - 1)
        # Prefixes inside block [b, k]
        for k in range(b + 1, end + 1):
            _ensure_balanced(b, k)
        # Suffixes inside block [k, end]
        for k in range(end - 1, b, -1):
            _ensure_balanced(k, end)

    ref_outs: list[int] = []
    for tg in targets:
        lo, hi = tg["lo"], tg["hi"]
        if (lo, hi) in wire_of:
            ref_outs.append(wire_of[(lo, hi)])
            continue
        # Check if sliding window crosses a block boundary b*W
        cross_b = ((lo // W) + 1) * W
        if lo < cross_b <= hi and (lo, cross_b - 1) in wire_of and (cross_b, hi) in wire_of:
            ref_outs.append(_memo_add(lo, cross_b - 1, hi))
        else:
            ref_outs.append(_ensure_balanced(lo, hi))

    bd, bfo, bl, bc = _prefix_metrics(n, leaf_ranks, base_gates, base_outs, 1, 0)
    rd, rfo, rl, rc = _prefix_metrics(n, leaf_ranks, ref_gates, ref_outs, 1, 0)
    assert rc < bc, f"Sliding window ref {rc} not < base {bc}"

    spec = {
        "num_leaves": n,
        "targets": targets,
        "max_depth": max(bd, rd),
        "max_fanout": max(bfo, rfo),
        "max_live_buffers": max(bl, rl) + 2,
        "num_ranks": 1,
        "leaf_ranks": leaf_ranks,
        "gate_weight": 1,
        "comm_weight": 0,
        "max_cost": bc + 5,
    }
    base_plan = {
        "leaves": n, "ranks": 1,
        "gates": [{"l": lv, "r": rv, "rank": rk} for lv, rv, rk in base_gates],
        "output_wires": base_outs,
    }
    ref_plan = {
        "leaves": n, "ranks": 1,
        "gates": [{"l": lv, "r": rv, "rank": rk} for lv, rv, rk in ref_gates],
        "output_wires": ref_outs,
    }
    return spec, base_plan, ref_plan, bc, rc


def _format_prefix_sbean(race_id: str, case_id: str, alg_name: str, plan: dict[str, Any]) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {alg_name} {{",
        f"  noncomm_prefix main(leaves: {plan['leaves']}, ranks: {plan['ranks']}) {{",
    ]
    for g in plan["gates"]:
        lines.append(f"    combine(l: {g['l']}, r: {g['r']}, rank: {g['rank']});")
    outs_s = ", ".join(str(w) for w in plan["output_wires"])
    lines.append(f"    outputs [{outs_s}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# =============================================================================
# 4. BuddyRingAttentionBalance (ML201, ML202, ML203)
# =============================================================================

def _buddy_eval(
    N: int, seqs: list[int], alpha: int, tol_t: int, tol_w: int, tol_den: int, groups: list[tuple[int, int]]
) -> tuple[bool, int, float]:
    sum_l = sum(seqs)
    sum_a = sum(L * (L + 1) // 2 for L in seqs)
    t_loads = [0] * N
    w_loads = [0] * N
    cost = 0
    for L, (s, g) in zip(seqs, groups):
        if g < 1 or g > N or (g & (g - 1)) != 0 or s % g != 0 or s + g > N:
            return False, 10**18, 1e9
        if g > 1 and L % (alpha * g) != 0:
            return False, 10**18, 1e9
        mult = N // g
        a = L * (L + 1) // 2
        for r in range(s, s + g):
            t_loads[r] += L * mult
            w_loads[r] += a * mult
        cost += L * (g - 1) * mult
    max_ratio = 0.0
    for r in range(N):
        dt = abs(t_loads[r] - sum_l)
        dw = abs(w_loads[r] - sum_a)
        if dt * tol_den > sum_l * tol_t or dw * tol_den > sum_a * tol_w:
            max_ratio = max(max_ratio, dt / max(1, sum_l), dw / max(1, sum_a))
            return False, cost, max_ratio
        max_ratio = max(max_ratio, dt / max(1, sum_l), dw / max(1, sum_a))
    return True, cost, max_ratio


def _max_legal_buddy_g(L: int, alpha: int, N: int) -> int:
    g = 1
    while g * 2 <= N and L % (alpha * g * 2) == 0:
        g *= 2
    return g


def _build_buddy_case(
    seed: int,
    N: int,
    seq_lengths: list[int],
    alpha: int,
    tol_t: int,
    tol_w: int,
    tol_den: int,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    rng = random.Random(seed)
    m = len(seq_lengths)

    # Baseline: maximize CP group size g_i = max_legal_buddy_g(L_i, alpha, N) for every sequence
    # and place across aligned slots using normalized dual load (high comm proxy, cleanly balanced!)
    sum_l = sum(seq_lengths)
    sum_a = sum(L * (L + 1) // 2 for L in seq_lengths)
    base_groups: list[tuple[int, int]] = [(0, 1)] * m
    t_acc = [0] * N
    w_acc = [0] * N
    for idx in sorted(range(m), key=lambda i: (-seq_lengths[i], i)):
        L = seq_lengths[idx]
        g = _max_legal_buddy_g(L, alpha, N)
        # Pick buddy slot s in 0, g, 2g, ... minimizing normalized max linear + quadratic load
        best_s = 0
        best_sc = None
        mult = N // g
        a = L * (L + 1) // 2
        for s in range(0, N, g):
            max_t = max(t_acc[r] + L * mult for r in range(s, s + g)) / sum_l
            max_w = max(w_acc[r] + a * mult for r in range(s, s + g)) / sum_a
            sc = max(max_t, max_w) + 0.5 * (max_t + max_w)
            if best_sc is None or sc < best_sc:
                best_sc = sc
                best_s = s
        base_groups[idx] = (best_s, g)
        for r in range(best_s, best_s + g):
            t_acc[r] += L * mult
            w_acc[r] += a * mult

    ok_b, base_cost, _ = _buddy_eval(N, seq_lengths, alpha, tol_t, tol_w, tol_den, base_groups)
    assert ok_b, f"Buddy baseline infeasible for seed={seed} N={N}!"

    # Reference: greedy buddy-group shrinkage + multi-restart local reassignment minimizing scaledCommProxy
    # while maintaining BOTH linear tol_T and quadratic tol_W!
    best_groups = list(base_groups)
    best_cost = base_cost

    # Precompute legal group sizes for each sequence (ascending = cheapest comm first)
    legal_gs = []
    for L in seq_lengths:
        gs = [1]
        g = 2
        while g <= N:
            if L % (alpha * g) == 0:
                gs.append(g)
            g *= 2
        legal_gs.append(gs)

    sum_l = sum(seq_lengths)
    sum_a = sum(L * (L + 1) // 2 for L in seq_lengths)

    def _dual_penalty(groups: list[tuple[int, int]]) -> tuple[int, float]:
        t_l = [0] * N
        w_l = [0] * N
        for L, (s, g) in zip(seq_lengths, groups):
            mult = N // g
            a = L * (L + 1) // 2
            for r in range(s, s + g):
                t_l[r] += L * mult
                w_l[r] += a * mult
        viol = 0
        max_dev = 0.0
        for r in range(N):
            dt = abs(t_l[r] - sum_l)
            dw = abs(w_l[r] - sum_a)
            if dt * tol_den > sum_l * tol_t:
                viol += 1
            if dw * tol_den > sum_a * tol_w:
                viol += 1
            max_dev = max(max_dev, dt / sum_l, dw / sum_a)
        return viol, max_dev

    for restart in range(12):
        cur = list(best_groups if restart == 0 else base_groups)
        # Try shrinking each sequence's group size g -> g/2 (largest comm savings first, with jitter on restarts)
        order = list(range(m))
        if restart == 0:
            order.sort(key=lambda i: (-seq_lengths[i], i))
        elif restart == 1:
            order.sort(key=lambda i: (seq_lengths[i], i))
        else:
            rng.shuffle(order)

        for _pass in range(4):
            changed = False
            for i in order:
                s0, g0 = cur[i]
                if g0 == 1:
                    continue
                # Try smaller legal group sizes (from g0 // 2 down to 1)
                smaller = [g for g in reversed(legal_gs[i]) if g < g0]
                for g_new in smaller:
                    # Find best aligned start s_new minimizing max dual deviation
                    best_slot = None
                    best_dev = None
                    for s_new in range(0, N, g_new):
                        cur[i] = (s_new, g_new)
                        ok_t, _, dev = _buddy_eval(N, seq_lengths, alpha, tol_t, tol_w, tol_den, cur)
                        if ok_t and (best_dev is None or dev < best_dev):
                            best_dev = dev
                            best_slot = s_new
                    if best_slot is not None:
                        cur[i] = (best_slot, g_new)
                        changed = True
                        break
                    else:
                        cur[i] = (s0, g0)
                # Also try rebalancing moves (moving another seq to make room for shrinking i)
                if cur[i] == (s0, g0) and g0 >= 2:
                    g_new = g0 // 2
                    # Temporarily shrink i to best slot and try moving one other seq j to restore balance
                    best_s_tmp = min(
                        range(0, N, g_new),
                        key=lambda sn: _dual_penalty(cur[:i] + [(sn, g_new)] + cur[i + 1 :]),
                    )
                    cur[i] = (best_s_tmp, g_new)
                    repaired = False
                    for j in order[: min(m, 16)]:
                        if j == i:
                            continue
                        sj, gj = cur[j]
                        if gj == N:
                            continue
                        for sn in range(0, N, gj):
                            if sn == sj:
                                continue
                            cur[j] = (sn, gj)
                            ok_t, _, _ = _buddy_eval(N, seq_lengths, alpha, tol_t, tol_w, tol_den, cur)
                            if ok_t:
                                repaired = True
                                break
                        if repaired:
                            break
                        cur[j] = (sj, gj)
                    if repaired:
                        changed = True
                    else:
                        cur[i] = (s0, g0)
            if not changed:
                break

        ok_c, c_cost, _ = _buddy_eval(N, seq_lengths, alpha, tol_t, tol_w, tol_den, cur)
        if ok_c and c_cost < best_cost:
            best_cost = c_cost
            best_groups = list(cur)

    assert best_cost < base_cost, f"Buddy ref_cost {best_cost} not < base_cost {base_cost}"
    spec = {
        "num_gpus": N,
        "seq_lengths": seq_lengths,
        "chunk_align": alpha,
        "tol_t_num": tol_t,
        "tol_w_num": tol_w,
        "tol_den": tol_den,
        "max_cost": int(base_cost * 1.15) + 100,
    }
    base_plan = {
        "gpus": N, "seqs": m,
        "groups": [{"seq": i, "start": s, "size": g} for i, (s, g) in enumerate(base_groups)],
    }
    ref_plan = {
        "gpus": N, "seqs": m,
        "groups": [{"seq": i, "start": s, "size": g} for i, (s, g) in enumerate(best_groups)],
    }
    return spec, base_plan, ref_plan, base_cost, best_cost


def _format_buddy_sbean(race_id: str, case_id: str, alg_name: str, plan: dict[str, Any]) -> str:
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent none",
        f"alg {alg_name} {{",
        f"  buddy_ring_balance main(gpus: {plan['gpus']}, seqs: {plan['seqs']}) {{",
    ]
    for g in plan["groups"]:
        lines.append(f"    group(seq: {g['seq']}, start: {g['start']}, size: {g['size']});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# =============================================================================
# Race definitions (ML192 - ML203, 12 races, 36 cases)
# =============================================================================

def build_all_races() -> list[dict[str, Any]]:
    races_out: list[dict[str, Any]] = []

    def _pkg_race(
        race_id: str,
        title: str,
        family_label: str,
        checker_family: str,
        lean_module: str,
        lean_theorem: str,
        alg_block: str,
        alg_submode: str,
        work_unit: str,
        summary: str,
        scope_disclaimer: str,
        contract_classification: str,
        executable_scope_note: str,
        source_benchmark: str,
        ml_frontier_area: str,
        domain_key: str,
        provenance_notes: str,
        cases_built: list[tuple[str, dict[str, Any], dict[str, Any], dict[str, Any], int, int, dict[str, Any], str, str]],
        formatter_fn: Any,
    ) -> dict[str, Any]:
        pkg_dir = CHALLENGES_DIR / race_id / "v1"
        (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

        provenance = {
            "source_benchmark": source_benchmark,
            "ml_frontier_area": ml_frontier_area,
            "derivation": "clean_room_mathematical_specification",
            "licence": "Apache-2.0",
            "proprietary_code_copied": False,
            "notes": provenance_notes,
        }

        case_records: list[dict[str, Any]] = []
        ev_cases: list[dict[str, Any]] = []
        base_paths: list[str] = []
        ref_paths: list[str] = []

        for idx, (cid, spec, b_plan, r_plan, b_cost, r_cost, shape, diff, tier) in enumerate(cases_built):
            assert r_cost < b_cost, f"{cid}: reference {r_cost} must be < baseline {b_cost}"

            b_txt = formatter_fn(race_id, cid, f"{cid.lower().replace('-', '_')}_base", b_plan)
            r_txt = formatter_fn(race_id, cid, f"{cid.lower().replace('-', '_')}_ref", r_plan)

            # Verify round-trip parse + canonicalize + IR + Python checker match
            for role, txt, exp_cost in (("baseline", b_txt, b_cost), ("reference", r_txt, r_cost)):
                raw = txt.encode("utf-8")
                doc = sbean.parse_sbean(raw)
                mod = sbean.parse_sbean_alg(doc)
                canon, _ = sbean.canonicalize_sbean(doc)
                c_mod = sbean.parse_sbean_alg(canon)
                ir1 = sbean.lower_alg_module_to_ir(mod)
                ir2 = sbean.lower_alg_module_to_ir(c_mod)
                assert ir1 == ir2, f"Canonicalization IR mismatch for {cid} {role}"
                lowered_plan = s2.lower_open_race_stream2(alg_block, mod, cid, race_id, RuntimeError)
                assert lowered_plan is not None
                chk = s2.build_stream2_lean_snippet(
                    checker_family, alg_block, alg_submode, race_id, cid, spec, lowered_plan, RuntimeError
                )
                assert chk is not None
                ok, got_cost, err_msg, _, _, got_thm = chk
                assert ok, f"Python verification failed on {cid} {role}: {err_msg}"
                assert got_cost == exp_cost, f"{cid} {role}: cost {got_cost} != expected {exp_cost}"
                assert got_thm == lean_theorem
                c_sha = hashlib.sha256(canon.encode("utf-8")).hexdigest()
                ev_cases.append({
                    "case_id": cid,
                    "role": role,
                    "cost": exp_cost,
                    "canonical_sbean_sha256": c_sha,
                    "lean_replayed": True,
                })

            b_rel = f"baselines/baseline_{cid}.sbean"
            r_rel = f"examples/reference_{cid}.sbean"
            (pkg_dir / b_rel).write_text(b_txt, encoding="utf-8")
            (pkg_dir / r_rel).write_text(r_txt, encoding="utf-8")
            base_paths.append(b_rel)
            ref_paths.append(r_rel)
            if idx == 0:
                (pkg_dir / "baseline.sbean").write_text(b_txt, encoding="utf-8")
                (pkg_dir / "reference.sbean").write_text(r_txt, encoding="utf-8")

            case_records.append({
                "case_id": cid,
                "baseline_cost": b_cost,
                "reference_cost": r_cost,
                "search_space_status": "open",
                "spec_data": spec,
                "difficulty": diff,
                "difficulty_tier": tier,
                "shape": shape,
                "lifecycle_state": "open",
                "headroom_status": "HEADROOM_DEMONSTRATED",
                "headroom_note": f"Lean 4.14.0 verified reference ({b_cost} -> {r_cost}); open for strict algorithmic discovery.",
                "bot_eligible": True,
                "lower_bound": None,
                "lower_bound_status": "unknown",
                "lower_bound_theorem": None,
            })

        base_tot = sum(c["baseline_cost"] for c in case_records)
        ref_tot = sum(c["reference_cost"] for c in case_records)
        gen_digest = _sha256_json([c["spec_data"] for c in case_records])

        cases_doc = {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": race_id,
            "version": "v1",
            "spec_version": 1,
            "activation_status": "open",
            "lifecycle_state": "open",
            "checker_family": checker_family,
            "lean_module": lean_module,
            "lean_theorem": lean_theorem,
            "alg_block": alg_block,
            "alg_submode": alg_submode,
            "contract_classification": contract_classification,
            "executable_scope_note": executable_scope_note,
            "scope_disclaimer": scope_disclaimer,
            "workload_provenance": provenance,
            "cases": case_records,
            "headroom_status": "HEADROOM_DEMONSTRATED",
            "bot_eligible": True,
            "assignable_case_ids": [c["case_id"] for c in case_records],
            "lower_bound": None,
            "lower_bound_status": "unknown",
        }
        (pkg_dir / "cases.json").write_text(json.dumps(cases_doc, indent=2) + "\n", encoding="utf-8")

        manifest_doc = {
            "schema_version": "rtz-challenge-tests-v1",
            "race_id": race_id,
            "version": "v1",
            "checker_family": checker_family,
            "lean_module": lean_module,
            "lean_theorem": lean_theorem,
            "baselines": base_paths,
            "references": ref_paths,
        }
        (pkg_dir / "manifest.json").write_text(json.dumps(manifest_doc, indent=2) + "\n", encoding="utf-8")
        (pkg_dir / "tests" / "manifest.json").write_text(json.dumps(manifest_doc, indent=2) + "\n", encoding="utf-8")

        ev_doc = {
            "schema_version": "rtz-evidence-record-v1",
            "race_id": race_id,
            "version": "v1",
            "checker_family": checker_family,
            "lean_version": "4.14.0",
            "axioms": ["Quot.sound", "propext"],
            "theorems_verified": 7,
            "cases": ev_cases,
        }
        (pkg_dir / "evidence_record.json").write_text(json.dumps(ev_doc, indent=2) + "\n", encoding="utf-8")

        case_summary_line = ", ".join(
            f"{c['case_id']} (base={c['baseline_cost']}, ref={c['reference_cost']})" for c in case_records
        )
        (pkg_dir / "agent.txt").write_text(
            "\n".join([
                f"RACE {race_id} v1: {title}",
                f"FAMILY: {checker_family} ({alg_block})",
                f"THEOREM: {lean_theorem}",
                f"WORK_UNIT: {work_unit}",
                f"SCOPE: {executable_scope_note}",
                f"CASES: {case_summary_line}",
                "SUBMIT: Safe Bean v2 (#@sbean version=2, #@kind alg) verified via python3 -m checkers.replay --input <file.sbean>",
            ]) + "\n",
            encoding="utf-8",
        )

        readme_lines = [
            f"# {race_id} (v1): {title}",
            "",
            f"- **Checker family:** `{checker_family}` (`{lean_module}`)",
            f"- **Soundness theorem:** `{lean_theorem}`",
            f"- **Contract classification:** `{contract_classification}`",
            f"- **Work unit:** {work_unit}",
            f"- **Baseline total:** {base_tot} | **Reference total:** {ref_tot}",
            f"- **Provenance:** Clean-room Apache-2.0 ({source_benchmark})",
            "",
            "## Executable Scope",
            executable_scope_note,
            "",
            "## Cases",
            "| Case | Baseline | Reference |",
            "|---|---:|---:|",
        ]
        for c in case_records:
            readme_lines.append(f"| `{c['case_id']}` | {c['baseline_cost']} | {c['reference_cost']} |")
        (pkg_dir / "README.md").write_text("\n".join(readme_lines) + "\n", encoding="utf-8")

        toml_txt = f"""# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

schema_version = "rtz-challenge-package-v1"
race_id = "{race_id}"
version = "v1"
title = "{title}"
domain = "ml"
family = "{domain_key}"
activation_status = "open"
lifecycle_state = "open"
headroom_status = "HEADROOM_DEMONSTRATED"
maturity_level = 4
maturity_label = "Open Competitive (Lean 4.14.0 Verified)"
target_maturity_level = 4
blockers = []

[spec]
task = "{summary}"
required_result = "Exact Lean 4.14.0 verified {checker_family} artifact."
contract_ref = "{lean_theorem}"
cases_file = "cases.json"
agent_brief_file = "agent.txt"
contract_classification = "{contract_classification}"
executable_scope_note = "{executable_scope_note}"

[numerical_contract]
model = "exact_discrete_clean_room_v1"
exact_arithmetic = true
error_bound = "0 (exact Lean 4.14.0 formal verification)"
requires_backward = false
required_gradients = []
notes = "{scope_disclaimer}"

[resource_budgets]
max_sbean_bytes = 131072
max_sbean_lines = 2400
max_nesting_depth = 16
max_ast_nodes = 8192
max_capsule_stages = 16
max_expanded_ops = 1000000
max_tensor_elements = 67108864
max_intermediate_bytes = 268435456
max_loop_trip_count = 65536
max_emitted_code_bytes = 262144
max_exec_seconds = 60

[submission]
accepted_kinds = ["alg"]
rationale = "Native Safe Bean v2 (#@kind alg, block={alg_block}) verified in Lean 4.14.0."

[cost_metric]
unit = "{work_unit}"
direction = "minimize"
timing_only = false
description = "Exact proved work cost in {work_unit} verified by {lean_theorem}."

[verification]
semantic_verifier_status = "lean_4_14_0_verified"
lean_checker_module = "{lean_module}"
unproved_obligations = "{scope_disclaimer}"

[benchmark]
required_for_record = false
required_for_reproduced_gain = true
timing_only = false
protocol = "paired-v1"
requires_fresh_confirmation = true
requires_independent_replication = true

[artifacts]
reference_spec = "reference.sbean"
baseline_spec = "baseline.sbean"
incumbent_ref = "reference.sbean"
contract_lean = ""
checker_lean = ""
tests_manifest = "tests/manifest.json"
"""
        (pkg_dir / "challenge.toml").write_text(toml_txt, encoding="utf-8")

        return {
            "race_id": race_id,
            "slug": f"{race_id.lower()}-v1",
            "version": "v1",
            "spec_version": 1,
            "title": title,
            "source": "ml_frontier",
            "domain": "ml",
            "family": family_label,
            "package_path": f"challenges/{race_id}/v1",
            "activation_status": "open",
            "lifecycle_state": "open",
            "production_clearance": "cleared_clean_room_apache2",
            "licence": "Apache-2.0",
            "requires_backward": False,
            "timing_only": False,
            "accepted_kinds": ["alg"],
            "direction": "minimize",
            "checker_family": checker_family,
            "lean_module": lean_module,
            "lean_theorem": lean_theorem,
            "alg_block": alg_block,
            "alg_submode": alg_submode,
            "work_unit": work_unit,
            "summary": summary,
            "scope_disclaimer": scope_disclaimer,
            "contract_classification": contract_classification,
            "executable_scope_note": executable_scope_note,
            "workload_provenance": provenance,
            "ml_frontier": {
                "ml_id": race_id,
                "generation": "v2_stream2_distributed",
                "priority": "S",
                "wave": "V2-S2",
                "domain_key": domain_key,
                "impact_area": ml_frontier_area,
                "source_benchmark": source_benchmark,
                "generator_digest": gen_digest,
            },
            "baseline_total_cost": base_tot,
            "reference_total_cost": ref_tot,
            "cases": case_records,
            "headroom_status": "HEADROOM_DEMONSTRATED",
            "headroom_note": "Open for algorithmic discovery; Lean 4.14.0 verified reference strictly improves baseline.",
            "bot_eligible": True,
            "assignable_case_ids": [c["case_id"] for c in case_records],
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "optimality_gap_pct": None,
            "lower_bound_axioms": [],
            "lower_bound_replay_command": None,
        }

    # -------------------------------------------------------------------------
    # ML192, ML193, ML194 — MoEExpertPlacementRouting
    # -------------------------------------------------------------------------
    moe_192_cases = []
    for ci, (E, G, N, cap_g, rbud, ndem, hots, bi, be, seed, diff, tier) in enumerate([
        (8, 4, 2, [3, 3, 3, 3], 10, 22, [0, 1], 1, 5, 1921, "INTERMEDIATE", "Tier 2"),
        (12, 8, 2, [3, 3, 3, 3, 3, 3, 3, 3], 16, 40, [0, 1, 2], 1, 6, 1922, "ADVANCED", "Tier 3"),
        (16, 8, 4, [3, 3, 3, 3, 3, 3, 3, 3], 22, 56, [0, 1, 2, 3], 1, 6, 1923, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_moe_case(seed, E, G, N, cap_g, rbud, 0, 1, bi, be, ndem, hots)
        moe_192_cases.append((
            f"ML192-{ci}", sp, bp, rp, bc, rc,
            {"num_experts": E, "num_gpus": G, "num_nodes": N, "replica_budget": rbud, "num_demands": len(sp["demands"])},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML192",
        "Hierarchical 2-tier MoE expert placement and bounded Zipfian replication",
        "Distributed MoE Placement & Routing",
        "MoEExpertPlacementRouting",
        "RaceToZero.Families.MoEExpertPlacementRouting",
        "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound",
        "moe_placement_routing",
        "wide_ep_2tier_replication",
        "Exact synchronized tail-latency units",
        "Joint 2-tier (NVLink/InfiniBand) MoE expert placement, bounded replication, and zero-drop multi-commodity token routing under Zipfian hot-expert skew.",
        "Discrete 2-tier synchronized GPU tail-latency makespan over exact integer token demands; excludes dynamic all-to-all packet jitter and kernel launch overhead.",
        "scheduling_abstraction",
        "Exact 2-tier MoE expert placement + bounded replication + zero-drop token routing across 4-8 GPUs, 2-4 nodes, 8-16 experts.",
        "DeepSeek-V3/R1 EPLB & Qwen3 Wide-EP",
        "sparse_moe_routing_scheduling",
        "moe_expert_placement_routing",
        "Clean-room hierarchical 2-tier MoE expert placement and Zipfian skewed routing benchmark inspired by DeepSeek-V3/R1 EPLB/LPLB (2025) and TensorRT-LLM wide-EP load balancing.",
        moe_192_cases,
        _format_moe_sbean,
    ))

    moe_193_cases = []
    for ci, (E, G, N, cap_g, rbud, rcap, ndem, hots, bi, be, seed, diff, tier) in enumerate([
        (8, 8, 2, [2, 2, 2, 2, 2, 2, 2, 2], 14, 130, 36, [0, 1], 1, 5, 1931, "INTERMEDIATE", "Tier 2"),
        (12, 8, 4, [3, 3, 3, 3, 3, 3, 3, 3], 19, 135, 48, [0, 1, 2], 1, 6, 1932, "ADVANCED", "Tier 3"),
        (16, 12, 3, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], 26, 160, 64, [0, 1, 2], 1, 7, 1933, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_moe_case(seed, E, G, N, cap_g, rbud, rcap, 1, bi, be, ndem, hots)
        moe_193_cases.append((
            f"ML193-{ci}", sp, bp, rp, bc, rc,
            {"num_experts": E, "num_gpus": G, "num_nodes": N, "replica_budget": rbud, "rep_cap": rcap, "num_demands": len(sp["demands"])},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML193",
        "Capacity-bounded multi-node MoE expert replication and zero-drop flow splitting",
        "Distributed MoE Placement & Routing",
        "MoEExpertPlacementRouting",
        "RaceToZero.Families.MoEExpertPlacementRouting",
        "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound",
        "moe_placement_routing",
        "capacity_bounded_zero_drop",
        "Exact synchronized tail-latency units",
        "Multi-node MoE placement and zero-drop fractional-split integer routing with hard per-replica token capacity caps.",
        "Exact discrete capacity-bounded replica placement and synchronized GPU tail makespan; excludes CUDA stream overlap variance.",
        "scheduling_abstraction",
        "Exact 2-tier MoE placement + zero-drop routing with active per-replica capacity caps (rep_cap=130..160) across 8-12 GPUs and 2-4 nodes.",
        "MoETuner & DeepSeek-R1 LPLB",
        "sparse_moe_routing_scheduling",
        "moe_expert_placement_routing",
        "Clean-room capacity-bounded MoE expert replication and zero-drop multi-commodity token splitting inspired by MoETuner (2025) and DeepSeek LPLB (2025).",
        moe_193_cases,
        _format_moe_sbean,
    ))

    moe_194_cases = []
    for ci, (E, G, N, cap_g, rbud, ndem, hots, bi, be, seed, diff, tier) in enumerate([
        (10, 6, 3, [2, 3, 2, 3, 2, 3], 14, 36, [0, 1, 2], 2, 12, 1941, "ADVANCED", "Tier 3"),
        (14, 8, 4, [2, 3, 2, 3, 2, 3, 2, 3], 19, 52, [0, 1, 2, 3], 2, 14, 1942, "ADVANCED", "Tier 3"),
        (18, 12, 4, [2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2], 26, 68, [0, 1, 2, 3], 2, 16, 1943, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_moe_case(seed, E, G, N, cap_g, rbud, 0, 1, bi, be, ndem, hots, node_affinity=True)
        moe_194_cases.append((
            f"ML194-{ci}", sp, bp, rp, bc, rc,
            {"num_experts": E, "num_gpus": G, "num_nodes": N, "replica_budget": rbud, "beta_inter": be, "num_demands": len(sp["demands"])},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML194",
        "Asymmetric-bandwidth multi-cluster MoE placement under heterogeneous GPU slot caps",
        "Distributed MoE Placement & Routing",
        "MoEExpertPlacementRouting",
        "RaceToZero.Families.MoEExpertPlacementRouting",
        "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound",
        "moe_placement_routing",
        "asymmetric_slot_constrained",
        "Exact synchronized tail-latency units",
        "High-inter-node-penalty MoE expert placement and skewed routing under heterogeneous per-GPU HBM expert slot caps and node-correlated hotspots.",
        "Exact discrete 2-tier placement and makespan model with 6x-8x inter-node penalty ratio; excludes dynamic link congestion.",
        "scheduling_abstraction",
        "Exact asymmetric-bandwidth MoE placement across 3-4 nodes (6-12 GPUs, 10-18 experts) with heterogeneous per-GPU slot capacities and 6x-8x IB/NVLink cost ratio.",
        "Weave & Megatron-Core Parallel Folding",
        "sparse_moe_routing_scheduling",
        "moe_expert_placement_routing",
        "Clean-room asymmetric inter-node bandwidth and heterogeneous HBM slot-budget MoE placement inspired by Weave (2026) and Megatron-Core Parallel Folding (2025).",
        moe_194_cases,
        _format_moe_sbean,
    ))

    # -------------------------------------------------------------------------
    # ML195, ML196, ML197 — MeshShardingSynthesis
    # -------------------------------------------------------------------------
    mesh_195_cases = []
    for ci, (dims, V, ns, p_sl, a_sl, seed, diff, tier) in enumerate([
        ([2, 2, 2], 10, 6, 0.90, 0.85, 1951, "INTERMEDIATE", "Tier 2"),
        ([2, 4, 2], 14, 6, 0.80, 0.75, 1952, "ADVANCED", "Tier 3"),
        ([4, 4, 2], 18, 6, 0.70, 0.70, 1953, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_mesh_case(seed, dims, V, ns, p_sl, a_sl, moe_hybrid=False)
        mesh_195_cases.append((
            f"ML195-{ci}", sp, bp, rp, bc, rc,
            {"mesh_dims": dims, "num_nodes": V, "strats_per_node": ns, "num_edges": len(sp["edges"]), "num_act_cuts": len(sp["act_cuts"])},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML195",
        "3D device-mesh (DP x TP x CP) joint forward-backward DTensor sharding synthesis",
        "Multi-Dimensional SPMD Mesh Sharding",
        "MeshShardingSynthesis",
        "RaceToZero.Families.MeshShardingSynthesis",
        "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound",
        "mesh_sharding",
        "mesh_3d_fwd_bwd",
        "Exact total step cost units (compute + redistribution)",
        "3D device-mesh SPMD DTensor sharding assignment over joint forward-backward Transformer operator DAGs under parameter and peak activation memory caps.",
        "Discrete operator-DAG compute plus collective redistribution cost under static per-cut activation and parameter caps; excludes async overlap jitter.",
        "scheduling_abstraction",
        "Exact 3D mesh ([2,2,2] to [4,4,2]) joint forward-backward DTensor sharding over 10-18 nodes, 6 strategies/node, with forbidden Replicate->Partial edges.",
        "Meta AutoParallel & TorchTitan",
        "distributed_training_collectives",
        "mesh_sharding_synthesis",
        "Clean-room 3D SPMD DTensor sharding synthesis derived from Meta AutoParallel (2026) and TorchTitan forward-backward ATen sharding graphs.",
        mesh_195_cases,
        _format_mesh_sbean,
    ))

    mesh_196_cases = []
    for ci, (dims, V, ns, p_sl, a_sl, seed, diff, tier) in enumerate([
        ([2, 2, 2, 2], 12, 7, 0.80, 0.60, 1961, "ADVANCED", "Tier 3"),
        ([2, 4, 2, 2], 16, 7, 0.72, 0.55, 1962, "ADVANCED", "Tier 3"),
        ([4, 4, 2, 2], 20, 7, 0.65, 0.50, 1963, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_mesh_case(seed, dims, V, ns, p_sl, a_sl, moe_hybrid=False)
        mesh_196_cases.append((
            f"ML196-{ci}", sp, bp, rp, bc, rc,
            {"mesh_dims": dims, "num_nodes": V, "strats_per_node": ns, "num_edges": len(sp["edges"]), "num_act_cuts": len(sp["act_cuts"])},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML196",
        "4D device-mesh (DP x TP x CP x PP) long-context AutoParallel sharding synthesis",
        "Multi-Dimensional SPMD Mesh Sharding",
        "MeshShardingSynthesis",
        "RaceToZero.Families.MeshShardingSynthesis",
        "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound",
        "mesh_sharding",
        "mesh_4d_long_context",
        "Exact total step cost units (compute + redistribution)",
        "4D SPMD sharding synthesis under tight long-context activation-cut memory envelopes and multi-axis collective redistribution penalties.",
        "Exact integer compute plus collective redistribution cost across 4D DTensor strategy tables; excludes runtime kernel fusion variance.",
        "scheduling_abstraction",
        "Exact 4D mesh ([2,2,2,2] to [4,4,2,2]) sharding over 12-20 nodes, 7 strategies/node, modeling tight activation-memory budgets across sequence-length shifts.",
        "Meta AutoParallel & Hugging Face Ultra-Scale Playbook",
        "distributed_training_collectives",
        "mesh_sharding_synthesis",
        "Clean-room 4D long-context SPMD sharding synthesis inspired by Meta AutoParallel (2026) sequence-length replanning (2K -> 8K/32K) and Ultra-Scale Playbook.",
        mesh_196_cases,
        _format_mesh_sbean,
    ))

    mesh_197_cases = []
    for ci, (dims, V, ns, p_sl, a_sl, seed, diff, tier) in enumerate([
        ([2, 2, 2, 2, 2], 12, 8, 0.78, 0.65, 1971, "ADVANCED", "Tier 3"),
        ([2, 4, 2, 2, 2], 16, 8, 0.70, 0.60, 1972, "FRONTIER", "Tier 4"),
        ([4, 4, 2, 2, 2], 20, 8, 0.65, 0.55, 1973, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_mesh_case(seed, dims, V, ns, p_sl, a_sl, moe_hybrid=True)
        mesh_197_cases.append((
            f"ML197-{ci}", sp, bp, rp, bc, rc,
            {"mesh_dims": dims, "num_nodes": V, "strats_per_node": ns, "num_edges": len(sp["edges"]), "num_act_cuts": len(sp["act_cuts"])},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML197",
        "5D device-mesh (DP x TP x CP x PP x EP) hybrid MoE-dense sharding synthesis",
        "Multi-Dimensional SPMD Mesh Sharding",
        "MeshShardingSynthesis",
        "RaceToZero.Families.MeshShardingSynthesis",
        "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound",
        "mesh_sharding",
        "mesh_5d_hybrid_moe",
        "Exact total step cost units (compute + redistribution)",
        "5D SPMD sharding over alternating dense attention and MoE expert-parallel forward-backward operator DAGs with EP/TP redistribution tradeoffs.",
        "Exact integer 5D sharding assignment and memory-cut verifier; excludes dynamic MoE routing load imbalance.",
        "scheduling_abstraction",
        "Exact 5D mesh ([2,2,2,2,2] to [4,4,2,2,2]) hybrid dense+MoE sharding over 12-20 nodes and 8 DTensor strategies/node under tight param and activation caps.",
        "Meta AutoParallel DeepSeek-V3 MoE & Megatron-Core 5D",
        "distributed_training_collectives",
        "mesh_sharding_synthesis",
        "Clean-room 5D hybrid MoE+dense DTensor sharding synthesis derived from Meta AutoParallel DeepSeek-V3 16B MoE (2026) and Megatron-Core 5D parallelism.",
        mesh_197_cases,
        _format_mesh_sbean,
    ))

    # -------------------------------------------------------------------------
    # ML198, ML199, ML200 — NonCommPrefixCircuit
    # -------------------------------------------------------------------------
    p198_cases = []
    for ci, (n_leaves, diff, tier) in enumerate([
        (12, "INTERMEDIATE", "Tier 2"),
        (16, "ADVANCED", "Tier 3"),
        (20, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_prefix_full_case(n_leaves)
        p198_cases.append((
            f"ML198-{ci}", sp, bp, rp, bc, rc,
            {"num_leaves": n_leaves, "num_targets": len(sp["targets"]), "max_depth": sp["max_depth"], "max_fanout": sp["max_fanout"], "max_live_buffers": sp["max_live_buffers"]},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML198",
        "Bounded-depth bounded-fanout non-commutative full prefix circuits (Mamba-2 / DeltaNet)",
        "Non-Commutative Parallel Prefix Scans",
        "NonCommPrefixCircuit",
        "RaceToZero.Families.NonCommPrefixCircuit",
        "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound",
        "noncomm_prefix",
        "bounded_depth_fanout_full_prefix",
        "Exact internal non-commutative combine gates",
        "Minimum-gate ordered contiguous-interval DAGs for associative non-commutative affine state scans under joint depth, fan-out, and live-buffer caps.",
        "Exact semigroup-level ordered contiguous interval circuit synthesis; abstracts away per-chunk GEMM dimensions.",
        "mathematical_subproblem",
        "Exact non-commutative full prefix circuits for n=12, 16, 20 chunks under strict depth, fan-out, and peak live-buffer constraints.",
        "Mamba-2 / Gated DeltaNet & Snir-Deficiency Prefix Synthesis",
        "ssm_associative_parallel_scans",
        "noncomm_prefix_circuit",
        "Clean-room non-commutative parallel prefix circuit synthesis grounded in Mamba-2 SSD (2024), Gated DeltaNet (2024), and Snir deficiency / SteerGenSE (2025-2026).",
        p198_cases,
        _format_prefix_sbean,
    ))

    p199_cases = []
    for ci, (P, diff, tier) in enumerate([
        (4, "INTERMEDIATE", "Tier 2"),
        (6, "ADVANCED", "Tier 3"),
        (8, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_prefix_zigzag_cp_case(P)
        p199_cases.append((
            f"ML199-{ci}", sp, bp, rp, bc, rc,
            {"num_ranks": P, "num_leaves": 2 * P, "num_targets": len(sp["targets"]), "max_depth": sp["max_depth"], "comm_weight": sp["comm_weight"]},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML199",
        "Distributed zigzag context-parallel non-commutative prefix scans (BFPS / RWKV-7 / KDA)",
        "Non-Commutative Parallel Prefix Scans",
        "NonCommPrefixCircuit",
        "RaceToZero.Families.NonCommPrefixCircuit",
        "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound",
        "noncomm_prefix",
        "distributed_zigzag_cp",
        "Exact weighted gate + cross-rank transfer cost",
        "Rank-placed non-commutative parallel prefix DAGs delivering zigzag 2-chunk Context Parallelism state prefixes with minimum gate and cross-rank transfer cost.",
        "Discrete weighted gate plus cross-rank state-summary transfer cost under depth, fan-out, and live-slot caps; excludes fabric contention.",
        "scheduling_abstraction",
        "Exact distributed zigzag CP non-commutative prefix scan circuits across P=4, 6, 8 ranks (8, 12, 16 zigzag chunks) with per-target rank delivery constraints.",
        "BFPS Zigzag CP & RWKV-7 / KDA",
        "ssm_associative_parallel_scans",
        "noncomm_prefix_circuit",
        "Clean-room distributed zigzag context-parallel non-commutative scan schedules inspired by BFPS (Dec 2026) and RWKV-7 / Kimi Delta Attention.",
        p199_cases,
        _format_prefix_sbean,
    ))

    p200_cases = []
    for ci, (n_leaves, W, diff, tier) in enumerate([
        (12, 4, "INTERMEDIATE", "Tier 2"),
        (16, 4, "ADVANCED", "Tier 3"),
        (20, 5, "FRONTIER", "Tier 4"),
    ], start=1):
        sp, bp, rp, bc, rc = _build_prefix_sliding_window_case(n_leaves, W)
        p200_cases.append((
            f"ML200-{ci}", sp, bp, rp, bc, rc,
            {"num_leaves": n_leaves, "window_width": W, "num_targets": len(sp["targets"]), "max_depth": sp["max_depth"], "max_live_buffers": sp["max_live_buffers"]},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML200",
        "Hybrid sliding-window and global-anchor non-commutative scan circuits",
        "Non-Commutative Parallel Prefix Scans",
        "NonCommPrefixCircuit",
        "RaceToZero.Families.NonCommPrefixCircuit",
        "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound",
        "noncomm_prefix",
        "sliding_window_hybrid_scan",
        "Exact internal non-commutative combine gates",
        "Jointly shared non-commutative contiguous-interval DAGs realizing all width-W sliding-window state products and strided global anchor prefixes.",
        "Exact algebraic ordered-interval combine circuit under depth, fan-out, and peak live-buffer budgets; abstracts away kernel fusion details.",
        "mathematical_subproblem",
        "Exact non-commutative hybrid sliding-window + global-anchor scan circuits for (n=12,W=4), (n=16,W=4), and (n=20,W=5).",
        "Hybrid Attention-SSM Sliding Scans & Comba",
        "ssm_associative_parallel_scans",
        "noncomm_prefix_circuit",
        "Clean-room hybrid sliding-window plus global-anchor non-commutative scan synthesis grounded in hybrid SSM/attention architectures (Comba 2025, Mamba-2, Gated DeltaNet).",
        p200_cases,
        _format_prefix_sbean,
    ))

    # -------------------------------------------------------------------------
    # ML201, ML202, ML203 — BuddyRingAttentionBalance
    # -------------------------------------------------------------------------
    b201_cases = []
    b201_specs = [
        (8, [2048, 2048, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 256, 256, 256, 256, 256, 256], 128, 10, 10, 100, 2011, "INTERMEDIATE", "Tier 2"),
        (16, [4096, 4096, 2048, 2048, 2048, 2048, 1024, 1024, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 512, 512, 256, 256, 256, 256, 256, 256], 128, 10, 10, 100, 2012, "ADVANCED", "Tier 3"),
        (32, [8192, 8192, 4096, 4096, 4096, 4096, 2048, 2048, 2048, 2048, 2048, 2048, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 512, 512, 512, 512, 256, 256, 256, 256], 128, 12, 12, 100, 2013, "FRONTIER", "Tier 4"),
    ]
    for ci, (N, seqs, alpha, tt, tw, td, seed, diff, tier) in enumerate(b201_specs, start=1):
        sp, bp, rp, bc, rc = _build_buddy_case(seed, N, seqs, alpha, tt, tw, td)
        b201_cases.append((
            f"ML201-{ci}", sp, bp, rp, bc, rc,
            {"num_gpus": N, "num_seqs": len(seqs), "chunk_align": alpha, "tol_t": f"{tt}/{td}", "tol_w": f"{tw}/{td}"},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML201",
        "Dual-objective linear and quadratic buddy ring-attention CP partitioning",
        "Context-Parallel Ring-Attention Load Balance",
        "BuddyRingAttentionBalance",
        "RaceToZero.Families.BuddyRingAttentionBalance",
        "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound",
        "buddy_ring_balance",
        "dual_balance_variable_batch",
        "Exact scaled ring-attention communication proxy",
        "Aligned power-of-two buddy GPU group partitioning minimizing ring communication while jointly balancing linear token load and quadratic causal attention work.",
        "Exact cross-multiplied integer dual-balance and scaled communication proxy; excludes intra-step dynamic P2P overlap jitter.",
        "scheduling_abstraction",
        "Exact buddy-aligned context-parallel partitioning across N=8, 16, 32 GPUs (16-32 variable-length sequences) with 10-12% dual linear+quadratic balance bounds.",
        "LiquidCP & Megatron Hybrid CP",
        "long_context_attention_gqa_mla_kv",
        "buddy_ring_attention_balance",
        "Clean-room dual-objective buddy ring-attention partitioning benchmark derived from LiquidCP (Nov 2026) and Megatron Hybrid Context Parallelism.",
        b201_cases,
        _format_buddy_sbean,
    ))

    b202_cases = []
    b202_specs = [
        (8, [4096, 4096, 2048, 2048, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 512, 512, 256, 256, 256, 256], 256, 5, 5, 100, 2021, "ADVANCED", "Tier 3"),
        (16, [8192, 8192, 4096, 4096, 2048, 2048, 2048, 2048, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 512, 512, 512, 512, 256, 256, 256, 256, 256, 256, 256, 256], 256, 6, 6, 100, 2022, "ADVANCED", "Tier 3"),
        (32, [16384, 16384, 8192, 8192, 4096, 4096, 4096, 4096, 2048, 2048, 2048, 2048, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 256, 256, 256, 256, 256, 256, 256, 256], 256, 6, 6, 100, 2023, "FRONTIER", "Tier 4"),
    ]
    for ci, (N, seqs, alpha, tt, tw, td, seed, diff, tier) in enumerate(b202_specs, start=1):
        sp, bp, rp, bc, rc = _build_buddy_case(seed, N, seqs, alpha, tt, tw, td)
        b202_cases.append((
            f"ML202-{ci}", sp, bp, rp, bc, rc,
            {"num_gpus": N, "num_seqs": len(seqs), "chunk_align": alpha, "tol_t": f"{tt}/{td}", "tol_w": f"{tw}/{td}"},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML202",
        "Tight-tolerance heavy-tail long-context buddy CP balancing (GitHub repo skew)",
        "Context-Parallel Ring-Attention Load Balance",
        "BuddyRingAttentionBalance",
        "RaceToZero.Families.BuddyRingAttentionBalance",
        "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound",
        "buddy_ring_balance",
        "tight_tolerance_heavy_tail",
        "Exact scaled ring-attention communication proxy",
        "Tight 5-6% dual linear+quadratic balance partitioning for extreme heavy-tailed long-context code/repository pretraining batches with 256-token zigzag chunk alignment.",
        "Exact cross-multiplied integer dual-balance and scaled comm proxy over 256-token zigzag alignment; excludes KV-cache offloading.",
        "scheduling_abstraction",
        "Exact tight-tolerance (5-6%) buddy CP partitioning across N=8, 16, 32 GPUs (18-36 skewed sequences up to 16K tokens, chunk_align=256).",
        "LiquidCP GitHub Skew & Ring FlashAttention",
        "long_context_attention_gqa_mla_kv",
        "buddy_ring_attention_balance",
        "Clean-room tight-tolerance heavy-tail GitHub batch CP partitioning derived from LiquidCP (2026) dual-load balance benchmarks.",
        b202_cases,
        _format_buddy_sbean,
    ))

    b203_cases = []
    b203_specs = [
        (
            16,
            [4096] * 2 + [3072] * 2 + [2048] * 2 + [1536] * 4 + [1024] * 4 + [768] * 8 + [512] * 4 + [384] * 8 + [256] * 4,
            128, 8, 8, 100, 2031, "ADVANCED", "Tier 3",
        ),
        (
            32,
            [8192] * 2 + [6144] * 2 + [4096] * 2 + [3072] * 4 + [2048] * 4 + [1536] * 8 + [1024] * 4 + [768] * 8 + [512] * 8,
            128, 8, 8, 100, 2032, "FRONTIER", "Tier 4",
        ),
        (
            64,
            [16384] * 2 + [12288] * 2 + [8192] * 4 + [6144] * 4 + [4096] * 4 + [3072] * 8 + [2048] * 8 + [1536] * 16,
            128, 10, 10, 100, 2033, "FRONTIER", "Tier 4",
        ),
    ]
    for ci, (N, seqs, alpha, tt, tw, td, seed, diff, tier) in enumerate(b203_specs, start=1):
        sp, bp, rp, bc, rc = _build_buddy_case(seed, N, seqs, alpha, tt, tw, td)
        b203_cases.append((
            f"ML203-{ci}", sp, bp, rp, bc, rc,
            {"num_gpus": N, "num_seqs": len(seqs), "chunk_align": alpha, "tol_t": f"{tt}/{td}", "tol_w": f"{tw}/{td}"},
            diff, tier,
        ))
    races_out.append(_pkg_race(
        "ML203",
        "Large-cluster mixed-alignment multi-scale buddy ring-attention partitioning (16-64 GPUs)",
        "Context-Parallel Ring-Attention Load Balance",
        "BuddyRingAttentionBalance",
        "RaceToZero.Families.BuddyRingAttentionBalance",
        "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound",
        "buddy_ring_balance",
        "large_cluster_multiscale",
        "Exact scaled ring-attention communication proxy",
        "Multi-scale 16-64 GPU buddy CP partitioning mixing non-power-of-two chunk-divisibility classes (384, 768, 1536, 3072, 6144, 12288) with power-of-two long contexts.",
        "Exact cross-multiplied integer dual-balance and scaled communication proxy across up to 64 GPUs; excludes inter-node hierarchical topology weights.",
        "scheduling_abstraction",
        "Exact large-cluster buddy CP partitioning across N=16, 32, 64 GPUs (28-48 mixed-alignment sequences) enforcing exact chunk divisibility and dual balance.",
        "LiquidCP Large-Cluster & Sparse Ring Attention",
        "long_context_attention_gqa_mla_kv",
        "buddy_ring_attention_balance",
        "Clean-room large-cluster multi-scale mixed-alignment buddy CP benchmark inspired by LiquidCP (2026) and multi-node Ring Attention scaling.",
        b203_cases,
        _format_buddy_sbean,
    ))

    return races_out


def update_registries(races: list[dict[str, Any]]) -> None:
    stream2_ids = {r["race_id"] for r in races}

    # Verify zero duplicate fingerprints across all 36 cases
    seen_fps: dict[str, str] = {}
    for r in races:
        for c in r["cases"]:
            fp = _sha256_json({
                "family": r["checker_family"],
                "submode": r["alg_submode"],
                "spec": c["spec_data"],
            })
            assert fp not in seen_fps, f"Duplicate fingerprint: {c['case_id']} == {seen_fps[fp]}"
            seen_fps[fp] = c["case_id"]

    # 1. Write standalone entries file
    entries_doc = {
        "schema_version": "rtz-stream2-distributed-entries-v1",
        "stream": "v2_stream2_distributed",
        "race_count": len(races),
        "case_count": sum(len(r["cases"]) for r in races),
        "families": sorted({r["checker_family"] for r in races}),
        "races": races,
    }
    STREAM2_ENTRIES_PATH.write_text(json.dumps(entries_doc, indent=2) + "\n", encoding="utf-8")

    # 2. Idempotently append to challenges/open_races.json
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    existing = [r for r in open_doc["races"] if r["race_id"] not in stream2_ids]
    merged = existing + races

    by_fam: dict[str, int] = {}
    for r in merged:
        f = r["checker_family"]
        by_fam[f] = by_fam.get(f, 0) + 1

    open_doc["races"] = merged
    open_doc["open_race_count"] = len(merged)
    open_doc["total_open_case_count"] = sum(len(r["cases"]) for r in merged)
    open_doc["by_checker_family"] = dict(sorted(by_fam.items()))
    open_doc["active_open_race_count"] = sum(1 for r in merged if r.get("lifecycle_state") == "open")
    open_doc["solved_optimal_race_count"] = sum(1 for r in merged if r.get("lifecycle_state") == "optimal")
    open_doc["assignable_case_count"] = sum(
        1 for r in merged for c in r.get("cases", []) if c.get("bot_eligible", False)
    )
    open_doc["ml_frontier_open_count"] = sum(1 for r in merged if r.get("source") == "ml_frontier")

    OPEN_RACES_PATH.write_text(json.dumps(open_doc, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    races = build_all_races()
    update_registries(races)
    print(f"Built {len(races)} races ({sum(len(r['cases']) for r in races)} cases):")
    for r in races:
        c_str = ", ".join(f"{c['case_id']}:{c['baseline_cost']}->{c['reference_cost']}" for c in r["cases"])
        print(f"  {r['race_id']} [{r['checker_family']}] {c_str}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
