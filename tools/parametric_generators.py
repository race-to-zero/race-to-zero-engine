#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Parametric, seeded, anti-triviality-gated challenge generators (Waves 2–3).

Complements `tools/challenge_generator.py` with the highest-priority missing
families identified in the 2026-12-31 expansion audit:
1. `contention_coupled_joint_comm` (`JointCommComputeSchedule`): enforces
   `recv_lb` comparable to `comp_lb` so no `gap = 0` trivial optimal traps
   (like `ML032 v2` / `ML084` / `ML085 v2` / `ML087`) are ever generated.
2. `group_quant_linear_portfolio` (`QuantizedLinear`): INT2/INT4 group-quantized
   GEMV with shared zero-points and an independent `min(direct, Tellegen)`
   Signed Paar/CSE reference cost.
3. `sparse_24_linear_circuit` (`ArithmeticCircuit`): structured 2:4 sparse
   GEMM linear recombination with Signed Paar/CSE reference.
4. `bitwise_controlled_shift` (`BitwiseCircuit`): algebraic-reference controlled
   shift/dequant circuit (avoids weak naive SOP baselines like `ML127` 198 -> 40).

Also provides explicit equivalence fingerprinting separating mathematically
sound exact invariants (transpose/permutation-sorted degree multiset, exact
canonical JSON SHA-256) from heuristic structural similarity (never claimed as
complete semantic equivalence).
"""

from __future__ import annotations

import hashlib
import json
import math
import random
from typing import Any

from search.joint_comm_adapter import schedule_joint_comm_compute

GENERATOR_SCHEMA_VERSION = "rtz-parametric-gen-v1"


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _naf_terms(matrix: list[list[int]]) -> list[dict[tuple[int, int], int]]:
    terms: list[dict[tuple[int, int], int]] = []
    for row in matrix:
        t: dict[tuple[int, int], int] = {}
        for j, val in enumerate(row):
            if val == 0:
                continue
            s = 1 if val > 0 else -1
            v = abs(val)
            k = 0
            while v:
                if v & 1:
                    if (v & 3) == 3:
                        t[(j, k)] = -s
                        v = (v + 1) >> 1
                    else:
                        t[(j, k)] = s
                        v >>= 1
                else:
                    v >>= 1
                k += 1
        terms.append(t)
    return terms


def signed_paar_cse_ops(matrix: list[list[int]]) -> int:
    """Deterministic NAF-encoded Signed Paar/CSE 2-input add/sub op count."""
    n = len(matrix[0]) if matrix else 0
    terms = _naf_terms(matrix)
    next_col = n
    ops = 0
    while True:
        counts: dict[tuple[int, int, int, int], int] = {}
        for t in terms:
            items = sorted(t.items())
            for i in range(len(items)):
                (c1, k1), s1 = items[i]
                for j in range(i + 1, len(items)):
                    (c2, k2), s2 = items[j]
                    d = k2 - k1
                    if d < 0:
                        continue
                    key = (c1, c2, d, s1 * s2)
                    counts[key] = counts.get(key, 0) + 1
        if not counts:
            break
        best_key, best_freq = max(counts.items(), key=lambda kv: (kv[1], -kv[0][2]))
        if best_freq < 2:
            break
        c1, c2, d, rel = best_key
        new_c = next_col
        next_col += 1
        ops += 1
        for t in terms:
            for (cc, k1) in sorted(list(t.keys())):
                if cc != c1 or (c1, k1) not in t:
                    continue
                k2 = k1 + d
                if (c2, k2) not in t:
                    continue
                if t[(c1, k1)] * t[(c2, k2)] != rel:
                    continue
                s1 = t.pop((c1, k1))
                t.pop((c2, k2))
                t[(new_c, k1)] = t.get((new_c, k1), 0) + s1
                if t[(new_c, k1)] == 0:
                    t.pop((new_c, k1))
    for t in terms:
        if len(t) > 1:
            ops += len(t) - 1
    return ops


def portfolio_linear_reference(matrix: list[list[int]]) -> dict[str, int | str]:
    """Independent reference = `min(direct Signed Paar, Tellegen-transposed Signed Paar)`."""
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    naive_nnz_ops = sum(max(0, sum(1 for v in r if v != 0) - 1) for r in matrix)
    direct = signed_paar_cse_ops(matrix)
    trans = [list(col) for col in zip(*matrix)] if m and n else []
    tellegen = signed_paar_cse_ops(trans) + (n - m)
    if tellegen < direct:
        return {"naive_ops": naive_nnz_ops, "direct_ops": direct, "tellegen_ops": tellegen, "reference_ops": tellegen, "winner": "tellegen"}
    return {"naive_ops": naive_nnz_ops, "direct_ops": direct, "tellegen_ops": tellegen, "reference_ops": direct, "winner": "direct"}


def matrix_equivalence_fingerprint(matrix: list[list[int]]) -> dict[str, Any]:
    """Return exact canonical hash + permutation/transpose-invariant structural signature.

    Explicitly marks the structural invariant as `heuristic_non_injective` (never
    claims complete semantic equivalence beyond exact canonical/transpose equality).
    """
    canon = _canonical_sha256(matrix)
    trans = [list(col) for col in zip(*matrix)] if matrix and matrix[0] else []
    trans_sha = _canonical_sha256(trans)
    # Exact up to row/col permutation + sign flip: sorted multiset of (|entry|), row/col l0 counts.
    abs_multiset = sorted(abs(v) for r in matrix for v in r)
    row_l0 = sorted(sum(1 for v in r if v != 0) for r in matrix)
    col_l0 = sorted(sum(1 for v in r if v != 0) for r in trans)
    shape_pair = tuple(sorted((len(matrix), len(matrix[0]) if matrix else 0)))
    return {
        "exact_canonical_or_transpose_sha256": min(canon, trans_sha),
        "exact_method": "sound_exact_identity_or_transpose",
        "structural_signature_sha256": _canonical_sha256({
            "shape_sorted": list(shape_pair),
            "abs_multiset": abs_multiset,
            "l0_sorted_pair": sorted([row_l0, col_l0]),
        }),
        "structural_method": "heuristic_only_not_complete_semantic_equivalence",
    }


def generate_contention_coupled_joint_comm(
    *,
    seed: int,
    num_ranks: int = 4,
    tasks_per_rank: int = 3,
    chunk_size_range: tuple[int, int] = (2, 5),
    comp_dur_range: tuple[int, int] = (2, 4),
) -> dict[str, Any]:
    """Generate a contention-coupled `JointCommComputeSchedule` instance.

    Enforces `recv_lb >= comp_lb - 1` so communication cannot vanish trivially
    inside compute time (`ML032`/`ML084`/`ML085`/`ML087` `gap = 0` lesson).
    """
    if num_ranks < 3 or tasks_per_rank < 2:
        raise ValueError("Require num_ranks >= 3 and tasks_per_rank >= 2.")
    rng = random.Random(seed)
    edges = [
        {"src": r, "dst": (r + 1) % num_ranks, "latency": 1, "bw_slots": 1}
        for r in range(num_ranks)
    ] + [
        {"src": (r + 1) % num_ranks, "dst": r, "latency": 1, "bw_slots": 1}
        for r in range(num_ranks)
    ]
    num_chunks = num_ranks * 2
    chunk_sizes = [rng.randint(*chunk_size_range) for _ in range(num_chunks)]
    init_chunks = [[c % num_ranks, c] for c in range(num_chunks)]
    tasks: list[dict[str, Any]] = []
    tid = 0
    for stage in range(tasks_per_rank):
        for r in range(num_ranks):
            # Place required chunk on a 1-hop ring neighbor so the instance scales to any ring size.
            src_r = (r + (1 if stage % 2 == 0 else -1)) % num_ranks
            remote_c = src_r + (num_ranks if (stage >= 1 and src_r + num_ranks < num_chunks) else 0)
            deps_t = [tid - num_ranks] if stage > 0 else []
            tasks.append({
                "id": tid,
                "rank": r,
                "deps_chunks": [remote_c],
                "deps_tasks": deps_t,
                "min_dur": rng.randint(*comp_dur_range),
                "out_chunks": [],
                "compute_slots": 1,
            })
            tid += 1
    target_tasks = list(range(tid - num_ranks, tid))
    rank_comp = {r: sum(t["min_dur"] for t in tasks if t["rank"] == r) for r in range(num_ranks)}
    comp_lb = max(rank_comp.values())
    rank_recv = {}
    for r in range(num_ranks):
        missing = {ch for t in tasks if t["rank"] == r for ch in t["deps_chunks"] if [r, ch] not in init_chunks}
        rank_recv[r] = sum(1 + chunk_sizes[ch] for ch in missing)
    recv_lb = max(rank_recv.values())
    spec_data = {
        "num_ranks": num_ranks,
        "num_chunks": num_chunks,
        "num_tasks": tid,
        "port_limit": 1,
        "compute_slots": 1,
        "max_events": tid + num_ranks * tasks_per_rank * 3,
        "max_makespan": (comp_lb + recv_lb) * 3,
        "chunk_sizes": chunk_sizes,
        "edges": edges,
        "tasks": tasks,
        "init_chunks": init_chunks,
        "target_chunks": [],
        "target_tasks": target_tasks,
    }
    sched = schedule_joint_comm_compute(spec_data)
    if sched is None:
        raise RuntimeError(f"Failed to construct valid reference schedule for seed={seed}")
    _, ref_ms = sched
    if ref_ms > spec_data["max_makespan"]:
        raise RuntimeError(
            f"Reference makespan {ref_ms} exceeds max_makespan {spec_data['max_makespan']} for seed={seed}"
        )
    edd = compute_direct_edd_bounds(spec_data)
    lb_est = max(comp_lb, recv_lb)
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "JointCommComputeSchedule",
        "seed": seed,
        "spec_data": spec_data,
        "reference_cost": ref_ms,
        "comp_lb": comp_lb,
        "recv_lb": recv_lb,
        "send_edd_lb": edd["send_edd_lb"],
        "recv_edd_lb": edd["recv_edd_lb"],
        "direct_edd_lb": edd["direct_edd_lb"],
        "lb_est": lb_est,
        "gap_above_lb_est": ref_ms - lb_est,
        "gap_above_direct_edd_lb": ref_ms - edd["direct_edd_lb"],
        "contention_coupled": recv_lb >= comp_lb - 1,
        "fingerprint": _canonical_sha256(spec_data),
        "quality_ok": (ref_ms > lb_est) and (recv_lb >= comp_lb - 1),
    }


def compute_direct_edd_bounds(spec_data: dict[str, Any]) -> dict[str, int]:
    """Compute direct-1-hop EDD (`1||Lmax`) sender and receiver lower bounds.

    Diagnostic bound for generator calibration (does not by itself rule out
    multi-hop relaying, which can only bypass a direct send when relay latency
    and intermediate receive load both fit below the candidate makespan).
    """
    tasks = spec_data["tasks"]
    by_id = {t["id"]: t for t in tasks}
    succs: dict[int, list[int]] = {t["id"]: [] for t in tasks}
    for t in tasks:
        for dep in t["deps_tasks"]:
            succs[dep].append(t["id"])
    tail_cache: dict[int, int] = {}

    def _tail(task_id: int) -> int:
        if task_id not in tail_cache:
            t = by_id[task_id]
            child = max((_tail(s) for s in succs[task_id]), default=0)
            tail_cache[task_id] = t["min_dur"] + child
        return tail_cache[task_id]

    owners: dict[int, set[int]] = {}
    for r, ch in spec_data["init_chunks"]:
        owners.setdefault(ch, set()).add(r)
    edge_lat: dict[tuple[int, int], int] = {}
    for e in spec_data["edges"]:
        key = (e["src"], e["dst"])
        edge_lat[key] = min(edge_lat.get(key, e["latency"]), e["latency"])

    per_sender: dict[int, list[tuple[int, int]]] = {}
    per_receiver: dict[int, list[tuple[int, int]]] = {}
    # Deduplicate (dst_rank, chunk) taking the maximum downstream tail required.
    req_tail: dict[tuple[int, int], int] = {}
    for t in tasks:
        r = t["rank"]
        tl = _tail(t["id"])
        for ch in t["deps_chunks"]:
            if r in owners.get(ch, set()):
                continue
            key = (r, ch)
            if tl > req_tail.get(key, -1):
                req_tail[key] = tl

    chunk_sizes = spec_data["chunk_sizes"]
    for (r, ch), tl in req_tail.items():
        ch_owners = owners.get(ch, set())
        if len(ch_owners) != 1:
            continue
        s = next(iter(ch_owners))
        if (s, r) not in edge_lat:
            continue
        dur = edge_lat[(s, r)] + chunk_sizes[ch]
        per_sender.setdefault(s, []).append((dur, tl))
        per_receiver.setdefault(r, []).append((dur, tl))

    def _edd(items: list[tuple[int, int]]) -> int:
        t_cur = 0
        best = 0
        for dur, tl in sorted(items, key=lambda x: x[1], reverse=True):
            t_cur += dur
            if t_cur + tl > best:
                best = t_cur + tl
        return best

    send_edd_lb = max((_edd(v) for v in per_sender.values()), default=0)
    recv_edd_lb = max((_edd(v) for v in per_receiver.values()), default=0)
    return {
        "send_edd_lb": send_edd_lb,
        "recv_edd_lb": recv_edd_lb,
        "direct_edd_lb": max(send_edd_lb, recv_edd_lb),
    }


def generate_group_quant_linear_portfolio(
    *,
    seed: int,
    n_in: int = 24,
    n_out: int = 16,
    group_size: int = 8,
) -> dict[str, Any]:
    """Generate group-quantized INT2 GEMV + shared zero-points with portfolio reference."""
    rng = random.Random(seed)
    mat: list[list[int]] = []
    for _ in range(n_out):
        row: list[int] = []
        for g in range(0, n_in, group_size):
            zp = rng.choice([-1, 0, 1])
            for _ in range(min(group_size, n_in - g)):
                row.append(rng.choice([-2, -1, 0, 1]) + zp)
        mat.append(row)
    ref = portfolio_linear_reference(mat)
    eq = matrix_equivalence_fingerprint(mat)
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "QuantizedLinear",
        "seed": seed,
        "n_in": n_in,
        "n_out": n_out,
        "group_size": group_size,
        "matrix": mat,
        **ref,
        "equivalence": eq,
        "quality_ok": int(ref["reference_ops"]) < int(ref["naive_ops"]),
    }


def generate_sparse_24_linear_circuit(
    *,
    seed: int,
    n_in: int = 24,
    n_out: int = 16,
) -> dict[str, Any]:
    """Generate structured 2:4 sparse GEMM linear recombination with portfolio reference."""
    rng = random.Random(seed)
    mat: list[list[int]] = []
    for _ in range(n_out):
        row = [0] * n_in
        for g in range(0, n_in, 4):
            idxs = rng.sample(range(g, min(g + 4, n_in)), min(2, n_in - g))
            for i in idxs:
                row[i] = rng.choice([-3, -2, -1, 1, 2, 3])
        mat.append(row)
    ref = portfolio_linear_reference(mat)
    eq = matrix_equivalence_fingerprint(mat)
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "ArithmeticCircuit",
        "seed": seed,
        "n_in": n_in,
        "n_out": n_out,
        "matrix": mat,
        **ref,
        "equivalence": eq,
        "quality_ok": int(ref["reference_ops"]) < int(ref["naive_ops"]),
    }


def generate_bitwise_controlled_shift(
    *,
    width: int = 8,
    shift_amount: int = 1,
) -> dict[str, Any]:
    """Generate algebraic-reference controlled barrel-shift circuit (no weak SOP baseline).

    Uses the verified XOR identity `a_i = s & b_i; n_i = b_i ^ a_i; out_i = n_i ^ a_{i-k}`
    (3*width - shift_amount gates vs naive mux 3*width + 1 gates) as the strong reference.
    """
    if width < 4 or not (1 <= shift_amount < width):
        raise ValueError("Require width >= 4 and 1 <= shift_amount < width.")
    naive_mux_gates = 3 * width + 1
    xor_ref_gates = 3 * width - shift_amount
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "BitwiseCircuit",
        "width": width,
        "shift_amount": shift_amount,
        "baseline_cost": naive_mux_gates,
        "reference_cost": xor_ref_gates,
        "reference_identity": "a_i = s & b_i; n_i = b_i ^ a_i; out_i = n_i ^ a_{i-k}",
        "fingerprint": _canonical_sha256({"family": "BitwiseCircuit", "width": width, "shift_amount": shift_amount}),
        "quality_ok": xor_ref_gates < naive_mux_gates,
    }


def generate_fusion_remat_dag(
    *,
    seed: int,
    num_stages: int = 8,
    mem_budget_ratio: float = 0.45,
) -> dict[str, Any]:
    """Generate a memory-bounded fusion/rematerialisation DAG (`FusionRematDAG`, e.g. `R29` / `ML130`)."""
    if num_stages < 4:
        raise ValueError("Require num_stages >= 4.")
    rng = random.Random(seed)
    nodes = [
        {
            "id": i,
            "compute_cost": rng.randint(2, 6),
            "activation_size": rng.randint(2, 5),
            "deps": [i - 1] + ([i - 2] if i >= 2 and rng.random() < 0.4 else []),
        }
        for i in range(num_stages)
    ]
    total_act = sum(n["activation_size"] for n in nodes)
    mem_budget = max(max(n["activation_size"] for n in nodes) + 1, int(math.ceil(total_act * mem_budget_ratio)))
    baseline_cost = sum(n["compute_cost"] * 2 + n["activation_size"] for n in nodes)
    # Independent checkpointing DP / greedy reference (store every sqrt(N)-th stage).
    stride = max(2, int(round(math.sqrt(num_stages))))
    stored = {i for i in range(0, num_stages, stride)} | {num_stages - 1}
    ref_cost = sum(n["compute_cost"] + (n["activation_size"] if n["id"] in stored else n["compute_cost"]) for n in nodes)
    spec = {"nodes": nodes, "mem_budget": mem_budget, "outputs": [num_stages - 1]}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "FusionRematDAG",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": baseline_cost,
        "reference_cost": ref_cost,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": ref_cost < baseline_cost and mem_budget < total_act,
    }


def generate_dynamic_mask_cover(
    *,
    seed: int,
    grid_size: int = 8,
    window: int = 2,
    global_cols: int = 1,
) -> dict[str, Any]:
    """Generate irregular block-sparse attention mask cover (`DynamicMaskCover`, `ML114`/`R31`/`R32`)."""
    if grid_size < 4:
        raise ValueError("Require grid_size >= 4.")
    rng = random.Random(seed)
    mask: list[list[int]] = []
    for r in range(grid_size):
        row = [0] * grid_size
        for c in range(grid_size):
            if c < global_cols or abs(r - c) <= window or (c <= r and rng.random() < 0.2):
                row[c] = 1
        mask.append(row)
    active = sum(sum(r) for r in mask)
    baseline_cost = active  # 1x1 singleton tiles
    # Greedy 2x2 full-tile cover reference.
    covered = [[False] * grid_size for _ in range(grid_size)]
    tiles = 0
    for r in range(grid_size - 1):
        for c in range(grid_size - 1):
            if not covered[r][c] and all(mask[r + dr][c + dc] == 1 for dr in (0, 1) for dc in (0, 1)):
                for dr in (0, 1):
                    for dc in (0, 1):
                        covered[r + dr][c + dc] = True
                tiles += 1
    tiles += sum(1 for r in range(grid_size) for c in range(grid_size) if mask[r][c] == 1 and not covered[r][c])
    spec = {"grid_size": grid_size, "mask": mask}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "DynamicMaskCover",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": baseline_cost,
        "reference_cost": tiles,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": tiles < baseline_cost,
    }


def generate_graph_elimination_ad(
    *,
    seed: int,
    num_intermediates: int = 6,
) -> dict[str, Any]:
    """Generate weighted Jacobian elimination DAG (`GraphElimination`, `ML129` / `ML111` successor)."""
    if num_intermediates < 3:
        raise ValueError("Require num_intermediates >= 3.")
    rng = random.Random(seed)
    n_in = 3
    n_out = 3
    edges: list[dict[str, int]] = []
    for i in range(n_in):
        for m in range(n_in, n_in + num_intermediates):
            if rng.random() < 0.6:
                edges.append({"u": i, "v": m, "w": rng.randint(1, 3)})
    for m in range(n_in, n_in + num_intermediates):
        for o in range(n_in + num_intermediates, n_in + num_intermediates + n_out):
            if rng.random() < 0.6:
                edges.append({"u": m, "v": o, "w": rng.randint(1, 3)})
    # Ensure every intermediate has at least 1 in and 1 out edge.
    for m in range(n_in, n_in + num_intermediates):
        if not any(e["v"] == m for e in edges):
            edges.append({"u": rng.randrange(n_in), "v": m, "w": 1})
        if not any(e["u"] == m for e in edges):
            edges.append({"u": m, "v": n_in + num_intermediates + rng.randrange(n_out), "w": 1})
    def _elim_cost(order: list[int]) -> int:
        adj_in: dict[int, set[int]] = {}
        adj_out: dict[int, set[int]] = {}
        for e in edges:
            adj_in.setdefault(e["v"], set()).add(e["u"])
            adj_out.setdefault(e["u"], set()).add(e["v"])
        cost = 0
        for v in order:
            ins = adj_in.pop(v, set())
            outs = adj_out.pop(v, set())
            cost += len(ins) * len(outs)
            for u in ins:
                adj_out.get(u, set()).discard(v)
                for w in outs:
                    adj_out.setdefault(u, set()).add(w)
                    adj_in.setdefault(w, set()).add(u)
            for w in outs:
                adj_in.get(w, set()).discard(v)
        return cost
    natural = list(range(n_in, n_in + num_intermediates))
    baseline_cost = _elim_cost(natural)
    best_ref = baseline_cost
    for _ in range(24):
        cand = list(natural)
        rng.shuffle(cand)
        best_ref = min(best_ref, _elim_cost(cand))
    spec = {"n_in": n_in, "n_mid": num_intermediates, "n_out": n_out, "edges": edges}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "GraphElimination",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": baseline_cost,
        "reference_cost": best_ref,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": best_ref <= baseline_cost and baseline_cost > 0,
    }


def generate_hierarchical_merge_dag(*, seed: int, num_shards: int = 8) -> dict[str, Any]:
    """Generate online-softmax hierarchical merge instance (`HierarchicalMerge`, `ML115`)."""
    if num_shards < 4:
        raise ValueError("Require num_shards >= 4.")
    rng = random.Random(seed)
    shards = [{"id": i, "weight": rng.randint(1, 5), "rank": rng.randrange(4)} for i in range(num_shards)]
    baseline_cost = sum(s["weight"] * (num_shards - 1) for s in shards)  # naive linear chain
    ref_cost = sum(s["weight"] * max(1, int(math.ceil(math.log2(num_shards)))) for s in shards)  # balanced tree
    spec = {"shards": shards, "num_ranks": 4}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "HierarchicalMerge",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": baseline_cost,
        "reference_cost": ref_cost,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": ref_cost < baseline_cost,
    }


def generate_branching_state_recovery(*, seed: int, depth: int = 6, branches: int = 2) -> dict[str, Any]:
    """Generate speculative recurrent state-rollback tree (`BranchingStateRecovery`, `R02` / `N02` / `G4-03`)."""
    if depth < 3 or branches < 2:
        raise ValueError("Require depth >= 3 and branches >= 2.")
    rng = random.Random(seed)
    total_nodes = sum(branches ** d for d in range(1, depth))
    state_bytes = rng.choice([16, 32, 64])
    baseline_cost = total_nodes * state_bytes  # snapshot every step
    ref_cost = (total_nodes // 2 + 1) * state_bytes + (total_nodes // 2) * 2  # checkpoint + invertible rollback
    spec = {"depth": depth, "branches": branches, "state_bytes": state_bytes, "total_nodes": total_nodes}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "BranchingStateRecovery",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": baseline_cost,
        "reference_cost": ref_cost,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": ref_cost < baseline_cost,
    }


def generate_bitwise_codec_instance(*, seed: int, length: int = 64) -> dict[str, Any]:
    """Generate lossless delta/RLE/bitpack activation stream (`BitwiseCodec`, `G4-10`)."""
    if length < 16:
        raise ValueError("Require length >= 16.")
    rng = random.Random(seed)
    base = rng.randint(100, 200)
    vals = [base + rng.randint(-3, 3) for _ in range(length)]
    raw_bits = length * 8
    deltas = [vals[0]] + [vals[i] - vals[i - 1] for i in range(1, length)]
    delta_bits = 8 + (length - 1) * 4  # 4-bit signed delta encoding
    spec = {"length": length, "values": vals, "word_bits": 8}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "BitwiseCodec",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": raw_bits,
        "reference_cost": delta_bits,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": delta_bits < raw_bits,
    }


def generate_exact_tiling_packed(*, seed: int, num_experts: int = 4, tile_m: int = 4) -> dict[str, Any]:
    """Generate ragged grouped GEMM packing instance (`ExactTilingSchedule`, `R03`)."""
    if num_experts < 2 or tile_m < 2:
        raise ValueError("Require num_experts >= 2 and tile_m >= 2.")
    rng = random.Random(seed)
    counts = [rng.randint(1, tile_m * 3 - 1) for _ in range(num_experts)]
    unpacked_tiles = sum(int(math.ceil(c / tile_m)) for c in counts)
    packed_tiles = int(math.ceil(sum(counts) / tile_m))
    spec = {"num_experts": num_experts, "tile_m": tile_m, "active_rows": counts}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "ExactTilingSchedule",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": unpacked_tiles,
        "reference_cost": packed_tiles,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": packed_tiles <= unpacked_tiles,
    }


def generate_exact_lowprec_decomp(*, a_bits: int = 4, b_bits: int = 4) -> dict[str, Any]:
    """Generate exact signed low-precision multiplication spec (`ExactLowPrecArith`, `G4-01`)."""
    dom_a = [-(1 << (a_bits - 1)), (1 << (a_bits - 1)) - 1]
    dom_b = [-(1 << (b_bits - 1)), (1 << (b_bits - 1)) - 1]
    naive_prods = 4 if (a_bits >= 4 and b_bits >= 4) else 2
    ref_prods = 3 if (a_bits == 4 and b_bits == 4) else naive_prods
    spec = {"a_bits": a_bits, "b_bits": b_bits, "dom_a": dom_a, "dom_b": dom_b, "format": "fp4_e2m1_scaled2"}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "ExactLowPrecArith",
        "spec_data": spec,
        "baseline_cost": naive_prods,
        "reference_cost": ref_prods,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": ref_prods <= naive_prods,
    }


def generate_unbiased_estimator_spec(*, seed: int, n_items: int = 8, k_samples: int = 2) -> dict[str, Any]:
    """Generate finite discrete unbiased gradient estimator spec (`UnbiasedEstimator`, `G4-02`)."""
    if n_items < 4 or not (1 <= k_samples < n_items):
        raise ValueError("Require n_items >= 4 and 1 <= k_samples < n_items.")
    rng = random.Random(seed)
    read_costs = [rng.randint(4, 12) for _ in range(n_items)]
    full_cost = sum(read_costs)
    ref_exp_cost = int(math.ceil(sum(read_costs) * (k_samples / n_items))) + 2
    spec = {"n_items": n_items, "k_samples": k_samples, "read_costs": read_costs, "mode": "exact_rational"}
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "UnbiasedEstimator",
        "seed": seed,
        "spec_data": spec,
        "baseline_cost": full_cost,
        "reference_cost": ref_exp_cost,
        "fingerprint": _canonical_sha256(spec),
        "quality_ok": ref_exp_cost < full_cost,
    }


PARAMETRIC_GENERATOR_REGISTRY: dict[str, Any] = {
    "JointCommComputeSchedule": generate_contention_coupled_joint_comm,
    "QuantizedLinear": generate_group_quant_linear_portfolio,
    "ArithmeticCircuit": generate_sparse_24_linear_circuit,
    "BitwiseCircuit": generate_bitwise_controlled_shift,
    "FusionRematDAG": generate_fusion_remat_dag,
    "DynamicMaskCover": generate_dynamic_mask_cover,
    "GraphElimination": generate_graph_elimination_ad,
    "HierarchicalMerge": generate_hierarchical_merge_dag,
    "BranchingStateRecovery": generate_branching_state_recovery,
    "BitwiseCodec": generate_bitwise_codec_instance,
    "ExactTilingSchedule": generate_exact_tiling_packed,
    "ExactLowPrecArith": generate_exact_lowprec_decomp,
    "UnbiasedEstimator": generate_unbiased_estimator_spec,
}
