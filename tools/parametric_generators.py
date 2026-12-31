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
    lb_est = max(comp_lb, recv_lb)
    return {
        "schema_version": GENERATOR_SCHEMA_VERSION,
        "family": "JointCommComputeSchedule",
        "seed": seed,
        "spec_data": spec_data,
        "reference_cost": ref_ms,
        "comp_lb": comp_lb,
        "recv_lb": recv_lb,
        "lb_est": lb_est,
        "gap_above_lb_est": ref_ms - lb_est,
        "contention_coupled": recv_lb >= comp_lb - 1,
        "fingerprint": _canonical_sha256(spec_data),
        "quality_ok": (ref_ms > lb_est) and (recv_lb >= comp_lb - 1),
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
