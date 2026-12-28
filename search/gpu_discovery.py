# SPDX-License-Identifier: Apache-2.0
"""Bounded RTX 5070 development experiments for CuBeans PT-EMC (NON-COMPETITIVE).

All measurements produced by this module are explicitly classified as:
    private_development_evidence_non_competitive

They NEVER unlock official GPU benchmarking, never modify competitive race
statuses, and never manufacture an advantage for PT-EMC: if random, local
search, or MAP-Elites wins on a workload or seed, that outcome is reported
verbatim.

Experiments:
- Experiment A: GPU-assisted batched PyTorch CUDA candidate evaluation on
  competitive dev N03 (64x64 and 256x256 with reordering cost) and O02
  (N=16, k=3 exact 0-1 principle across all 65,536 binary inputs), comparing
  upstream CuBeans `pt_emc`, `map_elites`, `random`, and local search across
  >= 3 seeds under matched evaluation budgets, with exact CPU verification of
  every best candidate.
- Experiment B: Bounded hardware-in-the-loop CuBeans kernel evolution smoke
  test on a reviewed local Bean spec (`specs/norm/rmsnorm_fwd.bean`), capturing
  exact RuntimeWarning/compilation/fallback behavior honestly.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import time
from typing import Any, Callable, Sequence

from .cubeans_adapter import (
    CUBEANS_API_NOTES,
    PINNED_CUBEANS_COMMIT,
    load_cubeans_optimizer_symbols,
    probe_cubeans_runtime,
    run_cubeans_optimizer_batched,
)
from .spaces import (
    AlgorithmicSearchSpace,
    SpaceEvaluation,
    apply_stable_topk_reference,
    evaluate_n03_with_reordering,
    evaluate_o02_network_cpu,
    make_comparator_network_space,
    make_n03_competitive_space,
)

CLASSIFICATION = "private_development_evidence_non_competitive"


def _require_torch_cuda() -> Any:
    import torch

    if not torch.cuda.is_available():
        raise RuntimeError("CUDA is not available in this Python environment")
    return torch


def _prepare_n03_row_table_cuda(rows: Sequence[Sequence[int]], device: str = "cuda") -> tuple[Any, int]:
    import torch

    max_len = max((len(r) for r in rows), default=0)
    padded = [list(r) + [-1] * (max_len - len(r)) for r in rows]
    tbl = torch.tensor(padded, dtype=torch.int32, device=device)
    return tbl, max_len


def evaluate_n03_batch_cuda(
    perms: Sequence[Sequence[int]],
    row_table: Any,
    *,
    cache_cap: int,
    block_size: int = 8,
    include_reordering_cost: bool = True,
    device: str = "cuda",
) -> dict[str, list[int]]:
    """Exact vectorized fully-associative LRU + reordering cost on PyTorch CUDA."""
    torch = _require_torch_cuda()
    batch = len(perms)
    n_rows = int(row_table.shape[0])
    max_row_len = int(row_table.shape[1])
    if batch == 0:
        return {"lru_misses": [], "moved_rows": [], "reordering_cost": [], "total_cost": []}

    perms_t = torch.tensor(perms, dtype=torch.int64, device=device)
    # Exact reordering cost: ceil(moved_rows / block_size) + (1 if moved_rows > 0 else 0).
    ident = torch.arange(n_rows, dtype=torch.int64, device=device).unsqueeze(0)
    moved_t = (perms_t != ident).sum(dim=1, dtype=torch.int32)
    if include_reordering_cost:
        reorder_t = ((moved_t + block_size - 1) // block_size) + (moved_t > 0).to(torch.int32)
    else:
        reorder_t = torch.zeros(batch, dtype=torch.int32, device=device)

    # Exact LRU cache simulation: column 0 is LRU, column cap-1 is MRU.
    cache = torch.full((batch, cache_cap), -1, dtype=torch.int32, device=device)
    misses = torch.zeros(batch, dtype=torch.int32, device=device)
    slot_idx = torch.arange(cache_cap - 1, dtype=torch.int32, device=device).unsqueeze(0)
    zeros_b = torch.zeros(batch, dtype=torch.int32, device=device)

    # Gather accessed block sequence per candidate: [B, n_rows, max_row_len].
    seq = row_table[perms_t].reshape(batch, n_rows * max_row_len)
    total_steps = n_rows * max_row_len
    for step in range(total_steps):
        blk = seq[:, step]
        active = blk >= 0
        if not bool(active.any().item()):
            continue
        match = (cache == blk.unsqueeze(1)) & active.unsqueeze(1)
        is_hit = match.any(dim=1)
        misses += (active & (~is_hit)).to(torch.int32)
        pos = match.to(torch.int32).argmax(dim=1)
        shift_from = torch.where(is_hit, pos, zeros_b)
        take_next = active.unsqueeze(1) & (slot_idx >= shift_from.unsqueeze(1))
        if cache_cap > 1:
            new_front = torch.where(take_next, cache[:, 1:], cache[:, :-1])
            new_mru = torch.where(active, blk, cache[:, -1])
            cache = torch.cat((new_front, new_mru.unsqueeze(1)), dim=1)
        else:
            cache = torch.where(active.unsqueeze(1), blk.unsqueeze(1), cache)

    total_t = misses + reorder_t
    return {
        "lru_misses": misses.cpu().tolist(),
        "moved_rows": moved_t.cpu().tolist(),
        "reordering_cost": reorder_t.cpu().tolist(),
        "total_cost": total_t.cpu().tolist(),
    }


def _build_o02_cuda_tables(n: int, device: str = "cuda") -> tuple[Any, Any, Any]:
    """Build exact bit-parallel 32-bit packed tables for all ``2^n`` 0-1 inputs."""
    import numpy as np
    import torch

    if n < 5 or n > 16:
        raise ValueError(f"Bit-parallel CUDA 0-1 table expects 5 <= n <= 16, got {n}")
    total = 1 << n
    n_words = total // 32
    xs = np.arange(total, dtype=np.uint32)
    bits_weights = np.array([1 << b for b in range(32)], dtype=np.uint32)

    init_wires = np.zeros((n, n_words), dtype=np.uint32)
    for pos in range(n):
        mask = ((xs >> pos) & 1).reshape(n_words, 32)
        init_wires[pos] = (mask * bits_weights).sum(axis=1, dtype=np.uint32)

    # Popcount for each 16-bit input x.
    pop = np.zeros(total, dtype=np.uint8)
    tmp = xs.copy()
    for _ in range(n):
        pop += (tmp & 1).astype(np.uint8)
        tmp >>= 1

    pop_gt = np.zeros((n + 1, n_words), dtype=np.uint32)
    for r in range(n + 1):
        mask = (pop > r).astype(np.uint32).reshape(n_words, 32)
        pop_gt[r] = (mask * bits_weights).sum(axis=1, dtype=np.uint32)

    lut = np.array([bin(i).count("1") for i in range(256)], dtype=np.int32)
    init_t = torch.from_numpy(init_wires.view(np.int32)).to(device=device)
    pop_t = torch.from_numpy(pop_gt.view(np.int32)).to(device=device)
    lut_t = torch.from_numpy(lut).to(device=device)
    return init_t, pop_t, lut_t


def evaluate_o02_batch_cuda(
    wires_batch: Sequence[Sequence[Sequence[int]]],
    init_t: Any,
    pop_t: Any,
    lut_t: Any,
    *,
    n: int = 16,
    k: int = 3,
    max_wires: int = 80,
) -> list[dict[str, Any]]:
    """Exact bit-parallel Knuth 0-1 verification on CUDA across all ``2^n`` inputs."""
    torch = _require_torch_cuda()
    batch = len(wires_batch)
    if batch == 0:
        return []
    total_patterns = 1 << n
    n_words = int(init_t.shape[1])

    # State tensor: [B, n, n_words] int32 bit-parallel across all 2^n patterns.
    state = init_t.unsqueeze(0).expand(batch, n, n_words).contiguous().clone()
    depths: list[int] = []
    wire_counts: list[int] = []
    max_len = max(len(w) for w in wires_batch)

    # Compute greedy depth on CPU (negligible cost) and validate syntax.
    for wlist in wires_batch:
        if len(wlist) == 0 or len(wlist) > max_wires:
            raise ValueError(f"Wire count {len(wlist)} out of bounds 1..{max_wires}")
        wd = [0] * n
        for i, j in wlist:
            if not (0 <= i < j < n):
                raise ValueError(f"Invalid wire ({i}, {j}) for n={n}")
            d = max(wd[i], wd[j]) + 1
            wd[i] = d
            wd[j] = d
        depths.append(max(wd))
        wire_counts.append(len(wlist))

    # Execute comparator steps grouped by index across the batch (inactive padded lanes skip).
    for s in range(max_len):
        active_b = [b for b in range(batch) if s < len(wires_batch[b])]
        if not active_b:
            break
        b_idx = torch.tensor(active_b, dtype=torch.int64, device=state.device)
        i_idx = torch.tensor([wires_batch[b][s][0] for b in active_b], dtype=torch.int64, device=state.device)
        j_idx = torch.tensor([wires_batch[b][s][1] for b in active_b], dtype=torch.int64, device=state.device)
        ai = state[b_idx, i_idx]
        aj = state[b_idx, j_idx]
        state[b_idx, i_idx] = ai | aj  # descending: max at i
        state[b_idx, j_idx] = ai & aj  # descending: min at j

    bad = torch.zeros((batch, n_words), dtype=torch.int32, device=state.device)
    for pos in range(k):
        bad |= state[:, pos] ^ pop_t[pos].unsqueeze(0)

    # Exact popcount via uint8 view + 256-entry LUT (zero signed-shift pitfall).
    bad_bytes = bad.contiguous().view(torch.uint8).view(batch, n_words * 4)
    fail_counts = lut_t[bad_bytes.long()].sum(dim=1).cpu().tolist()

    out: list[dict[str, Any]] = []
    for b in range(batch):
        fc = int(fail_counts[b])
        out.append(
            {
                "valid_top_k": fc == 0,
                "wire_count": wire_counts[b],
                "depth": depths[b],
                "failing_01_patterns": fc,
                "total_01_patterns": total_patterns,
                "failure_rate": fc / float(total_patterns),
            }
        )
    return out


def _run_local_search_batched(
    space: AlgorithmicSearchSpace,
    batch_eval_fn: Callable[[list[Any]], list[SpaceEvaluation]],
    *,
    seed: int,
    max_proposals: int,
    batch_size: int,
    restart_after_stale: int = 32,
) -> dict[str, Any]:
    """Matched-budget local search baseline using the exact same seeds & batched GPU evaluator."""
    rng = random.Random(seed)
    t0 = time.monotonic()
    seen: set[str] = set()
    inc_cand = space.baseline_candidate
    inc_cost = float(space.baseline_cost)
    best_cand = inc_cand
    best_cost = inc_cost
    best_eval: SpaceEvaluation | None = None
    stale = 0
    n_eval = 0
    n_valid = 0
    n_feasible = 0
    n_invalid = 0
    trajectory: list[dict[str, Any]] = []
    seed_queue = list(space.seeds)

    while n_eval < max_proposals:
        k = min(batch_size, max_proposals - n_eval)
        batch: list[Any] = []
        # Evaluate the exact same initial seeds as CuBeans optimizers (within budget).
        while seed_queue and len(batch) < k:
            cand = seed_queue.pop(0)
            fp = space.fingerprint(cand)
            if fp not in seen:
                seen.add(fp)
                batch.append(cand)
        tries = 0
        while len(batch) < k and tries < k * 40:
            tries += 1
            if stale >= restart_after_stale and space.sampler_fn is not None:
                cand = space.sampler_fn(rng)
                stale = 0
            else:
                cand = space.mutate_fn(inc_cand, rng)
            fp = space.fingerprint(cand)
            if fp not in seen:
                seen.add(fp)
                batch.append(cand)
        if not batch:
            break
        evals = batch_eval_fn(batch)
        improved_batch = False
        for cand, ev in zip(batch, evals):
            n_eval += 1
            if ev.valid:
                n_valid += 1
            else:
                n_invalid += 1
            if ev.valid and ev.feasible and ev.work_cost is not None:
                n_feasible += 1
                c = float(ev.work_cost)
                if c < inc_cost:
                    inc_cand = cand
                    inc_cost = c
                    improved_batch = True
                    stale = 0
                if c < best_cost:
                    best_cost = c
                    best_cand = cand
                    best_eval = ev
                    trajectory.append(
                        {
                            "eval": n_eval,
                            "elapsed_s": round(time.monotonic() - t0, 6),
                            "cost": c,
                            "tag": "local_mut",
                        }
                    )
        if not improved_batch:
            stale += len(batch)

    return {
        "optimizer": "local_search",
        "upstream_class": "RaceToZeroLocalSearchBatched",
        "seed": seed,
        "proposals_evaluated": n_eval,
        "valid_count": n_valid,
        "feasible_count": n_feasible,
        "invalid_count": n_invalid,
        "baseline_cost": float(space.baseline_cost),
        "best_cost": best_cost,
        "best_candidate": best_cand,
        "best_eval_payload": best_eval.payload if best_eval is not None else None,
        "improved": best_cost < float(space.baseline_cost),
        "elapsed_seconds": time.monotonic() - t0,
        "trajectory": trajectory,
        "tags_seen": {"local_mut": n_eval},
        "optimizer_stats": {"optimizer": "local_search", "n_evaluated": n_eval},
    }


def _make_n03_gpu_batch_eval(space: AlgorithmicSearchSpace, fixture: dict[str, Any]) -> Callable[[list[Any]], list[SpaceEvaluation]]:
    rows = fixture["block_columns_by_row"]
    cache_cap = int(fixture["cache_cap"])
    block_size = int(fixture["block_size"])
    n = len(rows)
    row_tbl, _ = _prepare_n03_row_table_cuda(rows, device="cuda")

    def _eval_batch(cands: list[Any]) -> list[SpaceEvaluation]:
        valid_idx: list[int] = []
        valid_perms: list[list[int]] = []
        results: list[SpaceEvaluation | None] = [None] * len(cands)
        for i, c in enumerate(cands):
            fp = space.fingerprint(c)
            if (
                isinstance(c, list)
                and len(c) == n
                and all(type(x) is int and 0 <= x < n for x in c)
                and len(set(c)) == n
            ):
                valid_idx.append(i)
                valid_perms.append(c)
            else:
                results[i] = SpaceEvaluation(
                    False, None, space.baseline_cost, 99.0, 0.0, False, False, "invalid", None, fp, "invalid_perm", False
                )
        if valid_perms:
            gpu_res = evaluate_n03_batch_cuda(
                valid_perms, row_tbl, cache_cap=cache_cap, block_size=block_size, include_reordering_cost=True
            )
            for j, orig_i in enumerate(valid_idx):
                c = valid_perms[j]
                fp = space.fingerprint(c)
                payload = {
                    "lru_misses": gpu_res["lru_misses"][j],
                    "moved_rows": gpu_res["moved_rows"][j],
                    "reordering_cost": gpu_res["reordering_cost"][j],
                    "total_cost": gpu_res["total_cost"][j],
                }
                results[orig_i] = SpaceEvaluation(
                    True,
                    payload["total_cost"],
                    space.baseline_cost,
                    0.0,
                    1.0,
                    True,
                    False,
                    space.mechanism_fn(c),
                    space.descriptor_fn(c, None),
                    fp,
                    "ok_cuda",
                    True,
                    payload=payload,
                )
        return [r for r in results if r is not None]

    return _eval_batch


def _make_o02_gpu_batch_eval(space: AlgorithmicSearchSpace, *, n: int = 16, k: int = 3, max_wires: int = 80) -> Callable[[list[Any]], list[SpaceEvaluation]]:
    init_t, pop_t, lut_t = _build_o02_cuda_tables(n, device="cuda")

    def _eval_batch(cands: list[Any]) -> list[SpaceEvaluation]:
        valid_idx: list[int] = []
        valid_wires: list[list[list[int]]] = []
        results: list[SpaceEvaluation | None] = [None] * len(cands)
        for i, c in enumerate(cands):
            fp = space.fingerprint(c)
            ok_syn = (
                isinstance(c, list)
                and 1 <= len(c) <= max_wires
                and all(
                    isinstance(w, list) and len(w) == 2 and type(w[0]) is int and type(w[1]) is int and 0 <= w[0] < w[1] < n
                    for w in c
                )
            )
            if ok_syn:
                valid_idx.append(i)
                valid_wires.append(c)
            else:
                results[i] = SpaceEvaluation(
                    False, None, space.baseline_cost, 99.0, 0.0, False, False, "invalid", None, fp, "invalid_wire_list", False
                )
        if valid_wires:
            gpu_res = evaluate_o02_batch_cuda(valid_wires, init_t, pop_t, lut_t, n=n, k=k, max_wires=max_wires)
            for j, orig_i in enumerate(valid_idx):
                c = valid_wires[j]
                fp = space.fingerprint(c)
                info = gpu_res[j]
                if info["valid_top_k"]:
                    results[orig_i] = SpaceEvaluation(
                        True, info["wire_count"], space.baseline_cost, 0.0, 1.0,
                        True, False, space.mechanism_fn(c), space.descriptor_fn(c, None),
                        fp, "ok_01_exact_cuda", True, payload=info,
                    )
                else:
                    fr = float(info["failure_rate"])
                    results[orig_i] = SpaceEvaluation(
                        True, info["wire_count"], space.baseline_cost, max(1e-4, fr), max(0.0, 1.0 - fr),
                        False, False, space.mechanism_fn(c), space.descriptor_fn(c, None),
                        fp, f"fails_{info['failing_01_patterns']}_of_{info['total_01_patterns']}_01_patterns",
                        False, payload=info,
                    )
        return [r for r in results if r is not None]

    return _eval_batch


def run_experiment_a(
    *,
    seeds: Sequence[int] = (0, 1, 2),
    n03_64_budget: int = 256,
    n03_256_budget: int = 256,
    o02_budget: int = 320,
    batch_size: int = 8,
) -> dict[str, Any]:
    """Run Experiment A: GPU-assisted batched algorithmic discovery on RTX 5070."""
    torch = _require_torch_cuda()
    probe = probe_cubeans_runtime()
    if not probe["pt_emc_algorithmic_available"]:
        raise RuntimeError(f"CuBeans algorithmic PT-EMC unavailable: {probe['fallback_reason']}")
    # Ensure upstream optimizer module is loaded cleanly.
    load_cubeans_optimizer_symbols()

    device_name = torch.cuda.get_device_name(0)
    cc = torch.cuda.get_device_capability(0)
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(0)

    n03_64_space, n03_64_fix = make_n03_competitive_space(64, block_size=8, seed=20261228)
    n03_256_space, n03_256_fix = make_n03_competitive_space(256, block_size=8, seed=20261228)
    o02_space = make_comparator_network_space("O02-dev-16-3", n=16, k=3, max_wires=80)

    workloads: list[tuple[str, AlgorithmicSearchSpace, Callable[[list[Any]], list[SpaceEvaluation]], int, dict[str, Any]]] = [
        ("N03-dev-64", n03_64_space, _make_n03_gpu_batch_eval(n03_64_space, n03_64_fix), n03_64_budget, {"kind": "n03", "fixture": n03_64_fix}),
        ("N03-dev-256", n03_256_space, _make_n03_gpu_batch_eval(n03_256_space, n03_256_fix), n03_256_budget, {"kind": "n03", "fixture": n03_256_fix}),
        ("O02-dev-16-3", o02_space, _make_o02_gpu_batch_eval(o02_space, n=16, k=3, max_wires=80), o02_budget, {"kind": "o02", "n": 16, "k": 3}),
    ]

    # Quick GPU/CPU parity smoke check on baseline candidates before starting.
    smoke_checks: dict[str, Any] = {}
    for w_name, sp, gpu_eval, _budget, meta in workloads:
        g_ev = gpu_eval([sp.baseline_candidate])[0]
        c_ev = sp.evaluate(sp.baseline_candidate)
        assert g_ev.work_cost == c_ev.work_cost and g_ev.feasible == c_ev.feasible, (
            f"Baseline GPU/CPU mismatch on {w_name}: gpu={g_ev} cpu={c_ev}"
        )
        smoke_checks[w_name] = {
            "baseline_cost_gpu": g_ev.work_cost,
            "baseline_cost_cpu": c_ev.work_cost,
            "discrepancy": 0,
        }

    engines = ("pt_emc", "map_elites", "random", "local_search")
    pt_emc_kwargs = {
        "n_replicas": 8,
        "pool_size": 96,
        "warmup_evals": 16,
        "refit_every": 8,
        "inner_schedule_steps": 2,
    }
    dup_rng = random.Random(20261228)
    dup_cases = [[dup_rng.randint(0, 4) for _ in range(16)] for _ in range(250)]

    workload_reports: list[dict[str, Any]] = []
    for w_name, sp, gpu_eval, budget, meta in workloads:
        runs: list[dict[str, Any]] = []
        by_engine: dict[str, list[dict[str, Any]]] = {e: [] for e in engines}

        for seed in seeds:
            for eng in engines:
                torch.cuda.synchronize()
                torch.cuda.reset_peak_memory_stats(0)
                if eng == "local_search":
                    res = _run_local_search_batched(sp, gpu_eval, seed=seed, max_proposals=budget, batch_size=batch_size)
                elif eng == "pt_emc":
                    res = run_cubeans_optimizer_batched(
                        sp, gpu_eval, seed=seed, max_proposals=budget, batch_size=batch_size,
                        optimizer_name="pt_emc", optimizer_kwargs=pt_emc_kwargs,
                    )
                else:
                    res = run_cubeans_optimizer_batched(
                        sp, gpu_eval, seed=seed, max_proposals=budget, batch_size=batch_size,
                        optimizer_name=eng,
                    )
                torch.cuda.synchronize()
                max_alloc = int(torch.cuda.max_memory_allocated(0))
                max_resv = int(torch.cuda.max_memory_reserved(0))

                # Independent CPU verification of every best valid candidate.
                best_cand = res["best_candidate"]
                if meta["kind"] == "n03":
                    fix = meta["fixture"]
                    cpu_detail = evaluate_n03_with_reordering(
                        best_cand, fix["block_columns_by_row"], cache_cap=fix["cache_cap"],
                        block_size=fix["block_size"], include_reordering_cost=True,
                    )
                    cpu_cost = float(cpu_detail["total_cost"])
                    discrepancy = abs(cpu_cost - float(res["best_cost"]))
                    cpu_verified = (discrepancy == 0.0)
                    dup_checked = 0
                else:
                    cpu_detail = evaluate_o02_network_cpu(best_cand, n=16, k=3, max_wires=80)
                    cpu_cost = float(cpu_detail["wire_count"])
                    discrepancy = abs(cpu_cost - float(res["best_cost"]))
                    dup_ok = True
                    for arr in dup_cases:
                        expected = sorted([(v, -idx) for idx, v in enumerate(arr)], reverse=True)[:3]
                        expected_norm = [(v, -ni) for v, ni in expected]
                        got = apply_stable_topk_reference(arr, 3, best_cand)
                        if got != expected_norm:
                            dup_ok = False
                            break
                    cpu_verified = bool(cpu_detail["valid_top_k"]) and discrepancy == 0.0 and dup_ok
                    dup_checked = len(dup_cases)

                if not cpu_verified:
                    raise AssertionError(
                        f"CPU verification failed on {w_name} eng={eng} seed={seed}: "
                        f"gpu={res['best_cost']} cpu={cpu_cost} detail={cpu_detail}"
                    )

                elapsed = max(res["elapsed_seconds"], 1e-9)
                run_entry = {
                    "workload": w_name,
                    "optimizer": eng,
                    "upstream_class": res["upstream_class"],
                    "seed": seed,
                    "budget": budget,
                    "batch_size": batch_size,
                    "proposals_evaluated": res["proposals_evaluated"],
                    "valid_count": res["valid_count"],
                    "feasible_count": res["feasible_count"],
                    "invalid_count": res["invalid_count"],
                    "baseline_cost": res["baseline_cost"],
                    "best_cost": res["best_cost"],
                    "best_saving_pct": round(100.0 * (1.0 - float(res["best_cost"]) / float(res["baseline_cost"])), 3),
                    "best_detail_cpu": cpu_detail,
                    "cpu_verified": cpu_verified,
                    "cpu_gpu_discrepancy": discrepancy,
                    "duplicate_key_cases_checked": dup_checked,
                    "elapsed_seconds": round(elapsed, 4),
                    "evals_per_second": round(res["proposals_evaluated"] / elapsed, 2),
                    "max_cuda_memory_allocated_bytes": max_alloc,
                    "max_cuda_memory_reserved_bytes": max_resv,
                    "trajectory": res["trajectory"],
                    "tags_seen": res["tags_seen"],
                    "optimizer_stats": res["optimizer_stats"],
                    "fallback_reason": None,
                }
                runs.append(run_entry)
                by_engine[eng].append(run_entry)

        summaries: list[dict[str, Any]] = []
        for eng in engines:
            er = by_engine[eng]
            costs = [float(x["best_cost"]) for x in er]
            elapseds = [float(x["elapsed_seconds"]) for x in er]
            throughputs = [float(x["evals_per_second"]) for x in er]
            summaries.append(
                {
                    "optimizer": eng,
                    "runs": len(er),
                    "baseline_cost": sp.baseline_cost,
                    "best_cost_min": min(costs),
                    "best_cost_mean": round(statistics.mean(costs), 3),
                    "best_cost_median": round(statistics.median(costs), 3),
                    "best_cost_max": max(costs),
                    "mean_saving_pct": round(statistics.mean(x["best_saving_pct"] for x in er), 3),
                    "mean_elapsed_seconds": round(statistics.mean(elapseds), 4),
                    "mean_evals_per_second": round(statistics.mean(throughputs), 2),
                    "max_cuda_memory_allocated_bytes": max(x["max_cuda_memory_allocated_bytes"] for x in er),
                    "all_cpu_verified": all(x["cpu_verified"] for x in er),
                }
            )
        winner_mean = min(summaries, key=lambda s: (s["best_cost_mean"], s["best_cost_min"]))["optimizer"]
        winner_best = min(summaries, key=lambda s: (s["best_cost_min"], s["best_cost_mean"]))["optimizer"]
        workload_reports.append(
            {
                "workload": w_name,
                "space_kind": sp.kind,
                "metric_name": sp.metric_name,
                "baseline_cost": sp.baseline_cost,
                "budget": budget,
                "batch_size": batch_size,
                "seeds": list(seeds),
                "metadata": sp.metadata,
                "honest_winner_by_mean_cost": winner_mean,
                "honest_winner_by_best_cost": winner_best,
                "pt_emc_beat_all_by_mean": winner_mean == "pt_emc",
                "summaries": summaries,
                "runs": runs,
            }
        )

    return {
        "experiment": "A_gpu_assisted_algorithmic_discovery",
        "classification": CLASSIFICATION,
        "device_name": device_name,
        "compute_capability": f"sm_{cc[0]}{cc[1]}",
        "cuda_version": torch.version.cuda,
        "torch_version": torch.__version__,
        "baseline_gpu_cpu_smoke_checks": smoke_checks,
        "pt_emc_hyperparameters": pt_emc_kwargs,
        "workloads": workload_reports,
    }


def run_experiment_b(*, cubeans_root: Path | None = None, timeout_s: float = 180.0) -> dict[str, Any]:
    """Run Experiment B: bounded CuBeans hardware-in-the-loop kernel evolution on RTX 5070."""
    env = dict(os.environ)
    env["PATH"] = f"/usr/local/cuda/bin:{env.get('PATH', '')}"
    env.pop("CUBEANS_DISABLE_CPP_DISPATCH", None)
    if cubeans_root is not None:
        env["CUBEANS_ROOT"] = str(Path(cubeans_root).expanduser().resolve())

    script = r"""
import json, os, sys, time, warnings, traceback
from pathlib import Path
import torch

out = {
    "classification": "private_development_evidence_non_competitive",
    "python": sys.version,
    "torch": torch.__version__,
    "cuda_version": torch.version.cuda,
    "device_name": torch.cuda.get_device_name(0) if torch.cuda.is_available() else None,
    "compute_capability": list(torch.cuda.get_device_capability(0)) if torch.cuda.is_available() else None,
    "runtime_warnings": [],
    "autotune_test": None,
    "evolve_bean_kernel_test": None,
    "max_cuda_memory_allocated_bytes": 0,
}

with warnings.catch_warnings(record=True) as caught:
    warnings.simplefilter("always")
    import cubeans
    out["cubeans_version"] = getattr(cubeans, "__version__", None)
    out["cubeans_file"] = cubeans.__file__
    try:
        hw = cubeans.hardware_info()
        out["hardware_info"] = {
            "backend": getattr(hw, "backend", None),
            "arch": getattr(hw, "arch", None),
            "name": getattr(hw, "name", None),
            "has_nvcc": getattr(hw, "has_nvcc", None),
            "nvcc_path": getattr(hw, "nvcc_path", None),
        }
    except Exception as exc:
        out["hardware_info"] = {"error": f"{type(exc).__name__}: {exc}"}

    # Trigger native dispatcher load explicitly to capture real C++20 vs -std=c++17 behavior.
    try:
        from cubeans.runtime.native import load_native_dispatcher
        nat = load_native_dispatcher()
        out["native_cpp_dispatcher_loaded"] = nat is not None
    except Exception as exc:
        out["native_cpp_dispatcher_loaded"] = False
        out["native_cpp_dispatcher_error"] = traceback.format_exc()[-1500:]

    # 1. Bounded cubeans.autotune test on reviewed local spec norm/rmsnorm_fwd.
    t0 = time.perf_counter()
    try:
        torch.cuda.reset_peak_memory_stats(0)
        at = cubeans.autotune(
            "norm/rmsnorm_fwd",
            shapes={"R": 2048, "D": 2048},
            dtype="bf16",
            max_candidates=12,
            iters=10,
            cache=False,
            verify_strict=False,
            strategy="surrogate",
            optimizer="pt_emc",
            compile_workers=2,
            seed=20261228,
        )
        torch.cuda.synchronize()
        out["autotune_test"] = {
            "status": "ok",
            "spec_id": at.spec_id,
            "arch": at.arch,
            "dtype": at.dtype,
            "strategy": at.strategy,
            "optimizer_passed": "pt_emc",
            "best_q_vec": at.best_q_vec,
            "best_ms": at.best_ms,
            "default_ms": at.default_ms,
            "speedup": at.speedup,
            "evaluated": at.evaluated,
            "regs": at.regs,
            "smem_bytes": at.smem_bytes,
            "spill_bytes": at.spill_bytes,
            "pareto_len": len(at.pareto_front),
            "elapsed_s": at.elapsed_s,
            "max_cuda_memory_allocated_bytes": int(torch.cuda.max_memory_allocated(0)),
            "note": "verify_strict=False (host Lean 4.14.0 != pinned 4.36.0; bean-lang 0.5.2 != 0.5.3)",
        }
    except Exception as exc:
        out["autotune_test"] = {
            "status": "error",
            "elapsed_s": round(time.perf_counter() - t0, 3),
            "error_type": type(exc).__name__,
            "error": str(exc),
            "traceback": traceback.format_exc()[-2000:],
        }

    # 2. Bounded cubean.evolver.evolve_bean_kernel smoke test using libcubean_evo_worker.so.
    t1 = time.perf_counter()
    try:
        root_env = os.environ.get("CUBEANS_ROOT", "").strip()
        if root_env:
            resolved_root = Path(root_env).expanduser().resolve()
        elif getattr(cubeans, "__file__", None):
            resolved_root = Path(cubeans.__file__).resolve().parents[1]
        else:
            resolved_root = None

        spec_path = (resolved_root / "specs" / "norm" / "rmsnorm_fwd.bean") if resolved_root is not None else None
        if resolved_root is None or spec_path is None or not spec_path.is_file():
            out["evolve_bean_kernel_test"] = {
                "status": "unavailable",
                "elapsed_s": round(time.perf_counter() - t1, 3),
                "resolved_cubeans_root": str(resolved_root) if resolved_root is not None else None,
                "spec_path": str(spec_path) if spec_path is not None else None,
                "reason": (
                    "Could not locate specs/norm/rmsnorm_fwd.bean under configured "
                    "cubeans_root, CUBEANS_ROOT, or installed cubeans package root."
                ),
            }
        else:
            from cubean.evolver import evolve_bean_kernel
            torch.cuda.reset_peak_memory_stats(0)
            rep = evolve_bean_kernel(
                spec_path,
                "rtz_dev_smoke_rmsnorm_bf16",
                dtype="bf16",
                verify_dims_aligned={"R": 64, "D": 64},
                verify_dims_irregular={"R": 53, "D": 53},
                verify_dims_unseen={"R": 72, "D": 72},
                bench_shapes=[{"R": 2048, "D": 2048}],
                budget=16,
                bench_iters=10,
                gpu_id=0,
                seed=20261228,
                verify_strict=False,
                run_random_baseline=False,
            )
            torch.cuda.synchronize()
            eb = rep.get("evolved_best", {}) if isinstance(rep, dict) else {}
            out["evolve_bean_kernel_test"] = {
                "status": "ok",
                "spec_path": str(spec_path),
                "budget": 16,
                "elapsed_s": round(time.perf_counter() - t1, 3),
                "passed": bool(eb.get("passed", False)),
                "sampler": rep.get("sampler") if isinstance(rep, dict) else None,
                "schema_dim": rep.get("schema_dim") if isinstance(rep, dict) else None,
                "total_space": rep.get("total_space") if isinstance(rep, dict) else None,
                "tier1_evals": rep.get("tier1_evals") if isinstance(rep, dict) else None,
                "gpu_wall_s": rep.get("gpu_wall_s") if isinstance(rep, dict) else None,
                "evals_per_sec": rep.get("evals_per_sec") if isinstance(rep, dict) else None,
                "gpu_duty_pct": rep.get("gpu_duty_pct") if isinstance(rep, dict) else None,
                "speedup_vs_seed": rep.get("speedup_vs_seed") if isinstance(rep, dict) else None,
                "best_q_vec": eb.get("q_vec"),
                "best_ms": eb.get("cand_ms"),
                "regs": eb.get("regs"),
                "smem_bytes": eb.get("smem_bytes"),
                "spill_bytes": eb.get("spill_bytes"),
                "compile_ms": eb.get("compile_ms"),
                "max_err_aligned": eb.get("max_err_aligned"),
                "max_err_irregular": eb.get("max_err_irregular"),
                "max_err_unseen": eb.get("max_err_unseen"),
                "strict_v1_ok": eb.get("strict_v1_ok"),
                "summary_keys": sorted(list(rep.keys())) if isinstance(rep, dict) else [],
                "max_cuda_memory_allocated_bytes": int(torch.cuda.max_memory_allocated(0)),
                "note": "verify_strict=False; non-competitive dev smoke test only. PyTorch reports 0 B because libcubean_evo_worker.so allocates via CUDA driver API outside PyTorch's caching allocator.",
            }
            # Clean up temporary dev smoke checkpoint files from resolved CuBeans checkout.
            for suffix in ("_best.cu", "_best.gbean", "_report.json"):
                tmp_p = resolved_root / "checkpoints" / f"rtz_dev_smoke_rmsnorm_bf16{suffix}"
                tmp_p.unlink(missing_ok=True)
    except Exception as exc:
        out["evolve_bean_kernel_test"] = {
            "status": "error",
            "elapsed_s": round(time.perf_counter() - t1, 3),
            "error_type": type(exc).__name__,
            "error": str(exc),
            "traceback": traceback.format_exc()[-2500:],
        }

    out["max_cuda_memory_allocated_bytes"] = int(torch.cuda.max_memory_allocated(0))
    for w in caught:
        out["runtime_warnings"].append({
            "category": w.category.__name__,
            "message": str(w.message)[:1500],
        })

print("RTZ_EXP_B_JSON:" + json.dumps(out))
"""
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [sys.executable, "-c", script],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        return {
            "experiment": "B_cubeans_hil_kernel_evolution",
            "classification": CLASSIFICATION,
            "status": "timeout",
            "elapsed_seconds": round(time.perf_counter() - t0, 3),
            "stdout_tail": (exc.stdout or "")[-2000:] if isinstance(exc.stdout, str) else "",
            "stderr_tail": (exc.stderr or "")[-2000:] if isinstance(exc.stderr, str) else "",
        }

    payload: dict[str, Any] = {}
    for line in proc.stdout.splitlines():
        if line.startswith("RTZ_EXP_B_JSON:"):
            payload = json.loads(line[len("RTZ_EXP_B_JSON:") :])
            break

    return {
        "experiment": "B_cubeans_hil_kernel_evolution",
        "classification": CLASSIFICATION,
        "returncode": proc.returncode,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "result": payload if payload else None,
        "stdout_tail": proc.stdout[-2000:] if not payload else "",
        "stderr_tail": proc.stderr[-2000:],
    }


def run_all_rtx5070_experiments(
    *,
    out_path: Path | None = None,
    seeds: Sequence[int] = (0, 1, 2),
) -> dict[str, Any]:
    probe = probe_cubeans_runtime()
    exp_a = run_experiment_a(seeds=seeds)
    exp_b = run_experiment_b()
    report = {
        "schema_version": "rtz-rtx5070-pt-emc-dev-report-v1",
        "classification": CLASSIFICATION,
        "official_gpu_benchmark_unlocked": False,
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "host": {
            "platform": platform.platform(),
            "python": sys.version,
            "pinned_cubeans_commit": PINNED_CUBEANS_COMMIT,
        },
        "probe": probe,
        "api_notes": CUBEANS_API_NOTES,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
    }
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return report


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run bounded RTX 5070 CuBeans PT-EMC dev experiments (non-competitive)."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("bench/dev_evidence/rtx5070_pt_emc_report.json"),
    )
    parser.add_argument("--skip-exp-b", action="store_true")
    args = parser.parse_args(argv)

    if args.skip_exp_b:
        report = {
            "schema_version": "rtz-rtx5070-pt-emc-dev-report-v1",
            "classification": CLASSIFICATION,
            "official_gpu_benchmark_unlocked": False,
            "generated_at_utc": datetime.now(timezone.utc).isoformat(),
            "probe": probe_cubeans_runtime(),
            "api_notes": CUBEANS_API_NOTES,
            "experiment_a": run_experiment_a(),
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    else:
        report = run_all_rtx5070_experiments(out_path=args.out)

    print(f"Wrote {args.out}")
    for w in report["experiment_a"]["workloads"]:
        print(
            f"  [{w['workload']}] baseline={w['baseline_cost']} "
            f"winner_mean={w['honest_winner_by_mean_cost']} "
            f"winner_best={w['honest_winner_by_best_cost']}"
        )
        for s in w["summaries"]:
            print(
                f"    {s['optimizer']:12s}: mean={s['best_cost_mean']} min={s['best_cost_min']} "
                f"save={s['mean_saving_pct']}% {s['mean_evals_per_second']} evals/s "
                f"cpu_ok={s['all_cpu_verified']}"
            )
    if "experiment_b" in report:
        b_res = report["experiment_b"].get("result") or {}
        print("  [Experiment B] rc=", report["experiment_b"].get("returncode"),
              "native_cpp=", b_res.get("native_cpp_dispatcher_loaded"),
              "autotune=", (b_res.get("autotune_test") or {}).get("status"),
              "evolve=", (b_res.get("evolve_bean_kernel_test") or {}).get("status"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
