#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CPU-only, pure-stdlib research benchmark for optimizer saturation & transfer.

Research-only contract:
- ``classification``: ``"private_development_evidence_non_competitive"``
- ``autonomous_promotion_enabled``: ``False`` (hard-locked; results NEVER
  promote optimizers automatically or earn competitive records).
- Pure Python stdlib, CPU-only, deterministic across seeds.

Evaluates 3 baselines (`random_search`, `hill_climb`, `sa_archive` — a
MAP-Elites-style behavior-archived simulated annealing engine with plateau
escape) across 2 algorithmic problem families (`perm_cache` sparse-row LRU
reordering + `bit_xor_cover` Boolean linear basis / XOR-synthesis proxy) at
two scales (`small`, `scaled`), measuring all 7 required metrics:
  1. evals_to_first_improvement & time_ms_to_first_improvement
  2. fixed_budget_gain_pct
  3. plateau_escape_rate
  4. cross_family_transfer_delta
  5. archive_diversity
  6. seed_robustness_std
  7. scale_generalisation_ratio
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import random
import statistics
import time
from typing import Any, Callable, Sequence

CLASSIFICATION = "private_development_evidence_non_competitive"
AUTONOMOUS_PROMOTION_ENABLED = False


# ---------------------------------------------------------------------------
# Family 1: Permutation LRU Cache Row Reordering (`perm_cache`)
# ---------------------------------------------------------------------------

def _make_perm_cache_instance(n_rows: int, n_cols: int, cache_cap: int, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    # Plant clustered block structure scrambled across row indices so reordering has real headroom.
    n_clusters = max(2, n_rows // 4)
    col_groups = [
        [c for c in range(n_cols) if (c % n_clusters) == g]
        for g in range(n_clusters)
    ]
    raw_rows: list[frozenset[int]] = []
    for i in range(n_rows):
        g = i % n_clusters
        base_cols = col_groups[g]
        picked = set(rng.sample(base_cols, max(1, min(len(base_cols), 3))))
        # Add 1 noise column outside group.
        noise = rng.randrange(n_cols)
        picked.add(noise)
        raw_rows.append(frozenset(picked))
    order = list(range(n_rows))
    rng.shuffle(order)
    rows = [raw_rows[i] for i in order]
    return {"kind": "perm_cache", "n": n_rows, "cache_cap": cache_cap, "rows": rows}


def _eval_perm_cache(inst: dict[str, Any], perm: Sequence[int]) -> tuple[int, tuple[int, int]]:
    rows: list[frozenset[int]] = inst["rows"]
    cap: int = inst["cache_cap"]
    lru: list[int] = []
    misses = 0
    for r_idx in perm:
        for col in sorted(rows[r_idx]):
            if col in lru:
                lru.remove(col)
                lru.append(col)
            else:
                misses += 1
                if len(lru) >= cap:
                    lru.pop(0)
                lru.append(col)
    # Behavior descriptor (for archive diversity):
    # (displacement quartile, adjacent-Jaccard overlap bucket)
    disp = sum(abs(p - i) for i, p in enumerate(perm))
    disp_bucket = min(3, disp * 4 // max(1, len(perm) * len(perm) // 2))
    ov = sum(len(rows[perm[i]] & rows[perm[i + 1]]) for i in range(len(perm) - 1))
    ov_bucket = min(3, ov // max(1, len(perm) // 2))
    return misses, (disp_bucket, ov_bucket)


def _mutate_perm(perm: list[int], rng: random.Random) -> list[int]:
    cand = list(perm)
    n = len(cand)
    op = rng.random()
    if op < 0.65:
        i, j = rng.sample(range(n), 2)
        cand[i], cand[j] = cand[j], cand[i]
    else:
        i, j = sorted(rng.sample(range(n), 2))
        cand[i : j + 1] = reversed(cand[i : j + 1])
    return cand


# ---------------------------------------------------------------------------
# Family 2: Binary Matrix Row-Order XOR-Diff Encoding (`bit_xor_cover`)
# ---------------------------------------------------------------------------

def _make_xor_cover_instance(n_rows: int, n_bits: int, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    n_templates = max(2, n_rows // 4)
    templates = [rng.getrandbits(n_bits) for _ in range(n_templates)]
    rows: list[int] = []
    for i in range(n_rows):
        t = templates[i % n_templates]
        # Flip 1-2 bits from template so grouping similar rows strictly slashes XOR cost!
        flip = 0
        for _ in range(rng.choice([1, 2])):
            flip ^= 1 << rng.randrange(n_bits)
        rows.append(t ^ flip)
    rng.shuffle(rows)
    return {"kind": "bit_xor_cover", "n": n_rows, "n_bits": n_bits, "rows": rows}


def _eval_xor_cover(inst: dict[str, Any], perm: Sequence[int]) -> tuple[int, tuple[int, int]]:
    rows: list[int] = inst["rows"]
    cost = rows[perm[0]].bit_count()
    for i in range(1, len(perm)):
        cost += (rows[perm[i]] ^ rows[perm[i - 1]]).bit_count()
    disp = sum(abs(p - i) for i, p in enumerate(perm))
    disp_bucket = min(3, disp * 4 // max(1, len(perm) * len(perm) // 2))
    first_pop = min(3, rows[perm[0]].bit_count() // max(1, inst["n_bits"] // 4))
    return cost, (disp_bucket, first_pop)


# ---------------------------------------------------------------------------
# Optimizer runners (budget-matched)
# ---------------------------------------------------------------------------

def _run_optimizer(
    name: str,
    inst: dict[str, Any],
    eval_fn: Callable[[dict[str, Any], Sequence[int]], tuple[int, tuple[int, int]]],
    *,
    budget: int,
    seed: int,
    init_perm: list[int] | None = None,
) -> dict[str, Any]:
    rng = random.Random(seed)
    n = inst["n"]
    baseline_perm = list(range(n))
    baseline_cost, base_desc = eval_fn(inst, baseline_perm)

    cur_perm = list(init_perm) if init_perm is not None else list(baseline_perm)
    cur_cost, cur_desc = eval_fn(inst, cur_perm)
    best_cost = cur_cost
    best_perm = list(cur_perm)

    archive: dict[tuple[int, int], tuple[int, list[int]]] = {base_desc: (baseline_cost, baseline_perm)}
    if cur_cost <= archive.get(cur_desc, (10**9, []))[0]:
        archive[cur_desc] = (cur_cost, list(cur_perm))

    first_imp_eval: int | None = 0 if cur_cost < baseline_cost else None
    first_imp_ms: float | None = 0.0 if cur_cost < baseline_cost else None
    stall_len = 0
    plateaus_entered = 0
    plateaus_escaped = 0
    in_plateau = False
    plateau_thresh = max(12, budget // 10)
    t0 = time.perf_counter()

    for ev in range(1, budget + 1):
        if name == "random_search":
            cand = list(range(n))
            rng.shuffle(cand)
        elif name == "hill_climb":
            cand = _mutate_perm(best_perm, rng)
        elif name == "sa_archive":
            # 20% probability: pick a random elite niche to escape plateaus!
            if in_plateau and archive and rng.random() < 0.35:
                _, elite = rng.choice(list(archive.values()))
                cand = _mutate_perm(_mutate_perm(elite, rng), rng)
            else:
                cand = _mutate_perm(cur_perm, rng)
        else:
            raise ValueError(f"Unknown optimizer: {name!r}")

        cost, desc = eval_fn(inst, cand)
        prev_niche = archive.get(desc)
        if prev_niche is None or cost < prev_niche[0]:
            archive[desc] = (cost, list(cand))

        if cost < best_cost:
            if in_plateau:
                plateaus_escaped += 1
                in_plateau = False
            best_cost = cost
            best_perm = list(cand)
            stall_len = 0
            if first_imp_eval is None:
                first_imp_eval = ev
                first_imp_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        else:
            stall_len += 1
            if stall_len == plateau_thresh and not in_plateau:
                in_plateau = True
                plateaus_entered += 1

        if name == "hill_climb":
            if cost <= cur_cost:
                cur_perm, cur_cost = cand, cost
        elif name == "sa_archive":
            diff = cost - cur_cost
            temp = max(0.2, 2.5 * (0.08 ** (ev / max(1, budget))))
            if diff <= 0 or rng.random() < math.exp(-diff / temp):
                cur_perm, cur_cost = cand, cost

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    gain_pct = round(100.0 * (baseline_cost - best_cost) / max(1, baseline_cost), 3)
    esc_rate = round(plateaus_escaped / plateaus_entered, 3) if plateaus_entered else 1.0
    return {
        "baseline_cost": baseline_cost,
        "best_cost": best_cost,
        "best_perm": best_perm,
        "fixed_budget_gain_pct": gain_pct,
        "evals_to_first_improvement": first_imp_eval,
        "time_ms_to_first_improvement": first_imp_ms,
        "plateau_escape_rate": esc_rate,
        "plateaus_entered": plateaus_entered,
        "plateaus_escaped": plateaus_escaped,
        "archive_diversity": len(archive),
        "elapsed_ms": elapsed_ms,
    }


def run_saturation_benchmark(
    *,
    seeds: Sequence[int] = (11, 23, 37),
    budget_small: int = 120,
    budget_scaled: int = 180,
) -> dict[str, Any]:
    """Run deterministic CPU-only multi-family, multi-scale optimizer comparison."""
    optimizers = ("random_search", "hill_climb", "sa_archive")
    families = (
        ("perm_cache", "small", _make_perm_cache_instance(12, 16, 4, 101), _eval_perm_cache, budget_small),
        ("perm_cache", "scaled", _make_perm_cache_instance(24, 24, 5, 202), _eval_perm_cache, budget_scaled),
        ("bit_xor_cover", "small", _make_xor_cover_instance(12, 16, 303), _eval_xor_cover, budget_small),
        ("bit_xor_cover", "scaled", _make_xor_cover_instance(24, 24, 404), _eval_xor_cover, budget_scaled),
    )

    raw_runs: list[dict[str, Any]] = []
    # Keep best small perm_cache permutations per optimizer for cross-family warm-start transfer test.
    transfer_seeds: dict[tuple[str, int], list[int]] = {}

    for fam_name, scale, inst, eval_fn, budget in families:
        for opt in optimizers:
            for sd in seeds:
                res = _run_optimizer(opt, inst, eval_fn, budget=budget, seed=sd * 1009 + len(opt))
                raw_runs.append(
                    {
                        "family": fam_name,
                        "scale": scale,
                        "optimiser": opt,
                        "seed": sd,
                        "budget": budget,
                        **{k: v for k, v in res.items() if k != "best_perm"},
                    }
                )
                if fam_name == "perm_cache" and scale == "small":
                    transfer_seeds[(opt, sd)] = res["best_perm"]

    # Cross-family transfer probe: seed `bit_xor_cover/small` with `perm_cache/small` best permutation.
    xor_small = families[2][2]
    transfer_deltas: dict[str, list[float]] = {opt: [] for opt in optimizers}
    for opt in optimizers:
        for sd in seeds:
            cold = next(
                r for r in raw_runs
                if r["family"] == "bit_xor_cover" and r["scale"] == "small" and r["optimiser"] == opt and r["seed"] == sd
            )
            warm = _run_optimizer(
                opt,
                xor_small,
                _eval_xor_cover,
                budget=budget_small,
                seed=sd * 1009 + len(opt) + 7,
                init_perm=transfer_seeds[(opt, sd)],
            )
            transfer_deltas[opt].append(round(warm["fixed_budget_gain_pct"] - cold["fixed_budget_gain_pct"], 3))

    summary: dict[str, Any] = {}
    for opt in optimizers:
        opt_runs = [r for r in raw_runs if r["optimiser"] == opt]
        small_gains = [r["fixed_budget_gain_pct"] for r in opt_runs if r["scale"] == "small"]
        scaled_gains = [r["fixed_budget_gain_pct"] for r in opt_runs if r["scale"] == "scaled"]
        all_gains = [r["fixed_budget_gain_pct"] for r in opt_runs]
        first_evals = [r["evals_to_first_improvement"] for r in opt_runs if r["evals_to_first_improvement"] is not None]
        first_ms = [r["time_ms_to_first_improvement"] for r in opt_runs if r["time_ms_to_first_improvement"] is not None]
        mean_small = statistics.mean(small_gains) if small_gains else 0.0
        mean_scaled = statistics.mean(scaled_gains) if scaled_gains else 0.0
        summary[opt] = {
            "mean_fixed_budget_gain_pct": round(statistics.mean(all_gains), 3),
            "evals_to_first_improvement_mean": round(statistics.mean(first_evals), 2) if first_evals else None,
            "time_ms_to_first_improvement_mean": round(statistics.mean(first_ms), 3) if first_ms else None,
            "plateau_escape_rate_mean": round(statistics.mean(r["plateau_escape_rate"] for r in opt_runs), 3),
            "cross_family_transfer_delta_pct": round(statistics.mean(transfer_deltas[opt]), 3),
            "archive_diversity_mean": round(statistics.mean(r["archive_diversity"] for r in opt_runs), 2),
            "seed_robustness_std_pct": round(statistics.stdev(all_gains), 3) if len(all_gains) >= 2 else 0.0,
            "scale_generalisation_ratio": round(mean_scaled / mean_small, 3) if mean_small > 0 else 0.0,
        }

    return {
        "schema_version": "rtz-optimiser-saturation-bench-v1",
        "classification": CLASSIFICATION,
        "autonomous_promotion_enabled": AUTONOMOUS_PROMOTION_ENABLED,
        "hardware": "cpu_only_pure_stdlib",
        "generated_at_utc": datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "seeds": list(seeds),
        "budget_small": budget_small,
        "budget_scaled": budget_scaled,
        "summary_by_optimiser": summary,
        "runs": raw_runs,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run CPU-only research optimizer saturation benchmark.")
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--budget-small", type=int, default=120)
    parser.add_argument("--budget-scaled", type=int, default=180)
    args = parser.parse_args(argv)

    rep = run_saturation_benchmark(budget_small=args.budget_small, budget_scaled=args.budget_scaled)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {args.out}")
    print(json.dumps(rep["summary_by_optimiser"], indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


# Backward-compatible alias for internal helper.
_run_optimiser = _run_optimizer
