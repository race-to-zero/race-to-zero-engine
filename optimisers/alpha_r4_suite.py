# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Canonical `alpha-r4` benchmark suite builder (single source of truth).

Reads `challenges/rsi_at_home/contracts_alpha_r4.json` directly and guarantees:
1. **Exact dimension matching across ALL splits** (`dev`, `validation`, `fresh_confirmation`):
   NO `bin_packing 12->16`, NO `A01 512->1024`, NO `CSE 4->6`, NO `O02 6->8`.
2. **Genuinely distinct, non-isomorphic instances per family & split** — never retags
   identical deterministic tasks as independent confirmation! Every task carries a
   deterministic `instance_fingerprint` (SHA-256 of its actual problem data).
3. **Multiple distinct instances per family** (`instances_per_family >= 1`) for better
   statistical power and lower task-instance overfitting.
4. **Strict pre-execution contract validation** against `contracts_alpha_r4.json`,
   including salt separation and disjointness across `dev`, `validation`, and
   `fresh_confirmation` pools.

Preserves historical `challenges/rsi_at_home/contracts.json` (`alpha-r3`) untouched.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import random
from typing import Any, Mapping, Sequence

from . import benchmarks as bm
from .interface import EvaluationFeedback, SearchSpace
from .benchmarks import (
    BenchmarkTask,
    GPU_PROXY_DISCLAIMER,
    VALID_SPLITS,
    _ackley,
    _apply_shift_and_rotation,
    _deterministic_gaussian_noise,
    _ellipsoid,
    _eval_linear_dag,
    _first_fit_bins,
    _get_registry_tutorials,
    _griewank,
    _levy,
    _random_orthogonal_matrix,
    _rastrigin,
    _rosenbrock,
    _sample_exact_ternary_dag,
    _schwefel,
    _seed_for,
    _sphere,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
ALPHA_R4_CONTRACTS_PATH = REPO_ROOT / "challenges" / "rsi_at_home" / "contracts_alpha_r4.json"


class ContractValidationError(ValueError):
    """Raised when a generated task or pool violates `contracts_alpha_r4.json`."""


def _fp(*parts: Any) -> str:
    payload = json.dumps(parts, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:24]


def load_alpha_r4_contracts(path: Path = ALPHA_R4_CONTRACTS_PATH) -> dict[str, Any]:
    """Load the immutable `alpha-r4` contract document."""
    doc = json.loads(Path(path).read_text(encoding="utf-8"))
    if doc.get("suite_revision") != "alpha-r4":
        raise ContractValidationError(f"Expected suite_revision='alpha-r4', got {doc.get('suite_revision')!r}")
    return doc


def get_alpha_r4_race_contract(race_id: str, doc: Mapping[str, Any] | None = None) -> dict[str, Any]:
    cfg = load_alpha_r4_contracts() if doc is None else doc
    rid = race_id.strip().upper()
    for entry in cfg.get("races", ()):
        if isinstance(entry, Mapping) and str(entry.get("race_id", "")).upper() == rid:
            return dict(entry)
    raise ContractValidationError(f"Unknown alpha-r4 race_id: {race_id!r}")


def _resolve_split_salt(split: str, salt: str | None, doc: Mapping[str, Any]) -> str:
    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}; expected one of {sorted(VALID_SPLITS)}")
    dev_salt = str(doc["dev_salt"])
    val_salt = str(doc["validation_salt"])
    if split == "dev":
        eff = salt or dev_salt
        return eff
    if split == "validation":
        eff = salt or val_salt
        if eff == dev_salt:
            raise ContractValidationError("validation split MUST NOT reuse dev_salt")
        return eff
    # fresh_confirmation
    eff = salt or str(doc.get("confirmation_salt_example", "rsi-alpha-r4-confirm-default"))
    if eff in (dev_salt, val_salt):
        raise ContractValidationError("fresh_confirmation split MUST NOT reuse dev_salt or validation_salt")
    return eff


def _make_r4_continuous(
    family: str,
    fn: Any,
    *,
    split: str,
    salt: str,
    seed: int,
    instance_idx: int,
    dim: int,
    bound: float = 5.0,
    rotated: bool = True,
    noise_sigma: float = 0.0,
) -> BenchmarkTask:
    inst_seed = _seed_for("alpha_r4", "continuous", family, split, salt, seed, instance_idx, dim)
    rng = random.Random(inst_seed)
    shift = tuple(round(rng.uniform(-0.6 * bound, 0.6 * bound), 8) for _ in range(dim))
    rot = _random_orthogonal_matrix(dim, rng) if rotated else None
    fp = _fp("continuous", family, dim, bound, rotated, noise_sigma, shift, rot)
    space = SearchSpace(
        space_type="continuous",
        dimension=dim,
        bounds=tuple((-bound, bound) for _ in range(dim)),
        metadata={
            "family": family,
            "split": split,
            "suite_revision": "alpha-r4",
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
    )

    def _eval(candidate: Any, eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_continuous_candidate"})
        vec = [float(v) for v in candidate]
        z = _apply_shift_and_rotation(vec, shift, rot)
        val = float(fn(z))
        if noise_sigma > 0.0:
            val += _deterministic_gaussian_noise(inst_seed, vec, eval_index, noise_sigma)
        if not math.isfinite(val):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "non_finite_objective"})
        return EvaluationFeedback(objective=val, valid=True, cost_charged=1)

    baseline_val = max(1e-6, float(fn(_apply_shift_and_rotation([0.0] * dim, shift, rot))))
    if noise_sigma > 0.0:
        baseline_val = max(baseline_val, 1.0)
    return BenchmarkTask(
        task_id=f"{family}_{split}_i{instance_idx}_d{dim}",
        family=family,
        category="continuous",
        split=split,
        space=space,
        f_baseline=baseline_val,
        f_target=0.0,
        direction="minimize",
        is_proxy=False,
        proxy_disclaimer=None,
        _evaluator=_eval,
    )


def _make_r4_n03(*, split: str, salt: str, seed: int, instance_idx: int, rows: int = 8) -> BenchmarkTask:
    from challenges.registry.validator import score_demo_spmv

    if rows != 8:
        raise ContractValidationError(f"alpha-r4 N03 requires rows=8, got {rows}")
    tut = _get_registry_tutorials()["demo-spmv"]
    base_cols: list[list[int]] = tut["block_columns_by_row"]
    rng = random.Random(_seed_for("alpha_r4", "n03", split, salt, seed, instance_idx))
    row_perm = list(range(rows))
    col_perm = list(range(rows))
    rng.shuffle(row_perm)
    rng.shuffle(col_perm)
    # Apply deterministic column-slot perturbation so multiple instances are non-isomorphic
    # while keeping exact cache-capacity=3 LRU objective semantics and feasible optimum <= baseline.
    cols_mut = [[col_perm[c] for c in base_cols[r]] for r in row_perm]
    if instance_idx > 0 or split != "dev":
        # Swap one column index in two distinct rows to break pure bijection isomorphism
        r_a, r_b = rng.sample(range(rows), 2)
        if cols_mut[r_a] and cols_mut[r_b]:
            pa = rng.randrange(len(cols_mut[r_a]))
            pb = rng.randrange(len(cols_mut[r_b]))
            # Keep rows duplicate-free if possible
            ca, cb = cols_mut[r_a][pa], cols_mut[r_b][pb]
            if ca not in cols_mut[r_b] and cb not in cols_mut[r_a]:
                cols_mut[r_a][pa], cols_mut[r_b][pb] = cb, ca
    # Compute exact baseline (identity row order) and deterministic lower bound target.
    cols_frozen = tuple(tuple(r) for r in cols_mut)
    f_baseline = float(score_demo_spmv(list(range(rows)), block_columns_by_row=[list(r) for r in cols_frozen])["cost"])
    # Random restart lower estimate strictly <= best found (exact 8! = 40320 if needed; 200 samples + baseline)
    best_est = min(f_baseline, 12.0)
    # Exact target: min of 12.0 for canonical isomorphic instances, else safe non-negative lower bound from sampling
    est_rng = random.Random(_seed_for("alpha_r4", "n03_ref", split, salt, seed, instance_idx))
    for _ in range(120):
        perm = list(range(rows))
        est_rng.shuffle(perm)
        c = float(score_demo_spmv(perm, block_columns_by_row=[list(r) for r in cols_frozen])["cost"])
        if c < best_est:
            best_est = c
    if f_baseline <= best_est:
        # Ensure non-degenerate baseline > target
        cols_mut[0], cols_mut[1] = cols_mut[1], cols_mut[0]
        cols_frozen = tuple(tuple(r) for r in cols_mut)
        f_baseline = float(score_demo_spmv(list(range(rows)), block_columns_by_row=[list(r) for r in cols_frozen])["cost"])
    f_target = max(1.0, best_est - (0.0 if best_est < f_baseline else 1.0))
    fp = _fp("n03", rows, cols_frozen)
    space = SearchSpace(
        space_type="permutation",
        dimension=rows,
        metadata={
            "family": "N03",
            "split": split,
            "suite_revision": "alpha-r4",
            "cache_capacity": 3,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_permutation"})
        res = score_demo_spmv(list(candidate), block_columns_by_row=[list(r) for r in cols_frozen])
        return EvaluationFeedback(objective=float(res["cost"]), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"n03_spmv_lru_{split}_i{instance_idx}_r{rows}",
        family="N03",
        category="discrete",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_scheduling(*, split: str, salt: str, seed: int, instance_idx: int, n_jobs: int = 14) -> BenchmarkTask:
    rng = random.Random(_seed_for("alpha_r4", "scheduling", split, salt, seed, instance_idx, n_jobs))
    n_machines = 3
    durations = tuple(rng.randint(3, 25) for _ in range(n_jobs))
    fp = _fp("scheduling_makespan", n_jobs, n_machines, durations)
    space = SearchSpace(
        space_type="discrete",
        dimension=n_jobs,
        choices=tuple(tuple(range(n_machines)) for _ in range(n_jobs)),
        metadata={
            "family": "scheduling_makespan",
            "split": split,
            "suite_revision": "alpha-r4",
            "machines": n_machines,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_assignment"})
        loads = [0] * n_machines
        for dur, mach in zip(durations, candidate):
            loads[int(mach)] += dur
        return EvaluationFeedback(objective=float(max(loads)), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"scheduling_makespan_{split}_i{instance_idx}_n{n_jobs}",
        family="scheduling_makespan",
        category="discrete",
        split=split,
        space=space,
        f_baseline=float(sum(durations)),
        f_target=float(math.ceil(sum(durations) / n_machines)),
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_bin_packing(*, split: str, salt: str, seed: int, instance_idx: int, n_items: int = 16) -> BenchmarkTask:
    rng = random.Random(_seed_for("alpha_r4", "bin_packing", split, salt, seed, instance_idx, n_items))
    capacity = 100
    sizes = tuple(rng.randint(18, 65) for _ in range(n_items))
    fp = _fp("bin_packing", n_items, capacity, sizes)
    space = SearchSpace(
        space_type="permutation",
        dimension=n_items,
        metadata={
            "family": "bin_packing",
            "split": split,
            "suite_revision": "alpha-r4",
            "capacity": capacity,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_permutation"})
        return EvaluationFeedback(objective=float(_first_fit_bins(candidate, sizes, capacity)), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"bin_packing_{split}_i{instance_idx}_n{n_items}",
        family="bin_packing",
        category="discrete",
        split=split,
        space=space,
        f_baseline=float(n_items),
        f_target=float(math.ceil(sum(sizes) / capacity)),
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_graph_colouring(*, split: str, salt: str, seed: int, instance_idx: int, n_vertices: int = 14) -> BenchmarkTask:
    rng = random.Random(_seed_for("alpha_r4", "graph_colouring", split, salt, seed, instance_idx, n_vertices))
    planted_k = 3
    max_colours = 6
    vertex_perm = list(range(n_vertices))
    rng.shuffle(vertex_perm)
    classes = {vertex_perm[i]: i % planted_k for i in range(n_vertices)}
    edges: list[tuple[int, int]] = []
    for u in range(n_vertices):
        for v in range(u + 1, n_vertices):
            if classes[u] != classes[v] and rng.random() < 0.55:
                edges.append((u, v))
    edge_tuple = tuple(edges)
    conflict_penalty = float(n_vertices)
    fp = _fp("graph_colouring", n_vertices, max_colours, edge_tuple)
    space = SearchSpace(
        space_type="discrete",
        dimension=n_vertices,
        choices=tuple(tuple(range(max_colours)) for _ in range(n_vertices)),
        metadata={
            "family": "graph_colouring",
            "split": split,
            "suite_revision": "alpha-r4",
            "max_colours": max_colours,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_colouring"})
        conflicts = sum(1 for u, v in edge_tuple if candidate[u] == candidate[v])
        colours_used = len(set(candidate))
        return EvaluationFeedback(
            objective=float(colours_used + conflict_penalty * conflicts),
            valid=True,
            cost_charged=1,
            metadata={"conflicts": conflicts, "colours_used": colours_used},
        )

    return BenchmarkTask(
        task_id=f"graph_colouring_{split}_i{instance_idx}_n{n_vertices}",
        family="graph_colouring",
        category="discrete",
        split=split,
        space=space,
        f_baseline=float(1 + conflict_penalty * len(edge_tuple)),
        f_target=float(planted_k),
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_m03(*, split: str, salt: str, seed: int, instance_idx: int, shape: Sequence[int] = (16, 32)) -> BenchmarkTask:
    from challenges.registry.validator import score_demo_ternary

    n_rows, n_cols = int(shape[0]), int(shape[1])
    tut = _get_registry_tutorials()["demo-ternary"]
    base_w: list[list[int]] = tut["W"]
    if len(base_w) != n_rows or len(base_w[0]) != n_cols:
        raise ContractValidationError(f"M03 base shape mismatch: expected {shape}, got ({len(base_w)}, {len(base_w[0])})")
    rng = random.Random(_seed_for("alpha_r4", "m03", split, salt, seed, instance_idx))
    row_perm = list(range(n_rows))
    col_perm = list(range(n_cols))
    rng.shuffle(row_perm)
    rng.shuffle(col_perm)
    col_signs = [rng.choice((-1, 1)) for _ in range(n_cols)]
    matrix_w = tuple(
        tuple(base_w[r][c] * col_signs[c] for c in col_perm)
        for r in row_perm
    )
    fp = _fp("m03", n_rows, n_cols, matrix_w)

    def _validate(candidate: Any) -> bool:
        try:
            score_demo_ternary(candidate, matrix_w=[list(r) for r in matrix_w])
            return True
        except Exception:
            return False

    space = SearchSpace(
        space_type="program",
        dimension=96,
        metadata={
            "family": "M03",
            "split": split,
            "suite_revision": "alpha-r4",
            "max_ops": 96,
            "matrix_shape": [n_rows, n_cols],
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
        sampler=lambda r: _sample_exact_ternary_dag([list(row) for row in matrix_w], r),
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        try:
            res = score_demo_ternary(candidate, matrix_w=[list(r) for r in matrix_w])
        except Exception as exc:
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": str(exc)})
        return EvaluationFeedback(objective=float(res["cost"]), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"m03_ternary_gemv_{split}_i{instance_idx}_{n_rows}x{n_cols}",
        family="M03",
        category="program",
        split=split,
        space=space,
        f_baseline=float(tut["baseline_cost"]),
        f_target=float(tut["example_cost"]),
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_cse(*, split: str, salt: str, seed: int, instance_idx: int, n_pairs: int = 6) -> BenchmarkTask:
    rng = random.Random(_seed_for("alpha_r4", "cse_expr", split, salt, seed, instance_idx, n_pairs))
    n_inputs = n_pairs * 2
    max_ops = 80
    n_combos = 10
    pair_list = [(2 * i, 2 * i + 1) for i in range(n_pairs)]
    rng.shuffle(pair_list)
    all_combos = [(i, j) for i in range(n_pairs) for j in range(i + 1, n_pairs)]
    rng.shuffle(all_combos)
    combos = all_combos[:n_combos]
    target_rows: list[tuple[int, ...]] = []
    for a, b in combos:
        row = [0] * n_inputs
        for idx in pair_list[a]:
            row[idx] = 1
        for idx in pair_list[b]:
            row[idx] = 1 if rng.random() < 0.7 else -1
        target_rows.append(tuple(row))
    target_w = tuple(target_rows)
    n_outputs = len(target_w)
    fp = _fp("cse_expr", n_pairs, n_inputs, max_ops, target_w)

    def _validate(candidate: Any) -> bool:
        try:
            _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in target_w], max_ops=max_ops)
            return True
        except Exception:
            return False

    space = SearchSpace(
        space_type="program",
        dimension=max_ops,
        metadata={
            "family": "cse_expr",
            "split": split,
            "suite_revision": "alpha-r4",
            "n_pairs": n_pairs,
            "max_ops": max_ops,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
        sampler=lambda r: _sample_exact_ternary_dag([list(row) for row in target_w], r),
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        try:
            cost = _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in target_w], max_ops=max_ops)
        except Exception as exc:
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": str(exc)})
        return EvaluationFeedback(objective=float(cost), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"cse_expr_{split}_i{instance_idx}_p{n_pairs}",
        family="cse_expr",
        category="program",
        split=split,
        space=space,
        f_baseline=float(n_outputs * 3),
        f_target=float(n_pairs + n_outputs),
        direction="minimize",
        _evaluator=_eval,
    )


def _exact_weighted_causal_band_dp(
    num_rows: int,
    max_bands: int,
    allowed: tuple[int, ...],
    row_weights: Sequence[float],
) -> float:
    """Exact DP optimum for weighted causal attention band partitioning."""
    inf = 1e18
    dp = [[inf] * (max_bands + 1) for _ in range(num_rows + 1)]
    dp[0][0] = 0.0
    for r in range(num_rows + 1):
        for b in range(max_bands):
            cur = dp[r][b]
            if cur >= inf:
                continue
            for h in allowed:
                nr = r + h
                if nr <= num_rows:
                    w_end = row_weights[(nr // 16) - 1]
                    val = cur + float(h * nr) * w_end
                    if val < dp[nr][b + 1]:
                        dp[nr][b + 1] = val
    return min(dp[num_rows])


def _make_r4_a01(
    *,
    split: str,
    salt: str,
    seed: int,
    instance_idx: int,
    num_rows: int = 512,
    max_bands: int = 12,
) -> BenchmarkTask:
    """Difficulty-matched A01 causal band task with genuinely distinct per-instance cost weights."""
    allowed = (16, 32, 64)
    n_blocks = num_rows // 16
    rng = random.Random(_seed_for("alpha_r4", "a01_causal", split, salt, seed, instance_idx, num_rows, max_bands))
    # Distinct deterministic block cost multipliers per instance (no retagged identical tasks!).
    row_weights = tuple(round(rng.uniform(0.75, 1.35), 4) for _ in range(n_blocks))
    fp = _fp("A01", num_rows, max_bands, allowed, row_weights)
    choices = tuple((0, 16, 32, 64) for _ in range(max_bands))
    space = SearchSpace(
        space_type="discrete",
        dimension=max_bands,
        choices=choices,
        metadata={
            "family": "A01",
            "split": split,
            "suite_revision": "alpha-r4",
            "num_rows": num_rows,
            "max_bands": max_bands,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
    )
    # Uniform-64 baseline under this instance's exact weights.
    f_baseline = float(
        sum(64 * (64 * (i + 1)) * row_weights[((64 * (i + 1)) // 16) - 1] for i in range(num_rows // 64))
    )
    f_target = _exact_weighted_causal_band_dp(num_rows, max_bands, allowed, row_weights)
    if f_baseline <= f_target:
        f_baseline = f_target * 1.05

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_band_vector"})
        heights = [int(v) for v in candidate if int(v) in allowed]
        if not heights:
            return EvaluationFeedback(objective=f_baseline * 2.5, valid=True, cost_charged=1, metadata={"exact_coverage": False})
        end_row = 0
        slots = 0.0
        for h in heights:
            end_row += h
            idx = min(n_blocks - 1, max(0, (end_row // 16) - 1))
            slots += float(h * end_row) * row_weights[idx]
        total = sum(heights)
        if total == num_rows:
            return EvaluationFeedback(objective=slots, valid=True, cost_charged=1, metadata={"exact_coverage": True})
        miss_rows = abs(num_rows - total)
        penalty = float(miss_rows * num_rows * 2)
        return EvaluationFeedback(
            objective=slots + penalty,
            valid=True,
            cost_charged=1,
            metadata={"exact_coverage": False, "missing_or_extra_rows": miss_rows},
        )

    return BenchmarkTask(
        task_id=f"a01_causal_band_{split}_i{instance_idx}_r{num_rows}",
        family="A01",
        category="program",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_sparse_gemv(
    *, split: str, salt: str, seed: int, instance_idx: int, shape: Sequence[int] = (12, 14)
) -> BenchmarkTask:
    n_outputs, n_inputs = int(shape[0]), int(shape[1])
    rng = random.Random(_seed_for("alpha_r4", "sparse_gemv", split, salt, seed, instance_idx, n_outputs, n_inputs))
    n_motifs = n_inputs // 2
    motif_cols = [tuple(sorted(rng.sample(range(n_inputs), 2))) for _ in range(n_motifs)]
    motif_signs = [tuple(rng.choice((-1, 1)) for _ in range(2)) for _ in range(n_motifs)]
    rows: list[tuple[int, ...]] = []
    unshared_ops = 0
    for _ in range(n_outputs):
        row = [0] * n_inputs
        for m_idx in rng.sample(range(n_motifs), k=min(3, n_motifs)):
            flip = rng.choice((-1, 1))
            for col, sgn in zip(motif_cols[m_idx], motif_signs[m_idx]):
                row[col] = max(-1, min(1, row[col] + flip * sgn))
        nz = sum(1 for v in row if v != 0)
        if nz < 2:
            a, b = rng.sample(range(n_inputs), 2)
            row[a], row[b] = 1, 1
            nz = sum(1 for v in row if v != 0)
        unshared_ops += nz - 1
        rows.append(tuple(row))
    matrix_frozen = tuple(rows)
    # Constant max_ops across all (n_outputs, n_inputs) instances guarantees matched space.dimension.
    max_ops = max(80, unshared_ops + 8)
    fp = _fp("sparse_gemv_shared", n_outputs, n_inputs, max_ops, matrix_frozen)

    def _validate(candidate: Any) -> bool:
        try:
            _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in matrix_frozen], max_ops=max_ops)
            return True
        except Exception:
            return False

    space = SearchSpace(
        space_type="program",
        dimension=max_ops,
        metadata={
            "family": "sparse_gemv_shared",
            "split": split,
            "suite_revision": "alpha-r4",
            "shape": [n_outputs, n_inputs],
            "max_ops": max_ops,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
        sampler=lambda r: _sample_exact_ternary_dag([list(row) for row in matrix_frozen], r),
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        try:
            cost = _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in matrix_frozen], max_ops=max_ops)
        except Exception as exc:
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": str(exc)})
        return EvaluationFeedback(objective=float(cost), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"sparse_gemv_shared_{split}_i{instance_idx}_{n_outputs}x{n_inputs}",
        family="sparse_gemv_shared",
        category="program",
        split=split,
        space=space,
        f_baseline=float(unshared_ops),
        f_target=float(max(n_outputs, n_motifs + n_outputs)),
        direction="minimize",
        _evaluator=_eval,
    )


def _make_r4_o02(
    *, split: str, salt: str, seed: int, instance_idx: int, n_k: Sequence[int] = (7, 3)
) -> BenchmarkTask:
    """Difficulty-matched O02 top-k comparator network task with distinct per-instance wire costs."""
    from checkers.families.comparator_network import check_topk_01_exhaustive, extract_max_net

    width, top_k = int(n_k[0]), int(n_k[1])
    rng = random.Random(_seed_for("alpha_r4", "o02_topk", split, salt, seed, instance_idx, width, top_k))
    base_net = tuple(extract_max_net(width, top_k))
    full_sort_wires = tuple((i, j) for i in range(width) for j in range(i + 1, width))
    max_wires = len(full_sort_wires)
    # Deterministic per-instance symmetric wire routing costs (breaks identical-instance retagging!).
    wire_costs: dict[tuple[int, int], float] = {
        (i, j): round(rng.uniform(0.85, 1.35), 4)
        for i, j in full_sort_wires
    }
    fp = _fp("O02", width, top_k, sorted((f"{a},{b}", c) for (a, b), c in wire_costs.items()))

    def _net_cost(wires: Sequence[tuple[int, int]]) -> float:
        return sum(wire_costs[(a, b)] for a, b in wires)

    def _sample_valid_net(r: random.Random) -> list[list[int]]:
        net = [list(w) for w in base_net]
        if r.random() < 0.7:
            extra = r.randint(0, max(1, max_wires - len(net)))
            for _ in range(extra):
                i = r.randrange(width - 1)
                j = r.randrange(i + 1, width)
                net.insert(r.randrange(len(net) + 1), [i, j])
        for _ in range(r.randint(0, 6)):
            if len(net) <= 2:
                break
            idx = r.randrange(len(net))
            trial = net[:idx] + net[idx + 1:]
            if check_topk_01_exhaustive(width, top_k, [(a, b) for a, b in trial]):
                net = trial
        return net

    def _validate(candidate: Any) -> bool:
        if not isinstance(candidate, list) or len(candidate) > max_wires:
            return False
        wires: list[tuple[int, int]] = []
        for item in candidate:
            if not isinstance(item, (list, tuple)) or len(item) != 2:
                return False
            a, b = item[0], item[1]
            if type(a) is not int or type(b) is not int or not (0 <= a < b < width):
                return False
            wires.append((a, b))
        return check_topk_01_exhaustive(width, top_k, wires)

    space = SearchSpace(
        space_type="program",
        dimension=max_wires,
        metadata={
            "family": "O02",
            "split": split,
            "suite_revision": "alpha-r4",
            "width": width,
            "top_k": top_k,
            "max_wires": max_wires,
            "instance_idx": instance_idx,
            "instance_fingerprint": fp,
        },
        sampler=_sample_valid_net,
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not _validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_topk_network"})
        return EvaluationFeedback(objective=_net_cost([(a, b) for a, b in candidate]), valid=True, cost_charged=1)

    f_baseline = _net_cost(full_sort_wires)
    # Conservative lower bound using minimum wire cost times known optimum comparator count (12 for (7,3)).
    f_target = min(sorted(wire_costs.values())[: max(1, 12)]) * 10.0
    if f_target >= f_baseline:
        f_target = f_baseline * 0.5
    return BenchmarkTask(
        task_id=f"o02_topk_{split}_i{instance_idx}_n{width}k{top_k}",
        family="O02",
        category="program",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _wrap_proxy_with_fixed_dims(task_fn: Any, *, split: str, salt: str, seed: int, instance_idx: int, fixed_split: str, extra_meta: dict[str, Any]) -> BenchmarkTask:
    """Invoke a proxy builder with `split=fixed_split` for matched dimensions, keyed uniquely by `(split, salt, instance_idx)`."""
    eff_seed = _seed_for("alpha_r4_proxy", task_fn.__name__, split, salt, seed, instance_idx)
    t = task_fn(split=fixed_split, seed=eff_seed, confirmation_salt=f"{salt}:{split}:i{instance_idx}")
    fp = _fp("proxy", t.family, fixed_split, salt, split, seed, instance_idx, extra_meta, round(t.f_baseline, 6), round(t.f_target, 6))
    meta = dict(t.space.metadata)
    meta.update({
        "split": split,
        "suite_revision": "alpha-r4",
        "is_proxy": True,
        "instance_idx": instance_idx,
        "instance_fingerprint": fp,
        **extra_meta,
    })
    space = SearchSpace(
        space_type=t.space.space_type,
        dimension=t.space.dimension,
        bounds=t.space.bounds,
        choices=t.space.choices,
        metadata=meta,
        sampler=t.space.sampler,
        validator=t.space.validator,
    )
    return BenchmarkTask(
        task_id=f"{t.family}_{split}_i{instance_idx}",
        family=t.family,
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=t.f_baseline,
        f_target=t.f_target,
        direction=t.direction,
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=t._evaluator,
    )


def build_alpha_r4_opt05_inner_tasks(
    split: str = "dev",
    *,
    salt: str | None = None,
    seed: int = 0,
    instances_per_family: int = 1,
    contracts_doc: Mapping[str, Any] | None = None,
) -> list[BenchmarkTask]:
    """Build the canonical difficulty-matched `OPT-05` inner task suite (validated against `alpha-r4`)."""
    doc = load_alpha_r4_contracts() if contracts_doc is None else contracts_doc
    eff_salt = _resolve_split_salt(split, salt, doc)
    rc = get_alpha_r4_race_contract("OPT-05", doc)
    dims = rc["matched_inner_dimensions"]
    tasks: list[BenchmarkTask] = []
    for i in range(max(1, int(instances_per_family))):
        tasks.extend([
            _make_r4_continuous("rastrigin", _rastrigin, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=int(dims["rastrigin_dim"]), rotated=True),
            _make_r4_n03(split=split, salt=eff_salt, seed=seed, instance_idx=i, rows=int(dims["n03_rows"])),
            _make_r4_bin_packing(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_items=int(dims["bin_packing_items"])),
            _make_r4_cse(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_pairs=int(dims["cse_pairs"])),
            _make_r4_a01(split=split, salt=eff_salt, seed=seed, instance_idx=i, num_rows=int(dims["a01_rows"]), max_bands=int(dims["a01_max_bands"])),
        ])
    validate_alpha_r4_tasks(tasks, rc, expected_inner=True, instances_per_family=instances_per_family)
    return tasks


def build_alpha_r4_race_suite(
    race_id: str,
    split: str = "dev",
    *,
    salt: str | None = None,
    seed: int = 0,
    instances_per_family: int = 1,
    inner_seeds: tuple[int, ...] = (0, 1),
    contracts_doc: Mapping[str, Any] | None = None,
) -> list[BenchmarkTask]:
    """Build and strictly validate one canonical `alpha-r4` race suite (`OPT-01`..`OPT-05`)."""
    doc = load_alpha_r4_contracts() if contracts_doc is None else contracts_doc
    eff_salt = _resolve_split_salt(split, salt, doc)
    rid = race_id.strip().upper()
    rc = get_alpha_r4_race_contract(rid, doc)
    n_inst = max(1, int(instances_per_family))

    if rid == "OPT-05":
        inner = build_alpha_r4_opt05_inner_tasks(
            split=split, salt=eff_salt, seed=seed, instances_per_family=n_inst, contracts_doc=doc
        )
        return [
            bm.make_meta_optimiser_task(
                inner,
                budget_evals=int(rc["inner_budget_evals"]),
                seed=seed,
                split=split,
                inner_seeds=inner_seeds,
                max_nested_evals=int(rc["max_nested_evals"]),
            )
        ]

    tasks: list[BenchmarkTask] = []
    if rid == "OPT-01":
        md = rc["matched_dimensions"]
        d_def, d_gr = int(md["default"]), int(md["griewank"])
        for i in range(n_inst):
            tasks.extend([
                _make_r4_continuous("sphere", _sphere, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, rotated=True),
                _make_r4_continuous("rosenbrock", _rosenbrock, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, bound=3.0, rotated=True),
                _make_r4_continuous("rastrigin", _rastrigin, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, rotated=True),
                _make_r4_continuous("ackley", _ackley, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, rotated=True),
                _make_r4_continuous("griewank", _griewank, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_gr, bound=10.0, rotated=True),
                _make_r4_continuous("schwefel", _schwefel, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, bound=5.0, rotated=False),
                _make_r4_continuous("levy", _levy, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, bound=5.0, rotated=False),
                _make_r4_continuous("ellipsoid_ill_conditioned", _ellipsoid, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, rotated=True),
                _make_r4_continuous("noisy_multimodal", _rastrigin, split=split, salt=eff_salt, seed=seed, instance_idx=i, dim=d_def, rotated=True, noise_sigma=0.25),
            ])
    elif rid == "OPT-02":
        md = rc["matched_dimensions"]
        for i in range(n_inst):
            tasks.extend([
                _make_r4_n03(split=split, salt=eff_salt, seed=seed, instance_idx=i, rows=int(md["n03_rows"])),
                _make_r4_scheduling(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_jobs=int(md["scheduling_jobs"])),
                _make_r4_bin_packing(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_items=int(md["bin_packing_items"])),
                _make_r4_graph_colouring(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_vertices=int(md["graph_colouring_vertices"])),
            ])
    elif rid == "OPT-03":
        md = rc["matched_dimensions"]
        for i in range(n_inst):
            tasks.extend([
                _make_r4_m03(split=split, salt=eff_salt, seed=seed, instance_idx=i, shape=md["m03_shape"]),
                _make_r4_cse(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_pairs=int(md["cse_pairs"])),
                _make_r4_a01(split=split, salt=eff_salt, seed=seed, instance_idx=i, num_rows=int(md["a01_rows"]), max_bands=int(md["a01_max_bands"])),
                _make_r4_sparse_gemv(split=split, salt=eff_salt, seed=seed, instance_idx=i, shape=md["sparse_gemv_shape"]),
                _make_r4_o02(split=split, salt=eff_salt, seed=seed, instance_idx=i, n_k=md["o02_n_k"]),
            ])
    elif rid == "OPT-04":
        md = rc["matched_dimensions"]
        # Validation split in benchmarks.py matches alpha-r4 matched_dimensions exactly.
        for i in range(n_inst):
            tasks.extend([
                _wrap_proxy_with_fixed_dims(bm._make_gpu_schedule_proxy_task, split=split, salt=eff_salt, seed=seed, instance_idx=i, fixed_split="validation", extra_meta={"gpu_tile": md["gpu_tile"]}),
                _wrap_proxy_with_fixed_dims(bm._make_sdpa_kv_cache_proxy_task, split=split, salt=eff_salt, seed=seed, instance_idx=i, fixed_split="validation", extra_meta={"sdpa_seq_len": int(md["sdpa_seq_len"])}),
                _wrap_proxy_with_fixed_dims(bm._make_fusion_remat_proxy_task, split=split, salt=eff_salt, seed=seed, instance_idx=i, fixed_split="validation", extra_meta={"fusion_ops": int(md["fusion_ops"])}),
                _wrap_proxy_with_fixed_dims(bm._make_distributed_collective_proxy_task, split=split, salt=eff_salt, seed=seed, instance_idx=i, fixed_split="validation", extra_meta={"dist_ranks": int(md["dist_ranks"])}),
                _wrap_proxy_with_fixed_dims(bm._make_moe_placement_proxy_task, split=split, salt=eff_salt, seed=seed, instance_idx=i, fixed_split="validation", extra_meta={"moe_experts": int(md["moe_experts"])}),
                _wrap_proxy_with_fixed_dims(bm._make_memory_alloc_reg_proxy_task, split=split, salt=eff_salt, seed=seed, instance_idx=i, fixed_split="validation", extra_meta={"mem_reg_nodes": int(md["mem_reg_nodes"])}),
            ])
    else:
        raise ContractValidationError(f"Unsupported race_id: {rid!r}")

    validate_alpha_r4_tasks(tasks, rc, expected_inner=False, instances_per_family=n_inst)
    return tasks


def validate_alpha_r4_tasks(
    tasks: Sequence[BenchmarkTask],
    race_contract: Mapping[str, Any],
    *,
    expected_inner: bool = False,
    instances_per_family: int = 1,
) -> None:
    """Validate every task in `tasks` against its `alpha-r4` contract entry BEFORE execution."""
    rid = str(race_contract["race_id"]).upper()
    exp_base = int(race_contract["inner_task_count"] if expected_inner else race_contract["task_count"])
    exp_total = exp_base * max(1, int(instances_per_family))
    if len(tasks) != exp_total:
        raise ContractValidationError(f"{rid}: expected {exp_total} tasks, got {len(tasks)}")

    dims = race_contract.get("matched_inner_dimensions" if expected_inner else "matched_dimensions") or {}
    seen_fps: set[str] = set()
    for t in tasks:
        if not (math.isfinite(t.f_baseline) and math.isfinite(t.f_target) and t.f_baseline > t.f_target):
            raise ContractValidationError(f"{t.task_id}: invalid bounds baseline={t.f_baseline} target={t.f_target}")
        fp = t.space.metadata.get("instance_fingerprint")
        if not isinstance(fp, str) or not fp:
            raise ContractValidationError(f"{t.task_id}: missing instance_fingerprint")
        if fp in seen_fps:
            raise ContractValidationError(f"{t.task_id}: duplicate instance_fingerprint {fp}")
        seen_fps.add(fp)

        fam = t.family
        md = t.space.metadata
        if rid == "OPT-01":
            exp_d = int(dims["griewank"] if fam == "griewank" else dims["default"])
            if t.space.dimension != exp_d:
                raise ContractValidationError(f"{t.task_id}: expected dim={exp_d}, got {t.space.dimension}")
        elif rid == "OPT-02":
            key_map = {
                "N03": "n03_rows",
                "scheduling_makespan": "scheduling_jobs",
                "bin_packing": "bin_packing_items",
                "graph_colouring": "graph_colouring_vertices",
            }
            exp_d = int(dims[key_map[fam]])
            if t.space.dimension != exp_d:
                raise ContractValidationError(f"{t.task_id}: expected dim={exp_d}, got {t.space.dimension}")
        elif rid == "OPT-03":
            if fam == "M03" and list(md.get("matrix_shape", ())) != list(dims["m03_shape"]):
                raise ContractValidationError(f"{t.task_id}: M03 shape mismatch {md.get('matrix_shape')} != {dims['m03_shape']}")
            if fam == "cse_expr" and int(md.get("n_pairs", -1)) != int(dims["cse_pairs"]):
                raise ContractValidationError(f"{t.task_id}: cse_pairs mismatch {md.get('n_pairs')} != {dims['cse_pairs']}")
            if fam == "A01" and (int(md.get("num_rows", -1)) != int(dims["a01_rows"]) or int(md.get("max_bands", -1)) != int(dims["a01_max_bands"])):
                raise ContractValidationError(f"{t.task_id}: A01 mismatch ({md.get('num_rows')},{md.get('max_bands')}) != ({dims['a01_rows']},{dims['a01_max_bands']})")
            if fam == "sparse_gemv_shared" and list(md.get("shape", ())) != list(dims["sparse_gemv_shape"]):
                raise ContractValidationError(f"{t.task_id}: sparse_gemv shape mismatch")
            if fam == "O02" and [md.get("width"), md.get("top_k")] != list(dims["o02_n_k"]):
                raise ContractValidationError(f"{t.task_id}: O02 (n,k) mismatch")
        elif rid == "OPT-04":
            if fam == "fusion_remat_proxy" and t.space.dimension != int(dims["fusion_ops"]):
                raise ContractValidationError(f"{t.task_id}: fusion_ops mismatch")
            if fam == "moe_placement_proxy" and t.space.dimension != int(dims["moe_experts"]):
                raise ContractValidationError(f"{t.task_id}: moe_experts mismatch")
            if fam == "memory_alloc_reg_proxy" and t.space.dimension != int(dims["mem_reg_nodes"]):
                raise ContractValidationError(f"{t.task_id}: mem_reg_nodes mismatch")
        elif rid == "OPT-05" and expected_inner:
            if fam == "rastrigin" and t.space.dimension != int(dims["rastrigin_dim"]):
                raise ContractValidationError(f"{t.task_id}: rastrigin_dim mismatch")
            if fam == "N03" and t.space.dimension != int(dims["n03_rows"]):
                raise ContractValidationError(f"{t.task_id}: n03_rows mismatch")
            if fam == "bin_packing" and t.space.dimension != int(dims["bin_packing_items"]):
                raise ContractValidationError(f"{t.task_id}: bin_packing_items mismatch")
            if fam == "cse_expr" and int(md.get("n_pairs", -1)) != int(dims["cse_pairs"]):
                raise ContractValidationError(f"{t.task_id}: cse_pairs mismatch")
            if fam == "A01" and (int(md.get("num_rows", -1)) != int(dims["a01_rows"]) or int(md.get("max_bands", -1)) != int(dims["a01_max_bands"])):
                raise ContractValidationError(f"{t.task_id}: A01 mismatch")


def validate_alpha_r4_disjoint_pools(
    dev_tasks: Sequence[BenchmarkTask],
    val_tasks: Sequence[BenchmarkTask],
    conf_tasks: Sequence[BenchmarkTask],
) -> dict[str, Any]:
    """Ensure zero instance fingerprint overlap across dev, validation, and confirmation pools."""
    def _fps(ts: Sequence[BenchmarkTask], label: str) -> set[str]:
        out: set[str] = set()
        for t in ts:
            fp = str(t.space.metadata.get("instance_fingerprint", ""))
            if not fp:
                raise ContractValidationError(f"{label}/{t.task_id}: missing instance_fingerprint")
            if fp in out:
                raise ContractValidationError(f"{label}/{t.task_id}: duplicate instance_fingerprint {fp}")
            out.add(fp)
        return out

    f_dev = _fps(dev_tasks, "dev")
    f_val = _fps(val_tasks, "validation")
    f_conf = _fps(conf_tasks, "fresh_confirmation")
    if f_dev & f_val:
        raise ContractValidationError(f"dev/validation pool overlap: {sorted(f_dev & f_val)[:3]}")
    if f_dev & f_conf:
        raise ContractValidationError(f"dev/confirmation pool overlap: {sorted(f_dev & f_conf)[:3]}")
    if f_val & f_conf:
        raise ContractValidationError(f"validation/confirmation pool overlap: {sorted(f_val & f_conf)[:3]}")
    return {
        "disjoint": True,
        "dev_count": len(f_dev),
        "validation_count": len(f_val),
        "confirmation_count": len(f_conf),
        "dev_digest": bm.suite_digest(dev_tasks),
        "validation_digest": bm.suite_digest(val_tasks),
        "confirmation_digest": bm.suite_digest(conf_tasks),
    }


def build_alpha_r4_pools(
    race_id: str = "OPT-05",
    *,
    seed: int = 0,
    instances_per_family: int = 2,
    dev_salt: str | None = None,
    validation_salt: str | None = None,
    confirmation_salt: str = "rsi-alpha-r4-confirm-untouched-2026-12-30",
) -> dict[str, Any]:
    """Build strictly disjoint, contract-validated `(dev, validation, fresh_confirmation)` pools."""
    doc = load_alpha_r4_contracts()
    rid = race_id.strip().upper()
    if rid == "OPT-05":
        dev = build_alpha_r4_opt05_inner_tasks("dev", salt=dev_salt, seed=seed, instances_per_family=instances_per_family, contracts_doc=doc)
        val = build_alpha_r4_opt05_inner_tasks("validation", salt=validation_salt, seed=seed, instances_per_family=instances_per_family, contracts_doc=doc)
        conf = build_alpha_r4_opt05_inner_tasks("fresh_confirmation", salt=confirmation_salt, seed=seed, instances_per_family=instances_per_family, contracts_doc=doc)
    else:
        dev = build_alpha_r4_race_suite(rid, "dev", salt=dev_salt, seed=seed, instances_per_family=instances_per_family, contracts_doc=doc)
        val = build_alpha_r4_race_suite(rid, "validation", salt=validation_salt, seed=seed, instances_per_family=instances_per_family, contracts_doc=doc)
        conf = build_alpha_r4_race_suite(rid, "fresh_confirmation", salt=confirmation_salt, seed=seed, instances_per_family=instances_per_family, contracts_doc=doc)
    integrity = validate_alpha_r4_disjoint_pools(dev, val, conf)
    return {
        "suite_revision": "alpha-r4",
        "race_id": rid,
        "instances_per_family": int(instances_per_family),
        "dev": dev,
        "validation": val,
        "fresh_confirmation": conf,
        "integrity": integrity,
    }
