# SPDX-License-Identifier: Apache-2.0
"""Generalised algorithmic search spaces and CuBeans EvolutionSpace adapters.

Pure-stdlib compatible (no numpy/torch/sklearn/cubeans required at import time).
Supports 9 representation families:
- discrete_genome
- integer_vector
- permutation (incl. competitive N03 64x64 and 256x256 with reordering cost)
- comparator_network (incl. O02 N=16, k=3 exact 0-1 principle verification)
- arithmetic_dag (M03 ternary add/sub DAGs)
- expression_tree (typed arithmetic expression trees with algebraic rewrites)
- tiling_plan (data-movement / tiling plans with resource limits)
- precision_approx (permitted precision / approximation choices with hard error cap)
- continuous_params (bounded continuous parameters compatible with PT-EMC CMA-ME)

Non-negotiable invariants:
- Exact work-to-fitness mapping is baseline_work / candidate_work with explicit
  zero-cost, negative, and non-finite guards.
- Invalid or infeasible candidates are NEVER rewarded (fitness == 0.0).
- Self-reported scores are never accepted into SpaceEvaluation.
- Declarative submission serialization emits bounded data only (no code/hooks).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
import random
from typing import Any, Callable, Literal, Sequence

from checkers.bean.adapter import (
    AdapterRejectionError,
    canonical_json_bytes,
    lower_plan,
    sha256_hex,
)

from .engines import EvaluationResult, SearchMode, SearchTask

SpaceKind = Literal[
    "discrete_genome",
    "integer_vector",
    "permutation",
    "comparator_network",
    "arithmetic_dag",
    "expression_tree",
    "tiling_plan",
    "precision_approx",
    "continuous_params",
]


def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _is_finite_real(val: Any) -> bool:
    return not isinstance(val, bool) and isinstance(val, (int, float)) and math.isfinite(float(val))


def work_to_fitness(
    baseline_work: int | float,
    candidate_work: int | float | None,
    *,
    valid: bool = True,
    feasible: bool = True,
) -> float:
    """Map exact work cost to maximization fitness (`baseline_work / candidate_work`).

    Guards against zero, negative, and non-finite work costs.
    Never rewards invalid or infeasible candidates (always returns ``0.0``).
    """
    if not _is_finite_real(baseline_work) or float(baseline_work) <= 0.0:
        raise ValueError(f"baseline_work must be finite and > 0, got {baseline_work!r}")
    if not valid or not feasible:
        return 0.0
    if candidate_work is None:
        return 0.0
    if not _is_finite_real(candidate_work) or float(candidate_work) <= 0.0:
        raise ValueError(
            f"candidate_work for a valid feasible candidate must be finite and > 0, "
            f"got {candidate_work!r}"
        )
    return float(baseline_work) / float(candidate_work)


@dataclass(frozen=True)
class SpaceEvaluation:
    """Independent evaluation output for an ``AlgorithmicSearchSpace`` candidate."""

    valid: bool
    work_cost: int | float | None
    baseline_cost: int | float
    error: float
    cosine: float
    feasible: bool
    trainable: bool
    mechanism: str
    descriptor: tuple[int, ...] | None
    canonical_key: str
    reason: str
    changes_work_metric: bool
    payload: Any = None

    def __post_init__(self) -> None:
        if type(self.valid) is not bool:
            raise ValueError(f"valid must be bool, got {type(self.valid).__name__}")
        if type(self.feasible) is not bool:
            raise ValueError(f"feasible must be bool, got {type(self.feasible).__name__}")
        if type(self.trainable) is not bool:
            raise ValueError(f"trainable must be bool, got {type(self.trainable).__name__}")
        if type(self.changes_work_metric) is not bool:
            raise ValueError("changes_work_metric must be bool")
        if not _is_finite_real(self.baseline_cost) or float(self.baseline_cost) <= 0.0:
            raise ValueError(f"baseline_cost must be finite and > 0, got {self.baseline_cost!r}")
        if self.work_cost is not None:
            if not _is_finite_real(self.work_cost) or float(self.work_cost) < 0.0:
                raise ValueError(f"work_cost must be finite and >= 0, got {self.work_cost!r}")
        if not _is_finite_real(self.error) or float(self.error) < 0.0:
            raise ValueError(f"error must be finite and >= 0, got {self.error!r}")
        if not _is_finite_real(self.cosine):
            raise ValueError(f"cosine must be finite, got {self.cosine!r}")

    @property
    def fitness(self) -> float:
        if not self.valid or not self.feasible or self.work_cost is None:
            return 0.0
        if float(self.work_cost) <= 0.0:
            return 0.0
        return work_to_fitness(
            self.baseline_cost,
            self.work_cost,
            valid=self.valid,
            feasible=self.feasible,
        )

    def to_candidate_outcome(self, outcome_cls: Any | None = None) -> Any:
        """Convert to upstream CuBeans ``CandidateOutcome`` (or dict if absent)."""
        failed = (not self.valid) or (self.work_cost is None) or (float(self.work_cost) <= 0.0)
        fit = 0.0 if (failed or not self.feasible) else self.fitness
        err = 99.0 if failed else float(self.error)
        kwargs = {
            "fingerprint": self.canonical_key,
            "fitness": fit,
            "error": err,
            "cosine": 0.0 if failed else max(-1.0, min(1.0, float(self.cosine))),
            "feasible": bool(self.feasible and not failed),
            "trainable": bool(self.trainable and self.feasible and not failed),
            "mechanism": self.mechanism,
            "failed": failed,
            "fidelity": "full",
            "payload": self.payload,
        }
        if outcome_cls is not None:
            return outcome_cls(**kwargs)
        return kwargs

    def to_evaluation_result(self) -> EvaluationResult:
        cost = self.work_cost if (self.valid and self.feasible) else None
        return EvaluationResult(
            valid=(self.valid and self.feasible and cost is not None),
            cost=cost,
            descriptor=self.descriptor if (self.valid and self.feasible) else None,
            reason=self.reason,
            changes_work_metric=self.changes_work_metric,
            canonical_key=self.canonical_key,
        )


@dataclass
class AlgorithmicSearchSpace:
    """Generalised search space bridging Race to Zero evaluators and CuBeans ``EvolutionSpace``."""

    space_id: str
    kind: SpaceKind
    spec_version: int
    metric_name: str
    search_mode: SearchMode
    changes_work_metric_allowed: bool
    baseline_candidate: Any
    baseline_cost: float
    seeds: Sequence[Any]
    fingerprint_fn: Callable[[Any], str]
    mutate_fn: Callable[[Any, random.Random], Any]
    evaluate_fn: Callable[[Any], SpaceEvaluation]
    features_fn: Callable[[Any], list[float]]
    descriptor_fn: Callable[[Any, SpaceEvaluation | None], tuple[int, ...]]
    mechanism_fn: Callable[[Any], str]
    serialize_fn: Callable[[Any], Any]
    crossover_fn: Callable[[Any, Any, random.Random], Any] | None = None
    schedule_mutate_fn: Callable[[Any, random.Random], Any] | None = None
    sampler_fn: Callable[[random.Random], Any] | None = None
    continuous_get_fn: Callable[[Any], list[float]] | None = None
    continuous_set_fn: Callable[[Any, Sequence[float]], Any] | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.seeds:
            raise ValueError("AlgorithmicSearchSpace requires at least one seed")
        if not _is_finite_real(self.baseline_cost) or float(self.baseline_cost) <= 0.0:
            raise ValueError(f"baseline_cost must be finite and > 0, got {self.baseline_cost!r}")
        if self.search_mode == "schedule" and self.changes_work_metric_allowed:
            raise ValueError("Schedule search space cannot set changes_work_metric_allowed=True")

    def fingerprint(self, candidate: Any) -> str:
        return self.fingerprint_fn(candidate)

    def features(self, candidate: Any) -> list[float]:
        vec = [float(v) for v in self.features_fn(candidate)]
        if not vec or not all(math.isfinite(v) for v in vec):
            raise ValueError(f"Non-finite feature vector for space {self.space_id}")
        return vec

    def evaluate(self, candidate: Any) -> SpaceEvaluation:
        ev = self.evaluate_fn(candidate)
        if self.search_mode == "schedule" and ev.changes_work_metric:
            raise ValueError("Schedule space evaluator violated changes_work_metric=False")
        return ev

    def serialize_submission(self, candidate: Any, *, parent_id: str | None = None) -> dict[str, Any]:
        """Emit a bounded declarative JSON-compatible submission dict (no code/hooks)."""
        plan = self.serialize_fn(candidate)
        payload: dict[str, Any] = {
            "schema_version": "rtz-declarative-candidate-v1",
            "space_id": self.space_id,
            "space_kind": self.kind,
            "spec_version": self.spec_version,
            "search_mode": self.search_mode,
            "metric_name": self.metric_name,
            "parent_id": parent_id,
            "canonical_fingerprint": self.fingerprint(candidate),
            "plan": plan,
        }
        # Validate pure JSON-serializability and absence of NaN/Infinity.
        canonical_json_bytes(payload)
        return payload

    def to_cubeans_space(self, evolution_space_cls: Any | None = None) -> Any:
        """Convert to upstream CuBeans ``EvolutionSpace``."""
        if evolution_space_cls is None:
            from cubeans.evolve.optimizers import EvolutionSpace as evolution_space_cls
        return evolution_space_cls(
            seeds=list(self.seeds),
            fingerprint_fn=self.fingerprint_fn,
            mutate_fn=self.mutate_fn,
            crossover_fn=self.crossover_fn,
            schedule_mutate_fn=self.schedule_mutate_fn,
            mechanism_fn=self.mechanism_fn,
            features_fn=self.features_fn,
            continuous_get_fn=self.continuous_get_fn,
            continuous_set_fn=self.continuous_set_fn,
        )

    def to_search_task(self) -> SearchTask:
        """Convert to ``search.engines.SearchTask`` for local baseline engines."""

        def _sampler(rng: random.Random) -> Any:
            if self.sampler_fn is not None:
                return self.sampler_fn(rng)
            base = rng.choice(list(self.seeds))
            return self.mutate_fn(base, rng)

        return SearchTask(
            task_id=self.space_id,
            spec_version=self.spec_version,
            search_mode=self.search_mode,
            changes_work_metric_allowed=self.changes_work_metric_allowed,
            metric_name=self.metric_name,
            baseline_plan=self.baseline_candidate,
            evaluator=lambda p: self.evaluate(p).to_evaluation_result(),
            sampler=_sampler,
            mutator=self.mutate_fn,
            canonicalizer=self.fingerprint_fn,
        )


def _canon_hash(obj: Any) -> str:
    try:
        return sha256_hex(canonical_json_bytes(obj))
    except (TypeError, ValueError):
        return sha256_hex(repr(obj).encode("utf-8", errors="replace"))


# ============================================================================
# 1. Discrete Genome Space
# ============================================================================

def make_discrete_genome_space(
    space_id: str,
    domains: Sequence[Sequence[Any]],
    cost_fn: Callable[[list[Any]], tuple[bool, float, float, str]],
    *,
    baseline: Sequence[Any] | None = None,
    mechanism_fn: Callable[[list[Any]], str] | None = None,
    metric_name: str = "discrete_cost",
    search_mode: SearchMode = "algorithm",
    spec_version: int = 1,
    seed_count: int = 4,
    rng_seed: int = 0,
) -> AlgorithmicSearchSpace:
    """Discrete categorical/token genome space over finite per-locus domains."""
    dom_list = [list(d) for d in domains]
    if not dom_list or any(not d for d in dom_list):
        raise ValueError("domains must be non-empty sequences of non-empty choices")
    base = list(baseline) if baseline is not None else [d[0] for d in dom_list]
    if len(base) != len(dom_list):
        raise ValueError("baseline length must match domains length")
    ok_b, base_cost, _, msg_b = cost_fn(base)
    if not ok_b or base_cost <= 0:
        raise ValueError(f"Invalid discrete baseline: {msg_b} (cost={base_cost})")

    rng = random.Random(rng_seed)
    seeds: list[list[Any]] = [list(base)]
    for _ in range(max(0, seed_count - 1)):
        seeds.append([rng.choice(d) for d in dom_list])

    def _valid_cand(c: Any) -> bool:
        return isinstance(c, list) and len(c) == len(dom_list) and all(c[i] in dom_list[i] for i in range(len(dom_list)))

    def _features(c: Any) -> list[float]:
        out: list[float] = []
        for i, d in enumerate(dom_list):
            idx = d.index(c[i]) if _valid_cand(c) else 0
            out.append(idx / max(1.0, float(len(d) - 1)))
        return out

    def _mutate(c: Any, r: random.Random) -> list[Any]:
        cur = list(c) if _valid_cand(c) else list(base)
        k = 1 if r.random() < 0.7 else min(2, len(cur))
        for i in r.sample(range(len(cur)), k):
            choices = [v for v in dom_list[i] if v != cur[i]]
            if choices:
                cur[i] = r.choice(choices)
        return cur

    def _xover(a: Any, b: Any, r: random.Random) -> list[Any]:
        aa = a if _valid_cand(a) else base
        bb = b if _valid_cand(b) else base
        return [aa[i] if r.random() < 0.5 else bb[i] for i in range(len(dom_list))]

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        if not _valid_cand(c):
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "out_of_domain", False)
        ok, cost, err, reason = cost_fn(c)
        if not ok or not _is_finite_real(cost) or float(cost) <= 0.0:
            return SpaceEvaluation(False, None, base_cost, max(0.0, float(err) if _is_finite_real(err) else 99.0), 0.0, False, False, "invalid", None, fp, reason, False)
        mech = mechanism_fn(c) if mechanism_fn else f"g0_{dom_list[0].index(c[0])}"
        desc = (dom_list[0].index(c[0]), dom_list[-1].index(c[-1]))
        return SpaceEvaluation(
            True, float(cost), float(base_cost), max(0.0, float(err)), 1.0,
            True, False, mech, desc, fp, reason, search_mode == "algorithm",
        )

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="discrete_genome",
        spec_version=spec_version,
        metric_name=metric_name,
        search_mode=search_mode,
        changes_work_metric_allowed=(search_mode == "algorithm"),
        baseline_candidate=base,
        baseline_cost=float(base_cost),
        seeds=seeds,
        fingerprint_fn=_canon_hash,
        mutate_fn=_mutate,
        crossover_fn=_xover,
        mechanism_fn=mechanism_fn or (lambda c: f"g0_{dom_list[0].index(c[0])}" if _valid_cand(c) else "invalid"),
        features_fn=_features,
        descriptor_fn=lambda c, _e: (dom_list[0].index(c[0]), dom_list[-1].index(c[-1])) if _valid_cand(c) else (0, 0),
        serialize_fn=lambda c: {"genome": list(c)},
        evaluate_fn=_eval,
        sampler_fn=lambda r: [r.choice(d) for d in dom_list],
    )


# ============================================================================
# 2. Integer Vector Space
# ============================================================================

def make_integer_vector_space(
    space_id: str,
    bounds: Sequence[tuple[int, int]],
    cost_fn: Callable[[list[int]], tuple[bool, float, float, str]],
    *,
    baseline: Sequence[int] | None = None,
    metric_name: str = "integer_vector_cost",
    search_mode: SearchMode = "algorithm",
    spec_version: int = 1,
    seed_count: int = 4,
    rng_seed: int = 0,
) -> AlgorithmicSearchSpace:
    """Bounded integer vector space ``[lo_i, hi_i]``."""
    b_list = [(int(lo), int(hi)) for lo, hi in bounds]
    if not b_list or any(lo > hi for lo, hi in b_list):
        raise ValueError("Invalid integer vector bounds")
    base = [int(v) for v in baseline] if baseline is not None else [lo for lo, _ in b_list]
    if len(base) != len(b_list):
        raise ValueError("baseline length must match bounds length")
    ok_b, base_cost, _, msg_b = cost_fn(base)
    if not ok_b or base_cost <= 0:
        raise ValueError(f"Invalid integer baseline: {msg_b}")

    rng = random.Random(rng_seed)
    seeds: list[list[int]] = [list(base)]
    for _ in range(max(0, seed_count - 1)):
        seeds.append([rng.randint(lo, hi) for lo, hi in b_list])

    def _valid(c: Any) -> bool:
        return (
            isinstance(c, list)
            and len(c) == len(b_list)
            and all(_is_strict_int(c[i]) and b_list[i][0] <= c[i] <= b_list[i][1] for i in range(len(b_list)))
        )

    def _features(c: Any) -> list[float]:
        if not _valid(c):
            return [0.0] * len(b_list)
        return [
            (c[i] - lo) / max(1.0, float(hi - lo))
            for i, (lo, hi) in enumerate(b_list)
        ]

    def _mutate(c: Any, r: random.Random) -> list[int]:
        cur = list(c) if _valid(c) else list(base)
        k = 1 if r.random() < 0.65 else min(3, len(cur))
        for i in r.sample(range(len(cur)), k):
            lo, hi = b_list[i]
            if lo < hi:
                step = max(1, (hi - lo) // 4)
                cur[i] = max(lo, min(hi, cur[i] + r.randint(-step, step)))
        return cur

    def _xover(a: Any, b: Any, r: random.Random) -> list[int]:
        aa = a if _valid(a) else base
        bb = b if _valid(b) else base
        return [aa[i] if r.random() < 0.5 else bb[i] for i in range(len(b_list))]

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        if not _valid(c):
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "invalid_int_vec", False)
        ok, cost, err, reason = cost_fn(c)
        if not ok or not _is_finite_real(cost) or float(cost) <= 0.0:
            return SpaceEvaluation(False, None, base_cost, max(0.0, float(err) if _is_finite_real(err) else 99.0), 0.0, False, False, "invalid", None, fp, reason, False)
        norm_s = sum(_features(c)) / max(1, len(b_list))
        desc = (min(7, int(norm_s * 8)), int(c[0] - b_list[0][0]) % 8)
        return SpaceEvaluation(
            True, float(cost), float(base_cost), max(0.0, float(err)), 1.0,
            True, False, f"sum_q{min(3, int(norm_s * 4))}", desc, fp, reason, search_mode == "algorithm",
        )

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="integer_vector",
        spec_version=spec_version,
        metric_name=metric_name,
        search_mode=search_mode,
        changes_work_metric_allowed=(search_mode == "algorithm"),
        baseline_candidate=base,
        baseline_cost=float(base_cost),
        seeds=seeds,
        fingerprint_fn=_canon_hash,
        mutate_fn=_mutate,
        crossover_fn=_xover,
        mechanism_fn=lambda c: f"sum_q{min(3, int((sum(_features(c)) / max(1, len(b_list))) * 4))}",
        features_fn=_features,
        descriptor_fn=lambda c, _e: (min(7, int((sum(_features(c)) / max(1, len(b_list))) * 8)), 0),
        serialize_fn=lambda c: {"values": list(c)},
        evaluate_fn=_eval,
        sampler_fn=lambda r: [r.randint(lo, hi) for lo, hi in b_list],
    )


# ============================================================================
# 3. Permutation Space (incl. Competitive N03 64x64 and 256x256)
# ============================================================================

def make_n03_competitive_matrix(
    size: int,
    *,
    block_size: int = 8,
    n_clusters: int | None = None,
    seed: int = 20261228,
) -> dict[str, Any]:
    """Generate a deterministic seeded clustered sparse block-row matrix for dev testing.

    Explicitly marked as a self-contained private dev fixture (NOT an official
    frozen competitive race matrix) with genuine community block locality scattered
    across row indices so row reordering achieves substantial verified LRU savings
    even after charging permutation/restoration reordering cost.
    """
    if size not in (64, 256) and (size < 8 or size % block_size != 0):
        raise ValueError(f"Unsupported matrix size={size}, block_size={block_size}")
    n_blocks = size // block_size
    clusters = n_clusters if n_clusters is not None else max(2, n_blocks // 2)
    cache_cap = 4 if size <= 64 else 8
    blocks_per_cluster = max(2, min(cache_cap - 1, max(2, n_blocks // max(1, clusters))))
    rng = random.Random(seed + size)

    # Assign each row to a latent locality community, then scatter row positions
    # deterministically so the identity order suffers frequent LRU thrashing.
    cluster_rows = [i % clusters for i in range(size)]
    rng.shuffle(cluster_rows)

    rows: list[list[int]] = []
    for r in range(size):
        cid = cluster_rows[r]
        start_b = (cid * blocks_per_cluster) % n_blocks
        local_blocks = [(start_b + offset) % n_blocks for offset in range(blocks_per_cluster)]
        # Add 1 deterministic cross-community bridge block on ~25% of rows.
        if rng.random() < 0.25:
            bridge = rng.randrange(n_blocks)
            if bridge not in local_blocks:
                local_blocks.append(bridge)
        rows.append(sorted(local_blocks))

    return {
        "fixture_id": f"N03-dev-{size}",
        "classification": "private_development_fixture_non_competitive",
        "rows": size,
        "cols": size,
        "block_size": block_size,
        "num_col_blocks": n_blocks,
        "cache_cap": cache_cap,
        "n_clusters": clusters,
        "reordering_cost_rule": "ceil(moved_rows / block_size) + (1 if moved_rows > 0 else 0)",
        "block_columns_by_row": rows,
        "cluster_ids": cluster_rows,
        "seed": seed + size,
    }


def evaluate_n03_with_reordering(
    perm: Sequence[int],
    rows: Sequence[Sequence[int]],
    *,
    cache_cap: int,
    block_size: int = 8,
    include_reordering_cost: bool = True,
) -> dict[str, int]:
    """Validate bijection and compute exact LRU block misses + reordering/restore cost."""
    n = len(rows)
    if cache_cap < 1:
        raise ValueError(f"cache_cap must be >= 1, got {cache_cap}")
    if len(perm) != n:
        raise ValueError(f"Expected permutation of length {n}, got {len(perm)}")
    seen = [False] * n
    for v in perm:
        if not _is_strict_int(v) or not (0 <= v < n):
            raise ValueError(f"Invalid permutation entry {v!r} for n={n}")
        if seen[v]:
            raise ValueError(f"Duplicate row index {v} in permutation")
        seen[v] = True

    # Exact fully associative LRU cache preserving intra-row order.
    cache: list[int] = []
    misses = 0
    for row_idx in perm:
        for block in rows[row_idx]:
            if block in cache:
                cache.remove(block)
                cache.append(block)
            else:
                misses += 1
                if len(cache) >= cache_cap:
                    cache.pop(0)
                cache.append(block)

    moved_rows = sum(1 for i, r in enumerate(perm) if r != i)
    reorder_cost = (
        ((moved_rows + block_size - 1) // block_size) + (1 if moved_rows > 0 else 0)
        if include_reordering_cost
        else 0
    )
    return {
        "lru_misses": misses,
        "moved_rows": moved_rows,
        "reordering_cost": reorder_cost,
        "total_cost": misses + reorder_cost,
    }


def _perm_crossover_ox(a: list[int], b: list[int], r: random.Random) -> list[int]:
    """Order crossover (OX1) preserving exact bijection."""
    n = len(a)
    i, j = sorted(r.sample(range(n), 2))
    child: list[int] = [-1] * n
    child[i:j] = a[i:j]
    used = set(child[i:j])
    fill = [x for x in b if x not in used]
    it = iter(fill)
    for k in range(n):
        if child[k] == -1:
            child[k] = next(it)
    return child


def _perm_features(perm: Sequence[int], rows: Sequence[Sequence[int]], num_blocks: int) -> list[float]:
    """Compact structural features for ExtraTrees surrogate (cluster locality + displacement)."""
    n = len(perm)
    row_sets = [set(r) for r in rows]
    adj_overlap = 0.0
    adj_jaccard = 0.0
    run_len_sum = 0.0
    cur_run = 1
    max_run = 1
    displaced = 0
    inv_pos = [0] * n
    for idx, r_id in enumerate(perm):
        if r_id != idx:
            displaced += 1
        inv_pos[r_id] = idx
        if idx > 0:
            prev_s = row_sets[perm[idx - 1]]
            cur_s = row_sets[r_id]
            inter = len(prev_s & cur_s)
            union = max(1, len(prev_s | cur_s))
            adj_overlap += inter
            adj_jaccard += inter / union
            if inter == len(prev_s) == len(cur_s):
                cur_run += 1
                max_run = max(max_run, cur_run)
            else:
                run_len_sum += cur_run
                cur_run = 1
    run_len_sum += cur_run

    # Windowed block churn over 4 chunks + block-signature transition histogram (8 bins).
    chunk_bins = [0.0] * 4
    c_size = max(1, n // 4)
    for idx in range(1, n):
        ci = min(3, idx // c_size)
        if row_sets[perm[idx]] != row_sets[perm[idx - 1]]:
            chunk_bins[ci] += 1.0 / c_size

    first_blk_hist = [0.0] * 8
    step = max(1, n // 8)
    for b_i in range(8):
        pos = min(n - 1, b_i * step)
        row = rows[perm[pos]]
        first_blk_hist[b_i] = (row[0] / max(1.0, float(num_blocks - 1))) if row else 0.0

    # Estimated block-miss transitions for lag 1, 2, 3 (informs LRU reuse directly).
    lag_hits = []
    for lag in (1, 2, 3):
        hits = 0
        total = 0
        for idx in range(lag, n):
            hits += len(row_sets[perm[idx]] & row_sets[perm[idx - lag]])
            total += max(1, len(row_sets[perm[idx]]))
        lag_hits.append(hits / max(1.0, float(total)))

    return [
        adj_overlap / max(1.0, float(n - 1)),
        adj_jaccard / max(1.0, float(n - 1)),
        max_run / float(n),
        (run_len_sum / max(1.0, float(sum(chunk_bins) * c_size + 1.0))),
        displaced / float(n),
        *lag_hits,
        *chunk_bins,
        *first_blk_hist,
    ]


def make_permutation_space(
    space_id: str,
    rows: Sequence[Sequence[int]],
    *,
    cache_cap: int = 4,
    block_size: int = 8,
    include_reordering_cost: bool = True,
    metric_name: str = "lru_block_transfers_incl_reordering",
    spec_version: int = 2,
    rng_seed: int = 0,
    metadata: dict[str, Any] | None = None,
) -> AlgorithmicSearchSpace:
    """Create a permutation search space for sparse-row LRU locality with reordering cost."""
    row_tuples = tuple(tuple(int(b) for b in row) for row in rows)
    n = len(row_tuples)
    num_blocks = max((max(r) + 1 for r in row_tuples if r), default=1)
    baseline = list(range(n))
    base_res = evaluate_n03_with_reordering(
        baseline, row_tuples, cache_cap=cache_cap, block_size=block_size, include_reordering_cost=include_reordering_cost
    )
    base_cost = float(base_res["total_cost"])

    # Seed with identity + deterministic row-signature sort + random shuffles.
    sig_sorted = sorted(range(n), key=lambda i: (row_tuples[i], i))
    rng = random.Random(rng_seed)
    r_shuf1 = list(range(n))
    rng.shuffle(r_shuf1)
    seeds = [baseline, sig_sorted, r_shuf1]

    def _mutate(c: Any, r: random.Random) -> list[int]:
        if not isinstance(c, list) or len(c) != n:
            out = list(range(n))
            r.shuffle(out)
            return out
        out = list(c)
        op = r.random()
        if op < 0.45:
            # Swap two rows.
            i, j = r.sample(range(n), 2)
            out[i], out[j] = out[j], out[i]
        elif op < 0.75:
            # Relocate a single row or small contiguous block (preserves clusters!).
            blk_len = r.randint(1, max(1, min(6, n // 4)))
            start = r.randrange(n - blk_len + 1)
            segment = out[start : start + blk_len]
            rem = out[:start] + out[start + blk_len :]
            dest = r.randrange(len(rem) + 1)
            out = rem[:dest] + segment + rem[dest:]
        else:
            # Reverse a sub-segment (2-opt move).
            i, j = sorted(r.sample(range(n), 2))
            out[i : j + 1] = reversed(out[i : j + 1])
        return out

    def _schedule_polish(c: Any, r: random.Random) -> list[int]:
        # Local adjacent/near swap polish.
        out = list(c) if isinstance(c, list) and len(c) == n else list(range(n))
        i = r.randrange(n)
        span = max(1, min(8, n // 4))
        j = max(0, min(n - 1, i + r.choice([-1, 1]) * r.randint(1, span)))
        if i != j:
            out[i], out[j] = out[j], out[i]
        return out

    def _mechanism(c: Any) -> str:
        if not isinstance(c, list) or len(c) != n:
            return "invalid"
        moved = sum(1 for idx, val in enumerate(c) if val != idx)
        # Bucket by fraction of rows moved (preserves low-reorder vs full-reorder niches!).
        q = min(4, int((moved / float(n)) * 5))
        return f"reorder_q{q}"

    def _descriptor(c: Any, ev: SpaceEvaluation | None) -> tuple[int, ...]:
        if not isinstance(c, list) or len(c) != n:
            return (0, 0)
        moved_b = min(4, int((sum(1 for idx, val in enumerate(c) if val != idx) / float(n)) * 5))
        head_b = min(7, int((c[0] / float(n)) * 8))
        return (moved_b, head_b)

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        if not isinstance(c, list):
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "not_a_list", False)
        try:
            res = evaluate_n03_with_reordering(
                c, row_tuples, cache_cap=cache_cap, block_size=block_size, include_reordering_cost=include_reordering_cost
            )
        except ValueError as exc:
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, str(exc), False)
        mech = _mechanism(c)
        desc = _descriptor(c, None)
        return SpaceEvaluation(
            valid=True,
            work_cost=res["total_cost"],
            baseline_cost=base_cost,
            error=0.0,
            cosine=1.0,
            feasible=True,
            trainable=False,
            mechanism=mech,
            descriptor=desc,
            canonical_key=fp,
            reason="ok",
            changes_work_metric=True,
            payload=res,
        )

    def _sampler(r: random.Random) -> list[int]:
        out = list(range(n))
        r.shuffle(out)
        return out

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="permutation",
        spec_version=spec_version,
        metric_name=metric_name,
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=baseline,
        baseline_cost=base_cost,
        seeds=seeds,
        fingerprint_fn=_canon_hash,
        mutate_fn=_mutate,
        crossover_fn=_perm_crossover_ox,
        schedule_mutate_fn=_schedule_polish,
        mechanism_fn=_mechanism,
        features_fn=lambda c: _perm_features(c, row_tuples, num_blocks) if isinstance(c, list) and len(c) == n else [0.0] * 19,
        descriptor_fn=_descriptor,
        serialize_fn=lambda c: {"row_order": list(c)},
        evaluate_fn=_eval,
        sampler_fn=_sampler,
        metadata=dict(metadata or {}),
    )


def make_n03_competitive_space(
    size: int = 64,
    *,
    block_size: int = 8,
    seed: int = 20261228,
) -> tuple[AlgorithmicSearchSpace, dict[str, Any]]:
    """Build competitive dev N03 search space (64x64 or 256x256) with reordering cost."""
    fixture = make_n03_competitive_matrix(size, block_size=block_size, seed=seed)
    space = make_permutation_space(
        fixture["fixture_id"],
        fixture["block_columns_by_row"],
        cache_cap=fixture["cache_cap"],
        block_size=fixture["block_size"],
        include_reordering_cost=True,
        spec_version=2,
        rng_seed=seed,
        metadata={
            "classification": fixture["classification"],
            "rows": fixture["rows"],
            "cols": fixture["cols"],
            "cache_cap": fixture["cache_cap"],
            "block_size": fixture["block_size"],
            "reordering_cost_rule": fixture["reordering_cost_rule"],
        },
    )
    return space, fixture


# ============================================================================
# 4. Comparator Network Space (O02 N=16, k=3 exact 0-1 principle)
# ============================================================================

def batcher_odd_even_mergesort_wires(n: int) -> list[tuple[int, int]]:
    """Construct exact Batcher odd-even mergesort comparator network (ascending wires).

    For descending top-k, wire ``(i, j)`` with ``i < j`` puts ``max(a[i], a[j])`` at ``i``
    and ``min(a[i], a[j])`` at ``j``; Batcher's network yields fully sorted descending output.
    """
    if n < 2 or (n & (n - 1)) != 0:
        raise ValueError("n must be a power of 2 >= 2")
    wires: list[tuple[int, int]] = []
    p = 1
    while p < n:
        k = p
        while k >= 1:
            j_start = k % p
            while j_start <= n - 1 - k:
                for i in range(k):
                    if ((i + j_start) // (p * 2)) == ((i + j_start + k) // (p * 2)):
                        wires.append((i + j_start, i + j_start + k))
                j_start += 2 * k
            k //= 2
        p *= 2
    return wires


def _pack_01_words_cpu(n: int) -> tuple[list[int], list[int]]:
    """Build exact packed 32-bit words covering all ``2^n`` binary inputs (for ``n <= 16``)."""
    if n > 16 or n < 2:
        raise ValueError(f"Exact 0-1 packed CPU check expects 2 <= n <= 16, got {n}")
    total = 1 << n
    n_words = total // 32 if total >= 32 else 1
    # Each wire_word[i] has bit b set iff input (w*32 + b) has bit i set.
    wire_words = [0] * n
    # For vectorised Python ints we use one big Python int of `total` bits per wire!
    all_vals = list(range(total))
    full_wires: list[int] = []
    for pos in range(n):
        acc = 0
        # Build bitmask where bit x is 1 iff (x >> pos) & 1 == 1.
        for x in all_vals:
            if (x >> pos) & 1:
                acc |= 1 << x
        full_wires.append(acc)
    pop_words: list[int] = []
    for r in range(n + 1):
        acc = 0
        for x in all_vals:
            if x.bit_count() > r:
                acc |= 1 << x
        pop_words.append(acc)
    return full_wires, pop_words


_O02_CPU_CACHE: dict[int, tuple[list[int], list[int]]] = {}


def _get_o02_cpu_tables(n: int) -> tuple[list[int], list[int]]:
    if n not in _O02_CPU_CACHE:
        _O02_CPU_CACHE[n] = _pack_01_words_cpu(n)
    return _O02_CPU_CACHE[n]


def evaluate_o02_network_cpu(
    wires: Sequence[Sequence[int]],
    *,
    n: int = 16,
    k: int = 3,
    max_wires: int = 128,
) -> dict[str, Any]:
    """Exact verification of descending top-k comparator network via Knuth's 0-1 principle.

    Every wire ``(i, j)`` satisfies ``0 <= i < j < n`` and performs stable descending
    compare-exchange on ``(value, -orig_idx)`` pairs:
        ``a[i], a[j] = max(a[i], a[j]), min(a[i], a[j])``.
    Because ``(value, -orig_idx)`` induces a strict total order on every input,
    correctness on all ``2^n`` 0-1 vectors is necessary and sufficient for exact
    descending top-k with lower-original-index tie-breaking on ALL inputs.
    """
    if not isinstance(wires, (list, tuple)):
        raise ValueError("wires must be a list of [i, j] pairs")
    if len(wires) == 0:
        raise ValueError("Comparator network cannot be empty")
    if len(wires) > max_wires:
        raise ValueError(f"Comparator count {len(wires)} exceeds max_wires={max_wires}")
    norm_wires: list[tuple[int, int]] = []
    for idx, w in enumerate(wires):
        if not isinstance(w, (list, tuple)) or len(w) != 2:
            raise ValueError(f"Wire {idx} must be a pair (i, j)")
        i, j = w[0], w[1]
        if not (_is_strict_int(i) and _is_strict_int(j)):
            raise ValueError(f"Wire {idx} endpoints must be strict ints")
        if not (0 <= i < j < n):
            raise ValueError(f"Wire {idx} ({i}, {j}) violates 0 <= i < j < {n}")
        norm_wires.append((i, j))

    init_wires, pop_gt = _get_o02_cpu_tables(n)
    state = list(init_wires)
    for i, j in norm_wires:
        ai, aj = state[i], state[j]
        state[i] = ai | aj  # max on {0, 1}
        state[j] = ai & aj  # min on {0, 1}

    bad_patterns = 0
    for pos in range(k):
        bad_patterns |= state[pos] ^ pop_gt[pos]
    failing_count = bad_patterns.bit_count()
    valid = failing_count == 0
    total_patterns = 1 << n
    # Compute circuit depth greedily.
    wire_depth = [0] * n
    for i, j in norm_wires:
        d = max(wire_depth[i], wire_depth[j]) + 1
        wire_depth[i] = d
        wire_depth[j] = d
    return {
        "valid_top_k": valid,
        "wire_count": len(norm_wires),
        "depth": max(wire_depth) if wire_depth else 0,
        "failing_01_patterns": failing_count,
        "total_01_patterns": total_patterns,
        "failure_rate": failing_count / float(total_patterns),
    }


def apply_stable_topk_reference(values: Sequence[int], k: int, wires: Sequence[Sequence[int]]) -> list[tuple[int, int]]:
    """Run comparator network on concrete duplicate-key ``(val, -orig_idx)`` pairs."""
    arr = [(v, -idx) for idx, v in enumerate(values)]
    for i, j in wires:
        if arr[j] > arr[i]:
            arr[i], arr[j] = arr[j], arr[i]
    return [(v, -neg_i) for v, neg_i in arr[:k]]


def _o02_features(wires: Sequence[Sequence[int]], n: int = 16, k: int = 3) -> list[float]:
    if not wires:
        return [0.0] * 14
    m = float(len(wires))
    wire_deg = [0] * n
    top_touches = 0
    span_sum = 0.0
    wire_depth = [0] * n
    for i, j in wires:
        if 0 <= i < n and 0 <= j < n:
            wire_deg[i] += 1
            wire_deg[j] += 1
            if i < k:
                top_touches += 1
            span_sum += (j - i)
            d = max(wire_depth[i], wire_depth[j]) + 1
            wire_depth[i] = d
            wire_depth[j] = d
    depth = max(wire_depth) if wire_depth else 0
    return [
        m / 64.0,
        depth / 16.0,
        top_touches / max(1.0, m),
        span_sum / max(1.0, m * n),
        min(wire_deg) / max(1.0, m),
        max(wire_deg) / max(1.0, m),
        sum(wire_deg[:k]) / max(1.0, 2.0 * m),
        sum(wire_deg[k:n // 2]) / max(1.0, 2.0 * m),
        sum(wire_deg[n // 2:]) / max(1.0, 2.0 * m),
        float(sum(1 for d in wire_deg if d == 0)) / float(n),
        float(sum(1 for i, j in wires if i == 0)) / max(1.0, m),
        float(sum(1 for i, j in wires if i == 1)) / max(1.0, m),
        float(sum(1 for i, j in wires if i == 2)) / max(1.0, m),
        float(sum(1 for i, j in wires if j - i == 1)) / max(1.0, m),
    ]


def _make_o02_selection_seed(n: int = 16, k: int = 3) -> list[list[int]]:
    """Valid partial selection network for top-k (bubble/selection passes = 15+14+13=42)."""
    wires: list[list[int]] = []
    for p in range(k):
        for j in range(n - 1, p, -1):
            wires.append([p, j])
    return wires


def make_comparator_network_space(
    space_id: str = "O02-dev-16-3",
    *,
    n: int = 16,
    k: int = 3,
    max_wires: int = 80,
    spec_version: int = 1,
    rng_seed: int = 0,
    evaluator_fn: Callable[[list[list[int]]], dict[str, Any]] | None = None,
) -> AlgorithmicSearchSpace:
    """Create comparator network search space for exact descending top-k (O02)."""
    baseline = [[i, j] for i, j in batcher_odd_even_mergesort_wires(n)]
    sel_seed = _make_o02_selection_seed(n=n, k=k)
    base_cost = float(len(baseline))  # 63 for N=16 Batcher odd-even mergesort.

    # Also include a tree-tournament-style valid seed (still with room to prune/optimize).
    def _valid_syntax(c: Any) -> bool:
        if not isinstance(c, list) or not (1 <= len(c) <= max_wires):
            return False
        for w in c:
            if not isinstance(w, list) or len(w) != 2:
                return False
            if not (_is_strict_int(w[0]) and _is_strict_int(w[1])):
                return False
            if not (0 <= w[0] < w[1] < n):
                return False
        return True

    def _mutate(c: Any, r: random.Random) -> list[list[int]]:
        cur = [list(w) for w in c] if _valid_syntax(c) else [list(w) for w in baseline]
        op = r.random()
        if op < 0.42 and len(cur) > k:
            # Prune one comparator (primary reduction move!).
            idx = r.randrange(len(cur))
            cur.pop(idx)
        elif op < 0.62 and len(cur) > k + 1:
            # Prune two comparators simultaneously (aggressive jump).
            idxs = sorted(r.sample(range(len(cur)), 2), reverse=True)
            for idx in idxs:
                cur.pop(idx)
        elif op < 0.78:
            # Rewire one endpoint of a comparator (restores validity / enables pruning).
            idx = r.randrange(len(cur))
            i, j = r.sample(range(n), 2)
            cur[idx] = [min(i, j), max(i, j)]
        elif op < 0.90 and len(cur) >= 2:
            # Swap order of two comparators.
            a, b = r.sample(range(len(cur)), 2)
            cur[a], cur[b] = cur[b], cur[a]
        elif len(cur) < max_wires:
            # Insert a comparator (allows escaping stuck partial networks).
            i, j = r.sample(range(n), 2)
            pos = r.randrange(len(cur) + 1)
            cur.insert(pos, [min(i, j), max(i, j)])
        return cur

    def _xover(a: Any, b: Any, r: random.Random) -> list[list[int]]:
        aa = a if _valid_syntax(a) else baseline
        bb = b if _valid_syntax(b) else baseline
        ca = r.randrange(len(aa) + 1)
        cb = r.randrange(len(bb) + 1)
        merged = [list(w) for w in aa[:ca]] + [list(w) for w in bb[cb:]]
        if not merged:
            return [list(w) for w in aa]
        return merged[:max_wires]

    def _schedule_polish(c: Any, r: random.Random) -> list[list[int]]:
        # Try removing a single comparator (exact pruning step).
        cur = [list(w) for w in c] if _valid_syntax(c) else [list(w) for w in baseline]
        if len(cur) > k:
            cur.pop(r.randrange(len(cur)))
        return cur

    def _mechanism(c: Any) -> str:
        if not _valid_syntax(c):
            return "invalid"
        depth_b = min(5, len(c) // 10)
        return f"wires_b{depth_b}"

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        if not _valid_syntax(c):
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "invalid_wire_list", False)
        res = evaluator_fn(c) if evaluator_fn is not None else evaluate_o02_network_cpu(c, n=n, k=k, max_wires=max_wires)
        fail_rate = float(res["failure_rate"])
        valid_top_k = bool(res["valid_top_k"])
        wire_count = int(res["wire_count"])
        depth = int(res.get("depth", 0))
        desc = (min(12, wire_count // 5), min(7, depth // 3))
        if not valid_top_k:
            # Infeasible partial network: ZERO fitness reward, informative error signal for surrogate!
            return SpaceEvaluation(
                valid=True,
                work_cost=wire_count,
                baseline_cost=base_cost,
                error=max(1e-4, fail_rate),
                cosine=max(0.0, 1.0 - fail_rate),
                feasible=False,
                trainable=False,
                mechanism=_mechanism(c),
                descriptor=desc,
                canonical_key=fp,
                reason=f"fails_{res['failing_01_patterns']}_of_{res['total_01_patterns']}_01_patterns",
                changes_work_metric=False,
                payload=res,
            )
        return SpaceEvaluation(
            valid=True,
            work_cost=wire_count,
            baseline_cost=base_cost,
            error=0.0,
            cosine=1.0,
            feasible=True,
            trainable=False,
            mechanism=_mechanism(c),
            descriptor=desc,
            canonical_key=fp,
            reason="ok_01_exact",
            changes_work_metric=True,
            payload=res,
        )

    # Start ALL engines from identical baseline (Batcher 63) for fair comparison;
    # keep selection seed available only when explicitly requested via seeds.
    _ = (rng_seed, sel_seed)
    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="comparator_network",
        spec_version=spec_version,
        metric_name="compare_exchanges",
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=baseline,
        baseline_cost=base_cost,
        seeds=[baseline],
        fingerprint_fn=_canon_hash,
        mutate_fn=_mutate,
        crossover_fn=_xover,
        schedule_mutate_fn=_schedule_polish,
        mechanism_fn=_mechanism,
        features_fn=lambda c: _o02_features(c, n=n, k=k) if _valid_syntax(c) else [0.0] * 14,
        descriptor_fn=lambda c, _e: (min(12, len(c) // 5), 0) if _valid_syntax(c) else (0, 0),
        serialize_fn=lambda c: {"n": n, "k": k, "order": "descending_stable_low_index_first", "wires": [list(w) for w in c]},
        evaluate_fn=_eval,
        sampler_fn=lambda r: _mutate(baseline, r),
        metadata={
            "classification": "private_development_fixture_non_competitive",
            "n": n,
            "k": k,
            "baseline_algorithm": "batcher_odd_even_mergesort",
            "baseline_wire_count": len(baseline),
            "verification": "exact_knuth_0_1_principle_all_65536_patterns",
            "tie_break": "lower_original_index_first",
        },
    )


# ============================================================================
# 5. Arithmetic Circuit / DAG Space (M03)
# ============================================================================

def make_arithmetic_dag_space(
    space_id: str,
    matrix: Sequence[Sequence[int]],
    baseline_plan: dict[str, Any],
    *,
    spec_version: int = 1,
) -> AlgorithmicSearchSpace:
    """Wrap M03 ternary add/sub DAG lowering & exact symbolic checking."""
    from .expressiveness_bench import DagPlan, verify_m03_dag

    n_in = len(matrix[0])
    mat_t = tuple(tuple(int(v) for v in row) for row in matrix)
    base_plan = {"num_inputs": n_in, "ops": [list(op) for op in baseline_plan["ops"]], "out": list(baseline_plan["out"])}
    ok_b, base_cost, msg_b = verify_m03_dag(
        DagPlan(ops=tuple((str(o[0]), int(o[1]), int(o[2])) for o in base_plan["ops"]), out=tuple(int(x) for x in base_plan["out"])),
        mat_t,
    )
    if not ok_b or base_cost is None or base_cost <= 0:
        raise ValueError(f"Invalid M03 baseline DAG: {msg_b}")

    def _valid_struct(c: Any) -> bool:
        return (
            isinstance(c, dict)
            and _is_strict_int(c.get("num_inputs"))
            and c["num_inputs"] == n_in
            and isinstance(c.get("ops"), list)
            and isinstance(c.get("out"), list)
            and len(c["out"]) == len(mat_t)
        )

    def _features(c: Any) -> list[float]:
        if not _valid_struct(c):
            return [0.0] * 5
        ops = c["ops"]
        n_add = sum(1 for o in ops if isinstance(o, (list, tuple)) and o and o[0] == "add")
        n_sub = sum(1 for o in ops if isinstance(o, (list, tuple)) and o and o[0] == "sub")
        n_ops = max(1, len(ops))
        return [len(ops) / 100.0, n_add / n_ops, n_sub / n_ops, len(set(c["out"])) / max(1.0, len(mat_t)), float(n_in) / 64.0]

    def _mutate(c: Any, r: random.Random) -> dict[str, Any]:
        # Safe CSE deduplication / redundant-op pruning / valid identity rewrite.
        cur = c if _valid_struct(c) else base_plan
        ops = [list(o) for o in cur["ops"]]
        out = list(cur["out"])
        # Pick a random op and try either merging duplicate identical op or adding harmless CSE reuse.
        seen_expr: dict[tuple[str, int, int], int] = {}
        remap: dict[int, int] = {i: i for i in range(n_in)}
        new_ops: list[list[Any]] = []
        changed = False
        for idx, op in enumerate(ops):
            wire_id = n_in + idx
            kind, a, b = str(op[0]), remap.get(int(op[1]), int(op[1])), remap.get(int(op[2]), int(op[2]))
            key = (kind, min(a, b), max(a, b)) if kind == "add" else (kind, a, b)
            if key in seen_expr and (not changed or r.random() < 0.5):
                remap[wire_id] = seen_expr[key]
                changed = True
            else:
                new_id = n_in + len(new_ops)
                seen_expr[key] = new_id
                remap[wire_id] = new_id
                new_ops.append([kind, a, b])
        new_out = [remap.get(int(o), int(o)) for o in out]
        if not changed and new_ops and r.random() < 0.5:
            # Commute operands on a random add op to expose new CSE pairs.
            idx = r.randrange(len(new_ops))
            if new_ops[idx][0] == "add":
                new_ops[idx] = ["add", new_ops[idx][2], new_ops[idx][1]]
        return {"num_inputs": n_in, "ops": new_ops, "out": new_out}

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        if not _valid_struct(c):
            return SpaceEvaluation(False, None, float(base_cost), 99.0, 0.0, False, False, "invalid", None, fp, "bad_dag_shape", False)
        try:
            dag = DagPlan(
                ops=tuple((str(o[0]), int(o[1]), int(o[2])) for o in c["ops"]),
                out=tuple(int(x) for x in c["out"]),
            )
            ok, cost, reason = verify_m03_dag(dag, mat_t)
        except Exception as exc:
            return SpaceEvaluation(False, None, float(base_cost), 99.0, 0.0, False, False, "invalid", None, fp, str(exc), False)
        if not ok or cost is None or cost <= 0:
            return SpaceEvaluation(False, None, float(base_cost), 1.0, 0.0, False, False, "invalid_math", None, fp, reason, False)
        return SpaceEvaluation(
            True, int(cost), float(base_cost), 0.0, 1.0, True, False,
            f"ops_b{min(4, cost // 20)}", (min(9, cost // 10), len(c["ops"]) % 8),
            fp, reason, True,
        )

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="arithmetic_dag",
        spec_version=spec_version,
        metric_name="binary_add_sub_ops",
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=base_plan,
        baseline_cost=float(base_cost),
        seeds=[base_plan],
        fingerprint_fn=_canon_hash,
        mutate_fn=_mutate,
        schedule_mutate_fn=_mutate,
        mechanism_fn=lambda c: f"ops_b{min(4, len(c.get('ops', [])) // 20)}" if isinstance(c, dict) else "invalid",
        features_fn=_features,
        descriptor_fn=lambda c, _e: (min(9, len(c.get("ops", [])) // 10), 0) if isinstance(c, dict) else (0, 0),
        serialize_fn=lambda c: dict(c),
        evaluate_fn=_eval,
    )


# ============================================================================
# 6. Typed Expression Tree / Rewrite Space
# ============================================================================

def _eval_expr(node: Any, env: Sequence[int]) -> int:
    if isinstance(node, list) and len(node) == 2 and node[0] == "var":
        return int(env[node[1]])
    if isinstance(node, list) and len(node) == 2 and node[0] == "const":
        return int(node[1])
    if isinstance(node, list) and len(node) == 2 and node[0] == "neg":
        return -_eval_expr(node[1], env)
    if isinstance(node, list) and len(node) == 3:
        op, a, b = node
        va, vb = _eval_expr(a, env), _eval_expr(b, env)
        if op == "add":
            return va + vb
        if op == "sub":
            return va - vb
        if op == "mul":
            return va * vb
    raise ValueError(f"Unsupported expression node: {node!r}")


def _expr_cost(node: Any) -> int:
    if isinstance(node, list) and node[0] in ("var", "const"):
        return 0
    if isinstance(node, list) and node[0] == "neg":
        return 1 + _expr_cost(node[1])
    if isinstance(node, list) and len(node) == 3:
        w = 3 if node[0] == "mul" else 1
        return w + _expr_cost(node[1]) + _expr_cost(node[2])
    raise ValueError(f"Unsupported expression node: {node!r}")


def _rewrite_expr_once(node: Any, r: random.Random) -> Any:
    """Apply one sound algebraic rewrite rule inside a typed integer expression tree."""
    if not isinstance(node, list):
        return node
    op = node[0]
    if op in ("var", "const"):
        return list(node)
    if op == "neg":
        inner = _rewrite_expr_once(node[1], r)
        if isinstance(inner, list) and inner[0] == "neg":
            return inner[1]
        if isinstance(inner, list) and inner[0] == "const":
            return ["const", -inner[1]]
        return ["neg", inner]
    if len(node) == 3:
        a = _rewrite_expr_once(node[1], r)
        b = _rewrite_expr_once(node[2], r)
        if op == "add":
            if b == ["const", 0]:
                return a
            if a == ["const", 0]:
                return b
            if isinstance(a, list) and isinstance(b, list) and a[0] == "const" and b[0] == "const":
                return ["const", a[1] + b[1]]
            if a == b and r.random() < 0.5:
                return ["mul", ["const", 2], a]
            if r.random() < 0.25:
                return ["add", b, a]
        elif op == "sub":
            if b == ["const", 0]:
                return a
            if a == b:
                return ["const", 0]
            if isinstance(a, list) and isinstance(b, list) and a[0] == "const" and b[0] == "const":
                return ["const", a[1] - b[1]]
        elif op == "mul":
            if a == ["const", 0] or b == ["const", 0]:
                return ["const", 0]
            if a == ["const", 1]:
                return b
            if b == ["const", 1]:
                return a
            if isinstance(a, list) and isinstance(b, list) and a[0] == "const" and b[0] == "const":
                return ["const", a[1] * b[1]]
            # Factor common left multiplier: (c*x) + (c*y) handled at add level; here fold 2*x -> x+x (cost 1 < 3!).
            if a == ["const", 2]:
                return ["add", b, b]
            if b == ["const", 2]:
                return ["add", a, a]
            if r.random() < 0.25:
                return ["mul", b, a]
        # Distributive factoring when parent is add/sub of matching products.
        if op in ("add", "sub") and isinstance(a, list) and isinstance(b, list) and a[0] == "mul" and b[0] == "mul":
            if a[1] == b[1]:
                return ["mul", a[1], [op, a[2], b[2]]]
            if a[2] == b[2]:
                return ["mul", [op, a[1], b[1]], a[2]]
        return [op, a, b]
    return node


def make_expression_tree_space(
    space_id: str,
    baseline_expr: list[Any],
    n_vars: int,
    *,
    test_vectors: Sequence[Sequence[int]] | None = None,
    spec_version: int = 1,
) -> AlgorithmicSearchSpace:
    """Typed integer expression tree space with semantic equivalence checks and rewrites."""
    if test_vectors is None:
        rng_v = random.Random(1337)
        test_vectors = [[rng_v.randint(-7, 7) for _ in range(n_vars)] for _ in range(32)]
    vecs = [tuple(int(x) for x in v) for v in test_vectors]
    target_vals = [_eval_expr(baseline_expr, v) for v in vecs]
    base_cost = float(max(1, _expr_cost(baseline_expr)))

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        try:
            obs = [_eval_expr(c, v) for v in vecs]
            cost = _expr_cost(c)
        except (ValueError, IndexError, TypeError) as exc:
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, str(exc), False)
        if obs != target_vals:
            return SpaceEvaluation(True, max(1, cost), base_cost, 1.0, 0.0, False, False, "wrong_semantics", (min(7, cost), 1), fp, "semantic_mismatch", False)
        eff_cost = max(1, cost)
        return SpaceEvaluation(True, eff_cost, base_cost, 0.0, 1.0, True, False, f"cost_b{min(4, eff_cost // 3)}", (min(7, eff_cost), 0), fp, "ok", True)

    def _features(c: Any) -> list[float]:
        s = repr(c)
        return [
            float(s.count("'add'")),
            float(s.count("'sub'")),
            float(s.count("'mul'")),
            float(s.count("'neg'")),
            float(s.count("'const'")),
            float(s.count("'var'")),
        ]

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="expression_tree",
        spec_version=spec_version,
        metric_name="weighted_ast_ops",
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=baseline_expr,
        baseline_cost=base_cost,
        seeds=[baseline_expr],
        fingerprint_fn=_canon_hash,
        mutate_fn=_rewrite_expr_once,
        mechanism_fn=lambda c: f"cost_b{min(4, len(repr(c)) // 25)}",
        features_fn=_features,
        descriptor_fn=lambda c, e: e.descriptor if (e and e.descriptor) else (0, 0),
        serialize_fn=lambda c: {"expr": c, "n_vars": n_vars},
        evaluate_fn=_eval,
    )


# ============================================================================
# 7. Data-Movement / Tiling Plan Space (A01-style exact work-slot / M01 schedule)
# ============================================================================

def make_tiling_plan_space(
    space_id: str = "a01-tile-plan",
    *,
    seq_len: int = 512,
    max_bands: int = 12,
    allowed_heights: Sequence[int] = (16, 32, 64),
    spec_version: int = 1,
) -> AlgorithmicSearchSpace:
    """Data-movement / causal tiling plan space (tile-slot proof scope, NOT full FP kernel)."""
    heights = tuple(sorted(int(h) for h in allowed_heights))
    largest = heights[-1]
    baseline = [largest] * (seq_len // largest)
    if sum(baseline) != seq_len:
        raise ValueError("seq_len must be divisible by largest allowed tile height")

    def _slot_cost(plan: Sequence[int]) -> int:
        end = 0
        total = 0
        for h in plan:
            end += h
            total += h * end
        return total

    base_cost = float(_slot_cost(baseline))

    def _valid(c: Any) -> bool:
        return (
            isinstance(c, list)
            and 1 <= len(c) <= max_bands
            and all(_is_strict_int(h) and h in heights for h in c)
            and sum(c) == seq_len
        )

    def _mutate(c: Any, r: random.Random) -> list[int]:
        cur = list(c) if _valid(c) else list(baseline)
        if r.random() < 0.5 and len(cur) < max_bands:
            # Split one tile in half if possible.
            splittable = [i for i, h in enumerate(cur) if h // 2 in heights]
            if splittable:
                idx = r.choice(splittable)
                half = cur[idx] // 2
                cur[idx : idx + 1] = [half, half]
                return cur
        # Merge two adjacent equal tiles if possible.
        mergeable = [i for i in range(len(cur) - 1) if cur[i] == cur[i + 1] and cur[i] * 2 in heights]
        if mergeable:
            idx = r.choice(mergeable)
            cur[idx : idx + 2] = [cur[idx] * 2]
            return cur
        # Reorder bands (preserves sum!).
        r.shuffle(cur)
        return cur

    def _features(c: Any) -> list[float]:
        if not _valid(c):
            return [0.0] * (len(heights) + 2)
        counts = [sum(1 for h in c if h == hv) / float(max_bands) for hv in heights]
        # Front-half vs back-half average tile height (causal tiling rewards small bands late!).
        mid = len(c) // 2
        front = (sum(c[:mid]) / max(1, mid)) / float(largest)
        back = (sum(c[mid:]) / max(1, len(c) - mid)) / float(largest)
        return [*counts, front, back]

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash(c)
        if not _valid(c):
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "invalid_tiling_plan", False)
        cost = _slot_cost(c)
        desc = (len(c), c[-1] // heights[0])
        return SpaceEvaluation(
            True, cost, base_cost, 0.0, 1.0, True, False,
            f"bands_{len(c)}", desc, fp, "ok_tile_slots_only_not_fp_kernel", True,
        )

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="tiling_plan",
        spec_version=spec_version,
        metric_name="dense_causal_score_slots",
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=baseline,
        baseline_cost=base_cost,
        seeds=[baseline],
        fingerprint_fn=_canon_hash,
        mutate_fn=_mutate,
        schedule_mutate_fn=_mutate,
        mechanism_fn=lambda c: f"bands_{len(c)}" if isinstance(c, list) else "invalid",
        features_fn=_features,
        descriptor_fn=lambda c, _e: (len(c), c[-1] // heights[0]) if _valid(c) else (0, 0),
        serialize_fn=lambda c: {"seq_len": seq_len, "q_tile_heights": list(c), "scope": "tile_plan_slots_only"},
        evaluate_fn=_eval,
        metadata={"scope": "tile_plan_work_slots_not_full_fp_kernel"},
    )


# ============================================================================
# 8. Permitted Precision / Approximation Choice Space
# ============================================================================

def make_precision_approx_space(
    space_id: str,
    options: Sequence[dict[str, Any]],
    *,
    max_error: float = 0.05,
    spec_version: int = 1,
) -> AlgorithmicSearchSpace:
    """Search permitted precision/approximation choices under a hard error ceiling.

    Each option specifies ``name``, ``work_cost`` (>0), ``error`` (>=0), ``cosine``.
    Options exceeding ``max_error`` are marked infeasible and receive ZERO fitness reward.
    """
    if not options:
        raise ValueError("options must be non-empty")
    opts = [dict(o) for o in options]
    by_name = {str(o["name"]): o for o in opts}
    if len(by_name) != len(opts):
        raise ValueError("Duplicate precision option name")
    # Baseline is the highest-accuracy (lowest-error, ties highest-cost) option.
    baseline = min(opts, key=lambda o: (float(o["error"]), -float(o["work_cost"])))
    base_name = str(baseline["name"])
    base_cost = float(baseline["work_cost"])
    names = list(by_name.keys())

    def _mutate(c: Any, r: random.Random) -> str:
        choices = [nm for nm in names if nm != c]
        return r.choice(choices) if choices else base_name

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _canon_hash({"precision_option": c})
        if c not in by_name:
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "unknown_precision_choice", False)
        o = by_name[c]
        cost = float(o["work_cost"])
        err = float(o["error"])
        cos = float(o.get("cosine", 1.0 - err))
        feasible = err <= max_error
        return SpaceEvaluation(
            valid=True,
            work_cost=cost,
            baseline_cost=base_cost,
            error=err,
            cosine=cos,
            feasible=feasible,
            trainable=bool(o.get("trainable", feasible)),
            mechanism=str(o.get("family", c)),
            descriptor=(names.index(c), 0 if feasible else 1),
            canonical_key=fp,
            reason="ok" if feasible else f"error_{err}_exceeds_max_{max_error}",
            changes_work_metric=feasible,
            payload=dict(o),
        )

    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="precision_approx",
        spec_version=spec_version,
        metric_name="approx_version_work_cost",
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=base_name,
        baseline_cost=base_cost,
        seeds=[base_name],
        fingerprint_fn=lambda c: _canon_hash({"precision_option": c}),
        mutate_fn=_mutate,
        mechanism_fn=lambda c: str(by_name[c].get("family", c)) if c in by_name else "invalid",
        features_fn=lambda c: [
            float(by_name[c]["work_cost"]) / base_cost if c in by_name else 1.0,
            float(by_name[c]["error"]) if c in by_name else 1.0,
            float(names.index(c)) / max(1.0, float(len(names) - 1)) if c in by_name else 0.0,
        ],
        descriptor_fn=lambda c, _e: (names.index(c), 0) if c in by_name else (0, 1),
        serialize_fn=lambda c: {"precision_option": c, "max_error": max_error},
        evaluate_fn=_eval,
        metadata={"max_error": max_error},
    )


# ============================================================================
# 9. Continuous Parameters Space (wires directly into PT-EMC CMA-ME emitter)
# ============================================================================

def make_continuous_params_space(
    space_id: str,
    bounds: Sequence[tuple[float, float]],
    cost_fn: Callable[[list[float]], tuple[bool, float, float, str]],
    *,
    baseline: Sequence[float] | None = None,
    spec_version: int = 1,
    metric_name: str = "continuous_objective",
    rng_seed: int = 0,
) -> AlgorithmicSearchSpace:
    """Bounded continuous parameter vector with ``continuous_get_fn``/``continuous_set_fn``."""
    b_list = [(float(lo), float(hi)) for lo, hi in bounds]
    if not b_list or any(not (_is_finite_real(lo) and _is_finite_real(hi) and lo < hi) for lo, hi in b_list):
        raise ValueError("Invalid continuous bounds")
    base = [float(x) for x in baseline] if baseline is not None else [0.5 * (lo + hi) for lo, hi in b_list]
    if len(base) != len(b_list):
        raise ValueError("baseline length must match bounds length")
    ok_b, base_cost, _, msg_b = cost_fn(base)
    if not ok_b or base_cost <= 0:
        raise ValueError(f"Invalid continuous baseline: {msg_b}")

    def _clip(vec: Sequence[float]) -> list[float]:
        out: list[float] = []
        for (lo, hi), x in zip(b_list, vec):
            fx = float(x)
            if not math.isfinite(fx):
                fx = 0.5 * (lo + hi)
            out.append(max(lo, min(hi, fx)))
        return out

    def _norm(vec: Sequence[float]) -> list[float]:
        return [(float(x) - lo) / (hi - lo) for (lo, hi), x in zip(b_list, vec)]

    def _valid(c: Any) -> bool:
        return (
            isinstance(c, list)
            and len(c) == len(b_list)
            and all(_is_finite_real(c[i]) and b_list[i][0] <= float(c[i]) <= b_list[i][1] for i in range(len(b_list)))
        )

    def _fp(c: Any) -> str:
        # Round to 6 decimals for canonical deduplication.
        if not isinstance(c, list):
            return _canon_hash(c)
        return _canon_hash([round(float(x), 6) if _is_finite_real(x) else str(x) for x in c])

    def _mutate(c: Any, r: random.Random) -> list[float]:
        cur = list(c) if _valid(c) else list(base)
        return _clip([
            cur[i] + r.gauss(0.0, 0.12 * (b_list[i][1] - b_list[i][0]))
            for i in range(len(b_list))
        ])

    def _xover(a: Any, b: Any, r: random.Random) -> list[float]:
        aa = a if _valid(a) else base
        bb = b if _valid(b) else base
        alpha = r.random()
        return _clip([alpha * aa[i] + (1.0 - alpha) * bb[i] for i in range(len(b_list))])

    def _eval(c: Any) -> SpaceEvaluation:
        fp = _fp(c)
        if not _valid(c):
            return SpaceEvaluation(False, None, base_cost, 99.0, 0.0, False, False, "invalid", None, fp, "out_of_bounds_continuous", False)
        ok, cost, err, reason = cost_fn([float(x) for x in c])
        if not ok or not _is_finite_real(cost) or float(cost) <= 0.0:
            return SpaceEvaluation(False, None, base_cost, max(0.0, float(err) if _is_finite_real(err) else 99.0), 0.0, False, False, "invalid", None, fp, reason, False)
        nv = _norm(c)
        desc = (min(7, int(nv[0] * 8)), min(7, int(nv[-1] * 8)))
        return SpaceEvaluation(
            True, float(cost), float(base_cost), max(0.0, float(err)), 1.0,
            True, False, f"c0_q{min(3, int(nv[0] * 4))}", desc, fp, reason, True,
        )

    rng = random.Random(rng_seed)
    seeds = [list(base), _mutate(base, rng)]
    return AlgorithmicSearchSpace(
        space_id=space_id,
        kind="continuous_params",
        spec_version=spec_version,
        metric_name=metric_name,
        search_mode="algorithm",
        changes_work_metric_allowed=True,
        baseline_candidate=base,
        baseline_cost=float(base_cost),
        seeds=seeds,
        fingerprint_fn=_fp,
        mutate_fn=_mutate,
        crossover_fn=_xover,
        mechanism_fn=lambda c: f"c0_q{min(3, int(_norm(c)[0] * 4))}" if _valid(c) else "invalid",
        features_fn=lambda c: _norm(c) if _valid(c) else [0.5] * len(b_list),
        descriptor_fn=lambda c, _e: (min(7, int(_norm(c)[0] * 8)), min(7, int(_norm(c)[-1] * 8))) if _valid(c) else (0, 0),
        continuous_get_fn=lambda c: list(c) if _valid(c) else list(base),
        continuous_set_fn=lambda _c, v: _clip(v),
        serialize_fn=lambda c: {"params": [round(float(x), 8) for x in c]},
        evaluate_fn=_eval,
        sampler_fn=lambda r: [r.uniform(lo, hi) for lo, hi in b_list],
    )


__all__ = [
    "AlgorithmicSearchSpace",
    "SpaceEvaluation",
    "SpaceKind",
    "apply_stable_topk_reference",
    "batcher_odd_even_mergesort_wires",
    "evaluate_n03_with_reordering",
    "evaluate_o02_network_cpu",
    "make_arithmetic_dag_space",
    "make_comparator_network_space",
    "make_continuous_params_space",
    "make_discrete_genome_space",
    "make_expression_tree_space",
    "make_integer_vector_space",
    "make_n03_competitive_matrix",
    "make_n03_competitive_space",
    "make_permutation_space",
    "make_precision_approx_space",
    "make_tiling_plan_space",
    "work_to_fitness",
]
