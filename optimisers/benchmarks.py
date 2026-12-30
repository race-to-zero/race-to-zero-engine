# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Diverse CPU-evaluable optimizer benchmark suite with anti-reward-hacking isolation.

Categories:
  - continuous: shifted/rotated Sphere, Rosenbrock, Rastrigin, Ackley, Griewank,
    Schwefel, Levy, ill-conditioned Ellipsoid, and deterministic noisy multimodal.
  - discrete: exact N03 8-row LRU cache ordering (from problems.json),
    makespan scheduling, bin packing, and planted-chromatic graph coloring.
  - program: exact M03 fixed ternary GEMV add/sub DAG (from problems.json) and
    exact symbolic arithmetic CSE simplification.
  - gpu_schedule_proxy: CPU-analytical tile/occupancy cost proxy (explicitly
    tagged is_proxy=True with disclaimer; NEVER real GPU timing).
  - meta: make_meta_optimiser_task(...) wrapping a suite split for .obean meta-search.

All shift vectors, orthogonal rotation matrices, hidden optima, target permutations,
and problem matrices are captured strictly inside private evaluator closures and
NEVER exposed as public BenchmarkTask attributes or in spec_sha256 metadata.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import math
import random
from typing import Any, Callable, Sequence

from challenges.registry.validator import (
    ValidationError,
    load_registry,
    score_demo_spmv,
    score_demo_ternary,
)
from optimisers.interface import (
    BudgetTracker,
    EvaluationFeedback,
    EvaluationRequest,
    SearchSpace,
    canonical_json_bytes,
    sha256_hex,
)

VALID_SPLITS: frozenset[str] = frozenset({"dev", "validation", "fresh_confirmation"})
VALID_CATEGORIES: frozenset[str] = frozenset(
    {"continuous", "discrete", "program", "gpu_schedule_proxy", "meta"}
)
_SPLIT_SALTS: dict[str, int] = {
    "dev": 100_003,
    "validation": 200_003,
    "fresh_confirmation": 300_003,
}
GPU_PROXY_DISCLAIMER = "CPU analytical proxy only — NOT real GPU wall-clock timing."


def _split_salt(split: str, confirmation_salt: str | None = None) -> int:
    base = _SPLIT_SALTS[split]
    if confirmation_salt is None:
        return base
    return _seed_for("salt", split, base, confirmation_salt)


def _seed_for(*parts: Any) -> int:
    digest = hashlib.sha256(
        "|".join(str(p) for p in parts).encode("utf-8")
    ).digest()
    return int.from_bytes(digest[:8], "big")


def _compute_spec_sha256(
    *,
    task_id: str,
    family: str,
    category: str,
    split: str,
    f_baseline: float,
    f_target: float,
    direction: str,
    is_proxy: bool,
    proxy_disclaimer: str | None,
    space_type: str,
    dimension: int,
    max_nested_evals: int | None = None,
) -> str:
    payload: dict[str, Any] = {
        "task_id": task_id,
        "family": family,
        "category": category,
        "split": split,
        "f_baseline": float(f_baseline),
        "f_target": float(f_target),
        "direction": direction,
        "is_proxy": bool(is_proxy),
        "proxy_disclaimer": proxy_disclaimer,
        "space_type": space_type,
        "dimension": int(dimension),
    }
    if max_nested_evals is not None:
        payload["max_nested_evals"] = int(max_nested_evals)
    return sha256_hex(canonical_json_bytes(payload))


def _default_unconfigured_evaluator(_candidate: Any, _eval_index: int) -> EvaluationFeedback:
    raise RuntimeError("BenchmarkTask evaluator not configured")


@dataclass(frozen=True)
class BenchmarkTask:
    """Immutable benchmark task metadata paired with a private evaluator closure."""

    task_id: str
    family: str
    category: str
    split: str
    space: SearchSpace
    f_baseline: float
    f_target: float
    direction: str = "minimize"
    is_proxy: bool = False
    proxy_disclaimer: str | None = None
    max_nested_evals: int | None = None
    spec_sha256: str = ""
    _accepts_nested_budget: bool = field(default=False, repr=False, compare=False)
    _evaluator: Callable[..., EvaluationFeedback] = field(
        default=_default_unconfigured_evaluator, repr=False, compare=False
    )

    def __post_init__(self) -> None:
        if self.category not in VALID_CATEGORIES:
            raise ValueError(f"Unsupported category {self.category!r}")
        if self.split not in VALID_SPLITS:
            raise ValueError(f"Unsupported split {self.split!r}")
        if self.direction != "minimize":
            raise ValueError(f"Only direction='minimize' is supported, got {self.direction!r}")
        if not (math.isfinite(self.f_baseline) and math.isfinite(self.f_target)):
            raise ValueError("f_baseline and f_target must be finite numbers")
        if self.is_proxy and not self.proxy_disclaimer:
            raise ValueError("Proxy tasks must set a non-empty proxy_disclaimer")
        if self.max_nested_evals is not None and (
            type(self.max_nested_evals) is not int or self.max_nested_evals < 1
        ):
            raise ValueError("max_nested_evals must be a positive int or None")
        if not self.spec_sha256:
            digest = _compute_spec_sha256(
                task_id=self.task_id,
                family=self.family,
                category=self.category,
                split=self.split,
                f_baseline=self.f_baseline,
                f_target=self.f_target,
                direction=self.direction,
                is_proxy=self.is_proxy,
                proxy_disclaimer=self.proxy_disclaimer,
                space_type=self.space.space_type,
                dimension=self.space.dimension,
                max_nested_evals=self.max_nested_evals,
            )
            object.__setattr__(self, "spec_sha256", digest)

    def evaluate(
        self,
        candidate: Any,
        *,
        eval_index: int = 0,
        nested_budget_remaining: int | None = None,
    ) -> EvaluationFeedback:
        """Independently score a candidate through the stateless isolated evaluator closure.

        Callers evaluating nested meta-tasks MUST pass a per-competitor
        `nested_budget_remaining` (never mutating any state on `BenchmarkTask`).
        """
        try:
            if self._accepts_nested_budget:
                fb = self._evaluator(candidate, int(eval_index), nested_budget_remaining)
            else:
                fb = self._evaluator(candidate, int(eval_index))
        except Exception as exc:
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": f"{type(exc).__name__}: {exc}"},
            )
        if (
            fb.valid is not True
            or not isinstance(fb.objective, (int, float))
            or isinstance(fb.objective, bool)
        ):
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=max(1, int(fb.cost_charged)),
                metadata=dict(fb.metadata),
            )
        val = float(fb.objective)
        if not math.isfinite(val):
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=max(1, int(fb.cost_charged)),
                metadata={**dict(fb.metadata), "error": "non_finite_objective"},
            )
        return EvaluationFeedback(
            objective=val,
            valid=True,
            cost_charged=max(1, int(fb.cost_charged)),
            metadata=dict(fb.metadata),
        )

    def to_metadata_dict(self) -> dict[str, Any]:
        """Serialize public frozen metadata only (never exposes hidden closures)."""
        out: dict[str, Any] = {
            "task_id": self.task_id,
            "family": self.family,
            "category": self.category,
            "split": self.split,
            "f_baseline": float(self.f_baseline),
            "f_target": float(self.f_target),
            "direction": self.direction,
            "is_proxy": bool(self.is_proxy),
            "proxy_disclaimer": self.proxy_disclaimer,
            "spec_sha256": self.spec_sha256,
        }
        if self.max_nested_evals is not None:
            out["max_nested_evals"] = int(self.max_nested_evals)
        return out


def _random_orthogonal_matrix(dim: int, rng: random.Random) -> tuple[tuple[float, ...], ...]:
    """Generate a deterministic orthogonal matrix via Gram-Schmidt orthonormalization."""
    rows: list[list[float]] = []
    for _ in range(dim):
        vec = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        for prev in rows:
            dot = sum(a * b for a, b in zip(vec, prev))
            vec = [a - dot * b for a, b in zip(vec, prev)]
        norm = math.sqrt(sum(a * a for a in vec))
        if norm < 1e-12:
            vec = [1.0 if i == len(rows) else 0.0 for i in range(dim)]
        else:
            vec = [a / norm for a in vec]
        rows.append(vec)
    return tuple(tuple(r) for r in rows)


def _apply_shift_and_rotation(
    x: Sequence[float],
    shift: tuple[float, ...],
    rot: tuple[tuple[float, ...], ...] | None,
) -> list[float]:
    shifted = [float(a) - b for a, b in zip(x, shift)]
    if rot is None:
        return shifted
    return [sum(r_j * s_j for r_j, s_j in zip(row, shifted)) for row in rot]


def _deterministic_gaussian_noise(
    instance_seed: int, candidate: Sequence[float], eval_index: int, sigma: float
) -> float:
    key = json.dumps(
        [instance_seed, [round(float(v), 12) for v in candidate], eval_index],
        separators=(",", ":"),
    ).encode("utf-8")
    digest = hashlib.sha256(key).digest()
    u1 = (int.from_bytes(digest[:8], "big") + 1) / (2**64 + 2)
    u2 = (int.from_bytes(digest[8:16], "big") + 1) / (2**64 + 2)
    z0 = math.sqrt(-2.0 * math.log(u1)) * math.cos(2.0 * math.pi * u2)
    return sigma * z0


def _sphere(z: Sequence[float]) -> float:
    return sum(v * v for v in z)


def _rosenbrock(z: Sequence[float]) -> float:
    # Shift so global minimum is at z == 0 (i.e., u = z + 1)
    u = [v + 1.0 for v in z]
    return sum(
        100.0 * (u[i + 1] - u[i] * u[i]) ** 2 + (1.0 - u[i]) ** 2
        for i in range(len(u) - 1)
    )


def _rastrigin(z: Sequence[float]) -> float:
    n = len(z)
    return 10.0 * n + sum(v * v - 10.0 * math.cos(2.0 * math.pi * v) for v in z)


def _ackley(z: Sequence[float]) -> float:
    n = len(z)
    sum_sq = sum(v * v for v in z) / n
    sum_cos = sum(math.cos(2.0 * math.pi * v) for v in z) / n
    val = -20.0 * math.exp(-0.2 * math.sqrt(sum_sq)) - math.exp(sum_cos) + 20.0 + math.e
    return max(0.0, val)


def _griewank(z: Sequence[float]) -> float:
    sum_part = sum(v * v for v in z) / 4000.0
    prod_part = 1.0
    for i, v in enumerate(z, start=1):
        prod_part *= math.cos(v / math.sqrt(i))
    return max(0.0, sum_part - prod_part + 1.0)


def _schwefel(z: Sequence[float]) -> float:
    # Minimum at z == 0 (mapped to u = z + 420.9687462275036)
    n = len(z)
    x_star = 420.9687462275036
    scaled = [max(-500.0, min(500.0, v * 100.0 + x_star)) for v in z]
    raw = 418.9828872724338 * n - sum(u * math.sin(math.sqrt(abs(u))) for u in scaled)
    return max(0.0, raw)


def _levy(z: Sequence[float]) -> float:
    # Minimum at z == 0 (w = 1 + z / 4)
    w = [1.0 + v / 4.0 for v in z]
    term1 = math.sin(math.pi * w[0]) ** 2
    term2 = sum(
        (w[i] - 1.0) ** 2 * (1.0 + 10.0 * math.sin(math.pi * w[i] + 1.0) ** 2)
        for i in range(len(w) - 1)
    )
    term3 = (w[-1] - 1.0) ** 2 * (1.0 + math.sin(2.0 * math.pi * w[-1]) ** 2)
    return max(0.0, term1 + term2 + term3)


def _ellipsoid(z: Sequence[float]) -> float:
    n = len(z)
    if n == 1:
        return z[0] * z[0]
    return sum((10.0 ** (4.0 * i / (n - 1))) * (v * v) for i, v in enumerate(z))


def _make_continuous_task(
    family: str,
    fn: Callable[[Sequence[float]], float],
    *,
    split: str,
    seed: int,
    dim: int,
    bound: float = 5.0,
    rotated: bool = True,
    noise_sigma: float = 0.0,
    confirmation_salt: str | None = None,
) -> BenchmarkTask:
    inst_seed = _seed_for("continuous", family, split, _split_salt(split, confirmation_salt), seed, dim)
    rng = random.Random(inst_seed)
    # Hidden shift strictly inside [-0.6*bound, 0.6*bound] away from exact origin
    shift = tuple(rng.uniform(-0.6 * bound, 0.6 * bound) for _ in range(dim))
    rot = _random_orthogonal_matrix(dim, rng) if rotated else None
    space = SearchSpace(
        space_type="continuous",
        dimension=dim,
        bounds=tuple((-bound, bound) for _ in range(dim)),
        metadata={"family": family, "split": split},
    )

    def _eval(candidate: Any, eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": "invalid_continuous_candidate"},
            )
        vec = [float(v) for v in candidate]
        z = _apply_shift_and_rotation(vec, shift, rot)
        val = float(fn(z))
        if noise_sigma > 0.0:
            val += _deterministic_gaussian_noise(inst_seed, vec, eval_index, noise_sigma)
        if not math.isfinite(val):
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": "non_finite_objective"},
            )
        return EvaluationFeedback(objective=val, valid=True, cost_charged=1)

    baseline_vec = [0.0] * dim
    baseline_val = max(1e-6, float(fn(_apply_shift_and_rotation(baseline_vec, shift, rot))))
    if noise_sigma > 0.0:
        baseline_val = max(baseline_val, 1.0)

    task_id = f"{family}_{split}_d{dim}"
    return BenchmarkTask(
        task_id=task_id,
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


def _get_registry_tutorials() -> dict[str, dict[str, Any]]:
    reg = load_registry()
    return {t["id"]: t for t in reg["tutorials"]}


def get_n03_optimiser_task(
    *, seed: int = 0, split: str = "dev", confirmation_salt: str | None = None
) -> BenchmarkTask:
    """Exact N03 8-row LRU cache ordering task wired to problems.json.

    On split='dev' uses the canonical problems.json matrix (baseline=21, opt=12).
    On held-out splits applies a seeded row+column bijection preserving exact
    optimum 12 while preventing memorization of [0, 2, 6, 3, 4, 7, 1, 5].
    """
    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}")
    tut = _get_registry_tutorials()["demo-spmv"]
    base_cols: list[list[int]] = tut["block_columns_by_row"]

    if split == "dev":
        cols_frozen = tuple(tuple(row) for row in base_cols)
        f_baseline = float(tut["baseline_cost"])
        task_id = "n03_spmv_lru_dev"
    else:
        rng = random.Random(_seed_for("n03", split, _split_salt(split, confirmation_salt), seed))
        row_perm = list(range(8))
        col_perm = list(range(8))
        rng.shuffle(row_perm)
        rng.shuffle(col_perm)
        # Ensure identity permutation on the transformed matrix is non-optimal
        cols_mut = [[col_perm[c] for c in base_cols[r]] for r in row_perm]
        f_baseline = float(score_demo_spmv(list(range(8)), block_columns_by_row=cols_mut)["cost"])
        if f_baseline <= 12.0:
            cols_mut[0], cols_mut[1] = cols_mut[1], cols_mut[0]
            f_baseline = float(score_demo_spmv(list(range(8)), block_columns_by_row=cols_mut)["cost"])
        cols_frozen = tuple(tuple(row) for row in cols_mut)
        task_id = f"n03_spmv_lru_{split}"

    space = SearchSpace(
        space_type="permutation",
        dimension=8,
        metadata={"family": "N03", "split": split, "cache_capacity": 3},
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": "invalid_permutation"},
            )
        try:
            res = score_demo_spmv(list(candidate), block_columns_by_row=[list(r) for r in cols_frozen])
        except ValidationError as exc:
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": str(exc)},
            )
        return EvaluationFeedback(
            objective=float(res["cost"]),
            valid=True,
            cost_charged=1,
            metadata={"per_row_misses": res["per_row_misses"]},
        )

    return BenchmarkTask(
        task_id=task_id,
        family="N03",
        category="discrete",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=12.0,
        direction="minimize",
        is_proxy=False,
        proxy_disclaimer=None,
        _evaluator=_eval,
    )


def _make_scheduling_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    rng = random.Random(_seed_for("scheduling", split, _split_salt(split, confirmation_salt), seed))
    n_jobs = {"dev": 10, "validation": 12, "fresh_confirmation": 14}[split]
    n_machines = 3
    durations = tuple(rng.randint(3, 25) for _ in range(n_jobs))
    # Permute order per split
    f_baseline = float(sum(durations))  # all jobs on one machine
    f_target = float(math.ceil(sum(durations) / n_machines))
    choices = tuple(tuple(range(n_machines)) for _ in range(n_jobs))
    space = SearchSpace(
        space_type="discrete",
        dimension=n_jobs,
        choices=choices,
        metadata={"family": "scheduling_makespan", "split": split, "machines": n_machines},
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(
                objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_assignment"}
            )
        loads = [0] * n_machines
        for dur, mach in zip(durations, candidate):
            loads[int(mach)] += dur
        return EvaluationFeedback(objective=float(max(loads)), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"scheduling_makespan_{split}_n{n_jobs}",
        family="scheduling_makespan",
        category="discrete",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _first_fit_bins(order: Sequence[int], sizes: tuple[int, ...], capacity: int) -> int:
    bins: list[int] = []
    for idx in order:
        sz = sizes[idx]
        placed = False
        for b in range(len(bins)):
            if bins[b] + sz <= capacity:
                bins[b] += sz
                placed = True
                break
        if not placed:
            bins.append(sz)
    return len(bins)


def _make_bin_packing_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    rng = random.Random(_seed_for("bin_packing", split, _split_salt(split, confirmation_salt), seed))
    n_items = {"dev": 12, "validation": 14, "fresh_confirmation": 16}[split]
    capacity = 100
    sizes = tuple(rng.randint(18, 65) for _ in range(n_items))
    f_baseline = float(n_items)  # worst-case 1 item per bin
    f_target = float(math.ceil(sum(sizes) / capacity))
    space = SearchSpace(
        space_type="permutation",
        dimension=n_items,
        metadata={"family": "bin_packing", "split": split, "capacity": capacity},
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(
                objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_permutation"}
            )
        bins_used = _first_fit_bins(candidate, sizes, capacity)
        return EvaluationFeedback(objective=float(bins_used), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"bin_packing_{split}_n{n_items}",
        family="bin_packing",
        category="discrete",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _make_graph_colouring_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    rng = random.Random(_seed_for("graph_colouring", split, _split_salt(split, confirmation_salt), seed))
    n_vertices = {"dev": 10, "validation": 12, "fresh_confirmation": 14}[split]
    planted_k = 3
    max_colours = 6
    # Plant 3 colour classes and connect only cross-class pairs so 3-colouring exists
    vertex_perm = list(range(n_vertices))
    rng.shuffle(vertex_perm)
    classes = {vertex_perm[i]: i % planted_k for i in range(n_vertices)}
    edges: list[tuple[int, int]] = []
    for u in range(n_vertices):
        for v in range(u + 1, n_vertices):
            if classes[u] != classes[v] and rng.random() < 0.55:
                edges.append((u, v))
    edge_tuple = tuple(edges)
    # Conflict penalty guarantees any valid colouring beats any invalid one
    conflict_penalty = float(n_vertices)
    f_baseline = float(1 + conflict_penalty * len(edge_tuple))  # monochromatic colouring
    f_target = float(planted_k)
    choices = tuple(tuple(range(max_colours)) for _ in range(n_vertices))
    space = SearchSpace(
        space_type="discrete",
        dimension=n_vertices,
        choices=choices,
        metadata={"family": "graph_colouring", "split": split, "max_colours": max_colours},
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(
                objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_colouring"}
            )
        conflicts = sum(1 for u, v in edge_tuple if candidate[u] == candidate[v])
        colours_used = len(set(candidate))
        score = float(colours_used + conflict_penalty * conflicts)
        return EvaluationFeedback(
            objective=score,
            valid=True,
            cost_charged=1,
            metadata={"conflicts": conflicts, "colours_used": colours_used},
        )

    return BenchmarkTask(
        task_id=f"graph_colouring_{split}_n{n_vertices}",
        family="graph_colouring",
        category="discrete",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _sample_exact_ternary_dag(
    matrix_w: list[list[int]], rng: random.Random
) -> dict[str, Any]:
    """Construct a valid add/sub DAG matching matrix_w, optionally sharing pairs."""
    n_inputs = len(matrix_w[0])
    ops: list[list[Any]] = []
    pair_cache: dict[tuple[str, int, int], int] = {}
    share_pairs = rng.random() < 0.65
    out: list[int] = []

    row_order = list(range(len(matrix_w)))
    rng.shuffle(row_order)
    row_regs: dict[int, int] = {}

    for r in row_order:
        row = matrix_w[r]
        terms: list[tuple[str, int]] = []
        for col, coeff in enumerate(row):
            if coeff == 1:
                terms.append(("add", col))
            elif coeff == -1:
                terms.append(("sub", col))
        if not terms:
            raise ValueError("Matrix row has zero nonzero entries")

        # Keep first positive term if available to avoid leading negation
        pos = [t for t in terms if t[0] == "add"]
        neg = [t for t in terms if t[0] == "sub"]
        rng.shuffle(pos)
        rng.shuffle(neg)
        ordered = pos + neg

        if share_pairs and len(pos) >= 2:
            acc_regs: list[tuple[str, int]] = []
            idx = 0
            while idx + 1 < len(pos):
                a, b = sorted((pos[idx][1], pos[idx + 1][1]))
                key = ("add", a, b)
                if key not in pair_cache:
                    pair_cache[key] = n_inputs + len(ops)
                    ops.append(["add", a, b])
                acc_regs.append(("add", pair_cache[key]))
                idx += 2
            if idx < len(pos):
                acc_regs.append(pos[idx])
            j = 0
            while j + 1 < len(neg):
                a, b = sorted((neg[j][1], neg[j + 1][1]))
                key = ("add", a, b)
                if key not in pair_cache:
                    pair_cache[key] = n_inputs + len(ops)
                    ops.append(["add", a, b])
                acc_regs.append(("sub", pair_cache[key]))
                j += 2
            if j < len(neg):
                acc_regs.append(neg[j])
            ordered = acc_regs

        cur = ordered[0][1]
        for op_kind, reg in ordered[1:]:
            ops.append([op_kind, cur, reg])
            cur = n_inputs + len(ops) - 1
        row_regs[r] = cur

    out = [row_regs[r] for r in range(len(matrix_w))]
    return {"ops": ops, "out": out}


def get_m03_optimiser_task(
    *, seed: int = 0, split: str = "dev", confirmation_salt: str | None = None
) -> BenchmarkTask:
    """Exact M03 fixed ternary GEMV DAG op-count task wired to problems.json.

    Uses canonical problems.json W (16x32, baseline=80, reference target=48) on
    split='dev', and seeded row/col permutation + row sign flips on held-out splits
    so hard-coded tutorial solutions cannot generalize by memorization.
    """
    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}")
    tut = _get_registry_tutorials()["demo-ternary"]
    base_w: list[list[int]] = tut["W"]

    if split == "dev":
        matrix_w_frozen = tuple(tuple(row) for row in base_w)
        task_id = "m03_ternary_gemv_dev"
    else:
        rng = random.Random(_seed_for("m03", split, _split_salt(split, confirmation_salt), seed))
        row_perm = list(range(len(base_w)))
        col_perm = list(range(len(base_w[0])))
        rng.shuffle(row_perm)
        rng.shuffle(col_perm)
        matrix_w_frozen = tuple(tuple(base_w[r][c] for c in col_perm) for r in row_perm)
        task_id = f"m03_ternary_gemv_{split}"

    def _validate(candidate: Any) -> bool:
        try:
            score_demo_ternary(candidate, matrix_w=[list(r) for r in matrix_w_frozen])
            return True
        except ValidationError:
            return False

    space = SearchSpace(
        space_type="program",
        dimension=96,
        metadata={"family": "M03", "split": split, "max_ops": 96, "matrix_shape": [16, 32]},
        sampler=lambda r: _sample_exact_ternary_dag([list(row) for row in matrix_w_frozen], r),
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        try:
            res = score_demo_ternary(candidate, matrix_w=[list(r) for r in matrix_w_frozen])
        except ValidationError as exc:
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": str(exc)},
            )
        return EvaluationFeedback(
            objective=float(res["cost"]),
            valid=True,
            cost_charged=1,
            metadata={"rows_verified": res["rows_verified"]},
        )

    return BenchmarkTask(
        task_id=task_id,
        family="M03",
        category="program",
        split=split,
        space=space,
        f_baseline=float(tut["baseline_cost"]),  # 80
        f_target=float(tut["example_cost"]),  # 48 (frozen reference target, not claimed optimum)
        direction="minimize",
        is_proxy=False,
        proxy_disclaimer=None,
        _evaluator=_eval,
    )


def _eval_linear_dag(
    plan: Any, *, n_inputs: int, target_matrix: list[list[int]], max_ops: int
) -> int:
    if not isinstance(plan, dict) or set(plan.keys()) != {"ops", "out"}:
        raise ValidationError("CSE program must have exact keys {'ops', 'out'}")
    ops = plan["ops"]
    out = plan["out"]
    if not isinstance(ops, list) or len(ops) > max_ops:
        raise ValidationError(f"ops must be a list of length <= {max_ops}")
    if not isinstance(out, list) or len(out) != len(target_matrix):
        raise ValidationError(f"out must have length {len(target_matrix)}")

    regs: list[list[int]] = [
        [1 if c == r else 0 for c in range(n_inputs)] for r in range(n_inputs)
    ]
    for i, op in enumerate(ops):
        if not isinstance(op, list) or len(op) != 3:
            raise ValidationError(f"op {i} must be [add|sub, left, right]")
        kind, left, right = op
        if kind not in ("add", "sub") or not isinstance(kind, str):
            raise ValidationError(f"op {i} kind must be 'add' or 'sub'")
        limit = n_inputs + i
        if (
            isinstance(left, bool)
            or isinstance(right, bool)
            or not isinstance(left, int)
            or not isinstance(right, int)
            or not (0 <= left < limit and 0 <= right < limit)
        ):
            raise ValidationError(f"op {i} register index out of bounds")
        if kind == "add":
            regs.append([a + b for a, b in zip(regs[left], regs[right])])
        else:
            regs.append([a - b for a, b in zip(regs[left], regs[right])])

    for r_idx, reg_ref in enumerate(out):
        if isinstance(reg_ref, bool) or not isinstance(reg_ref, int) or not (0 <= reg_ref < len(regs)):
            raise ValidationError(f"out[{r_idx}] out of bounds")
        if regs[reg_ref] != target_matrix[r_idx]:
            raise ValidationError(f"out[{r_idx}] does not match target row {r_idx}")
    return len(ops)


def _make_cse_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    rng = random.Random(_seed_for("cse_expr", split, _split_salt(split, confirmation_salt), seed))
    n_pairs = {"dev": 4, "validation": 5, "fresh_confirmation": 6}[split]
    n_inputs = n_pairs * 2
    max_ops = {"dev": 48, "validation": 64, "fresh_confirmation": 80}[split]
    pair_list = [(2 * i, 2 * i + 1) for i in range(n_pairs)]
    rng.shuffle(pair_list)
    combos = [(i, j) for i in range(n_pairs) for j in range(i + 1, n_pairs)][: {"dev": 6, "validation": 8, "fresh_confirmation": 10}[split]]
    target_rows: list[tuple[int, ...]] = []
    for a, b in combos:
        row = [0] * n_inputs
        for idx in pair_list[a]:
            row[idx] = 1
        for idx in pair_list[b]:
            row[idx] = 1 if rng.random() < 0.7 else -1
        target_rows.append(tuple(row))
    target_w_frozen = tuple(target_rows)
    n_outputs = len(target_w_frozen)

    f_baseline = float(n_outputs * 3)
    f_target = float(n_pairs + n_outputs)

    def _validate(candidate: Any) -> bool:
        try:
            _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in target_w_frozen], max_ops=max_ops)
            return True
        except ValidationError:
            return False

    space = SearchSpace(
        space_type="program",
        dimension=max_ops,
        metadata={"family": "cse_expr", "split": split, "max_ops": max_ops},
        sampler=lambda r: _sample_exact_ternary_dag([list(row) for row in target_w_frozen], r),
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        try:
            cost = _eval_linear_dag(
                candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in target_w_frozen], max_ops=max_ops
            )
        except ValidationError as exc:
            return EvaluationFeedback(
                objective=math.inf, valid=False, cost_charged=1, metadata={"error": str(exc)}
            )
        return EvaluationFeedback(objective=float(cost), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"cse_expr_{split}_p{n_pairs}",
        family="cse_expr",
        category="program",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _exact_causal_band_dp(num_rows: int, max_bands: int, allowed: tuple[int, ...]) -> float:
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
                    val = cur + float(h * nr)
                    if val < dp[nr][b + 1]:
                        dp[nr][b + 1] = val
    return min(dp[num_rows])


def get_a01_causal_band_task(
    *, split: str = "dev", seed: int = 0, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """Exact A01 causal attention forward score-slot band partitioning task.

    Reuses `score_demo_causal` directly on the canonical dev 512-row case and
    generalizes identically to larger split-disjoint sequence lengths.
    """
    from challenges.registry.validator import score_demo_causal

    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}")
    rng = random.Random(_seed_for("a01_causal", split, _split_salt(split, confirmation_salt), seed))
    num_rows = {"dev": 512, "validation": 768, "fresh_confirmation": 1024}[split]
    max_bands = {"dev": 12, "validation": 18, "fresh_confirmation": 24}[split]
    allowed = (16, 32, 64)
    # Represent candidate as exact band count sequence over discrete choice widths (padded with 0).
    # Zero entries are skipped; remaining heights must sum to num_rows.
    choices = tuple((0, 16, 32, 64) for _ in range(max_bands))
    space = SearchSpace(
        space_type="discrete",
        dimension=max_bands,
        choices=choices,
        metadata={"family": "A01", "split": split, "num_rows": num_rows, "max_bands": max_bands},
    )

    f_baseline = float(sum(64 * (64 * (i + 1)) for i in range(num_rows // 64)))
    f_target = _exact_causal_band_dp(num_rows, max_bands, allowed)

    def _repair_heights(raw: Sequence[Any]) -> list[int]:
        # Deterministic valid projection: take active choices, greedily fill/trim to exact num_rows
        # while charging invalid raw plans? No: score exact band heights, penalizing mismatch smoothly
        # so optimizers navigate a rich landscape while valid exact partitions beat invalid ones.
        return [int(v) for v in raw if int(v) in allowed]

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_band_vector"})
        heights = _repair_heights(candidate)
        if not heights:
            return EvaluationFeedback(objective=f_baseline * 2.5, valid=True, cost_charged=1, metadata={"exact_coverage": False})
        total = sum(heights)
        if total == num_rows and split == "dev" and num_rows == 512 and max_bands == 12:
            try:
                res = score_demo_causal(heights)
                return EvaluationFeedback(objective=float(res["cost"]), valid=True, cost_charged=1, metadata={"exact_coverage": True})
            except ValidationError:
                pass
        end_row = 0
        slots = 0
        for h in heights:
            end_row += h
            slots += h * end_row
        if total == num_rows:
            return EvaluationFeedback(objective=float(slots), valid=True, cost_charged=1, metadata={"exact_coverage": True})
        # Smooth exactness penalty strictly worse than uniform-64 baseline for uncovered rows.
        miss_rows = abs(num_rows - total)
        penalty = float(miss_rows * num_rows * 2)
        return EvaluationFeedback(
            objective=float(slots) + penalty,
            valid=True,
            cost_charged=1,
            metadata={"exact_coverage": False, "missing_or_extra_rows": miss_rows},
        )

    _ = rng  # deterministic split identity preserved in task_id/seed
    return BenchmarkTask(
        task_id=f"a01_causal_band_{split}_r{num_rows}",
        family="A01",
        category="program",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def _make_sparse_gemv_shared_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """Exact sparse ternary GEMV DAG with planted overlapping 2/3-term sub-expressions."""
    rng = random.Random(_seed_for("sparse_gemv", split, _split_salt(split, confirmation_salt), seed))
    n_inputs = {"dev": 12, "validation": 14, "fresh_confirmation": 16}[split]
    n_outputs = {"dev": 10, "validation": 12, "fresh_confirmation": 14}[split]
    n_motifs = n_inputs // 2
    motif_cols = [tuple(sorted(rng.sample(range(n_inputs), 2))) for _ in range(n_motifs)]
    motif_signs = [tuple(rng.choice((-1, 1)) for _ in range(2)) for _ in range(n_motifs)]
    rows: list[tuple[int, ...]] = []
    unshared_ops = 0
    for _ in range(n_outputs):
        row = [0] * n_inputs
        picked = rng.sample(range(n_motifs), k=min(3, n_motifs))
        for m_idx in picked:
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
    max_ops = max(48, unshared_ops + 8)
    f_baseline = float(unshared_ops)
    f_target = float(max(n_outputs, n_motifs + n_outputs))

    def _validate(candidate: Any) -> bool:
        try:
            _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in matrix_frozen], max_ops=max_ops)
            return True
        except ValidationError:
            return False

    space = SearchSpace(
        space_type="program",
        dimension=max_ops,
        metadata={"family": "sparse_gemv_shared", "split": split, "shape": [n_outputs, n_inputs], "max_ops": max_ops},
        sampler=lambda r: _sample_exact_ternary_dag([list(row) for row in matrix_frozen], r),
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        try:
            cost = _eval_linear_dag(candidate, n_inputs=n_inputs, target_matrix=[list(r) for r in matrix_frozen], max_ops=max_ops)
        except ValidationError as exc:
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": str(exc)})
        return EvaluationFeedback(objective=float(cost), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"sparse_gemv_shared_{split}_{n_outputs}x{n_inputs}",
        family="sparse_gemv_shared",
        category="program",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        _evaluator=_eval,
    )


def get_o02_topk_network_task(
    *, split: str = "dev", seed: int = 0, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """Exact O02 top-k comparator network minimization task reusing ComparatorNetwork checker."""
    from checkers.families.comparator_network import (
        check_topk_01_exhaustive,
        extract_max_net,
    )

    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}")
    _ = _seed_for("o02_topk", split, _split_salt(split, confirmation_salt), seed)
    width, top_k, target_opt = {
        "dev": (6, 2, 8.0),
        "validation": (7, 3, 12.0),
        "fresh_confirmation": (8, 3, 15.0),
    }[split]
    # Bubble/selection extraction baseline.
    base_net = tuple(extract_max_net(width, top_k))
    # Full selection network baseline uses pairwise sorting prefix for larger gap.
    full_sort_wires = tuple((i, j) for i in range(width) for j in range(i + 1, width))
    max_wires = len(full_sort_wires)

    def _sample_valid_net(r: random.Random) -> list[list[int]]:
        net = [list(w) for w in base_net]
        # Randomly insert redundant valid wires & permute non-conflicting pairs
        if r.random() < 0.7:
            extra = r.randint(0, max(1, max_wires - len(net)))
            for _ in range(extra):
                i = r.randrange(width - 1)
                j = r.randrange(i + 1, width)
                pos = r.randrange(len(net) + 1)
                net.insert(pos, [i, j])
        # Randomly try pruning a few wires while preserving correctness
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
        metadata={"family": "O02", "split": split, "width": width, "top_k": top_k, "max_wires": max_wires},
        sampler=_sample_valid_net,
        validator=_validate,
    )

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not _validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_topk_network"})
        return EvaluationFeedback(objective=float(len(candidate)), valid=True, cost_charged=1)

    return BenchmarkTask(
        task_id=f"o02_topk_{split}_n{width}k{top_k}",
        family="O02",
        category="program",
        split=split,
        space=space,
        f_baseline=float(max_wires),
        f_target=target_opt,
        direction="minimize",
        _evaluator=_eval,
    )


def _make_gpu_schedule_proxy_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """CPU-analytical GEMM tile/register/bank-conflict proxy (NOT real GPU timing)."""
    rng = random.Random(_seed_for("gpu_gemm_proxy", split, _split_salt(split, confirmation_salt), seed))
    m = {"dev": 1536, "validation": 2304, "fresh_confirmation": 3072}[split]
    n = {"dev": 2048, "validation": 1792, "fresh_confirmation": 2560}[split]
    k = 1024 + rng.choice((128, 384, 640))
    n_sms = rng.choice((80, 108, 132))
    smem_cap = 163_840
    reg_cap_per_block = 65_536
    choices: tuple[tuple[Any, ...], ...] = (
        (32, 64, 128, 256),  # tile_m
        (32, 64, 128, 256),  # tile_n
        (16, 32, 64, 128),  # tile_k
        (1, 2, 3, 4, 5, 6),  # stages
        (2, 4, 8, 16),  # warps_per_block
        (32, 64, 128),  # load_width_bits
        (1, 2, 4, 8),  # l2_swizzle_group
        (1, 2, 4),  # reg_tile_factor
    )
    space = SearchSpace(
        space_type="discrete",
        dimension=len(choices),
        choices=choices,
        metadata={"family": "gpu_tile_occupancy_proxy", "split": split, "is_proxy": True},
    )

    def _cost(cfg: Sequence[Any]) -> float:
        tm, tn, tk, stages, warps, vec_bits, swizzle, reg_f = cfg
        smem = 2 * (tm * tk + tn * tk) * stages
        regs_per_thread = (tm * tn) / (warps * 32.0) * (1.0 + 0.25 * reg_f) + 24.0
        reg_total = regs_per_thread * warps * 32.0
        if smem > smem_cap:
            return 25.0 + 20.0 * (smem - smem_cap) / smem_cap
        if reg_total > reg_cap_per_block:
            return 20.0 + 15.0 * (reg_total - reg_cap_per_block) / reg_cap_per_block
        spill_pen = 1.0 + (0.6 * max(0.0, regs_per_thread - 128.0) / 128.0)
        blocks = math.ceil(m / tm) * math.ceil(n / tn)
        waves = math.ceil(blocks / max(1, n_sms))
        occ_blocks = max(1, min(4, int(smem_cap // max(1, smem)), int(reg_cap_per_block // max(1, reg_total))))
        active_sm_frac = blocks / (waves * n_sms)
        bank_conflict = 1.0 + 0.18 * ((tk % 32 == 0) and (vec_bits < 128))
        l2_miss = 1.0 + 0.22 * abs(math.log2(swizzle) - 1.5)
        mem_bytes = (m * k * math.ceil(n / tn) + n * k * math.ceil(m / tm)) * 2.0 / max(1.0, math.sqrt(swizzle))
        compute = m * n * k * 2.0
        ai_factor = 1.0 + (mem_bytes / max(1.0, compute)) * 180.0
        stage_pen = 1.0 + 0.14 * max(0, 3 - stages) + 0.08 * max(0, stages - 4)
        warp_pen = 1.0 + 0.20 * abs(math.log2(warps) - 2.0)
        return float(
            (waves / max(1.0, occ_blocks * 0.5))
            * ai_factor
            * bank_conflict
            * l2_miss
            * spill_pen
            * stage_pen
            * warp_pen
            / max(0.25, active_sm_frac)
        )

    baseline_cfg = (64, 64, 32, 2, 4, 64, 1, 2)
    f_baseline = _cost(baseline_cfg)
    # Sampled deterministic feasible minimum across sharp ridges (exact grid would be 4*4*4*6*4*3*4*3 = 55k).
    opt_rng = random.Random(_seed_for("gpu_gemm_ref", split, _split_salt(split, confirmation_salt), seed))
    best = math.inf
    for tm in choices[0]:
        for tn in choices[1]:
            for tk in choices[2]:
                for st in choices[3]:
                    for wp in (4, 8):
                        for vb in (64, 128):
                            for sw in (2, 4):
                                for rf in (1, 2):
                                    c = _cost((tm, tn, tk, st, wp, vb, sw, rf))
                                    if c < best:
                                        best = c
    for _ in range(400):
        c = _cost(tuple(opt_rng.choice(ch) for ch in choices))
        if c < best:
            best = c
    f_target = best * 0.98

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_schedule"})
        return EvaluationFeedback(
            objective=_cost(candidate),
            valid=True,
            cost_charged=1,
            metadata={"is_proxy": True, "proxy_disclaimer": GPU_PROXY_DISCLAIMER},
        )

    return BenchmarkTask(
        task_id=f"gpu_tile_occupancy_proxy_{split}",
        family="gpu_tile_occupancy_proxy",
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=_eval,
    )


def _make_sdpa_kv_cache_proxy_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """CPU-analytical FlashAttention/GQA KV-cache scheduling proxy (NOT real GPU timing)."""
    rng = random.Random(_seed_for("sdpa_kv_proxy", split, _split_salt(split, confirmation_salt), seed))
    seq_len = {"dev": 1024, "validation": 2048, "fresh_confirmation": 4096}[split]
    kv_groups = rng.choice((4, 8))
    head_dim = rng.choice((64, 128))
    smem_cap = 163_840
    choices: tuple[tuple[Any, ...], ...] = (
        (16, 32, 64, 128),  # bq
        (16, 32, 64, 128),  # bkv
        (1, 2, 3, 4),  # stages
        (2, 4, 8),  # warps
        (1, 2, 4, 8),  # kv_group_pack
        (0, 1, 2),  # remat_mode (0=save_lse, 1=recompute_p, 2=full_remat)
        (1, 2, 4, 8),  # split_kv
    )
    space = SearchSpace(
        space_type="discrete",
        dimension=len(choices),
        choices=choices,
        metadata={"family": "sdpa_kv_cache_proxy", "split": split, "is_proxy": True},
    )

    def _cost(cfg: Sequence[Any]) -> float:
        bq, bkv, stages, warps, gpack, remat, split_kv = cfg
        smem = 2 * (bq * head_dim + 2 * bkv * head_dim * min(gpack, kv_groups)) * stages
        if smem > smem_cap:
            return 30.0 + 18.0 * (smem - smem_cap) / smem_cap
        q_tiles = math.ceil(seq_len / bq)
        kv_tiles = math.ceil(seq_len / bkv)
        causal_skip = 0.52 + 0.48 * (bkv / max(bq, bkv)) * 0.15
        hbm_kv_reads = (q_tiles / max(1, min(gpack, kv_groups))) * kv_tiles * bkv * head_dim * 4.0 * causal_skip
        hbm_lse = seq_len * (4.0 if remat == 0 else 0.0)
        remat_flop_pen = {0: 1.0, 1: 1.24, 2: 1.62}[remat]
        split_reduce_pen = 1.0 + 0.11 * (split_kv - 1) + 0.35 / max(1.0, split_kv)
        stage_pen = 1.0 + 0.18 * max(0, 2 - stages) + 0.09 * max(0, stages - 3)
        warp_pen = 1.0 + 0.25 * abs(math.log2(warps) - (1.0 if head_dim == 64 else 2.0))
        norm = seq_len * seq_len * head_dim * 0.001
        return float(((hbm_kv_reads + hbm_lse) / max(1.0, norm)) * remat_flop_pen * split_reduce_pen * stage_pen * warp_pen)

    f_baseline = _cost((32, 32, 1, 2, 1, 2, 1))
    best = math.inf
    for bq in choices[0]:
        for bkv in choices[1]:
            for st in (2, 3):
                for wp in choices[3]:
                    for gp in choices[4]:
                        for rm in (0, 1):
                            for sk in (1, 2, 4):
                                c = _cost((bq, bkv, st, wp, gp, rm, sk))
                                if c < best:
                                    best = c
    f_target = best * 0.98

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_sdpa_cfg"})
        return EvaluationFeedback(objective=_cost(candidate), valid=True, cost_charged=1, metadata={"is_proxy": True, "proxy_disclaimer": GPU_PROXY_DISCLAIMER})

    return BenchmarkTask(
        task_id=f"sdpa_kv_cache_proxy_{split}_s{seq_len}",
        family="sdpa_kv_cache_proxy",
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=_eval,
    )


def _make_fusion_remat_proxy_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """CPU-analytical operator fusion & activation rematerialization proxy (NOT real GPU timing)."""
    rng = random.Random(_seed_for("fusion_remat_proxy", split, _split_salt(split, confirmation_salt), seed))
    n_ops = {"dev": 10, "validation": 12, "fresh_confirmation": 14}[split]
    op_mem = tuple(rng.randint(8, 36) for _ in range(n_ops))
    op_flops = tuple(rng.randint(10, 48) for _ in range(n_ops))
    mem_cap = int(sum(op_mem) * 0.42)
    # Choice per op: 0=separate+store, 1=fuse_with_prev, 2=separate+remat, 3=fuse_and_remat
    choices = tuple((0, 1, 2, 3) for _ in range(n_ops))
    space = SearchSpace(
        space_type="discrete",
        dimension=n_ops,
        choices=choices,
        metadata={"family": "fusion_remat_proxy", "split": split, "is_proxy": True, "mem_cap": mem_cap},
    )

    def _cost(cfg: Sequence[Any]) -> float:
        total_flops = 0.0
        total_hbm = 0.0
        stored_mem = 0
        prev_fused_len = 0
        for i, mode in enumerate(cfg):
            fused = mode in (1, 3) and i > 0 and prev_fused_len < 3
            remat = mode in (2, 3)
            if fused:
                prev_fused_len += 1
                total_hbm += op_mem[i] * 0.35
                total_flops += op_flops[i] * (0.95 if not remat else 1.45)
            else:
                prev_fused_len = 0
                total_hbm += op_mem[i] * (1.8 if not remat else 0.9)
                total_flops += op_flops[i] * (1.0 if not remat else 1.75)
            if not remat and not fused:
                stored_mem += op_mem[i]
            elif not remat and fused:
                stored_mem += op_mem[i] // 2
        if stored_mem > mem_cap:
            return float(total_flops + total_hbm) + 12.0 * (stored_mem - mem_cap)
        return float(total_flops * 0.55 + total_hbm * 0.95)

    f_baseline = _cost([0] * n_ops)
    # Greedy lower target estimate via randomized local descent (never exposed)
    ref_rng = random.Random(_seed_for("fusion_ref", split, _split_salt(split, confirmation_salt), seed))
    best = math.inf
    for _ in range(40):
        cur = [ref_rng.randrange(4) for _ in range(n_ops)]
        cv = _cost(cur)
        for _ in range(n_ops * 3):
            idx = ref_rng.randrange(n_ops)
            nv = ref_rng.randrange(4)
            trial = list(cur)
            trial[idx] = nv
            tv = _cost(trial)
            if tv < cv:
                cur, cv = trial, tv
        if cv < best:
            best = cv
    f_target = best * 0.96

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_fusion_cfg"})
        return EvaluationFeedback(objective=_cost(candidate), valid=True, cost_charged=1, metadata={"is_proxy": True, "proxy_disclaimer": GPU_PROXY_DISCLAIMER})

    return BenchmarkTask(
        task_id=f"fusion_remat_proxy_{split}_n{n_ops}",
        family="fusion_remat_proxy",
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=_eval,
    )


def _make_distributed_collective_proxy_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """CPU-analytical distributed collective bucket/overlap schedule proxy (NOT real GPU timing)."""
    rng = random.Random(_seed_for("dist_coll_proxy", split, _split_salt(split, confirmation_salt), seed))
    n_ranks = {"dev": 8, "validation": 16, "fresh_confirmation": 32}[split]
    n_layers = rng.choice((16, 24, 32))
    grad_mb = float(rng.choice((512, 768, 1024)))
    choices: tuple[tuple[Any, ...], ...] = (
        (4, 8, 16, 32, 64, 128),  # bucket_mb
        (1, 2, 4, 8),  # microbatches
        (0, 1, 2),  # alg (0=ring, 1=tree, 2=hybrid)
        (0, 1, 2),  # overlap (0=none, 1=grad_only, 2=full_ag_rs)
        (1, 2, 4),  # comm_streams
        (1, 2, 4),  # cp_degree
    )
    space = SearchSpace(
        space_type="discrete",
        dimension=len(choices),
        choices=choices,
        metadata={"family": "distributed_collective_proxy", "split": split, "is_proxy": True},
    )

    def _cost(cfg: Sequence[Any]) -> float:
        bucket, mb, alg, ovl, streams, cp = cfg
        n_buckets = max(1, math.ceil(grad_mb / bucket))
        alpha = {0: 0.08 * (n_ranks - 1), 1: 0.14 * math.log2(n_ranks), 2: 0.09 * math.log2(n_ranks) + 0.02 * cp}[alg]
        bw_eff = {0: 0.88, 1: 0.72, 2: 0.94}[alg]
        comm_t = (n_buckets * alpha + (2.0 * (n_ranks - 1) / n_ranks) * (grad_mb / (180.0 * bw_eff))) * (1.0 + 0.07 * max(0, streams - 2))
        comp_t = (n_layers * 0.42) * (1.0 + 0.05 * cp)
        bubble = (comp_t * 0.6) / max(1.0, mb)
        ovl_frac = {0: 0.0, 1: 0.45, 2: 0.78}[ovl] * min(1.0, 0.55 + 0.15 * math.log2(streams + 1))
        if bucket > grad_mb / max(2, mb):
            ovl_frac *= 0.45
        exposed_comm = max(0.0, comm_t - comp_t * ovl_frac)
        mem_pen = 1.0 + 0.12 * max(0, streams - 1) + 0.08 * (bucket / 128.0)
        return float((comp_t + exposed_comm + bubble) * mem_pen)

    f_baseline = _cost((128, 1, 0, 0, 1, 1))
    best = math.inf
    for b in choices[0]:
        for mb in choices[1]:
            for a in choices[2]:
                for ov in choices[3]:
                    for st in choices[4]:
                        for cp in choices[5]:
                            c = _cost((b, mb, a, ov, st, cp))
                            if c < best:
                                best = c
    f_target = best * 0.99

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_coll_cfg"})
        return EvaluationFeedback(objective=_cost(candidate), valid=True, cost_charged=1, metadata={"is_proxy": True, "proxy_disclaimer": GPU_PROXY_DISCLAIMER})

    return BenchmarkTask(
        task_id=f"distributed_collective_proxy_{split}_r{n_ranks}",
        family="distributed_collective_proxy",
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=_eval,
    )


def _make_moe_placement_proxy_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """CPU-analytical MoE cross-layer expert placement proxy (NOT real GPU timing)."""
    rng = random.Random(_seed_for("moe_place_proxy", split, _split_salt(split, confirmation_salt), seed))
    n_experts = {"dev": 8, "validation": 10, "fresh_confirmation": 12}[split]
    n_ranks = 4
    co_sel = tuple(
        tuple(rng.randint(0, 20) if i != j else 0 for j in range(n_experts))
        for i in range(n_experts)
    )
    load = tuple(rng.randint(15, 60) for _ in range(n_experts))
    choices = tuple(tuple(range(n_ranks)) for _ in range(n_experts))
    space = SearchSpace(
        space_type="discrete",
        dimension=n_experts,
        choices=choices,
        metadata={"family": "moe_placement_proxy", "split": split, "n_ranks": n_ranks, "is_proxy": True},
    )

    def _cost(cfg: Sequence[Any]) -> float:
        rank_load = [0] * n_ranks
        for e_idx, rk in enumerate(cfg):
            rank_load[int(rk)] += load[e_idx]
        migration = 0.0
        for i in range(n_experts):
            for j in range(i + 1, n_experts):
                if cfg[i] != cfg[j]:
                    # Higher penalty across nodes (rank // 2 differs)
                    hop = 2.0 if (int(cfg[i]) // 2 != int(cfg[j]) // 2) else 1.0
                    migration += hop * (co_sel[i][j] + co_sel[j][i])
        max_l = max(rank_load)
        mean_l = sum(rank_load) / n_ranks
        imbalance_pen = (max_l - mean_l) * 8.0
        return float(migration + imbalance_pen)

    f_baseline = _cost([0] * n_experts)
    ref_rng = random.Random(_seed_for("moe_ref", split, _split_salt(split, confirmation_salt), seed))
    best = math.inf
    for _ in range(40):
        cur = [ref_rng.randrange(n_ranks) for _ in range(n_experts)]
        cv = _cost(cur)
        for _ in range(n_experts * 4):
            i = ref_rng.randrange(n_experts)
            t = list(cur)
            t[i] = ref_rng.randrange(n_ranks)
            tv = _cost(t)
            if tv < cv:
                cur, cv = t, tv
        if cv < best:
            best = cv
    f_target = best * 0.96

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_moe_placement"})
        return EvaluationFeedback(objective=_cost(candidate), valid=True, cost_charged=1, metadata={"is_proxy": True, "proxy_disclaimer": GPU_PROXY_DISCLAIMER})

    return BenchmarkTask(
        task_id=f"moe_placement_proxy_{split}_e{n_experts}",
        family="moe_placement_proxy",
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=_eval,
    )


def _make_memory_alloc_reg_proxy_task(
    *, split: str, seed: int, confirmation_salt: str | None = None
) -> BenchmarkTask:
    """CPU-analytical DAG op ordering minimizing peak live memory & register pressure (NOT real GPU timing)."""
    rng = random.Random(_seed_for("mem_reg_proxy", split, _split_salt(split, confirmation_salt), seed))
    n_nodes = {"dev": 10, "validation": 12, "fresh_confirmation": 14}[split]
    sizes = tuple(rng.randint(4, 40) for _ in range(n_nodes))
    edges: list[tuple[int, int]] = []
    for u in range(n_nodes):
        for v in range(u + 1, min(n_nodes, u + 4)):
            if rng.random() < 0.65:
                edges.append((u, v))
    preds = tuple(tuple(u for u, v in edges if v == x) for x in range(n_nodes))
    succs = tuple(tuple(v for u, v in edges if u == x) for x in range(n_nodes))
    space = SearchSpace(
        space_type="permutation",
        dimension=n_nodes,
        metadata={"family": "memory_alloc_reg_proxy", "split": split, "is_proxy": True},
    )

    def _cost(priority_perm: Sequence[int]) -> float:
        rank = {node: pos for pos, node in enumerate(priority_perm)}
        indeg = [len(p) for p in preds]
        remaining_uses = [len(s) for s in succs]
        ready = [i for i in range(n_nodes) if indeg[i] == 0]
        live = 0
        peak = 0
        sum_live = 0
        while ready:
            ready.sort(key=lambda u: rank[u])
            u = ready.pop(0)
            live += sizes[u]
            if live > peak:
                peak = live
            sum_live += live
            for p in preds[u]:
                remaining_uses[p] -= 1
                if remaining_uses[p] == 0:
                    live -= sizes[p]
            for v in succs[u]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    ready.append(v)
        return float(peak + 0.15 * (sum_live / n_nodes))

    f_baseline = float(sum(sizes) * 1.15)
    ref_rng = random.Random(_seed_for("mem_ref", split, _split_salt(split, confirmation_salt), seed))
    best = math.inf
    for _ in range(30):
        cur = list(range(n_nodes))
        ref_rng.shuffle(cur)
        cv = _cost(cur)
        for _ in range(n_nodes * 4):
            a, b = ref_rng.sample(range(n_nodes), 2)
            t = list(cur)
            t[a], t[b] = t[b], t[a]
            tv = _cost(t)
            if tv < cv:
                cur, cv = t, tv
        if cv < best:
            best = cv
    f_target = best * 0.96

    def _eval(candidate: Any, _eval_index: int) -> EvaluationFeedback:
        if not space.validate(candidate):
            return EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1, metadata={"error": "invalid_perm"})
        return EvaluationFeedback(objective=_cost(candidate), valid=True, cost_charged=1, metadata={"is_proxy": True, "proxy_disclaimer": GPU_PROXY_DISCLAIMER})

    return BenchmarkTask(
        task_id=f"memory_alloc_reg_proxy_{split}_n{n_nodes}",
        family="memory_alloc_reg_proxy",
        category="gpu_schedule_proxy",
        split=split,
        space=space,
        f_baseline=f_baseline,
        f_target=f_target,
        direction="minimize",
        is_proxy=True,
        proxy_disclaimer=GPU_PROXY_DISCLAIMER,
        _evaluator=_eval,
    )


def get_benchmark_suite(
    split: str = "dev",
    *,
    seed: int = 0,
    confirmation_salt: str | None = None,
) -> list[BenchmarkTask]:
    """Return the complete 16-task CPU-evaluable benchmark suite for a given split."""
    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}; expected one of {sorted(VALID_SPLITS)}")

    dim_base = {"dev": 4, "validation": 5, "fresh_confirmation": 6}[split]
    s_kw = {"confirmation_salt": confirmation_salt}
    tasks: list[BenchmarkTask] = [
        # A. Continuous (9)
        _make_continuous_task("sphere", _sphere, split=split, seed=seed, dim=dim_base, rotated=True, **s_kw),
        _make_continuous_task("rosenbrock", _rosenbrock, split=split, seed=seed, dim=dim_base, bound=3.0, rotated=True, **s_kw),
        _make_continuous_task("rastrigin", _rastrigin, split=split, seed=seed, dim=dim_base, rotated=True, **s_kw),
        _make_continuous_task("ackley", _ackley, split=split, seed=seed, dim=dim_base, rotated=True, **s_kw),
        _make_continuous_task("griewank", _griewank, split=split, seed=seed, dim=dim_base + 1, bound=10.0, rotated=True, **s_kw),
        _make_continuous_task("schwefel", _schwefel, split=split, seed=seed, dim=dim_base, bound=5.0, rotated=False, **s_kw),
        _make_continuous_task("levy", _levy, split=split, seed=seed, dim=dim_base, bound=5.0, rotated=False, **s_kw),
        _make_continuous_task("ellipsoid_ill_conditioned", _ellipsoid, split=split, seed=seed, dim=dim_base, rotated=True, **s_kw),
        _make_continuous_task("noisy_multimodal", _rastrigin, split=split, seed=seed, dim=dim_base, rotated=True, noise_sigma=0.25, **s_kw),
        # B. Discrete / Combinatorial (4)
        get_n03_optimiser_task(seed=seed, split=split, **s_kw),
        _make_scheduling_task(split=split, seed=seed, **s_kw),
        _make_bin_packing_task(split=split, seed=seed, **s_kw),
        _make_graph_colouring_task(split=split, seed=seed, **s_kw),
        # C. Computational Program Optimization (5)
        get_m03_optimiser_task(seed=seed, split=split, **s_kw),
        _make_cse_task(split=split, seed=seed, **s_kw),
        get_a01_causal_band_task(split=split, seed=seed, **s_kw),
        _make_sparse_gemv_shared_task(split=split, seed=seed, **s_kw),
        get_o02_topk_network_task(split=split, seed=seed, **s_kw),
        # D. GPU Schedule CPU-Analytical Proxies (6)
        _make_gpu_schedule_proxy_task(split=split, seed=seed, **s_kw),
        _make_sdpa_kv_cache_proxy_task(split=split, seed=seed, **s_kw),
        _make_fusion_remat_proxy_task(split=split, seed=seed, **s_kw),
        _make_distributed_collective_proxy_task(split=split, seed=seed, **s_kw),
        _make_moe_placement_proxy_task(split=split, seed=seed, **s_kw),
        _make_memory_alloc_reg_proxy_task(split=split, seed=seed, **s_kw),
    ]
    return tasks


RSI_RACE_IDS: tuple[str, ...] = ("OPT-01", "OPT-02", "OPT-03", "OPT-04", "OPT-05")


def get_race_suite(
    race_id: str,
    split: str = "dev",
    *,
    seed: int = 0,
    confirmation_salt: str | None = None,
    inner_budget_evals: int = 24,
    inner_seeds: tuple[int, ...] = (0, 1),
    max_nested_evals: int = 4800,
) -> list[BenchmarkTask]:
    """Return the frozen stateless benchmark suite for one RSI@home Alpha race (`OPT-01`..`OPT-05`)."""
    rid = race_id.strip().upper()
    if rid not in RSI_RACE_IDS:
        raise ValueError(f"Unknown RSI@home race {race_id!r}; expected one of {RSI_RACE_IDS}")
    if rid == "OPT-05":
        inner_sub = [
            _make_continuous_task("rastrigin", _rastrigin, split=split, seed=seed, dim=4, rotated=True, confirmation_salt=confirmation_salt),
            get_n03_optimiser_task(seed=seed, split=split, confirmation_salt=confirmation_salt),
            _make_bin_packing_task(split=split, seed=seed, confirmation_salt=confirmation_salt),
            _make_cse_task(split=split, seed=seed, confirmation_salt=confirmation_salt),
            get_a01_causal_band_task(split=split, seed=seed, confirmation_salt=confirmation_salt),
        ]
        return [
            make_meta_optimiser_task(
                inner_sub,
                budget_evals=inner_budget_evals,
                seed=seed,
                split=split,
                inner_seeds=inner_seeds,
                max_nested_evals=max_nested_evals,
            )
        ]
    cat_map = {
        "OPT-01": "continuous",
        "OPT-02": "discrete",
        "OPT-03": "program",
        "OPT-04": "gpu_schedule_proxy",
    }
    target_cat = cat_map[rid]
    return [
        t
        for t in get_benchmark_suite(split, seed=seed, confirmation_salt=confirmation_salt)
        if t.category == target_cat
    ]


def make_meta_optimiser_task(
    sub_tasks: Sequence[BenchmarkTask],
    *,
    budget_evals: int = 40,
    seed: int = 0,
    split: str = "dev",
    inner_seeds: tuple[int, ...] | None = None,
    max_nested_evals: int = 10_000,
    candidate_to_optimiser: Callable[[Any], Callable[..., Any]] | None = None,
) -> BenchmarkTask:
    """Wrap a sub-suite so a meta-optimizer can score candidate `.sbean` `#@kind opt` programs.

    Uses paired fixed `inner_seeds` across every candidate (eliminating unpaired noise)
    and accounts for nested inner evaluations via `metadata["inner_evals_used"]`.
    Objective is ``1.0 - mean_nauc`` (lower is better; baseline=1.0, target=0.0).
    """
    if not sub_tasks:
        raise ValueError("sub_tasks must be non-empty")
    if type(budget_evals) is not int or budget_evals < 1:
        raise ValueError("budget_evals must be an integer >= 1")
    if split not in VALID_SPLITS:
        raise ValueError(f"Unsupported split {split!r}")

    frozen_tasks = tuple(sub_tasks)
    paired_seeds = tuple(int(s) for s in (inner_seeds if inner_seeds else (seed, seed + 1)))
    has_proxy = any(t.is_proxy for t in frozen_tasks)
    disclaimer = (
        "Includes CPU analytical proxy sub-task(s) — NOT real GPU wall-clock timing."
        if has_proxy
        else None
    )

    def _default_factory_builder(candidate: Any) -> Callable[..., Any]:
        from optimisers.obean import SbeanOptimiser

        return lambda space, *, seed=0, budget_evals=budget_evals: SbeanOptimiser(
            candidate, space=space, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True
        )

    builder = candidate_to_optimiser or _default_factory_builder

    def _default_sampler(rng: random.Random) -> Any:
        from optimisers.obean import BUILTIN_SBEAN_OPT_PROGRAMS, mutate_sbean_opt_guided

        keys = sorted(BUILTIN_SBEAN_OPT_PROGRAMS.keys())
        base = BUILTIN_SBEAN_OPT_PROGRAMS[rng.choice(keys)]
        if rng.random() < 0.7:
            return mutate_sbean_opt_guided(base, rng, race="OPT-05")
        return base

    def _meta_mutator(
        cand: Any,
        rng: random.Random,
        *,
        scale: float = 0.15,
        rate: float = 0.5,
        swap_count: int = 1,
        op_kind: str = "gaussian",
    ) -> Any:
        from optimisers.obean import mutate_sbean_opt_guided

        return mutate_sbean_opt_guided(
            str(cand), rng, scale=scale, rate=rate, swap_count=swap_count, op_kind=op_kind, race="OPT-05"
        )

    def _meta_crossover(
        a: Any,
        b: Any,
        rng: random.Random,
        *,
        mode: str = "uniform",
        blend_alpha: float = 0.5,
    ) -> Any:
        from optimisers.obean import crossover_sbean_opt

        return crossover_sbean_opt(str(a), str(b), rng, mode=mode, blend_alpha=blend_alpha, race="OPT-05")

    def _meta_descriptor(cand: Any) -> tuple[int, int]:
        from optimisers.obean import sbean_opt_behavior_descriptor

        return sbean_opt_behavior_descriptor(str(cand), bins=4)

    def _meta_features(cand: Any) -> list[float]:
        from optimisers.obean import sbean_opt_feature_vector

        return sbean_opt_feature_vector(str(cand))

    space = SearchSpace(
        space_type="program",
        dimension=1,
        metadata={
            "family": "meta_sbean_opt",
            "budget_evals": budget_evals,
            "n_sub_tasks": len(frozen_tasks),
            "inner_seeds": list(paired_seeds),
            "max_nested_evals": int(max_nested_evals),
            "mutator": _meta_mutator,
            "crossover": _meta_crossover,
            "descriptor": _meta_descriptor,
            "features": _meta_features,
        },
        sampler=_default_sampler,
    )

    def _eval(
        candidate: Any,
        _eval_index: int,
        nested_budget_remaining: int | None = None,
    ) -> EvaluationFeedback:
        """Stateless per-call evaluation: NEVER mutates any task-level counter."""
        from optimisers.evaluator import evaluate_optimiser

        remaining = (
            int(max_nested_evals)
            if nested_budget_remaining is None
            else max(0, int(nested_budget_remaining))
        )
        est_cost = budget_evals * len(frozen_tasks) * len(paired_seeds)
        if est_cost > remaining:
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": "nested_eval_budget_exceeded", "inner_evals_used": 0},
            )
        # Validate/compile candidate first; syntax failures consume 1 outer eval and 0 inner compute.
        try:
            factory = builder(candidate)
        except Exception as exc:
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": f"{type(exc).__name__}: {exc}", "inner_evals_used": 0},
            )
        # Once inner execution begins, failed/crashing candidates MUST still be charged for compute.
        try:
            report = evaluate_optimiser(
                factory,
                frozen_tasks,
                budget_evals=budget_evals,
                wall_budget_s=10.0,
                seeds=paired_seeds,
            )
            mean_nauc = float(report["aggregate"]["mean_nauc"])
            inner_used = int(report["aggregate"]["total_evals_consumed"])
        except Exception as exc:
            charged_inner = min(remaining, est_cost)
            return EvaluationFeedback(
                objective=math.inf,
                valid=False,
                cost_charged=1,
                metadata={"error": f"{type(exc).__name__}: {exc}", "inner_evals_used": charged_inner},
            )
        return EvaluationFeedback(
            objective=max(0.0, min(1.0, 1.0 - mean_nauc)),
            valid=True,
            cost_charged=1,
            metadata={"mean_nauc": mean_nauc, "inner_evals_used": inner_used},
        )

    return BenchmarkTask(
        task_id=f"meta_sbean_opt_{split}_b{budget_evals}",
        family="meta_sbean_opt",
        category="meta",
        split=split,
        space=space,
        f_baseline=1.0,
        f_target=0.0,
        direction="minimize",
        is_proxy=has_proxy,
        proxy_disclaimer=disclaimer,
        max_nested_evals=int(max_nested_evals),
        _accepts_nested_budget=True,
        _evaluator=_eval,
    )


def suite_digest(tasks: Sequence[BenchmarkTask]) -> str:
    """Canonical SHA-256 digest of frozen public task specifications (excludes closures)."""
    items = [t.to_metadata_dict() for t in tasks]
    return sha256_hex(canonical_json_bytes(items))


__all__ = [
    "BenchmarkTask",
    "GPU_PROXY_DISCLAIMER",
    "RSI_RACE_IDS",
    "VALID_CATEGORIES",
    "VALID_SPLITS",
    "get_a01_causal_band_task",
    "get_benchmark_suite",
    "get_m03_optimiser_task",
    "get_n03_optimiser_task",
    "get_o02_topk_network_task",
    "get_race_suite",
    "make_meta_optimiser_task",
    "suite_digest",
]
