# Race to Zero · Optimiser Benchmark Suite & Evaluation Contract

This document defines the open-source licence audit, evaluation protocol, frozen normalisation math, and anti-reward-hacking controls for Race to Zero's CPU-evaluable optimiser benchmark suite (`optimisers/benchmarks.py` and `optimisers/evaluator.py`).

> **Scope & honesty notice:** This suite evaluates **optimisation algorithms** across synthetic continuous, discrete/combinatorial, exact computational program (`N03`, `M03`, CSE), meta-optimisation, and explicitly labelled CPU-analytical GPU-schedule **proxy** tasks. Proxy scores are **never** real GPU wall-clock measurements and never earn hardware speed claims or proved records.

## 1. Upstream Open-Suite Licence & Design Audit

All three established suites below were checked for repository licence status during design. Zero code, data tables, or binaries were copied from any upstream repository into Race to Zero.

| Suite | Upstream Repository | Verified Licence | What We Adopt Conceptually | Why Race to Zero Implements Clean Zero-Dependency Contracts |
|---|---|---|---|---|
| **COCO / BBOB** | `https://github.com/numbbo/coco` | **BSD-3-Clause** (verified via GitHub search; note minor third-party AVL tree exception) | Shifted/rotated continuous function families (Sphere, Rosenbrock, Rastrigin, Ackley, Griewank, Schwefel, Ellipsoid), ill-conditioning, fixed target/budget perspectives, instance variation to block memorisation. | Avoids C/native build toolchain and external dependencies; keeps pure-stdlib CPU reproducibility and pairs continuous tasks with Race to Zero's discrete and exact-program families (`N03`, `M03`). |
| **IOHprofiler** | `https://github.com/IOHprofiler/IOHexperimenter` | **BSD-3-Clause** (verified via GitHub search) | Separation of problem instance transforms from algorithm state, any-time improvement curves, clean split between discrete/pseudo-Boolean and continuous landscapes, reproducible seeded logging. | Avoids C++/pybind11 dependencies and keeps the evaluator small, auditable, and strictly isolated behind private closure state so optimisers cannot inspect hidden optima. |
| **Nevergrad** | `https://github.com/facebookresearch/nevergrad` | **MIT** (verified via GitHub search) | Unified ask/tell budget-limited black-box evaluation discipline, multi-seed statistical comparisons, explicit distinction between noisy vs deterministic tasks, and tracking invalid/out-of-bounds proposals. | Keeps zero external pip dependencies (no NumPy/SciPy required), enforces Race to Zero's strict anti-reward-hacking budget charging on invalid proposals, and plugs directly into exact `problems.json` verifiers (`M03`, `N03`). |

All benchmark implementations in `optimisers/benchmarks.py` and `optimisers/evaluator.py` are original Apache-2.0 Python standard-library code. No upstream revision SHA is needed because no upstream code or data is imported.

## 2. Benchmark Categories & Split Discipline

Every task belongs to exactly one split: `dev`, `validation`, or `fresh_confirmation`. Splits use **independent deterministic seed namespaces** producing disjoint shift vectors, orthogonal rotation matrices (Householder/Gram-Schmidt), dimension variations, and representation permutations:

| Category | Families | Representative Objective & Transforms | Proxy? |
|---|---|---|---|
| `continuous` | Sphere, Rosenbrock, Rastrigin, Ackley, Griewank, Schwefel, Levy, Ill-Conditioned Ellipsoid, Noisy Multimodal | Deterministic seeded shift vector `s`, orthogonal rotation `R` (where applicable), varying dimensions per split, and hash-keyed reproducible evaluation noise for noisy tasks. | No |
| `discrete` | Exact `N03` 8-row LRU cache ordering (`problems.json`, 21 → 12), Scheduling / Makespan Assignment, Bin Packing, Graph Colouring | Row-index / item / job / vertex permutations per split where applicable; exact `N03` anchors to the frozen 8-row practice matrix in `challenges/registry/problems.json`. | No |
| `program` | Exact `M03` fixed ternary GEMV DAG (`problems.json`, 80 → verified `< 80`), Arithmetic Expression CSE Simplification | Exact symbolic coefficient verification for `M03` against matrix `W` (no approximations, strict earlier-register acyclicity, `<= 96` ops); CSE simplification verifies exact symbolic polynomial/linear equivalence. | No |
| `gpu_schedule_proxy` | Analytical Tile & Occupancy Cost Proxy | Models wave quantisation, shared-memory footprint, register pressure, and L2 reuse analytically on CPU. Tagged `is_proxy: true` with mandatory disclaimer. | **Yes** — CPU analytical proxy only, NOT real GPU wall-clock timing |
| `meta` | `make_meta_optimiser_task(...)` | Wraps a sub-suite split with fixed `budget_evals` so a meta-optimiser can score candidate `.obean` optimiser programs cleanly without leaking held-out confirmation splits. | No (inherits disclaimer if wrapping proxy sub-tasks) |

## 3. Frozen Normalisation & NAUC Math

Every `BenchmarkTask` freezes **before search**:

- `f_baseline`: deterministic score of the declared baseline candidate (e.g., `21` for `N03`, `80` for `M03`, or a fixed baseline candidate on each procedural instance).
- `f_target`: frozen reference target (known optimum where exact, e.g. `12` for `N03`, or a frozen lower-bound / reference target for procedural instances — never derived from competing submissions).

For any verified evaluation sequence with running minimum `best_so_far[t]` at evaluation `t = 1..B`:

```text
norm_score(t) = clip((f_baseline - best_so_far[t]) / (f_baseline - f_target), 0.0, 1.0)
NAUC = (1 / B) * sum_{t=1..B} norm_score(t)
```

If `|f_baseline - f_target| <= 1e-12`, `norm_score(t)` safely returns `1.0` when `best_so_far[t] <= f_target`, else `0.0`. Because bounds are frozen per task version (`spec_sha256`), scores **never shift** when a new optimiser enters or leaves a comparison (no moving leaderboard).

## 4. Separate Evaluation-Count and Wall-Clock Tracks

`optimisers/evaluator.py` always reports evaluation-count progress and wall-clock time on **separate fields**:

- **Evaluation-count track:** `best_verified_objective`, `evals_consumed`, `evals_to_first_improvement`, `nauc`, `convergence_curve` (`[(eval_idx, best_so_far, mean_norm_score), ...]`), `search_diversity` (unique valid canonical candidates / total valid candidates), `valid_proposal_rate`, `invalid_proposals`.
- **Wall-clock track:** `wall_seconds`, `optimiser_overhead_s`, `evaluator_overhead_s`, `time_to_first_improvement_s`.
- **Multi-seed statistics:** `median_nauc`, `iqr_nauc`, paired bootstrap 95% CI (`ci95_low`, `ci95_high`), `n_seeds`.
- **Paired comparisons (`compare_optimisers`):** matched task sets, matched evaluation budgets, matched seeds, and explicit `paired_deltas` (difference vs baseline/reference optimiser across matching `(task_id, seed)` pairs).

## 5. Anti-Reward-Hacking Controls

1. **Hidden ground-truth isolation:** Shift vectors, orthogonal rotation matrices, hidden target optima, permutation keys, and exact problem matrices live exclusively inside a private evaluator closure — never exposed on public attributes of `BenchmarkTask` or serialized inside `spec_sha256` metadata.
2. **Independent recomputation:** `evaluator.py` ignores any self-reported objective or metadata attached by an optimiser. Every candidate is scored solely through `task.evaluate(candidate)`.
3. **Immutable task guard:** Before and after each run, the evaluator checks that public frozen metadata fields (`task_id`, `f_baseline`, `f_target`, `spec_sha256`, `direction`, `is_proxy`) were not mutated and marks/rejects tampered tasks cleanly.
4. **Invalid-proposal budget charging:** Out-of-bounds, malformed, duplicate-register, cyclic, or non-finite (`NaN`/`Infinity`) proposals are **rejected** from updating `best_so_far` AND **still charged** against the evaluation budget so spam cannot obtain free exploration.
5. **Reproducible paired noise:** Noisy tasks derive pseudo-random noise strictly from `(instance_seed, canonical_candidate_hash, eval_index)` so paired comparisons under the same seed see deterministic, reproducible evaluations.
6. **Split separation:** `dev`, `validation`, and `fresh_confirmation` use disjoint seed salts. Final claims must report `fresh_confirmation` results separately from `dev` tuning.
7. **Honest proxy separation:** `gpu_schedule_proxy` tasks always carry `is_proxy=True` and `proxy_disclaimer="CPU analytical proxy only — NOT real GPU wall-clock timing."` and are reported cleanly by category so analytical scores can never masquerade as CUDA timings.
