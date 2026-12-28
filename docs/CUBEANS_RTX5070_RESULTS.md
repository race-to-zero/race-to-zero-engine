# CuBeans PT-EMC Integration & Bounded RTX 5070 Development Results

> **Classification: `private_development_evidence_non_competitive`**
>
> All GPU experiments below are private development evidence run locally on one workstation GPU.
> They **do not** unlock official GPU benchmarking (`stage_3_gpu_benchmarking` remains disabled by policy), **do not** constitute competitive records, and **do not** substitute for Lean 4 formal proofs or independent multi-operator replication.

## 1. Environment & Pinned Upstream Revisions

| Component | Observed | Pin / Requirement | Notes |
|---|---|---|---|
| GPU | `NVIDIA GeForce RTX 5070` (`12227 MiB`, `sm_120`, cap `12.0`) | dev only | Driver `595.112.07` |
| CUDA toolkit | `nvcc 13.0` (`V13.0.88`, `/usr/local/cuda/bin/nvcc`) | host JIT | `PATH=/usr/local/cuda/bin:$PATH` |
| Conda Python (`cubeans` env) | `3.14.11` | optional dev env | `torch 2.16.0+cu132`, `numpy 2.5.5`, `scipy 1.18.1`, `scikit-learn 1.10.0`, `triton 3.9.0` |
| System Python (CI) | `3.12.3` (stdlib only) | required | Honest `cpu_local_fallback` (`pt_emc_available=False`) |
| CuBeans | `cubeans 0.1.0a1` editable (`99bbba880dfc271e740c230f0dfe268a6eadc125`) | `99bbba880dfc271e740c230f0dfe268a6eadc125` | Includes PR #1 (`4b9441b0`/`9dfd6bf2`) + `dd25878a` PT-EMC replica-exchange sign fix |
| `bean-lang` (`cubeans` env) | **`0.5.2`** | **`0.5.3`** | Mismatch: `bean_kernel_evo_available=False`, `strict_v1_available=False` |
| Lean | **`4.14.0`** | **`4.36.0`** (for Bean `strict_v1`) | Mismatch: `strict_v1_available=False` |

Machine-readable report: [`bench/dev_evidence/rtx5070_pt_emc_report.json`](../bench/dev_evidence/rtx5070_pt_emc_report.json) (`generated_at_utc`: `2026-12-28T23:10:27.376952+00:00`).

## 2. Verified Upstream CuBeans API Findings & PR #1 Sign Fix

Inspected directly in CuBeans (`cubeans/evolve/{optimizers,surrogate,api,engine}.py`, `cubean/evolver.py`, `DESIGN.md`, `README.md`, `cubeans/runtime/native.py`):

- **Upstream PT-EMC replica-exchange sign fix (`1e50b009` -> `99bbba88`)**:
  - Previously at `1e50b009`, both `cubeans/evolve/optimizers.py` and `cubean/evolver.py` computed:
    `la = (betas[i] - betas[i+1]) * (rep_e[i+1] - rep_e[i])` (**inverted sign** — cooling a *worse* candidate swapped unconditionally!).
  - Fixed in PR #1 (`4b9441b0`/`9dfd6bf2`) and `dd25878a` to:
    `la = (betas[i] - betas[i+1]) * (rep_e[i] - rep_e[i+1])`.
  - Our own `optimisers/library.py::ParallelTemperingOptimiser` already used the correct sign `(1/T_i - 1/T_{i+1}) * (oi - oj)`.
  - Both signs are now covered by direct regression tests in `tests/test_cubeans_pt_emc.py`.
- **`EvolutionSpace`**:
  ```python
  EvolutionSpace(
      seeds, fingerprint_fn, mutate_fn,
      crossover_fn=None, schedule_mutate_fn=None, mechanism_fn=None,
      features_fn=None, continuous_get_fn=None, continuous_set_fn=None,
  )
  ```
- **`CandidateOutcome`**:
  ```python
  CandidateOutcome(
      fingerprint, fitness, error,
      cosine=1.0, feasible=True, trainable=False,
      mechanism="default", failed=False, fidelity="full", payload=None,
  )
  ```
- **`EvolutionaryOptimizer` / `PTEMCSurrogateOptimizer`**:
  `bind(space, *, seed=20261223)`, `ask()`, `ask_batch(batch_size=4)`, `tell(candidate, outcome)`, `stats()`.
- **Confirmed divergence between `resolve_optimizer(None)` and `make_schema_proposer(..., optimizer=None)`**:
  - `resolve_optimizer(None)` returns **`PTEMCSurrogateOptimizer()`**.
  - `make_schema_proposer(schema, optimizer=None)` bypasses `resolve_optimizer(None)` and returns **`SurrogateMAPElites`**.
  - Race to Zero always passes `optimizer="pt_emc"` explicitly when PT-EMC is requested.
- **Confirmed `cubeans/runtime/native.py` C++20 compiler flag issue**:
  - `native.py` hardcodes `"-std=c++17"` (not overridden by `CXXFLAGS`), failing against PyTorch `2.16.0+cu132` headers (`#error C++20 or later compatible compiler is required to use PyTorch.`). CuBeans emits a `RuntimeWarning` and falls back cleanly to Python `custom_op`.
- **Honest availability split**:
  - `pt_emc_available` / `pt_emc_algorithmic_available`: **`True`** in `cubeans` conda env (`99bbba88...` + `scikit-learn 1.10.0`), **`False`** in stdlib `/usr/bin/python3`.
  - `bean_kernel_evo_available`: **`False`** (`bean-lang 0.5.2 != 0.5.3` and `Lean 4.14.0 != 4.36.0`).
  - `strict_v1_available`: **`False`**.

## 3. Experiment A — Post-Fix (`99bbba88`) GPU-Assisted Algorithmic Discovery (RTX 5070)

All 4 optimizers received **identical initial seeds** (counted inside the matched evaluation budget), **identical batched PyTorch CUDA evaluators**, and **3 fixed seeds (`0, 1, 2`)** with `batch_size=8`. Every winning candidate was independently re-verified on **CPU** with **exact zero discrepancy** (`cpu_gpu_discrepancy == 0.0`). `O02-dev-16-3` checked all `2^16 = 65,536` 0–1 patterns plus `250` random duplicate-key arrays with lower-original-index tie-breaking.

`PTEMCSurrogateOptimizer` hyperparameters: `n_replicas=8, pool_size=96, warmup_evals=16, refit_every=8, inner_schedule_steps=2`. (Note: upstream `ask_batch(8)` divides `pool_size` by `batch_size`, giving `12` candidates scored per replica slot.)

### `N03-dev-64` (64×64 clustered sparse rows, `cache_cap=4`, `block_size=8`, incl. reordering cost, baseline `70`, budget `256`)

| Optimizer | Best Mean | Best Min | Best Max | Mean Saving | Evals/s | Peak CUDA Alloc | CPU Verified |
|---|---:|---:|---:|---:|---:|---:|:---:|
| **`pt_emc` (sole best min, tie mean)** | **20.0** | **19.0** | 21.0 | **71.429%** | 86.88 | 294,400 B | 3/3 |
| `local_search` (tie mean) | **20.0** | 20.0 | **20.0** | **71.429%** | 237.14 | 294,400 B | 3/3 |
| `map_elites` | 20.333 | 20.0 | 21.0 | 70.953% | 224.63 | 294,400 B | 3/3 |
| `random` | 22.0 | 22.0 | 22.0 | 68.571% | 219.12 | 294,400 B | 3/3 |

- Post-fix PT-EMC reached **`19.0`** (`10` LRU misses + `9` reordering cost, `64` moved rows) on seed 1 — the lowest cost observed by any engine.
- PT-EMC telemetry: `surrogate_active=True`, `240/240` post-warmup surrogate picks on every seed, `1,316–1,358` PT swaps, `170–181` MH accepts, `4–5` niches, `pareto_hv=1.3224–1.3824`.

### `N03-dev-256` (256×256 clustered sparse rows, `cache_cap=8`, `block_size=8`, incl. reordering cost, baseline `440`, budget `256`)

| Optimizer | Best Mean | Best Min | Best Max | Mean Saving | Evals/s | Peak CUDA Alloc | CPU Verified |
|---|---:|---:|---:|---:|---:|---:|:---:|
| **`local_search` (winner)** | **117.667** | **116.0** | **119.0** | **73.258%** | 58.81 | 326,656 B | 3/3 |
| `pt_emc` | 122.0 | 121.0 | 123.0 | 72.273% | 35.97 | 326,656 B | 3/3 |
| `map_elites` | 122.0 | 120.0 | 123.0 | 72.272% | 53.59 | 326,656 B | 3/3 |
| `random` | 122.0 | 120.0 | 123.0 | 72.272% | 50.10 | 326,656 B | 3/3 |

- **Honest result**: **`local_search` beat `pt_emc` outright** (`117.667` vs `122.0` mean, `116` vs `121` min, `1.63×` faster throughput) under this tight 256-eval budget starting from identical seeds.

### `O02-dev-16-3` (Top-3 comparator network, `N=16, k=3`, exact `2^16 = 65,536` 0–1 patterns, Batcher baseline `63`, budget `320`)

| Optimizer | Best Mean | Best Min | Best Max | Mean Saving | Feasible (seeds 0,1,2) | Evals/s | Peak CUDA Alloc | CPU Verified |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|
| **`local_search` (winner)** | **36.333** | **35.0** | **37.0** | **42.328%** | — | 1,110.19 | 2,372,608 B | 3/3 |
| `map_elites` | 42.0 | 39.0 | 44.0 | 33.333% | — | 851.29 | 2,372,608 B | 3/3 |
| `pt_emc` | 56.0 | 54.0 | 59.0 | 11.111% | `167, 134, 141` / 320 | 84.95 | 2,372,608 B | 3/3 |
| `random` | 58.0 | 58.0 | 58.0 | 7.937% | — | 861.97 | 2,372,608 B | 3/3 |

- **Honest result**: **`local_search` beat `pt_emc` decisively** (`36.333` vs `56.0` mean, `35` vs `54` min, `13.1×` faster throughput). `pt_emc`'s feasibility-weighted `ExtraTrees` surrogate stayed conservative around the 54–59-wire safe region instead of aggressively pruning comparators down to 35 wires.

## 4. Before (`1e50b009` inverted sign) vs After (`99bbba88` fixed sign)

| Workload / Metric | Before (`1e50b009`, inverted sign) | After (`99bbba88`, fixed sign) | Delta |
|---|---:|---:|---|
| `N03-dev-64` `pt_emc` mean / min / max | `20.0` / `20.0` / `20.0` | `20.0` / **`19.0`** / `21.0` | min **-1 transfer** (new overall best) |
| `N03-dev-64` `pt_swaps` (seeds 0,1,2) | `1544, 1530, 1507` | `1328, 1358, 1316` | **-12.5%** mean swaps |
| `N03-dev-64` `n_niches` (seeds 0,1,2) | `3, 4, 3` | `4, 4, 5` | broader archive coverage |
| `N03-dev-256` `pt_emc` mean / min / max | `122.0` / `121.0` / `123.0` | `122.0` / `121.0` / `123.0` | unchanged (`local_search` wins `117.667`) |
| `N03-dev-256` `pt_swaps` (seeds 0,1,2) | `1541, 1571, 1586` | `1387, 1397, 1431` | **-10.3%** mean swaps |
| `O02-dev-16-3` `pt_emc` mean / min / max | `56.333` / `55.0` / `58.0` | **`56.0`** / **`54.0`** / `59.0` | mean **-0.333**, min **-1 wire** (`local_search` still wins `36.333`) |
| `O02-dev-16-3` `pt_swaps` (seeds 0,1,2) | `1931, 1945, 1926` | `1795, 1674, 1843` | **-8.4%** mean swaps |
| Exp B `evolve_bean_kernel` `speedup_vs_seed` | `1.0000×` (kept seed) | **`1.0756×`** (`[2,0,0,1,1,2,3,0,0]`) | improved 0-spill schedule discovered |
| Exp B `cubeans.autotune` `best_ms` (`speedup`) | `0.02971 ms` (`1.1035×`) | `0.03070 ms` (`1.0502×`) | both `0 B` spill, `24–26` regs |

The ~8–13% drop in `pt_swaps` matches the physics directly: fixing the reversed log acceptance ratio stops unconditional swaps that cool worse candidates, yielding better cold-replica elitism (`N03-dev-64` min `19.0`, `O02-dev-16-3` min `54.0`, `evolve_bean_kernel` `1.0756×`).

## 5. Experiment B — Post-Fix (`99bbba88`) CuBeans Kernel Evolution (`sm_120`)

Executed in a clean subprocess with `PATH=/usr/local/cuda/bin:$PATH`, `CUBEANS_DISABLE_CPP_DISPATCH` unset, and configurable root resolution (zero hardcoded `/datab/` paths in `search/gpu_discovery.py`).

- **Native C++ dispatcher**: `native_cpp_dispatcher_loaded = false` (real `RuntimeWarning`: `#error C++20 or later compatible compiler is required to use PyTorch.`; Python `custom_op` fallback OK).
- **`cubeans.autotune("norm/rmsnorm_fwd", shapes={"R": 2048, "D": 2048}, dtype="bf16", max_candidates=12, iters=10, cache=False, verify_strict=False, strategy="surrogate", optimizer="pt_emc", compile_workers=2)`**:
  - `status`: **`ok`** (`2.99 s`), `arch`: `sm_120`, `best_q_vec`: `[2, 1, 0, 1, 1, 2, 2, 0, 0]`
  - `default_ms`: `0.03224` → `best_ms`: **`0.03070`** (`1.0502×`), `regs`: `24`, `smem_bytes`: `0`, `spill_bytes`: **`0`**, `pareto_len`: `3`, peak PyTorch VRAM: `150,999,040 B` (`144.0 MiB`).
- **`cubean.evolver.evolve_bean_kernel(".../specs/norm/rmsnorm_fwd.bean", ..., budget=16, verify_strict=False, run_random_baseline=False)`**:
  - `status`: **`ok`** (`0.654 s` total, `gpu_wall_s`: `0.26 s`, `61.49 evals/s`, `gpu_duty_pct`: `14.5%`)
  - `sampler`: `pt_emc`, `schema_dim`: `9`, `total_space`: `34,560`, `tier1_evals`: `16`
  - `passed`: **`true`**, `best_q_vec`: `[2, 0, 0, 1, 1, 2, 3, 0, 0]`, `best_ms`: `0.026656`, `speedup_vs_seed`: **`1.0756×`**
  - `regs`: `36`, `smem_bytes`: `0`, `spill_bytes`: **`0`**, `compile_ms`: `1.25 ms`
  - `max_err_aligned = max_err_irregular = max_err_unseen = 0.0`, `strict_v1_ok`: **`null`** (not verified — Lean `4.14.0 != 4.36.0`, `bean-lang 0.5.2 != 0.5.3`).
  - Temporary checkpoint files cleaned automatically from the resolved CuBeans `checkpoints/` directory.

## 6. Key Takeaways & Next Safe Steps

1. **Pinning CuBeans at `99bbba880dfc271e740c230f0dfe268a6eadc125` fixes the inverted PT-EMC replica-exchange sign** in both `PTEMCSurrogateOptimizer` and `cubean/evolver.py`, and both upstream and local `ParallelTemperingOptimiser` signs now have direct unit-test regressions.
2. **Even with the fixed sign, PT-EMC is not universally dominant on short combinatorial budgets** (`N03-dev-64`: sole best min `19.0`, tied mean `20.0`; `N03-dev-256`: `local_search` wins `117.667` vs `122.0`; `O02-dev-16-3`: `local_search` wins `36.333` vs `56.0`). Pair greedy/local pruning alongside PT-EMC rather than assuming one optimizer wins everywhere (Bitter Lesson).
3. **Do not enable `bean_kernel_evo_available` or `strict_v1_available`** until the host pins `bean-lang==0.5.3` and `leanprover/lean4:v4.36.0` with a matching `BEAN_LEAN_DIR`.
4. **Upstream CuBeans follow-up**: allow `-std=c++20` in `cubeans/runtime/native.py` when PyTorch >= 2.16 is detected (or respect `CXXFLAGS`).
