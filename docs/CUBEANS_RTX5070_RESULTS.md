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
| CuBeans | `cubeans 0.1.0a1` editable at `/datab/CuBeans` (`1e50b009b4e177789c77592bb48b115f80156b9e`) | `1e50b009b4e177789c77592bb48b115f80156b9e` | Exact commit match verified via `git rev-parse HEAD` |
| `bean-lang` (`cubeans` env) | **`0.5.2`** | **`0.5.3`** | Mismatch: `bean_kernel_evo_available=False`, `strict_v1_available=False` |
| Lean | **`4.14.0`** | **`4.36.0`** (for Bean `strict_v1`) | Mismatch: `strict_v1_available=False` |

Machine-readable report: [`bench/dev_evidence/rtx5070_pt_emc_report.json`](../bench/dev_evidence/rtx5070_pt_emc_report.json) (`generated_at_utc`: `2026-12-28T21:36:06.171621+00:00`).

## 2. Verified Upstream CuBeans API Findings

Inspected directly in `/datab/CuBeans` (`cubeans/evolve/{optimizers,surrogate,api,engine}.py`, `cubean/evolver.py`, `DESIGN.md`, `README.md`, `cubeans/runtime/native.py`):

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
  - `bind(space, *, seed=20261223) -> EvolutionaryOptimizer`
  - `ask() -> Optional[Tuple[Any, str]]`
  - `ask_batch(batch_size=4) -> List[Tuple[Any, str]]`
  - `tell(candidate, outcome) -> None`
  - `stats() -> Dict[str, Any]` (returns `optimizer`, `n_evaluated`, `n_failed`, `n_seen`, `n_niches`, `operator_means`, `surrogate_active`, `surrogate_picks`, `inner_schedule_evals`, `n_replicas`, `mh_accepts`, `pt_swaps`, `temps`, `cold_energy`, `pareto_hv`, `cma_updates`).
- **Confirmed divergence between `resolve_optimizer(None)` and `make_schema_proposer(..., optimizer=None)`**:
  - `resolve_optimizer(None)` returns **`PTEMCSurrogateOptimizer()`**.
  - `make_schema_proposer(schema, optimizer=None)` bypasses `resolve_optimizer(None)` and directly returns **`SurrogateMAPElites`** (2D EHVI + 1-knob neighbors) instead of wrapping `PTEMCSurrogateOptimizer` via `SchemaOptimizerAdapter`.
  - Race to Zero always passes `optimizer="pt_emc"` explicitly when PT-EMC is requested.
- **Confirmed `cubeans/runtime/native.py` C++20 compiler flag issue**:
  - `native.py` hardcodes `"-std=c++17"` in `subprocess.run(cmd, ...)`, which does **not** honor `CXXFLAGS` and fails against PyTorch `2.16.0+cu132` headers (`#error C++20 or later compatible compiler is required to use PyTorch.`).
  - CuBeans emits a `RuntimeWarning` and falls back cleanly to Python `custom_op` (`native_cpp_dispatcher_loaded: false`).
  - For pure-Python algorithmic `EvolutionSpace` search, `search/cubeans_adapter.py` temporarily sets `CUBEANS_DISABLE_CPP_DISPATCH=1` only during import and restores `os.environ` in `finally`.
- **Honest availability split**:
  - `pt_emc_available` / `pt_emc_algorithmic_available`: **`True`** in `cubeans` conda env (`1e50b009...` + `scikit-learn 1.10.0`), **`False`** in stdlib `/usr/bin/python3`.
  - `bean_kernel_evo_available`: **`False`** (`bean-lang 0.5.2 != 0.5.3` and `Lean 4.14.0 != 4.36.0`).
  - `strict_v1_available`: **`False`**.

## 3. Experiment A — GPU-Assisted Batched Algorithmic Discovery (RTX 5070)

All 4 optimizers received **identical initial seeds** (counted inside the matched evaluation budget), **identical batched PyTorch CUDA evaluators**, and **3 fixed seeds (`0, 1, 2`)** with `batch_size=8`. Every winning candidate was independently re-verified on **CPU** with **exact zero discrepancy** (`cpu_gpu_discrepancy == 0.0`). `O02-dev-16-3` checked all `2^16 = 65,536` 0–1 patterns plus `250` random duplicate-key arrays with lower-original-index tie-breaking.

`PTEMCSurrogateOptimizer` hyperparameters: `n_replicas=8, pool_size=96, warmup_evals=16, refit_every=8, inner_schedule_steps=2`. (Note: upstream `ask_batch(8)` internally divides `pool_size` by `batch_size`, giving `12` candidates scored per replica slot.)

### `N03-dev-64` (64×64 clustered sparse rows, `cache_cap=4`, `block_size=8`, incl. reordering cost, baseline `70`, budget `256`)

| Optimizer | Best Mean | Best Min | Best Max | Mean Saving | Evals/s | Peak CUDA Alloc | CPU Verified |
|---|---:|---:|---:|---:|---:|---:|:---:|
| `pt_emc` (tie #1) | **20.0** | **20.0** | **20.0** | **71.429%** | 84.93 | 294,400 B | 3/3 |
| `local_search` (tie #1) | **20.0** | **20.0** | **20.0** | **71.429%** | 233.74 | 294,400 B | 3/3 |
| `map_elites` | 20.333 | 20.0 | 21.0 | 70.953% | 220.59 | 294,400 B | 3/3 |
| `random` | 22.0 | 22.0 | 22.0 | 68.571% | 216.20 | 294,400 B | 3/3 |

- PT-EMC telemetry: `surrogate_active=True`, `240/240` post-warmup surrogate-guided picks on every seed, `1,507–1,544` PT replica swaps, `179–183` MH accepts, `3–4` niches, `pareto_hv=1.3517`.
- Best breakdown: `11` LRU misses + `9` reordering cost (`61–64` moved rows) = `20`.

### `N03-dev-256` (256×256 clustered sparse rows, `cache_cap=8`, `block_size=8`, incl. reordering cost, baseline `440`, budget `256`)

| Optimizer | Best Mean | Best Min | Best Max | Mean Saving | Evals/s | Peak CUDA Alloc | CPU Verified |
|---|---:|---:|---:|---:|---:|---:|:---:|
| **`local_search` (winner)** | **117.667** | **116.0** | **119.0** | **73.258%** | 57.25 | 326,656 B | 3/3 |
| `pt_emc` | 122.0 | 121.0 | 123.0 | 72.273% | 36.34 | 326,656 B | 3/3 |
| `map_elites` | 122.0 | 120.0 | 123.0 | 72.272% | 54.57 | 326,656 B | 3/3 |
| `random` | 122.0 | 120.0 | 123.0 | 72.272% | 52.58 | 326,656 B | 3/3 |

- **Honest result**: With identical starting seeds (including the row-signature sorted seed), **`local_search` beat `pt_emc` outright** (`117.667` vs `122.0` mean, `116` vs `121` min, and `1.58×` higher throughput). Under a tight 256-eval budget, `pt_emc` spent part of its budget maintaining hot replicas across `2–4` niches (`1,541–1,586` PT swaps, `240` surrogate picks) rather than greedily polishing the already strong signature-sorted seed.

### `O02-dev-16-3` (Top-3 comparator network, `N=16, k=3`, exact `2^16 = 65,536` 0–1 patterns, Batcher baseline `63`, budget `320`)

| Optimizer | Best Mean | Best Min | Best Max | Mean Saving | Feasible (seed 0) | Evals/s | Peak CUDA Alloc | CPU Verified |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|
| **`local_search` (winner)** | **36.333** | **35.0** | **37.0** | **42.328%** | 72/320 | 1,101.80 | 2,372,608 B | 3/3 |
| `map_elites` | 42.0 | 39.0 | 44.0 | 33.333% | 61/320 | 836.25 | 2,372,608 B | 3/3 |
| `pt_emc` | 56.333 | 55.0 | 58.0 | 10.582% | 174/320 | 84.74 | 2,372,608 B | 3/3 |
| `random` | 58.0 | 58.0 | 58.0 | 7.937% | 11/320 | 851.58 | 2,372,608 B | 3/3 |

- **Honest result**: **`local_search` beat `pt_emc` decisively** (`36.333` vs `56.333` mean, `35` vs `55` min, and `13×` faster throughput). `pt_emc`'s feasibility-weighted `ExtraTrees` surrogate achieved much higher feasibility (`159–174/320` feasible vs `72–94/320` for `local_search`), but that made it overly conservative around the 55–63-wire safe region instead of aggressively pruning comparators down to 35 wires.

*(Note: an earlier exploratory run had an unfair seed mismatch where `local_search` omitted the `sig_sorted` seed on N03; that bug was fixed before recording the tables above so every engine receives the exact same initial seeds within its budget.)*

## 4. Experiment B — Bounded CuBeans Hardware-in-the-Loop Kernel Evolution (`sm_120`)

Executed in a clean subprocess with `PATH=/usr/local/cuda/bin:$PATH` and `CUBEANS_DISABLE_CPP_DISPATCH` unset so the real native dispatcher warning was captured verbatim.

- **Native C++ dispatcher**: `native_cpp_dispatcher_loaded = false`. Exact `RuntimeWarning` captured:
  `#error C++20 or later compatible compiler is required to use PyTorch.` (caused by hardcoded `-std=c++17` in `cubeans/runtime/native.py`). Python `custom_op` fallback worked cleanly.
- **`cubeans.autotune("norm/rmsnorm_fwd", shapes={"R": 2048, "D": 2048}, dtype="bf16", max_candidates=12, iters=10, cache=False, verify_strict=False, strategy="surrogate", optimizer="pt_emc", compile_workers=2)`**:
  - `status`: **`ok`** (`3.02 s`)
  - `arch`: `sm_120`, `best_q_vec`: `[2, 0, 1, 2, 1, 2, 2, 0, 0]`
  - `default_ms`: `0.03278` → `best_ms`: **`0.02971`** (`1.1035×`)
  - `regs`: `26`, `smem_bytes`: `0`, `spill_bytes`: **`0`**, `pareto_len`: `3`
  - `max_cuda_memory_allocated_bytes`: `150,999,040 B` (`144.0 MiB`)
- **`cubean.evolver.evolve_bean_kernel("/datab/CuBeans/specs/norm/rmsnorm_fwd.bean", ..., budget=16, verify_strict=False, run_random_baseline=False)`**:
  - `status`: **`ok`** (`0.634 s` total, `gpu_wall_s`: `0.249 s`, `64.15 evals/s`, `gpu_duty_pct`: `12.6%`)
  - `sampler`: `pt_emc`, `schema_dim`: `9`, `total_space`: `34,560`, `tier1_evals`: `16`
  - `passed`: **`true`**, `best_q_vec`: `[2, 0, 0, 1, 1, 2, 2, 0, 0]`, `best_ms`: `0.026656`, `speedup_vs_seed`: `1.0`
  - `regs`: `27`, `smem_bytes`: `0`, `spill_bytes`: **`0`**, `compile_ms`: `1.76 ms`
  - `max_err_aligned = max_err_irregular = max_err_unseen = 0.0`
  - `strict_v1_ok`: **`null`** (not verified — Lean `4.14.0 != 4.36.0`, `bean-lang 0.5.2 != 0.5.3`)
  - `max_cuda_memory_allocated_bytes`: `0` in PyTorch (because `libcubean_evo_worker.so` allocates via CUDA driver API outside PyTorch's caching allocator).
  - Temporary checkpoint files (`rtz_dev_smoke_rmsnorm_bf16_*`) were deleted from `/datab/CuBeans/checkpoints/` after recording metrics.

## 5. Key Takeaways & Next Safe Steps

1. **Real PT-EMC integration works cleanly without vendoring CuBeans**, preserves strict commit pinning (`1e50b009...`), and keeps CI stdlib-only Python honestly on `cpu_local_fallback`.
2. **PT-EMC is not universally better on short combinatorial budgets.** It tied for #1 on `N03-dev-64` (20.0), lost narrowly to `local_search` on `N03-dev-256` (122.0 vs 117.667), and lost decisively on `O02-dev-16-3` (56.333 vs 36.333). For discrete pruning problems like O02, greedy/local pruning or lower feasibility-conservatism / higher exploration temperature should be paired alongside PT-EMC rather than assuming one optimizer wins everywhere (Bitter Lesson).
3. **Do not enable `bean_kernel_evo_available` or `strict_v1_available`** until the host environment pins `bean-lang==0.5.3` and `leanprover/lean4:v4.36.0` with a matching `BEAN_LEAN_DIR`.
4. **Upstream CuBeans fix worth proposing separately**: allow `-std=c++20` in `cubeans/runtime/native.py` when PyTorch >= 2.16 is detected (or respect `CXXFLAGS`).
