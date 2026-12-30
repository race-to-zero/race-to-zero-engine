# RSI@home Compute-Efficiency, Baseline, Multi-Gen & Transfer Report

- **Machine-readable results:** [`docs/rsi_compute_efficiency_report.json`](./rsi_compute_efficiency_report.json)
- **Generator:** `bench/rsi_baseline_and_multigen.py` (deterministic, read-only over `challenges/` & `events/ledger.jsonl`, `71.949s` total CPU wall-clock)
- **Environment:** Python `3.14.11` (`/home/hilbert/miniconda3/envs/cubeans/bin/python3`), `numpy 2.5.5`, `scikit-learn 1.10.0`
- **CuBeans PT-EMC status:** **Genuine upstream adapter benchmarked** (`optimisers.cubeans_adapter.CuBeansPTEMCOptimiser` wrapping `PTEMCSurrogateOptimizer`, upstream commit `570a9ce2`; `is_fallback: false`). Pure-stdlib CI/default Python lacks `cubeans`/`numpy`/`sklearn` and honestly reports `unavailable` without substituting a fallback.
- **Confirmation salt:** `rsi-compute-eff-2026-12-30` (`sha256` recorded in JSON)
- **Archived candidates loaded:** all 6 real submissions from `open-algorithm-agents/submissions/OPT-*`, including confirmed Gen 1 incumbent PR #1786 (`opt01-pop8-coord-decay-v1`, canonical SHA-256 `1d058e5ecc48…`), Gen 2 child `opt01-pop8-coord-arith-v2`, PR #1759 (`opt01-small-scale-gauss-v1`), PR #1772 (`opt02-mapelites-greedy-1flip-v1`), PR #1762 (`opt03-elitist-lowrate-cos-v1`), and PR #1788 (`opt04-mapelites-greedy-r12-v1`, `archived_inconclusive`).
- **Disclaimer:** Finite-budget empirical CPU measurements only. Never establishes formal optimality, Lean-verified work reduction, or GPU wall-clock speedup. Production promotion remains `disabled_by_policy`.

## 1. Executive Summary (Honest Milestones Verdict)

| Question | Status | Evidence |
|---|---|---|
| `alpha-r3` anomalies reproduced & root-caused? | **Yes** | Negative LOO correlation is a Nadaraya-Watson centering/bandwidth artifact (`-0.9645` on pure i.i.d. noise); **72.3%** (`0.1429 / 0.1976`) of dev→confirm gap is pure suite-difficulty shift on unmodified `gen0`; `37.5%` overall (`100%` on `recombination`/`budget_split`/`restart`) mutations are behaviorally neutral. |
| **`2x` / `5x` / `10x` compute-efficiency milestone?** | **NOT achieved (unbiased)** | On `OPT-01`, `OPT-02`, `OPT-04`, no solver beats `uniform_random` or `opt_metropolis_v1` by `>= 2x` on matched-hit-rate evals/wall-clock. On `OPT-03`, `cubeans_pt_emc` shows `2.38x` vs random / `5.25x` vs G0 at `t=0.50`, **but only via survivorship bias (`hit_rate=0.50` vs `0.60`/`0.70`)** — `opt03-elitist-lowrate-cos-v1` actually wins NAUC (`0.4430`) and hit rate (`0.80`) at `16.5` median evals. |
| Genuine recursive self-improvement (`G0 → G3`)? | **NOT achieved** | Small `G3` run beat `control_fixed_gen0` (`+0.0283`, CI95 `[+0.0050, +0.0582]`), **but** was indistinguishable from `control_random_search` (`+0.0052`, CI95 `[-0.0171, +0.0286]`) and `gen0` (`+0.0143`, CI95 `[-0.0087, +0.0422]`), **lost** to `hill_climbing` (`0.3242`) & `simulated_annealing` (`0.3164`), had **no eval savings** (`-2.0`/run, discovery cost `2,898` evals), and regressed on real RtZ transfer. Consistent with `alpha-r3` (`inconclusive`). |
| Real RtZ transfer (unseen `N03`/`I01`/`ML111`/`M03`/`A01`/`O02`)? | **Partial (hand-crafted archive only)** | `opt03-elitist-lowrate-cos-v1` (PR #1762) ranked **#1** on both `N03/I01/ML111` (`0.7179`, `5W/10T/3L` vs strongest conv baseline) and `M03/A01/O02` (`0.4868`, reaching `A01=0.1891` vs `0.0000` for all conventional baselines). Evolved `gen3_recursive` regressed (`0.6366`, `0W/9T/9L`). |

## 2. Independent `alpha-r3` Reproduction & Root-Cause Diagnosis

1. **Negative surrogate LOO Spearman (`alpha-r3` reported `-0.8542`, `n=12`):**
   - `optimisers/meta_evolve.py` computes leave-one-out Nadaraya-Watson predictions using standardized targets `z_j = (y_j - mean(y)) / std(y)` and fixed wide RBF bandwidth `bw = 4.0` in 16-D space.
   - Under pure **i.i.d. Gaussian noise** (`40` trials, `n=12`, `d=16` real feature vectors from `mutate_sbean_opt_guided(gen0)`):
     - Constant-weight LOO NW mean Spearman: **`-1.0000`** (exact algebraic identity $\hat z_i = -z_i / (n-1)$).
     - Actual `alpha-r3` `bw=4.0` LOO NW mean Spearman: **`-0.9645`**.
     - Narrowed `bw=0.25` LOO NW mean Spearman: **`-0.5476`**.
   - Compounding flaw: `sbean_opt_feature_vector` (16 dims) omits `recombination`, `budget_split`, `migration_rate`, and `expr_clauses`, and encodes categorical enums as linear scalars. `SbeanOptimiser._surrogate_predict` (`obean.py:1303`) uses the same fixed `bw_len = 0.25 * dim`.
2. **Large dev→confirm gap (`alpha-r3` reported `+0.1976`):**
   - Unmodified `gen0` (`opt_metropolis_v1`, zero search) scores `0.4165` on `dev_inner` vs `0.2736` on `fresh_confirmation` — a **`+0.1429`** gap (**`72.3%`** of the reported gap is pure suite-difficulty shift!).
   - Per-family shifts on `gen0`: `bin_packing` (`n=12→16`) **`-0.4113`**, `rastrigin` (`d=4→5`) **`-0.2862`**, `cse_expr` (`p=4→6`) `-0.0404`, `N03` `+0.0235`, `A01` `0.0000→0.0000` (flat dead signal at `budget=16`).
3. **Behavioral diversity collapse (`alpha-r3` reported `30.0%` neutral mutations, `9/12` effective behaviors):**
   - Despite `mutate_sbean_opt_guided`'s docstring claiming it skips neutral edits, `active_kinds` statically includes all 14 kinds unconditionally.
   - Measured neutrality on `gen0` (`budget=16`, `dev_inner`, `4` trials/kind, **`37.5%`** overall): `recombination` **`100%`**, `budget_split` **`100%`**, `restart` **`100%`** (`stale_steps>=48` never fires in 16 evals), `population` **`75%`**, `schedule` **`50%`**, `diversity` **`50%`**, `kind_weights` `25%`, `exploration_split` `25%`.

## 3. Strong Baseline Comparison Suite (`budget=80`, `seeds=[100, 101]`)

All 8 compute-efficiency metrics tracked in JSON (`evals_to_threshold`, `ms_to_threshold`, `final_norm_score`, `mean_nauc`, `optimiser_overhead_ms`, `peak_memory_kb`, `total_evals_including_nested`, transfer, and amortized cost). Threshold shown below is `0.50`.

### `OPT-01` — Continuous (9 tasks, non-proxy)

| Optimiser | Kind | Mean NAUC | Final Score | Ovh (ms/run) | Peak Mem (KB) | `t0.50` Evals / Hit | `t0.50` ms |
|---|---|---:|---:|---:|---:|---:|---:|
| `evolution_strategy` | `baseline_es` | `0.4267` | `0.5693` | `1.91` | `6.9` | `37.5 / 0.56` | `2.81` |
| `cma_es` | `baseline_es_cma` | `0.4220` | `0.5723` | `207.17` | `19.1` | `14.0 / 0.50` | `9.61` |
| `opt01-pop8-coord-arith-v2` | Gen 2 child of #1786 | `0.4211` | `0.6458` | `13.57` | `102.6` | `41.0 / 0.72` | `11.50` |
| `opt01-pop8-coord-decay-v1` | **PR #1786 Gen 1 inc.** | `0.4196` | **`0.6652`** | `12.70` | `101.3` | `37.0 / 0.72` | `9.93` |
| `opt_metropolis_v1` | bootstrap G0 | `0.4013` | `0.5458` | `9.67` | `21.4` | `22.0 / 0.44` | `5.04` |
| `random_restart` | ILS baseline | `0.3958` | `0.5378` | `1.57` | `5.4` | `17.0 / 0.39` | `1.17` |
| `opt01-small-scale-gauss-v1` | PR #1759 | `0.3818` | `0.6121` | `8.77` | `19.2` | `41.0 / 0.67` | `7.43` |
| `hill_climbing` | HC baseline | `0.3718` | `0.5397` | `1.60` | `5.5` | `24.0 / 0.50` | `1.59` |
| `simulated_annealing` | SA baseline | `0.3379` | `0.5644` | `1.72` | `5.4` | `30.5 / 0.56` | `2.46` |
| `cubeans_pt_emc` | **Genuine CuBeans** | `0.3318` | `0.5521` | `657.85` | `248.8` | `51.0 / 0.56` | `378.74` |
| `opt_pt_emc_archive_v1` | built-in `.sbean` | `0.3198` | `0.5319` | `18.62` | `103.3` | `47.0 / 0.56` | `13.43` |
| `parallel_tempering` | PT baseline | `0.2119` | `0.3850` | `1.84` | `6.2` | `35.0 / 0.28` | `2.47` |
| `uniform_random` | random baseline | `0.2049` | `0.2949` | `0.70` | `5.8` | `14.0 / 0.17` | `0.84` |

*(Note: PR #1786 hits `0.50` on **72%** of runs and achieves the highest final score `0.6652`, vs `uniform_random` `17%` / `0.2949` — its raw `t0.50` median looks higher only because `uniform_random` only crossed `0.50` on the easiest 17% of runs. Note also PR #1786's external contributor search compute is unrecorded, so amortized break-even cannot be computed honestly.)*

### `OPT-02` — Discrete / Combinatorial (4 tasks, non-proxy; `t0.50` saturated at `1.0` eval)

- Top: `cubeans_pt_emc` (`0.7783`, `649.30 ms/run`, `242.9 KB`), `simulated_annealing` (`0.7561`, `1.57 ms/run`), `opt02-mapelites-greedy-1flip-v1` (`0.7364`, `8.49 ms/run`), `random_restart` (`0.7334`), `hill_climbing` (`0.7272`), `opt01-pop8-coord-decay-v1` (`0.7271`), `parallel_tempering` (`0.7270`), `opt_metropolis_v1` (`0.7264`), `uniform_random` (`0.7252`).
- Milestones (`2x`/`5x`/`10x`): **none** (`t0.50 = 1.0` across all solvers).

### `OPT-03` — Algorithm / Program Optimization (5 tasks, non-proxy)

- Top: **`opt03-elitist-lowrate-cos-v1` (`0.4430`, final `0.5244`, `t0.50=16.5 / 0.80`)**, `hill_climbing` (`0.4012`, `0.5088`, `22.5 / 0.80`), `opt_metropolis_v1` (`0.3776`, `21.0 / 0.70`), `simulated_annealing` (`0.3556`, `13.5 / 0.60`), `opt01-pop8-coord-decay-v1` (`0.3504`), `uniform_random` (`0.3481`, `9.5 / 0.60`), `cubeans_pt_emc` (`0.3309`, `740.19 ms/run`, `4.0 / 0.50`).
- **Milestones note:** raw ratio flags `2x` vs random (`2.375x`) and `5x` vs G0 (`5.25x`) solely due to `cubeans_pt_emc` having lower hit rate (`0.50` vs `0.60`/`0.70`) — **not** an unbiased speedup milestone.

### `OPT-04` — ML Scheduling CPU Analytical Proxy (6 tasks, **`is_proxy: true`**; `t0.50` saturated at `1.0`)

- Top: `opt_metropolis_v1` (`0.9200`), `simulated_annealing` (`0.9187`), `opt04-mapelites-greedy-r12-v1` (`0.9175`, final **`0.9611`**), `cubeans_pt_emc` (`0.9114`, `649.68 ms/run`), `random_restart` (`0.9044`), `parallel_tempering` (`0.8999`), `uniform_random` (`0.8785`).
- Milestones (`2x`/`5x`/`10x`): **none**. CPU analytical proxy ONLY — never GPU timing.

## 4. Bounded Multi-Generation Experiment (`G0 → G3`) vs Matched Controls

- **Budget:** `n_generations=3`, `outer_budget=6/gen` (`18` total), `inner_budget=16`, `inner_seeds=[0,1]`, `confirmation_seeds=[200,201,202]`, stateless `OPT-05` task.
- **Total compute (including nested):** recursive `18 outer / 2,880 inner`; `control_fixed_gen0` `18 outer / 2,880 inner`; `control_random_search` `18 outer / 2,880 inner` (total `54 outer / 8,640 inner`).
- **Paired confirmation comparisons (`n=15` pairs):**
  - `gen3_recursive` (`dev=0.4519 → conf=0.2842`) vs `control_fixed_gen0` (`dev=0.4421 → conf=0.2559`): **`+0.0283`** (`CI95=[+0.0050, +0.0582]`, `d=+0.5116`).
  - `gen3_recursive` vs `control_random_search` (`dev=0.4754 → conf=0.2790`): **`+0.0052`** (`CI95=[-0.0171, +0.0286]`, `d=+0.1098`) — **inconclusive / indistinguishable**.
  - `gen3_recursive` vs `gen0_metropolis` (`conf=0.2699`): **`+0.0143`** (`CI95=[-0.0087, +0.0422]`, `d=+0.2754`) — **inconclusive**.
- **Held-out comparison vs strong fixed baselines:** `hill_climbing` **`0.3242`** > `simulated_annealing` **`0.3164`** > `opt01-pop8-coord-decay-v1` `0.2897` > `gen3_recursive` `0.2842` > `uniform_random` `0.2779` > `gen0_metropolis` `0.2699` > `parallel_tempering` `0.2670`.
- **Amortized discovery cost (`gen3` vs `gen0`, `t=0.25`):** `discovery_evals=2,898`, `evals_saved_per_run=-2.0`, `runs_to_break_even=null` (`no_eval_savings`).

## 5. Real RtZ Challenge Transfer (`budget=48`, `seeds=[0, 1]`)

### Official `optimisers/transfer_eval.py` (`N03-1..3`, `I01-1..3`, `ML111-1..3`)

| Optimiser | Overall Gain | Unseen Gain | vs Best Conv | W/T/L | `Arithmetic` (`I01`) | `GraphElim` (`ML111`) | `PermCache` (`N03`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`opt03-elitist-lowrate-cos-v1`** | **`0.7179`** | `0.6557` | **`+0.3889`** | `5/10/3` | `0.7750` | **`0.9609`** | `0.2311` |
| `local_search` | `0.7119` | **`0.6600`** | `-0.2222` | `0/15/3` | `0.7750` | `0.9523` | `0.2528` |
| `opt01-pop8-coord-decay-v1` | `0.7087` | `0.6420` | `+0.3333` | `3/12/3` | `0.7750` | `0.8947` | **`0.2563`** |
| `opt04-mapelites-greedy-r12-v1` | `0.6969` | `0.6271` | `-1.2778` | `5/9/4` | `0.7750` | `0.8890` | `0.2174` |
| `opt_metropolis_v1` | `0.6919` | `0.6181` | `-0.6111` | `5/8/5` | `0.7750` | `0.8555` | `0.2240` |
| `gen3_recursive` | `0.6366` | `0.5666` | `-6.6667` | `0/9/9` | `0.7750` | `0.7877` | `0.1370` |
| `uniform_random` | `0.6294` | `0.5595` | `-6.7778` | `0/6/12` | `0.7750` | `0.7776` | `0.1259` |

### Fresh `M03` (Ternary GEMV), `A01` (Causal SDPA Band), `O02` (Top-K Network)

| Optimiser | Mean NAUC | Final Score | `A01` | `M03` | `O02` |
|---|---:|---:|---:|---:|---:|
| **`opt03-elitist-lowrate-cos-v1`** | **`0.4868`** | **`0.6210`** | **`0.1891`** | `0.5020` | `0.7692` |
| `opt02-mapelites-greedy-1flip-v1` | `0.4746` | `0.6054` | `0.0921` | **`0.5625`** | `0.7692` |
| `opt04-mapelites-greedy-r12-v1` | `0.4704` | `0.6054` | `0.1484` | `0.4935` | `0.7692` |
| `simulated_annealing` | `0.4346` | `0.4647` | `0.0000` | `0.5345` | `0.7692` |
| `opt01-pop8-coord-decay-v1` | `0.4311` | `0.4543` | `0.0000` | `0.5241` | `0.7692` |
| `gen3_recursive` | `0.4120` | `0.4543` | `0.0000` | `0.4668` | `0.7692` |
| `opt_metropolis_v1` | `0.4062` | `0.4231` | `0.0000` | `0.4492` | `0.7692` |

## 6. Prioritized Research Backlog & Unresolved Scientific Questions

1. **Fix `OPT-05` benchmark discrimination & difficulty calibration (P0):** match `dev` and `fresh_confirmation` problem dimensions so `gen0` gap is `~0` instead of `+0.1429`; replace `A01` at `budget=16` (zero gradient signal) and `OPT-02`/`OPT-04` `t=0.50` threshold (saturated at `1.0` eval) with harder discriminative targets (`t=0.75`/`0.90` or restricted-mean hit-rate-adjusted ETT).
2. **Fix LOO surrogate calibration & feature vector (P0):** stop subtracting full-sample `mean(y)` inside LOO scoring, add ridge/prior shrinkage and cross-validated lengthscale, and include `recombination`, `budget_split`, `migration_rate`, and `expr_clauses` in `sbean_opt_feature_vector`.
3. **Prune neutral mutations & add bounded declarative expressiveness (P1):** implement the minimal proposals in [`docs/SBEAN_OPTIMISER_EXPRESSIVENESS_AUDIT.md`](./SBEAN_OPTIMISER_EXPRESSIVENESS_AUDIT.md) (dynamic `active_kinds` masking, `reverse_2opt`/`insert`/`k_flip`/`diff_vector`/`coord_cursor`, tabu ring, selectable surrogate + pool size, `if_lt`, align `verify.py` caps to `sbean.py`).
4. **Cut CuBeans `PTEMCSurrogateOptimizer` overhead (`~650–740 ms/run`) (P1):** amortize `ExtraTrees` refits (`refit_every` > 4, lighter estimator count) before evaluating it inside nested `OPT-05` loops where overhead dominates CPU budget.
5. **Unresolved scientific questions:**
   - Does any bounded `.sbean` `#@kind opt` optimizer achieve an **unbiased** `2x` matched-hit-rate speedup over `cma_es` / `simulated_annealing` / `local_search` across non-saturated discrete & program races?
   - When `dev`/`confirm` difficulty is matched and `A01` dead signal is fixed, can `G0 → G3` beat a matched-budget `control_random_search` AND `hill_climbing` AND amortize its nested discovery cost?
   - Why did hand-crafted `opt03-elitist-lowrate-cos-v1` generalize across `OPT-03`, `ML111`, and `A01` while `gen3_recursive` regressed — is elitist low-rate swap+cosine annealing uniquely suited to sparse valid combinatorial spaces?
