# RSI@home Alpha — `alpha-r3` Benchmark & Recursive Experiment Report

- **Suite revision:** `alpha-r3` *(supersedes `alpha-r1` at `1a04960` and `alpha-r2` at `673442e`)*
- **Contracts SHA-256 (`challenges/rsi_at_home/contracts.json`):** `0d62c60259bed1b76287ac6f1519952f1cd729ea539b54947746da9c9f34734b`
- **Confirmation salt:** `rsi-alpha-r3-2026-12-30` (`sha256=8d7329167427c045608929a4f1ee85d659a4997977717ec9404fcda0001eadb3`)
- **Total runtime:** `122.828s` (pure-stdlib Python CPU)
- **Order-invariance verified (reused task objects):** `{'OPT-01': True, 'OPT-02': True, 'OPT-03': True, 'OPT-04': True, 'OPT-05': True}`
- **CuBeans PT-EMC (`570a9ce2`):** `available=True` — adapter `optimisers.cubeans_adapter.CuBeansPTEMCOptimiser` (benchmarked natively across OPT-01..OPT-05)

## 1. Superseded Historical Results (`alpha-r1`, commit `1a04960`)

> **SUPERSEDED:** KESTREL independently identified a shared mutable `nested_counter` bug in `OPT-05` (`open-algorithm-agents#290#issuecomment-8222906961`). Under `alpha-r1`, reusing one `OPT-05` task object starved successive competitors (`1728, 1728, 480, 0, 0` inner evals). `alpha-r1` `OPT-05` results are superseded and retained only for audit transparency. The `alpha-r1` recursive experiment used separate `make_meta_optimiser_task(...)` instances per phase so its verdict (`inconclusive`, paired delta `+0.0062`, CI95 `[-0.0112, +0.0234]`) was unaffected by cross-competitor starvation, though its fixed-search control previously peeked at `[gen0, gen1]` and only ran 1 phase budget — fixed in `alpha-r2` below.

## 2. Benchmark Discrimination Audit (`OPT-01`..`OPT-05`, `alpha-r3`)

| Race | Tasks | Difficulty (mean NAUC) | Min | Max | Spread | Std | Ceiling (>0.95) | Dev→Confirm Gap | Inter-task Spearman |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `OPT-01` | 9 | 0.3677 | 0.3136 | 0.4349 | 0.1213 | 0.0398 | 0.00 | — | -0.006 |
| `OPT-02` | 4 | 0.8466 | 0.8277 | 0.8662 | 0.0386 | 0.0147 | 0.00 | — | -0.085 |
| `OPT-03` | 5 | 0.3622 | 0.3503 | 0.3843 | 0.0340 | 0.0111 | 0.00 | — | +0.003 |
| `OPT-04` | 6 | 0.8904 | 0.8801 | 0.9131 | 0.0330 | 0.0093 | 0.00 | — | -0.004 |
| `OPT-05` | 1 | 0.3907 | 0.3791 | 0.4027 | 0.0235 | 0.0087 | 0.00 | — | -0.655 |

## 3. Reference Optimizer & Baseline Benchmarks (`fresh_confirmation`)

| Race | Suite Digest | Optimiser | Kind | Mean NAUC | 95% CI | Wall (s) | NAUC/s | Inner Evals | Proxy |
|---|---|---|---|---:|---|---:|---:|---:|---|
| `OPT-01` | `b94556583ffc` | `cubeans_pt_emc` | `cubeans_pt_emc_adapter` | 0.4349 | [0.3574, 0.5069] | 29.247 | 0.01 | 0 | no |
| `OPT-01` | `b94556583ffc` | `local_search` | `conventional_baseline` | 0.4158 | [0.3345, 0.4823] | 0.095 | 4.36 | 0 | no |
| `OPT-01` | `b94556583ffc` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.3913 | [0.3032, 0.5299] | 0.201 | 1.95 | 0 | no |
| `OPT-01` | `b94556583ffc` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.3841 | [0.3431, 0.4337] | 0.229 | 1.68 | 0 | no |
| `OPT-01` | `b94556583ffc` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.3671 | [0.3187, 0.4398] | 0.291 | 1.26 | 0 | no |
| `OPT-01` | `b94556583ffc` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.3481 | [0.2844, 0.3945] | 0.258 | 1.35 | 0 | no |
| `OPT-01` | `b94556583ffc` | `simulated_annealing` | `conventional_baseline` | 0.3294 | [0.2715, 0.3830] | 0.098 | 3.36 | 0 | no |
| `OPT-01` | `b94556583ffc` | `uniform_random` | `conventional_baseline` | 0.3247 | [0.2903, 0.3801] | 0.076 | 4.28 | 0 | no |
| `OPT-01` | `b94556583ffc` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.3136 | [0.2681, 0.3442] | 2.049 | 0.15 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `local_search` | `conventional_baseline` | 0.8662 | [0.8459, 0.9073] | 0.035 | 24.44 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.8661 | [0.8441, 0.9103] | 0.084 | 10.34 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `cubeans_pt_emc` | `cubeans_pt_emc_adapter` | 0.8635 | [0.7754, 0.9452] | 13.078 | 0.07 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.8523 | [0.8091, 0.9131] | 0.122 | 7.00 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `simulated_annealing` | `conventional_baseline` | 0.8412 | [0.8083, 0.9062] | 0.037 | 22.50 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.8368 | [0.7936, 0.9023] | 0.105 | 7.97 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `uniform_random` | `conventional_baseline` | 0.8335 | [0.7911, 0.8602] | 0.032 | 26.23 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.8319 | [0.7939, 0.8702] | 0.092 | 9.03 | 0 | no |
| `OPT-02` | `e00f6f04204e` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.8277 | [0.7651, 0.8591] | 0.127 | 6.54 | 0 | no |
| `OPT-03` | `7575cdec8130` | `simulated_annealing` | `conventional_baseline` | 0.3843 | [0.3443, 0.4425] | 0.357 | 1.08 | 0 | no |
| `OPT-03` | `7575cdec8130` | `local_search` | `conventional_baseline` | 0.3761 | [0.3379, 0.4112] | 0.362 | 1.04 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.3685 | [0.3494, 0.3961] | 0.462 | 0.80 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.3617 | [0.3361, 0.3912] | 0.501 | 0.72 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.3584 | [0.3442, 0.3799] | 0.537 | 0.67 | 0 | no |
| `OPT-03` | `7575cdec8130` | `uniform_random` | `conventional_baseline` | 0.3549 | [0.3379, 0.3731] | 0.359 | 0.99 | 0 | no |
| `OPT-03` | `7575cdec8130` | `cubeans_pt_emc` | `cubeans_pt_emc_adapter` | 0.3527 | [0.2326, 0.4742] | 17.031 | 0.02 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.3527 | [0.3383, 0.3712] | 0.499 | 0.71 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.3503 | [0.3287, 0.3910] | 0.486 | 0.72 | 0 | no |
| `OPT-04` | `65b1bc17f3d7` | `cubeans_pt_emc` | `cubeans_pt_emc_adapter` | 0.9131 | [0.8796, 0.9420] | 19.727 | 0.05 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.8945 | [0.8673, 0.9174] | 0.121 | 7.38 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `simulated_annealing` | `conventional_baseline` | 0.8933 | [0.8467, 0.9254] | 0.052 | 17.24 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `local_search` | `conventional_baseline` | 0.8915 | [0.8653, 0.9197] | 0.049 | 18.09 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.8889 | [0.8455, 0.9118] | 0.186 | 4.78 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `uniform_random` | `conventional_baseline` | 0.8867 | [0.8752, 0.9073] | 0.045 | 19.63 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.8835 | [0.8742, 0.8926] | 0.129 | 6.84 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.8821 | [0.8623, 0.9054] | 0.187 | 4.71 | 0 | yes (CPU proxy) |
| `OPT-04` | `65b1bc17f3d7` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.8801 | [0.8652, 0.9030] | 0.151 | 5.82 | 0 | yes (CPU proxy) |
| `OPT-05` | `5fa523fa26d1` | `cubeans_pt_emc` | `cubeans_pt_emc_adapter` | 0.4027 | [0.3733, 0.4217] | 1.018 | 0.40 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.3978 | [0.3732, 0.4147] | 0.665 | 0.60 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.3965 | [0.3860, 0.4068] | 0.800 | 0.50 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.3854 | [0.3704, 0.3992] | 0.647 | 0.60 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.3825 | [0.3608, 0.4006] | 0.629 | 0.61 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.3791 | [0.3610, 0.4074] | 0.661 | 0.57 | 3840 | no |

## 4. Larger Bounded Recursive Experiment (`Gen 0 -> ... -> Gen N` vs Matched Controls)

- **Mechanism:** `gen_k_instantiated_as_outer_meta_optimiser_on_stateless_OPT-05_guided`
- **Verdict:** **`inconclusive`** *(honest finite-budget outcome; never manufactured)*
- **Dev inner digest:** `fd65e7f7a9b17b2b` | **Confirmation digest:** `da9a787fffb94940`
- **Final vs Fixed-Gen0 Control (no peeking):** `-0.0009` (CI95 `[-0.0251, +0.0223]`, Cohen's d `-0.015`, n=25)
- **Final vs Random-Search Control:** `-0.0160` (CI95 `[-0.0560, +0.0177]`, Cohen's d `-0.166`)
- **Best conventional baseline:** `uniform_random` = `0.2538`
- **Total compute:** outer=`90`, inner=`14400`

| Stage | Label | SHA-256 (prefix) | Discovered By | Confirm NAUC | 95% CI | Outer Evals | Inner Evals |
|---|---|---|---|---:|---|---:|---:|
| Gen 0 | `gen0` | `6c37d3d58006` | `reference_seed` | 0.2736 | [0.2230, 0.3229] | 0 | 0 |
| Gen 1 | `gen1` | `4a32a8ddbc6b` | `gen0_searching_OPT-05` | 0.2605 | [0.2160, 0.3670] | 10 | 1600 |
| Gen 2 | `gen2` | `1d002a24106a` | `gen1_searching_OPT-05` | 0.2717 | [0.2160, 0.3670] | 10 | 1600 |
| Gen 3 | `gen3_recursive` | `79ab790724d5` | `gen2_searching_OPT-05` | 0.2611 | [0.2116, 0.2884] | 10 | 1600 |
| Control | `control_fixed_gen0` | `086f6fa4e39d` | `fixed_gen0_searching_OPT-05_no_peeking` | 0.2621 | [0.2335, 0.3055] | 30 | 4800 |
| Control | `control_random_search` | `c4e44f8f393f` | `uniform_random_mutations_OPT-05` | 0.2771 | [0.2463, 0.3340] | 30 | 4800 |

### RSI Diagnostics (Neutrality, Effective Diversity & Surrogate Calibration)
- **Behaviourally neutral mutation rate:** `30.00%` (3/10 syntactically distinct mutations)
- **Effective vs nominal diversity:** `9/12` (ratio `0.7500`)
- **Surrogate LOO Spearman calibration:** `-0.8542` (n=12)
- **Dev→Confirm overfitting gap:** `0.197563`
- **Same-seed-pool meta-searcher head-to-head (3 reps):** Final vs Gen 0 mean delta `-0.0056`, Final vs Random mean delta `-0.0117`

### Transfer onto Real RtZ Challenges (`N03`, `M03`, `A01`, `O02`)
- **Suite digest:** `ad7b511a6c2b39b2` | **Budget:** `32`
- **Gen 0 NAUC:** `0.4856` → **Final Gen NAUC:** `0.4743` (delta `-0.0113`, CI95 `[-0.0377, +0.0120]`)
