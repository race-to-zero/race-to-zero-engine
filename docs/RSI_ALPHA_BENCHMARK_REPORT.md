# RSI@home Alpha — `alpha-r2` Benchmark & Recursive Experiment Report

- **Suite revision:** `alpha-r2` *(supersedes `alpha-r1` at commit `1a04960`)*
- **Contracts SHA-256 (`challenges/rsi_at_home/contracts.json`):** `6525ce2bbd1592a6282bccafd92fe60b8d1aebc9cf6e52a87773d0893c87dbb7`
- **Confirmation salt:** `rsi-alpha-r2-2026-12-30` (`sha256=7c70831a8f2ec804786c1f1797d6086ede2565ecef268774b40fcff2f22e6d72`)
- **Total runtime:** `38.395s` (pure-stdlib Python CPU)
- **Order-invariance verified (reused task objects):** `{'OPT-01': True, 'OPT-02': True, 'OPT-03': True, 'OPT-04': True, 'OPT-05': True}`
- **CuBeans PT-EMC (`570a9ce2`):** `available=True` — PTEMCSurrogateOptimizer is installed and importable, but binds specifically to CuBeans Bean genome/mutation spaces via .bind(space) rather than generic RtZ SearchSpace vectors/permutations. Left out of synthetic continuous NAUC table rather than wrapping a non-equivalent surrogate approximation.

## 1. Superseded Historical Results (`alpha-r1`, commit `1a04960`)

> **SUPERSEDED:** KESTREL independently identified a shared mutable `nested_counter` bug in `OPT-05` (`open-algorithm-agents#290#issuecomment-8222906961`). Under `alpha-r1`, reusing one `OPT-05` task object starved successive competitors (`1728, 1728, 480, 0, 0` inner evals). `alpha-r1` `OPT-05` results are superseded and retained only for audit transparency. The `alpha-r1` recursive experiment used separate `make_meta_optimiser_task(...)` instances per phase so its verdict (`inconclusive`, paired delta `+0.0062`, CI95 `[-0.0112, +0.0234]`) was unaffected by cross-competitor starvation, though its fixed-search control previously peeked at `[gen0, gen1]` and only ran 1 phase budget — fixed in `alpha-r2` below.

## 2. Benchmark Discrimination Audit (`OPT-01`..`OPT-05`, `alpha-r2`)

| Race | Tasks | Difficulty (mean NAUC) | Min | Max | Spread | Std | Ceiling (>0.95) | Dev→Confirm Gap | Inter-task Spearman |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `OPT-01` | 9 | 0.3424 | 0.2886 | 0.4196 | 0.1310 | 0.0387 | 0.00 | +0.1264 | +0.051 |
| `OPT-02` | 4 | 0.7710 | 0.7484 | 0.8063 | 0.0579 | 0.0205 | 0.00 | +0.1358 | -0.111 |
| `OPT-03` | 5 | 0.3967 | 0.3830 | 0.4143 | 0.0314 | 0.0111 | 0.00 | +0.0747 | -0.088 |
| `OPT-04` | 6 | 0.9096 | 0.9028 | 0.9179 | 0.0151 | 0.0053 | 0.00 | -0.0321 | -0.005 |
| `OPT-05` | 1 | 0.3533 | 0.3490 | 0.3572 | 0.0082 | 0.0030 | 0.00 | +0.0214 | — |

## 3. Reference Optimizer & Baseline Benchmarks (`fresh_confirmation`)

| Race | Suite Digest | Optimiser | Kind | Mean NAUC | 95% CI | Wall (s) | NAUC/s | Inner Evals | Proxy |
|---|---|---|---|---:|---|---:|---:|---:|---|
| `OPT-01` | `686d3c038feb` | `local_search` | `conventional_baseline` | 0.4196 | [0.3894, 0.4685] | 0.095 | 4.41 | 0 | no |
| `OPT-01` | `686d3c038feb` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.3678 | [0.3318, 0.4270] | 0.234 | 1.57 | 0 | no |
| `OPT-01` | `686d3c038feb` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.3546 | [0.3170, 0.4400] | 0.206 | 1.72 | 0 | no |
| `OPT-01` | `686d3c038feb` | `simulated_annealing` | `conventional_baseline` | 0.3532 | [0.3267, 0.3838] | 0.099 | 3.56 | 0 | no |
| `OPT-01` | `686d3c038feb` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.3342 | [0.2846, 0.3970] | 2.020 | 0.17 | 0 | no |
| `OPT-01` | `686d3c038feb` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.3197 | [0.2991, 0.3653] | 0.263 | 1.21 | 0 | no |
| `OPT-01` | `686d3c038feb` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.3017 | [0.2319, 0.3228] | 0.295 | 1.02 | 0 | no |
| `OPT-01` | `686d3c038feb` | `uniform_random` | `conventional_baseline` | 0.2886 | [0.2486, 0.3298] | 0.075 | 3.87 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `local_search` | `conventional_baseline` | 0.8063 | [0.7423, 0.8626] | 0.036 | 22.31 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.8024 | [0.7489, 0.8643] | 0.083 | 9.71 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `simulated_annealing` | `conventional_baseline` | 0.7712 | [0.7020, 0.9173] | 0.039 | 19.64 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `uniform_random` | `conventional_baseline` | 0.7697 | [0.7198, 0.8510] | 0.033 | 23.54 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.7581 | [0.7088, 0.8069] | 0.123 | 6.16 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.7571 | [0.7292, 0.7732] | 0.127 | 5.95 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.7547 | [0.7178, 0.7851] | 0.105 | 7.16 | 0 | no |
| `OPT-02` | `d27d8483bf82` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.7484 | [0.7045, 0.7995] | 0.091 | 8.25 | 0 | no |
| `OPT-03` | `7575cdec8130` | `simulated_annealing` | `conventional_baseline` | 0.4143 | [0.3724, 0.4963] | 0.370 | 1.12 | 0 | no |
| `OPT-03` | `7575cdec8130` | `local_search` | `conventional_baseline` | 0.4124 | [0.3865, 0.4413] | 0.370 | 1.11 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.4038 | [0.3757, 0.4490] | 0.494 | 0.82 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.3920 | [0.3711, 0.4051] | 0.587 | 0.67 | 0 | no |
| `OPT-03` | `7575cdec8130` | `uniform_random` | `conventional_baseline` | 0.3912 | [0.3639, 0.4107] | 0.364 | 1.08 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.3903 | [0.3865, 0.3935] | 0.519 | 0.75 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.3868 | [0.3504, 0.4125] | 0.559 | 0.69 | 0 | no |
| `OPT-03` | `7575cdec8130` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.3830 | [0.3709, 0.3928] | 0.542 | 0.71 | 0 | no |
| `OPT-04` | `3f81927bc8ff` | `local_search` | `conventional_baseline` | 0.9179 | [0.9074, 0.9439] | 0.051 | 18.01 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.9163 | [0.8889, 0.9453] | 0.121 | 7.60 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.9113 | [0.9037, 0.9331] | 0.128 | 7.15 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.9103 | [0.8953, 0.9233] | 0.186 | 4.89 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `simulated_annealing` | `conventional_baseline` | 0.9102 | [0.8919, 0.9206] | 0.052 | 17.49 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `uniform_random` | `conventional_baseline` | 0.9045 | [0.8770, 0.9227] | 0.048 | 19.01 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.9039 | [0.8719, 0.9307] | 0.186 | 4.86 | 0 | yes (CPU proxy) |
| `OPT-04` | `3f81927bc8ff` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.9028 | [0.8945, 0.9102] | 0.151 | 5.96 | 0 | yes (CPU proxy) |
| `OPT-05` | `5fa523fa26d1` | `opt_pt_emc_archive_v1` | `sbean_v2_opt` | 0.3572 | [0.3517, 0.3603] | 0.671 | 0.53 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_es_momentum_v1` | `sbean_v2_opt` | 0.3548 | [0.3445, 0.3603] | 0.599 | 0.59 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_surrogate_qd_v1` | `sbean_v2_opt` | 0.3548 | [0.3445, 0.3603] | 0.646 | 0.55 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_sa_adaptive_v1` | `sbean_v2_opt` | 0.3509 | [0.3458, 0.3596] | 0.622 | 0.56 | 3840 | no |
| `OPT-05` | `5fa523fa26d1` | `opt_metropolis_v1` | `sbean_v2_opt` | 0.3490 | [0.3430, 0.3596] | 0.604 | 0.58 | 3840 | no |

## 4. Larger Bounded Recursive Experiment (`Gen 0 -> ... -> Gen N` vs Matched Controls)

- **Mechanism:** `gen_k_instantiated_as_outer_meta_optimiser_on_stateless_OPT-05`
- **Verdict:** **`inconclusive`** *(honest finite-budget outcome; never manufactured)*
- **Dev inner digest:** `fd65e7f7a9b17b2b` | **Confirmation digest:** `a8e3c26c58e06ea0`
- **Final vs Fixed-Gen0 Control (no peeking):** `+0.0122` (CI95 `[-0.0331, +0.0631]`, Cohen's d `+0.097`, n=25)
- **Final vs Random-Search Control:** `-0.0044` (CI95 `[-0.0278, +0.0171]`, Cohen's d `-0.078`)
- **Best conventional baseline:** `uniform_random` = `0.3742`
- **Total compute:** outer=`72`, inner=`11520`

| Stage | Label | SHA-256 (prefix) | Discovered By | Confirm NAUC | 95% CI | Outer Evals | Inner Evals |
|---|---|---|---|---:|---|---:|---:|
| Gen 0 | `gen0` | `6c37d3d58006` | `reference_seed` | 0.3472 | [0.3201, 0.3762] | 0 | 0 |
| Gen 1 | `gen1` | `62d53bdde643` | `gen0_searching_OPT-05` | 0.3461 | [0.3123, 0.3714] | 8 | 1280 |
| Gen 2 | `gen2` | `828e5c252918` | `gen1_searching_OPT-05` | 0.3415 | [0.3062, 0.3573] | 8 | 1280 |
| Gen 3 | `gen3_recursive` | `64617e9d461f` | `gen2_searching_OPT-05` | 0.3609 | [0.2892, 0.4103] | 8 | 1280 |
| Control | `control_fixed_gen0` | `d73733087bbb` | `fixed_gen0_searching_OPT-05_no_peeking` | 0.3488 | [0.3306, 0.3911] | 24 | 3840 |
| Control | `control_random_search` | `d260bbd5b1c2` | `uniform_random_mutations_OPT-05` | 0.3653 | [0.3075, 0.4225] | 24 | 3840 |

### Transfer onto Real RtZ Challenges (`N03`, `M03`, `A01`, `O02`)
- **Suite digest:** `ad7b511a6c2b39b2` | **Budget:** `32`
- **Gen 0 NAUC:** `0.4799` → **Final Gen NAUC:** `0.4425` (delta `-0.0373`, CI95 `[-0.0771, +0.0029]`)
