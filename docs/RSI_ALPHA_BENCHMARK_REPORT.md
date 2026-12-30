# RSI@home Alpha — Phase B Local CPU Benchmark & Recursive Experiment Report

- **Contracts SHA-256 (`challenges/rsi_at_home/contracts.json`):** `18c9d13ab1307b36dddbf37a42875d69d4f4ad3130faff7980af9d043546a9d1`
- **Confirmation salt:** `rsi-alpha-phase-b-2026-12-30` (`sha256=7469ee7de334f4d0b53d22e081c499ed551f19001f886b25b00905fc539e3057`)
- **Total runtime:** `2.661s` (pure-stdlib Python CPU, zero external dependencies)
- **CuBeans PT-EMC (`570a9ce2`):** `available=False` — Optional upstream Chokyotager/CuBeans (570a9ce2) + numpy/scikit-learn not installed in this CPU environment; pt_emc_probe fails closed without substituting approximations.

## 1. Reference Optimizer Benchmarks (`OPT-01`..`OPT-05`, `fresh_confirmation`)

| Race | Suite Digest | Tasks | Budget | Optimiser | Mean NAUC | 95% CI | Wall (s) | NAUC/s | Inner Evals | Proxy |
|---|---|---:|---:|---|---:|---|---:|---:|---:|---|
| `OPT-01` | `4add7e1b1c63` | 9 | 48 | `opt_metropolis_v1` | 0.3193 | [0.2464, 0.3572] | 0.082 | 3.89 | 0 | no |
| `OPT-01` | `4add7e1b1c63` | 9 | 48 | `opt_sa_adaptive_v1` | 0.3233 | [0.2791, 0.3470] | 0.124 | 2.61 | 0 | no |
| `OPT-01` | `4add7e1b1c63` | 9 | 48 | `opt_es_momentum_v1` | 0.3312 | [0.2878, 0.4082] | 0.093 | 3.58 | 0 | no |
| `OPT-01` | `4add7e1b1c63` | 9 | 48 | `opt_pt_emc_archive_v1` | 0.2841 | [0.2567, 0.3311] | 0.104 | 2.73 | 0 | no |
| `OPT-01` | `4add7e1b1c63` | 9 | 48 | `opt_surrogate_qd_v1` | 0.3200 | [0.2741, 0.3535] | 0.534 | 0.60 | 0 | no |
| `OPT-02` | `8ee239c82d52` | 4 | 48 | `opt_metropolis_v1` | 0.8395 | [0.7841, 0.8927] | 0.033 | 25.49 | 0 | no |
| `OPT-02` | `8ee239c82d52` | 4 | 48 | `opt_sa_adaptive_v1` | 0.7476 | [0.7180, 0.7884] | 0.051 | 14.75 | 0 | no |
| `OPT-02` | `8ee239c82d52` | 4 | 48 | `opt_es_momentum_v1` | 0.8203 | [0.7884, 0.8788] | 0.036 | 22.82 | 0 | no |
| `OPT-02` | `8ee239c82d52` | 4 | 48 | `opt_pt_emc_archive_v1` | 0.7950 | [0.7433, 0.8380] | 0.042 | 18.80 | 0 | no |
| `OPT-02` | `8ee239c82d52` | 4 | 48 | `opt_surrogate_qd_v1` | 0.7955 | [0.7307, 0.8609] | 0.050 | 15.92 | 0 | no |
| `OPT-03` | `e6a8cfe65d78` | 2 | 48 | `opt_metropolis_v1` | 0.4944 | [0.4421, 0.5391] | 0.067 | 7.34 | 0 | no |
| `OPT-03` | `e6a8cfe65d78` | 2 | 48 | `opt_sa_adaptive_v1` | 0.4036 | [0.3665, 0.4440] | 0.077 | 5.27 | 0 | no |
| `OPT-03` | `e6a8cfe65d78` | 2 | 48 | `opt_es_momentum_v1` | 0.4796 | [0.4069, 0.5260] | 0.073 | 6.56 | 0 | no |
| `OPT-03` | `e6a8cfe65d78` | 2 | 48 | `opt_pt_emc_archive_v1` | 0.5304 | [0.5195, 0.5371] | 0.079 | 6.71 | 0 | no |
| `OPT-03` | `e6a8cfe65d78` | 2 | 48 | `opt_surrogate_qd_v1` | 0.4737 | [0.4414, 0.4909] | 0.084 | 5.62 | 0 | no |
| `OPT-04` | `85df5ddd9160` | 1 | 48 | `opt_metropolis_v1` | 0.9978 | [0.9973, 0.9982] | 0.007 | 136.76 | 0 | yes (CPU proxy) |
| `OPT-04` | `85df5ddd9160` | 1 | 48 | `opt_sa_adaptive_v1` | 0.9973 | [0.9967, 0.9981] | 0.011 | 86.97 | 0 | yes (CPU proxy) |
| `OPT-04` | `85df5ddd9160` | 1 | 48 | `opt_es_momentum_v1` | 0.9966 | [0.9960, 0.9973] | 0.007 | 135.94 | 0 | yes (CPU proxy) |
| `OPT-04` | `85df5ddd9160` | 1 | 48 | `opt_pt_emc_archive_v1` | 0.9973 | [0.9949, 0.9985] | 0.009 | 110.54 | 0 | yes (CPU proxy) |
| `OPT-04` | `85df5ddd9160` | 1 | 48 | `opt_surrogate_qd_v1` | 0.9967 | [0.9957, 0.9972] | 0.013 | 79.01 | 0 | yes (CPU proxy) |
| `OPT-05` | `35f64bec3a2f` | 1 | 6 | `opt_metropolis_v1` | 0.5400 | [0.5156, 0.5603] | 0.260 | 2.08 | 1728 | no |
| `OPT-05` | `35f64bec3a2f` | 1 | 6 | `opt_sa_adaptive_v1` | 0.5340 | [0.5129, 0.5603] | 0.248 | 2.15 | 1728 | no |
| `OPT-05` | `35f64bec3a2f` | 1 | 6 | `opt_es_momentum_v1` | 0.1868 | [0.0000, 0.5603] | 0.070 | 2.66 | 480 | no |
| `OPT-05` | `35f64bec3a2f` | 1 | 6 | `opt_pt_emc_archive_v1` | 0.0000 | [0.0000, 0.0000] | 0.017 | 0.00 | 0 | no |
| `OPT-05` | `35f64bec3a2f` | 1 | 6 | `opt_surrogate_qd_v1` | 0.0000 | [0.0000, 0.0000] | 0.018 | 0.00 | 0 | no |

## 2. Genuine Bounded Recursive Experiment (`Gen 0 -> Gen 1 -> Gen 2` vs Fixed-Search Control)

- **Mechanism:** `gen1_instantiated_as_outer_meta_optimiser_on_OPT-05`
- **Verdict:** **`inconclusive`** *(honest finite-budget outcome; never manufactured)*
- **Dev inner digest:** `9dbded049dc22768` | **Confirmation digest:** `9cca0f391db5e449`
- **Gen 2 vs Control paired delta:** `+0.0062` (CI95 `[-0.0112, +0.0234]`, n=9)
- **Total compute:** outer=18, inner=2592
- **Safety flags:** `auto_deployed_to_production=False`, `modified_evaluator=False`, `modified_limits=False`

| Stage | Label | SHA-256 (prefix) | Discovered By | Confirm NAUC | Outer Evals | Inner Evals |
|---|---|---|---|---:|---:|---:|
| Gen 0 | `gen0` | `6c37d3d58006` | `reference_seed` | 0.5430 | 0 | 0 |
| Gen 1 | `gen1` | `5d8311464596` | `gen0_searching_OPT-05` | 0.5611 | 6 | 864 |
| Gen 2 | `gen2_recursive` | `7fd8c8a1516b` | `gen1_searching_OPT-05` | 0.5599 | 6 | 864 |
| Control | `control_gen2` | `07f68c52521f` | `fixed_gen0_searching_OPT-05` | 0.5537 | 6 | 864 |
