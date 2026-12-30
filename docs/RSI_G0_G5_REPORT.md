# Bounded G0→G5 Recursive Optimiser Experiment

Generated: `2026-12-30T21:06:03Z` | Wall time: `97.793s` | Discovery cost: `14880` inner evals (`G0→G5`) vs `14880` (equal-budget random).

## Honest Verdict

- **Recursive improvement achieved (beats G0 AND equal-budget random, 95% CI > 0):** `False`
- **Unbiased `t0.50` eval ratio vs G0:** `None` (`2x`: `False`, `5x`: `False`, `10x`: `False`)
- **Unbiased `t0.50` eval ratio vs uniform random:** `0.526`
- **Genuine CuBeans PT-EMC (`is_fallback=false`):** `True`

## Generation-by-Generation Trajectory

| Gen | Dev NAUC | Conf NAUC | Conf 95% CI | `t0.50` Hit | `t0.50` Evals | LOO ρ | Accepted | Suppressed |
|---:|---:|---:|---|---:|---:|---:|---|---|
| G0 | 0.5289 | 0.3925 | [0.2802, 0.5217] | 0.53 | 17.94 | — | — | — |
| G1 | 0.5368 | 0.3988 | [0.2830, 0.5243] | 0.47 | 15.93 | 0.8571 | surrogate | — |
| G2 | 0.5368 | 0.3988 | [0.2830, 0.5243] | 0.47 | 15.93 | 0.456 | — | — |
| G3 | 0.5393 | 0.3967 | [0.2827, 0.5206] | 0.50 | 17.13 | 0.4158 | budget_split | — |
| G4 | 0.5887 | 0.4286 | [0.3155, 0.5515] | 0.50 | 12.6 | 0.36 | exploration_split | — |
| G5 | 0.5925 | 0.3959 | [0.2886, 0.5159] | 0.47 | 15.79 | 0.3065 | acceptance | — |

## Held-Out Comparison vs All Controls (`budget=48`, 6 held-out seeds)

| Method | Mean NAUC | 95% CI | `t0.50` Hit | `t0.50` Evals | Wall (s) | Overhead (s) | Peak RAM (KB) |
|---|---:|---|---:|---:|---:|---:|---:|
| `g5_recursive` | 0.3959 | [0.2886, 0.5159] | 0.47 | 15.79 | 3.830 | 3.687 | 67.5 |
| `g0_fixed_metropolis` | 0.3925 | [0.2802, 0.5217] | 0.53 | 17.94 | 0.448 | 0.311 | 54.4 |
| `equal_budget_random_search` | 0.3835 | [0.2698, 0.5127] | 0.50 | 16.87 | 0.546 | 0.399 | 107.9 |
| `hill_climbing` | 0.4301 | [0.3133, 0.5725] | 0.47 | 10.07 | 0.193 | 0.067 | 23.2 |
| `simulated_annealing` | 0.4082 | [0.2946, 0.5344] | 0.67 | 20.8 | 0.200 | 0.074 | 23.3 |
| `uniform_random` | 0.4096 | [0.2971, 0.5386] | 0.43 | 8.31 | 0.180 | 0.055 | 19.4 |
| `pr1786_opt01_incumbent` | 0.4487 | [0.3346, 0.5707] | 0.60 | 16.06 | 0.536 | 0.386 | 114.1 |
| `pr1762_opt03_archived` | 0.4660 | [0.3615, 0.5892] | 0.57 | 12.0 | 0.444 | 0.308 | 54.7 |
| `cubeans_pt_emc` | 0.4095 | [0.2251, 0.6247] | 0.50 | 19.0 | 20.493 | 20.428 | 432.6 |

## Paired Deltas (G5 − Control)

| Comparison | Mean Δ | 95% CI | Cohen's d | W/T/L |
|---|---:|---|---:|---|
| `g5_vs_g0` | +0.0034 | [-0.0430, +0.0547] | 0.024 | 8/11/11 |
| `g5_vs_equal_budget_random` | +0.0124 | [-0.0242, +0.0556] | 0.109 | 10/11/9 |
| `g5_vs_hill_climbing` | -0.0343 | [-0.1094, +0.0372] | -0.168 | 10/9/11 |
| `g5_vs_simulated_annealing` | -0.0123 | [-0.0636, +0.0433] | -0.084 | 9/9/12 |
| `g5_vs_uniform_random` | -0.0137 | [-0.0626, +0.0384] | -0.094 | 7/11/12 |
| `g5_vs_pr1786` | -0.0528 | [-0.1177, +0.0125] | -0.291 | 6/10/14 |
| `g5_vs_pr1762` | -0.0702 | [-0.1425, -0.0071] | -0.370 | 9/6/15 |
