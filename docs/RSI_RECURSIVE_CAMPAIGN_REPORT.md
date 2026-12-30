# Bounded Recursive Optimiser Campaign (`alpha-r4`, `G0 -> G5`)

Generated: `2026-12-30T21:22:44Z` | Wall time: `16.0984s` | Verdict: **`inconclusive`**

## Outer-Optimiser Ablation (does replacing `G0` change proposals?)

- `proposals_differ`: **`True`** (first divergence step: `1`, overlap: `0/4`)
- `mean_abs_mutation_rate_diff`: `0.025624`

## Surrogate-Guided vs Unguided Outer Selection Check

- `archive_size`: `30` | `selection_differs_from_unguided`: **`True`** | `changed_from_first`: `3`

## Untouched Confirmation Results (`alpha-r4` matched dims)

| Method | Mean NAUC | 95% CI | Overhead (s) | Evals |
|---|---:|---|---:|---:|
| `G0_fixed_metropolis` | 0.4382 | [0.4091, 0.4651] | 0.0027 | 2880 |
| `G5_recursive` | 0.4424 | [0.4004, 0.4992] | 0.0028 | 2880 |
| `equal_budget_fixed_g0_outer` | 0.4476 | [0.4261, 0.4699] | 0.0027 | 2880 |
| `equal_budget_random_search` | 0.4354 | [0.3960, 0.4696] | 0.0042 | 2880 |
| `control_1coord` | 0.4631 | [0.4133, 0.5141] | 0.0026 | 2880 |
| `control_1_over_d` | 0.4479 | [0.4188, 0.4751] | 0.0035 | 2880 |
| `local_search` | 0.4393 | [0.3972, 0.4668] | 0.0006 | 2880 |
| `simulated_annealing` | 0.4338 | [0.3952, 0.4621] | 0.0007 | 2880 |
| `uniform_random` | 0.4053 | [0.3656, 0.4507] | 0.0005 | 2880 |

## Paired Deltas

| Comparison | Mean Δ | 95% CI | Cohen's d | W/T/L |
|---|---:|---|---:|---|
| `G5_vs_G0_fixed_metropolis` | +0.0041 | [-0.0233, +0.0316] | 0.038 | 23/13/24 |
| `G5_vs_equal_budget_fixed_g0_outer` | -0.0052 | [-0.0378, +0.0271] | -0.039 | 25/11/24 |
| `G5_vs_equal_budget_random_search` | +0.0069 | [-0.0419, +0.0496] | 0.040 | 24/12/24 |
| `G5_vs_control_1coord` | -0.0208 | [-0.0570, +0.0118] | -0.147 | 18/12/30 |
| `G5_vs_control_1_over_d` | -0.0055 | [-0.0402, +0.0294] | -0.040 | 21/11/28 |
| `G5_vs_local_search` | +0.0030 | [-0.0331, +0.0356] | 0.021 | 30/6/24 |
| `G5_vs_simulated_annealing` | +0.0086 | [-0.0252, +0.0435] | 0.062 | 29/6/25 |
| `G5_vs_uniform_random` | +0.0370 | [-0.0006, +0.0767] | 0.231 | 26/12/22 |
