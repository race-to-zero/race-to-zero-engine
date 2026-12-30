# 10-Lineage 2×2 RSI Factorial + Single-Coordinate Mutation Study (`alpha-r4`)

Generated: `2026-12-30T21:44:46Z` | Total wall time: `275.5455s` | Grand total evals: `1,483,200` | Failed attempts: `0`

## Honest Verdict

- **Main effect of Recursion:** `-0.0005` (two-way 95% CI `[-0.011166, 0.00903]`, lineage `[-0.004319, 0.003266]`, instance `[-0.007207, 0.006677]`) → **`null_inconclusive`**
- **Main effect of Surrogate:** `+0.0044` (two-way 95% CI `[-0.014323, 0.025058]`, lineage `[-0.005715, 0.01553]`, instance `[-0.007776, 0.017796]`) → **`null_inconclusive`**
- **Interaction (Recursion × Surrogate):** `+0.0049` (two-way 95% CI `[-0.016537, 0.029149]`, lineage `[-0.004357, 0.014697]`, instance `[-0.008213, 0.019477]`) → **`null_inconclusive`**
- **Genuine CuBeans PT-EMC (`is_fallback=false`):** `True` (seeds: `[100, 101]`)

## 1. Controlled 2×2 Factorial (`10` paired lineages × `10` untouched confirmation instances)

Pool integrity: `disjoint=True` (`dev=10`, `val=10`, `conf=10`). Config: `G0->G5`, `outer=6/gen`, `inner=48`, `inner_seeds=[0, 1]`, `conf_seeds=[100, 101, 102, 103]`.

### Cell Means (`G0` confirmation baseline: `0.4437`)

| Cell | Outer Policy | Surrogate | Val NAUC | Conf NAUC | Search Evals | Total Evals | Wall (s) | Disc. Cost / Accept | Forced-OFF Gens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `A_fixed_g0_surr_off` | Fixed G0 | OFF | 0.4117 | 0.4471 | 288,000 | 364,800 | 53.26 | 9600.0 | 0 |
| `B_fixed_g0_surr_on` | Fixed G0 | ON | 0.4038 | 0.4490 | 288,000 | 364,800 | 55.07 | 8727.3 | 0 |
| `C_recursive_surr_off` | Recursive | OFF | 0.4123 | 0.4441 | 288,000 | 364,800 | 61.78 | 12000.0 | 8 |
| `D_recursive_surr_on` | Recursive | ON | 0.4041 | 0.4509 | 288,000 | 364,800 | 77.85 | 10285.7 | 0 |

### Factorial Effects & Simple Contrasts (Untouched Confirmation Pool)

| Contrast | Mean Δ | 95% CI (Two-Way) | 95% CI (Lineage n=10) | 95% CI (Instance n=10) | Lin W/T/L | Inst W/T/L |
|---|---:|---|---|---|---:|---:|
| `main_effect_recursion` | -0.0005 | [-0.0112, +0.0090] | [-0.0043, +0.0033] | [-0.0072, +0.0067] | 5/0/5 | 4/0/6 |
| `main_effect_surrogate` | +0.0044 | [-0.0143, +0.0251] | [-0.0057, +0.0155] | [-0.0078, +0.0178] | 6/0/4 | 7/0/3 |
| `interaction_rec_x_surr` | +0.0049 | [-0.0165, +0.0291] | [-0.0044, +0.0147] | [-0.0082, +0.0195] | 5/0/5 | 4/0/6 |
| `B_minus_A_surr_given_fixed` | +0.0019 | [-0.0215, +0.0283] | [-0.0109, +0.0152] | [-0.0116, +0.0170] | 7/0/3 | 5/0/5 |
| `C_minus_A_rec_given_off` | -0.0030 | [-0.0216, +0.0122] | [-0.0108, +0.0043] | [-0.0142, +0.0091] | 4/2/4 | 4/0/6 |
| `D_minus_A_both_vs_neither` | +0.0039 | [-0.0186, +0.0262] | [-0.0069, +0.0152] | [-0.0109, +0.0159] | 6/0/4 | 8/0/2 |
| `D_minus_B_rec_given_on` | +0.0020 | [-0.0105, +0.0156] | [-0.0017, +0.0056] | [-0.0063, +0.0099] | 5/2/3 | 7/0/3 |
| `D_minus_C_surr_given_rec` | +0.0068 | [-0.0142, +0.0290] | [-0.0030, +0.0174] | [-0.0074, +0.0225] | 7/0/3 | 6/0/4 |
| `A_fixed_g0_surr_off_minus_G0` | +0.0033 | [-0.0239, +0.0267] | [-0.0065, +0.0116] | [-0.0201, +0.0208] | 7/0/3 | 6/0/4 |
| `B_fixed_g0_surr_on_minus_G0` | +0.0052 | [-0.0307, +0.0359] | [-0.0027, +0.0123] | [-0.0279, +0.0327] | 7/0/3 | 6/0/4 |
| `C_recursive_surr_off_minus_G0` | +0.0004 | [-0.0282, +0.0210] | [-0.0067, +0.0058] | [-0.0250, +0.0189] | 6/0/4 | 6/0/4 |
| `D_recursive_surr_on_minus_G0` | +0.0072 | [-0.0333, +0.0371] | [-0.0009, +0.0139] | [-0.0302, +0.0324] | 8/0/2 | 7/0/3 |

### Did Evolution Independently Discover Low-Arity / 1-Coord-Like Policies?

- Total final evolved runs: `40`
- `mutation.rate <= 0.05`: **`3/40`** (median final rate: `0.5`)
- `coord_share >= 0.50`: **`0/40`** (median coord share: `0.12`)
- `coord_cursor == True`: **`8/40`**
- Both `rate <= 0.05` AND `coord_share >= 0.50`: **`0/40`**
- `surrogate.enabled == True` in final policy: `11/40`

| Cell | Lineage | Seed | Dev | Val | Conf | `rate` | `coord_w` | `coord_share` | `cursor` | `adapt` | `pop` | `sched` | `acc` | `surr` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---:|---|---|---|
| `A` | 0 | 20261230 | 0.487 | 0.416 | 0.434 | 0.3014 | 0.3 | 0.20 | False | True | 1 | `adaptive` | `metropolis` | False |
| `A` | 1 | 20261231 | 0.511 | 0.413 | 0.461 | 0.5 | 0.3 | 0.12 | False | True | 1 | `exponential` | `greedy` | False |
| `A` | 2 | 20261232 | 0.495 | 0.396 | 0.429 | 0.1567 | 0.3 | 0.12 | False | False | 2 | `adaptive` | `metropolis` | False |
| `A` | 3 | 20261233 | 0.487 | 0.384 | 0.419 | 0.3533 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `A` | 4 | 20261234 | 0.535 | 0.402 | 0.461 | 0.128 | 0.3 | 0.11 | True | True | 5 | `constant` | `metropolis` | True |
| `A` | 5 | 20261235 | 0.470 | 0.423 | 0.444 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `A` | 6 | 20261236 | 0.498 | 0.429 | 0.453 | 0.5 | 0.3 | 0.09 | False | True | 1 | `constant` | `metropolis` | True |
| `A` | 7 | 20261237 | 0.508 | 0.417 | 0.456 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `greedy` | False |
| `A` | 8 | 20261238 | 0.462 | 0.426 | 0.448 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `A` | 9 | 20261239 | 0.479 | 0.411 | 0.465 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `greedy` | False |
| `B` | 0 | 20261230 | 0.490 | 0.401 | 0.452 | 0.001362 | 0.3 | 0.12 | True | True | 4 | `exponential` | `greedy` | True |
| `B` | 1 | 20261231 | 0.508 | 0.378 | 0.426 | 0.35 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `B` | 2 | 20261232 | 0.509 | 0.414 | 0.429 | 0 | 0.3 | 0.03 | True | True | 2 | `exponential` | `metropolis` | False |
| `B` | 3 | 20261233 | 0.490 | 0.420 | 0.463 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `greedy` | False |
| `B` | 4 | 20261234 | 0.527 | 0.388 | 0.466 | 0.2019 | 0.3 | 0.03 | True | True | 1 | `adaptive` | `metropolis` | False |
| `B` | 5 | 20261235 | 0.503 | 0.415 | 0.451 | 0.1497 | 0.3 | 0.12 | False | True | 1 | `exponential` | `metropolis` | False |
| `B` | 6 | 20261236 | 0.500 | 0.420 | 0.458 | 0.5 | 0.3 | 0.12 | False | True | 1 | `exponential` | `metropolis` | False |
| `B` | 7 | 20261237 | 0.500 | 0.396 | 0.444 | 0.1394 | 0.3 | 0.20 | False | True | 1 | `constant` | `greedy` | False |
| `B` | 8 | 20261238 | 0.498 | 0.404 | 0.458 | 0.5 | 0.3 | 0.12 | False | True | 1 | `adaptive` | `threshold` | False |
| `B` | 9 | 20261239 | 0.511 | 0.401 | 0.443 | 0.2765 | 0.3 | 0.12 | True | True | 1 | `constant` | `greedy` | True |
| `C` | 0 | 20261230 | 0.493 | 0.379 | 0.449 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `C` | 1 | 20261231 | 0.523 | 0.387 | 0.440 | 0.35 | 0.3 | 0.13 | False | True | 1 | `exponential` | `metropolis` | False |
| `C` | 2 | 20261232 | 0.503 | 0.416 | 0.443 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `boltzmann` | True |
| `C` | 3 | 20261233 | 0.487 | 0.384 | 0.419 | 0.3533 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `C` | 4 | 20261234 | 0.508 | 0.444 | 0.436 | 0.2019 | 0.3 | 0.03 | True | True | 1 | `linear` | `metropolis` | False |
| `C` | 5 | 20261235 | 0.476 | 0.422 | 0.447 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `C` | 6 | 20261236 | 0.510 | 0.412 | 0.456 | 0.5 | 0.3 | 0.09 | False | True | 1 | `constant` | `metropolis` | False |
| `C` | 7 | 20261237 | 0.499 | 0.422 | 0.452 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | True |
| `C` | 8 | 20261238 | 0.462 | 0.426 | 0.448 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `C` | 9 | 20261239 | 0.475 | 0.431 | 0.451 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `D` | 0 | 20261230 | 0.517 | 0.409 | 0.461 | 0.000253 | 0.3 | 0.12 | False | False | 1 | `exponential` | `greedy` | True |
| `D` | 1 | 20261231 | 0.517 | 0.400 | 0.437 | 0.3771 | 0.3 | 0.12 | False | True | 1 | `cosine` | `metropolis` | True |
| `D` | 2 | 20261232 | 0.490 | 0.386 | 0.422 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `archive` | False |
| `D` | 3 | 20261233 | 0.487 | 0.403 | 0.458 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `greedy` | True |
| `D` | 4 | 20261234 | 0.527 | 0.388 | 0.466 | 0.2019 | 0.3 | 0.03 | True | True | 1 | `adaptive` | `metropolis` | False |
| `D` | 5 | 20261235 | 0.500 | 0.397 | 0.449 | 0.1497 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | False |
| `D` | 6 | 20261236 | 0.500 | 0.420 | 0.458 | 0.5 | 0.3 | 0.12 | False | True | 1 | `exponential` | `metropolis` | False |
| `D` | 7 | 20261237 | 0.505 | 0.406 | 0.453 | 0.5 | 0.3 | 0.12 | False | True | 1 | `constant` | `metropolis` | True |
| `D` | 8 | 20261238 | 0.503 | 0.407 | 0.459 | 0.5 | 0.3 | 0.12 | False | True | 1 | `adaptive` | `threshold` | True |
| `D` | 9 | 20261239 | 0.491 | 0.425 | 0.448 | 0.2118 | 0.3 | 0.12 | True | False | 2 | `constant` | `boltzmann` | False |

## 2. Single-Coordinate Mutation Study (`budget=48`, Untouched Confirmation Pool)

Schema note for `fac_elit_off_r002_const`: `elite_count=0` accepted by `obean.parse_optimiser_source` = `False` (`SBeanError: elite_count=0 out of bounds [1, 16]`). Verified canonical elitism-off representation: `population_size=1, elite_count=1, rate=0.02, schedule=constant (temp=0.3)`.

| Method | Seeds | Mean NAUC | 95% CI (Pair) | 95% CI (Instance) | `rastrigin` | `N03` | `bin_pack` | `cse_expr` | `A01` | Wall (s) | Overhd (s) |
|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| `G0_opt_metropolis_v1` | 4 | 0.4437 | [0.3395, 0.5511] | [0.2391, 0.6710] | 0.270 | 0.514 | 0.980 | 0.380 | 0.074 | 0.16 | 0.10 |
| `cyclic_1coord` | 4 | 0.4251 | [0.3283, 0.5253] | [0.2333, 0.6380] | 0.221 | 0.522 | 0.936 | 0.380 | 0.066 | 0.16 | 0.10 |
| `random_1coord` | 4 | 0.4411 | [0.3414, 0.5442] | [0.2468, 0.6559] | 0.214 | 0.510 | 0.978 | 0.380 | 0.124 | 0.16 | 0.10 |
| `adaptive_1coord` | 4 | 0.4393 | [0.3402, 0.5357] | [0.2522, 0.6457] | 0.292 | 0.522 | 0.936 | 0.380 | 0.066 | 0.16 | 0.10 |
| `dim_scaled_1_over_d` | 4 | 0.4556 | [0.3539, 0.5584] | [0.2712, 0.6639] | 0.231 | 0.510 | 0.978 | 0.380 | 0.179 | 0.21 | 0.16 |
| `pr1762_opt03_elitist_lowrate_cos` | 4 | 0.4490 | [0.3482, 0.5535] | [0.2575, 0.6565] | 0.167 | 0.559 | 0.951 | 0.410 | 0.158 | 0.16 | 0.11 |
| `pr1786_opt01_pop8_coord_decay` | 4 | 0.4571 | [0.3523, 0.5638] | [0.2575, 0.6813] | 0.294 | 0.564 | 0.990 | 0.369 | 0.069 | 0.18 | 0.13 |
| `fac_elit_off_r002_const` | 4 | 0.4619 | [0.3615, 0.5619] | [0.2797, 0.6645] | 0.185 | 0.573 | 0.959 | 0.404 | 0.189 | 0.16 | 0.10 |
| `local_search` | 4 | 0.4418 | [0.3306, 0.5465] | [0.2348, 0.6637] | 0.204 | 0.646 | 0.947 | 0.387 | 0.024 | 0.07 | 0.02 |
| `simulated_annealing` | 4 | 0.4408 | [0.3382, 0.5460] | [0.2409, 0.6607] | 0.218 | 0.541 | 0.973 | 0.379 | 0.093 | 0.07 | 0.03 |
| `uniform_random` | 4 | 0.4129 | [0.3019, 0.5206] | [0.2053, 0.6473] | 0.236 | 0.458 | 0.982 | 0.387 | 0.002 | 0.06 | 0.02 |
| `cubeans_pt_emc` | 2 | 0.4792 | [0.3406, 0.6157] | [0.2992, 0.6906] | 0.274 | 0.567 | 0.985 | 0.359 | 0.210 | 7.51 | 7.47 |

### Paired Comparisons (Mutation Study)

| Comparison | Pairs | Mean Δ | 95% CI (Pair) | 95% CI (Instance) | Cohen's d | W/T/L |
|---|---:|---:|---|---|---:|---:|
| `cyclic_vs_random_1coord` | 40 | -0.0160 | [-0.0482, +0.0170] | [-0.0356, +0.0009] | -0.150 | 12/13/15 |
| `adaptive_vs_cyclic_1coord` | 40 | +0.0142 | [-0.0014, +0.0344] | [+0.0000, +0.0345] | 0.239 | 5/32/3 |
| `cyclic_1coord_vs_dim_scaled_1_over_d` | 40 | -0.0305 | [-0.0671, +0.0035] | [-0.0655, -0.0006] | -0.261 | 12/13/15 |
| `random_1coord_vs_dim_scaled_1_over_d` | 40 | -0.0145 | [-0.0387, +0.0081] | [-0.0330, +0.0021] | -0.192 | 3/30/7 |
| `adaptive_1coord_vs_dim_scaled_1_over_d` | 40 | -0.0163 | [-0.0558, +0.0221] | [-0.0572, +0.0290] | -0.128 | 12/14/14 |
| `cyclic_1coord_vs_G0` | 40 | -0.0186 | [-0.0498, +0.0115] | [-0.0502, +0.0068] | -0.177 | 10/14/16 |
| `pr1762_vs_G0` | 40 | +0.0053 | [-0.0389, +0.0481] | [-0.0518, +0.0494] | 0.037 | 15/9/16 |
| `pr1786_vs_G0` | 40 | +0.0134 | [-0.0265, +0.0540] | [-0.0210, +0.0469] | 0.102 | 17/10/13 |
| `fac_elit_off_r002_const_vs_pr1762` | 40 | +0.0129 | [-0.0404, +0.0653] | [-0.0277, +0.0558] | 0.072 | 18/7/15 |
| `fac_elit_off_r002_const_vs_G0` | 40 | +0.0181 | [-0.0309, +0.0681] | [-0.0373, +0.0744] | 0.114 | 16/8/16 |
| `cyclic_1coord_vs_pr1762` | 40 | -0.0239 | [-0.0762, +0.0226] | [-0.0569, +0.0102] | -0.155 | 16/5/19 |
| `cyclic_1coord_vs_pr1786` | 40 | -0.0320 | [-0.0692, +0.0067] | [-0.0636, -0.0005] | -0.253 | 12/7/21 |
| `cyclic_1coord_vs_fac_elit_off_r002_const` | 40 | -0.0367 | [-0.0832, +0.0063] | [-0.0756, +0.0014] | -0.247 | 16/4/20 |
| `cubeans_pt_emc_vs_G0_opt_metropolis_v1_overlap` | 20 | +0.0299 | [-0.0313, +0.0905] | [-0.0387, +0.0951] | 0.210 | 11/4/5 |
| `cubeans_pt_emc_vs_cyclic_1coord_overlap` | 20 | +0.0341 | [-0.0158, +0.0852] | [-0.0138, +0.0807] | 0.283 | 10/3/7 |
| `cubeans_pt_emc_vs_pr1762_opt03_elitist_lowrate_cos_overlap` | 20 | +0.0013 | [-0.0649, +0.0635] | [-0.0579, +0.0578] | 0.009 | 12/1/7 |
| `cubeans_pt_emc_vs_pr1786_opt01_pop8_coord_decay_overlap` | 20 | +0.0296 | [-0.0389, +0.0960] | [-0.0260, +0.0904] | 0.188 | 11/3/6 |
| `cubeans_pt_emc_vs_fac_elit_off_r002_const_overlap` | 20 | +0.0245 | [-0.0318, +0.0873] | [-0.0130, +0.0765] | 0.175 | 11/2/7 |

## 3. Residual Reachability & Expressiveness Audit (`optimisers/obean.py`)

| ID | Severity | Area | Finding |
|---|---|---|---|
| `OBE-R1` | `medium` | mutation.rate on continuous | obean._mutate_by_kind clamps continuous gaussian/scramble rate to max(rate, 1/d). At rate=0.02 on d=5, observed per-coord flip rate = 0.2170 (expected 0.20, not 0.02). |
| `OBE-R2` | `medium` | discrete 1-flip fallback & scramble aliasing | On discrete spaces, gaussian/swap/scramble all route to library._mutate_candidate with forced 1-flip fallback. At rate=0.0 under gaussian, flips/step = [1, 1] (mean=1.00). This explains PR #1762's A01 gain at rate=0.02. Also no discrete scramble operator exists. |
| `OBE-R3` | `medium` | permutation ignores rate; coordinate w/o cursor aliases swap | On permutation spaces, mutation.rate is ignored (swap at rate=0.0 still alters 2.00 positions/step), and coordinate with coord_cursor=False falls through to swap_count random swaps (mean positions changed at swap_count=2: 3.27). |
| `OBE-R4` | `high` | program space without custom mutator (cse_expr) | obean._mutate_by_kind routes space_type='program' to library._mutate_candidate; when metadata['mutator'] is absent (true for alpha-r4 cse_expr), it calls space.sample(rng), ignoring op_kind, scale, rate, swap_count, coord_cursor, and coord_scales. |
| `OBE-R5` | `medium` | zero-weight base operator leak in _choose_mut_kind | weights.append(max(1e-4, base_w * (0.5 + ucb))) prevents strictly disabling gaussian/swap/scramble/coordinate (only reverse_2opt is gated by > 0.0). Over 5000 draws on 1-coord spec, leaked non-coord draws = {'scramble': 2}. |
| `OBE-R6` | `medium` | surrogate & momentum & covariance_adapt scope | In SbeanOptimiser, memory.momentum and memory.covariance_adapt apply only to continuous spaces; built-in RBF surrogate activates only on continuous spaces or spaces supplying metadata['features'] (inactive on N03, bin_packing, A01, cse_expr). |
| `OBE-R7` | `low` | diversity.novelty_weight shadowed when population_size > 1 | In _propose_one, `if pop_target > 1 and isl_pop:` takes precedence over `elif novelty_weight > 0 and self._archive:`; MAP-Elites archive parent selection is unreachable whenever population_size > 1 (also makes archive_bins unused for selection). |
| `OBE-R8` | `low` | surrogate feature vector blind spots & low toggle rates | sbean_opt_feature_vector (25-D) omits coord_cursor, adaptive_step, swap_count, swap/scramble/reverse_2opt weights, temp_end, decay, migration_interval, history_window, step_adapt_rate, target_accept_rate, archive_bins, surrogate.min_samples, surrogate.blend_weight, dynamic_shift, keep_best. From G0 (1000 single-step mutations): coord_cursor flipped=29 (2.9%), reverse_2opt>0=16 (1.6%). |
| `OBE-R9` | `low` | schedule='constant' drops island temperature ladder after step 1 & elite_count>=1 | schedule.kind='constant' returns base without applying ladder_factor (though _init_runtime_state initializes _island_temps geometrically). Also schema requires elite_count >= 1, so elitism-off requires population_size=1 rather than elite_count=0. |
