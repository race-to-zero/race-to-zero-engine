# Leak-Free Historical Discovery Replay Benchmark

> **Retrospective-evidence caveat:** Every case in this report is a **retrospective** replay of verified historical discoveries read strictly read-only from `origin/competition-data:events/ledger.jsonl`. Results measure how well generic black-box permutation optimisers rediscover verified costs under fixed canonical encodings at bounded budget — **not** prospective out-of-distribution discovery rates, and **never** global optimality.

## Protocol & Anti-Leakage Guarantees

- **Ledger source:** `origin/competition-data:events/ledger.jsonl` (strictly read-only)
- **Config SHA-256:** `75f6128ea7c87408`
- **Primary sweep:** `6` distinct RtZ checker families × `10` paired seeds (`0..9`) × `budget=96` evals
- **Zero leakage:** `ReplayProblemSpec` exposes only `SearchSpace(space_type='permutation', dimension=d)` with empty `metadata={}` and `evaluate_fn`. `WithheldHistoricalTargets` (`baseline_cost`, `shipped_reference_cost`, `target_costs`, PR numbers, contributor handles) are strictly isolated inside post-hoc scoring.
- **Independent verification:** Every run's final best candidate is re-verified by the real RtZ checker (`all_verified_match=True`).
- **Zero survivorship bias:** Censored runs (failing to reach target by `budget`) are included in hit rates, Wilson 95% CIs, Kaplan-Meier survival at budget, and RMST.

## Selected Historical Cases (6 Distinct Checker Families)

| Task | Domain | Checker | Dim | Baseline | Shipped Ref | First Community Target | Final Community Target | Steps | Contributors |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `A01-2-v1` | `attention_memory_schedule` | `MemorySchedule` | 42 | 272 | 182 | 117 | 89 | 3 | Chokyotager |
| `CL02-1-v1` | `tropical_min_plus_circuit` | `TropicalCircuit` | 24 | 74 | 67 | 40 | 37 | 3 | Chokyotager, thy-xin |
| `I01-3-v1` | `arithmetic_linear_circuit` | `ArithmeticCircuit` | 11 | 21 | 16 | 15 | 15 | 1 | Chokyotager |
| `ML006-1-v1` | `quantized_linear_shift_add` | `QuantizedLinear` | 180 | 217 | 126 | 99 | 89 | 7 | Chokyotager |
| `ML111-v2-1-v2` | `graph_jacobian_elimination` | `GraphElimination` | 28 | 217 | 105 | 93 | 93 | 1 | riatzukiza |
| `N03-3-v2` | `memory_lru_permutation` | `PermutationCache` | 64 | 297 | 118 | 106 | 105 | 2 | Chokyotager |

## Pooled Summary Across All 6 Races (budget=96, 10 paired seeds, 60 runs/optimiser)

| Optimiser | P(beat base) | P(<= ref) | P(<= 1st comm) | Censored (1st comm) | KM Med Evals | RMST (1st comm) | Macro Prog→Ref | Macro Prog→1st | Wall ms | Verified |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `opt_metropolis_v1` | 1.000 (60/60) | 0.333 (20/60) | 0.167 (10/60) | 0.833 | >96 | 81.1 | 0.7762 | 0.6119 | 1434 | yes |
| `opt03-elitist-lowrate-cos-v1` | 1.000 (60/60) | 0.333 (20/60) | 0.167 (10/60) | 0.833 | >96 | 81.3 | 0.7689 | 0.6069 | 1456 | yes |
| `opt01-pop8-coord-decay-v1` | 1.000 (60/60) | 0.333 (20/60) | 0.167 (10/60) | 0.833 | >96 | 80.4 | 0.7699 | 0.6087 | 1484 | yes |
| `fac_elit_off_r002_const` | 1.000 (60/60) | 0.350 (21/60) | 0.167 (10/60) | 0.833 | >96 | 81.2 | 0.7693 | 0.6053 | 1429 | yes |
| `cyclic_1coord` | 1.000 (60/60) | 0.333 (20/60) | 0.167 (10/60) | 0.833 | >96 | 81.4 | 0.7041 | 0.5465 | 1436 | yes |
| `random_1coord` | 1.000 (60/60) | 0.333 (20/60) | 0.167 (10/60) | 0.833 | >96 | 80.6 | 0.7811 | 0.6154 | 1438 | yes |
| `local_search` | 1.000 (60/60) | 0.333 (20/60) | 0.167 (10/60) | 0.833 | >96 | 81.2 | 0.7651 | 0.6048 | 1251 | yes |
| `simulated_annealing` | 1.000 (60/60) | 0.350 (21/60) | 0.167 (10/60) | 0.833 | >96 | 81.6 | 0.7643 | 0.6026 | 1273 | yes |
| `uniform_random` | 1.000 (60/60) | 0.350 (21/60) | 0.167 (10/60) | 0.833 | >96 | 80.4 | 0.6777 | 0.5228 | 1357 | yes |

## Per-Race Rediscovery & Verified Improvement Breakdown

### `A01-2-v1` — `MemorySchedule` (dim=42, base=272, ref=182, comm=[117, 99, 89])

| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `opt_metropolis_v1` | 191.6 [188, 200] | 80.4 | 0.5187 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 39.4 |
| `opt03-elitist-lowrate-cos-v1` | 195.8 [188, 212] | 76.2 | 0.4916 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 39.5 |
| `opt01-pop8-coord-decay-v1` | 195.1 [188, 205] | 76.9 | 0.4961 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 40.9 |
| `fac_elit_off_r002_const` | 192.8 [188, 206] | 79.2 | 0.5109 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 39.2 |
| `cyclic_1coord` | 202.3 [194, 212] | 69.7 | 0.4497 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 39.9 |
| `random_1coord` | 192.1 [188, 200] | 79.9 | 0.5155 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 39.7 |
| `local_search` | 196.2 [188, 206] | 75.8 | 0.4890 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 37.0 |
| `simulated_annealing` | 194.9 [182, 205] | 77.1 | 0.4974 | 0.10 (1/10) | 0.00 (0/10) | — | 96.0 | 36.7 |
| `uniform_random` | 195.0 [182, 200] | 77.0 | 0.4968 | 0.10 (1/10) | 0.00 (0/10) | — | 96.0 | 37.8 |

### `CL02-1-v1` — `TropicalCircuit` (dim=24, base=74, ref=67, comm=[40, 38, 37])

| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `opt_metropolis_v1` | 52.1 [52, 53] | 21.9 | 0.6442 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 12.0 |
| `opt03-elitist-lowrate-cos-v1` | 52.3 [52, 54] | 21.7 | 0.6383 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 11.9 |
| `opt01-pop8-coord-decay-v1` | 52.0 [52, 52] | 22.0 | 0.6471 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 12.7 |
| `fac_elit_off_r002_const` | 52.3 [52, 54] | 21.7 | 0.6383 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 12.0 |
| `cyclic_1coord` | 53.4 [52, 55] | 20.6 | 0.6059 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 11.8 |
| `random_1coord` | 52.3 [52, 53] | 21.7 | 0.6382 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 12.1 |
| `local_search` | 52.1 [52, 53] | 21.9 | 0.6442 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 9.5 |
| `simulated_annealing` | 52.2 [52, 53] | 21.8 | 0.6412 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 9.8 |
| `uniform_random` | 52.3 [52, 53] | 21.7 | 0.6382 | 1.00 (10/10) | 0.00 (0/10) | — | 96.0 | 9.5 |

### `I01-3-v1` — `ArithmeticCircuit` (dim=11, base=21, ref=16, comm=[15])

| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `opt_metropolis_v1` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 2.0 | 6.7 | 8.0 |
| `opt03-elitist-lowrate-cos-v1` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 4.0 | 7.9 | 8.1 |
| `opt01-pop8-coord-decay-v1` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 2.0 | 2.5 | 8.9 |
| `fac_elit_off_r002_const` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 3.5 | 7.4 | 8.1 |
| `cyclic_1coord` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 2.0 | 8.3 | 7.8 |
| `random_1coord` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 2.0 | 3.8 | 7.9 |
| `local_search` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 5.5 | 7.3 | 5.5 |
| `simulated_annealing` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 5.0 | 9.7 | 5.8 |
| `uniform_random` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (10/10) | 1.00 (10/10) | 2.0 | 2.5 | 5.5 |

### `ML006-1-v1` — `QuantizedLinear` (dim=180, base=217, ref=126, comm=[99, 96, 93, 92, 91, 90, 89])

| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `opt_metropolis_v1` | 152.1 [150, 155] | 64.9 | 0.5500 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 46.8 |
| `opt03-elitist-lowrate-cos-v1` | 151.5 [148, 157] | 65.5 | 0.5551 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 48.3 |
| `opt01-pop8-coord-decay-v1` | 151.1 [147, 153] | 65.9 | 0.5585 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 48.0 |
| `fac_elit_off_r002_const` | 151.1 [147, 155] | 65.9 | 0.5585 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 46.7 |
| `cyclic_1coord` | 153.8 [152, 155] | 63.2 | 0.5356 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 46.6 |
| `random_1coord` | 150.9 [148, 154] | 66.1 | 0.5602 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 46.8 |
| `local_search` | 152.0 [147, 157] | 65.0 | 0.5508 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 41.8 |
| `simulated_annealing` | 151.1 [147, 157] | 65.9 | 0.5585 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 43.0 |
| `uniform_random` | 151.0 [148, 152] | 66.0 | 0.5593 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 44.4 |

### `ML111-v2-1-v2` — `GraphElimination` (dim=28, base=217, ref=105, comm=[93])

| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `opt_metropolis_v1` | 131.5 [109, 150] | 85.5 | 0.6895 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 27.9 |
| `opt03-elitist-lowrate-cos-v1` | 135.0 [114, 165] | 82.0 | 0.6613 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 28.4 |
| `opt01-pop8-coord-decay-v1` | 134.4 [114, 152] | 82.6 | 0.6661 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 27.8 |
| `fac_elit_off_r002_const` | 138.1 [105, 172] | 78.9 | 0.6363 | 0.10 (1/10) | 0.00 (0/10) | — | 96.0 | 27.7 |
| `cyclic_1coord` | 151.6 [133, 173] | 65.4 | 0.5274 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 28.6 |
| `random_1coord` | 129.9 [106, 153] | 87.1 | 0.7024 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 28.3 |
| `local_search` | 137.2 [115, 157] | 79.8 | 0.6435 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 25.0 |
| `simulated_annealing` | 140.0 [119, 168] | 77.0 | 0.6210 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 25.5 |
| `uniform_random` | 175.7 [141, 204] | 41.3 | 0.3331 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 32.0 |

### `N03-3-v2` — `PermutationCache` (dim=64, base=297, ref=118, comm=[106, 105])

| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `opt_metropolis_v1` | 245.6 [228, 263] | 51.4 | 0.2691 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 9.3 |
| `opt03-elitist-lowrate-cos-v1` | 240.7 [232, 256] | 56.3 | 0.2948 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 9.3 |
| `opt01-pop8-coord-decay-v1` | 242.7 [227, 261] | 54.3 | 0.2843 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 10.1 |
| `fac_elit_off_r002_const` | 242.0 [232, 254] | 55.0 | 0.2880 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 9.2 |
| `cyclic_1coord` | 266.3 [255, 279] | 30.7 | 0.1607 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 8.9 |
| `random_1coord` | 244.3 [234, 256] | 52.7 | 0.2759 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 9.1 |
| `local_search` | 239.4 [232, 246] | 57.6 | 0.3016 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 6.3 |
| `simulated_annealing` | 240.2 [227, 251] | 56.8 | 0.2974 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 6.4 |
| `uniform_random` | 276.1 [269, 281] | 20.9 | 0.1094 | 0.00 (0/10) | 0.00 (0/10) | — | 96.0 | 6.4 |

## Genuine CuBeans `PTEMCSurrogateOptimizer` Paired Slice

- **Label:** genuine CuBeans PT-EMC reduced slice (seeds=[0, 1], budget=48) (NOT a fallback; `is_fallback=False`, upstream commit `570a9ce2`, numpy `2.5.5`, sklearn `1.10.0`, subprocess wall `21.509s`)
- **Pooled (12 runs):** P(beat base) = `1.000` (12/12), P(<= ref) = `0.333`, P(<= 1st comm) = `0.167`, macro Prog→Ref = `0.6262`, macro Prog→1st = `0.4786`, all verified = `True`

| Task | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | ms/run |
|---|---|---:|---:|---:|---:|---:|
| `A01-2-v1` | 199.5 [199, 200] | 72.5 | 0.4677 | 0.00 (0/2) | 0.00 (0/2) | 393.8 |
| `CL02-1-v1` | 52.5 [52, 53] | 21.5 | 0.6323 | 1.00 (2/2) | 0.00 (0/2) | 370.2 |
| `I01-3-v1` | 15.0 [15, 15] | 6.0 | 1.0000 | 1.00 (2/2) | 1.00 (2/2) | 371.1 |
| `ML006-1-v1` | 153.0 [153, 153] | 64.0 | 0.5424 | 0.00 (0/2) | 0.00 (0/2) | 493.5 |
| `ML111-v2-1-v2` | 204.5 [195, 214] | 12.5 | 0.1008 | 0.00 (0/2) | 0.00 (0/2) | 386.8 |
| `N03-3-v2` | 272.5 [272, 273] | 24.5 | 0.1283 | 0.00 (0/2) | 0.00 (0/2) | 402.3 |

## Honest Representation Limitations

- Fixed black-box permutation encodings cannot express algorithmic restructurings invented in some community PRs (e.g., row-blocking/reordering table reductions in `N03-3`, explicit recomputation schedules beyond priority list-scheduling in `A01-2`, or shift/depth-balanced factorizations in `ML006-1` and `CL02-1`). Any resulting `0/10` rediscovery rate is reported explicitly as censored (`censored_rate=1.000`).
- Total benchmark wall time: `34.53s` on Python `3.14.11`.
