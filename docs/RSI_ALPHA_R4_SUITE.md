# RSI@home `alpha-r4` Difficulty-Matched Evaluation Suite

- **Frozen contract:** [`challenges/rsi_at_home/contracts_alpha_r4.json`](../challenges/rsi_at_home/contracts_alpha_r4.json)
- **Contract SHA-256:** `4fecd33f37cac6142c7ec64129aeb6f9b29f9c8d07f30bc446e45b1de670d47e`
- **Historical preservation:** [`challenges/rsi_at_home/contracts.json`](../challenges/rsi_at_home/contracts.json) (`alpha-r3`) is **completely unmodified** so all historical results remain strictly reproducible under `alpha-r3`.
- **Measured by:** `bench/rsi_pr1762_study.py --write-contracts` (30 paired seeds `0..29`, results in [`docs/rsi_pr1762_ablation_report.json`](./rsi_pr1762_ablation_report.json)).
- **Status:** `alpha_r4_frozen_preview` — `autonomous_production_promotion_allowed: false`, `official_gpu_benchmarking_enabled: false`.

## 1. Exact Diff vs `alpha-r3`

| Dimension | `alpha-r3` (`contracts.json`) | `alpha-r4` (`contracts_alpha_r4.json`) | Why changed |
|---|---|---|---|
| **Schema / revision** | `rtz-rsi-alpha-contracts-v3` (`alpha-r3`) | `rtz-rsi-alpha-contracts-v4` (`alpha-r4`) | Preserve `alpha-r3` untouched; version revised suite cleanly. |
| **Split dimensions** | Escalating (`dev < val < confirm`, e.g. `rastrigin d=4→5`, `bin_packing n=12→16`, `cse p=4→6`, `A01 r=512→1024`) | **Matched across all splits** (`OPT-01`: `d=5`/`griewank d=6`; `OPT-02`: `8/14/16/14`; `OPT-03`: `16×32, p=6, r=512, 12×14, (7,3)`; `OPT-04`: `2304×1792, 2048, 12, 16, 10, 12`; `OPT-05`: `d=5, 8, 16, p=6, r=512`) | Eliminate pure suite-difficulty shift between `dev` and `fresh_confirmation`. |
| **Split separation** | Different dimensions + salt | Distinct deterministic salts (`rsi-alpha-r4-dev-2026-12-30`, `rsi-alpha-r4-val-2026-12-30`, `rsi-alpha-r4-confirm-2026-12-30`) | Keep splits independent while matching difficulty identically. |
| **`OPT-02` thresholds** | `t0.50` (saturated at `1.0` eval / `100%` hit rate) | **`[0.75, 0.85, 0.92, 0.96]`** (primary: **`0.85`**) | Separate weak vs strong optimisers (`uniform_random` `0.7667` vs `opt02` `0.8417` hit rate at `t0.85`). |
| **`OPT-04` thresholds** | `t0.50` (saturated at `1.0` eval / `92–98%` hit rate) | **`[0.85, 0.92, 0.96, 0.98]`** (primary: **`0.92`**) | De-saturate proxy eval-to-threshold (`uniform_random` `0.6500` vs `opt04` `0.8278` hit rate at `t0.92`). `is_proxy: true` retained. |
| **`OPT-03` thresholds** | `t0.50` | **`[0.25, 0.40, 0.50, 0.65]`** (primary: **`0.40`**) | Better mid-budget separation across `A01`, `M03`, `cse_expr`, `sparse_gemv`, `O02`. |
| **`OPT-05` inner budget & `A01`** | `inner_budget_evals=16`, `A01 r=512→1024` (`0.0000` flat on confirm) | **`inner_budget_evals=48`**, matched `A01 r=512, max_bands=12` (`max_nested_evals=14400`) | Fix dead-signal `A01` task so discrete/program strategies are actually discriminated. |
| **Confirmation seeds** | `3–6` seeds | **`30` paired seeds (`0..29`)** | Tighten paired bootstrap CIs and prevent 2-seed rank flips. |
| **Conventional controls** | `uniform_random`, `local_search`, `simulated_annealing` | Adds **`hill_climbing`** explicitly | Stronger deterministic greedy control alongside SA/random. |

## 2. Measured `gen0` (`opt_metropolis_v1`) Dev-vs-Confirm Calibration (30 Paired Seeds)

| Suite | `gen0` Dev NAUC | `gen0` Confirm NAUC | `dev − confirm` Gap | Paired 95% Bootstrap CI | Per-family `dev − confirm` / Notes |
|---|---:|---:|---:|---:|---|
| **`alpha-r3 OPT-05 inner (b=16)`** | `0.4145` | `0.2737` | **`+0.1408`** | `[+0.1067, +0.1750]` | `bin_packing +0.4205`, `rastrigin +0.1611`, `N03 +0.1585`, `cse_expr -0.0701`, `A01 +0.0339` |
| **`alpha-r4 OPT-05 inner (b=48)`** | `0.5025` | `0.4467` | **`+0.0558`** | `[+0.0309, +0.0825]` | **`-60.4%` gap reduction**; residual gap driven solely by 1-instance `rastrigin` shift (`+0.2846`); others near zero (`A01 0.0000`, `bin_packing -0.0147`, `cse_expr -0.0403`, `N03 +0.0491`) |
| **`alpha-r4 OPT-05 (dev vs val, b=48)`** | `0.5025` | `0.4856` | **`+0.0169`** | `[-0.0079, +0.0429]` | Indistinguishable from zero (`95% CI` covers `0`). |
| **`alpha-r4 OPT-01 (b=80)`** | `0.4736` | `0.4198` | `+0.0538` | `[+0.0207, +0.0886]` | Single random shift/rotation draw per family. |
| **`alpha-r4 OPT-02 (b=80)`** | `0.8867` | `0.8775` | **`+0.0092`** | `[-0.0045, +0.0237]` | **Indistinguishable from zero.** |
| **`alpha-r4 OPT-03 (b=80)`** | `0.4530` | `0.4585` | **`-0.0055`** | `[-0.0155, +0.0040]` | **Indistinguishable from zero.** |
| **`alpha-r4 OPT-04 (b=80, proxy)`** | `0.9005` | `0.8864` | `+0.0140` | `[+0.0073, +0.0208]` | Small residual from 1-draw proxy instance parameters. |

> **Honest calibration caveat:** Matching dimensions cuts `OPT-05`'s `dev − confirm` gap by **60.4%** (`+0.1408 → +0.0558`) and drives `OPT-02`/`OPT-03` gaps into noise around `0`. Because each split still draws **one** random instance per family (e.g., one `rastrigin d=5` shift vector), single-instance luck contributes `±0.05` residual gap on `OPT-01`/`OPT-05` (`rastrigin` alone accounted for `+0.2846` between the `dev` and `confirm` salts). A future `alpha-r5` should average over **multi-instance pools (`>= 5` independent shift/size instances per family per split)** to drive `OPT-01`/`OPT-05` variance to `~0`.

## 3. Verification Note on De-Saturated Thresholds

- `OPT-02` at `t0.85`: hit rates span `0.7667` (`uniform_random`) to `0.8417` (`opt02-mapelites-greedy-1flip-v1`) — still reaches `1.0` median eval on easy tasks (`scheduling_makespan`, `bin_packing`), so **`t0.92`/`t0.96`** should also be reported alongside `t0.85`.
- `OPT-04` at `t0.92`: hit rates span `0.6500` (`uniform_random`) to `0.8278` (`opt04-mapelites-greedy-r12-v1`), median evals span `4.0` (easy subset) to `13.0` (broader hit rate). Fully de-saturated relative to `alpha-r3` `t0.50` (`1.0` eval for everyone).
- `OPT-03` at `t0.40`: hit rates span `0.6933` (`uniform_random`) to `0.8200` / `0.7800` across top optimisers.
