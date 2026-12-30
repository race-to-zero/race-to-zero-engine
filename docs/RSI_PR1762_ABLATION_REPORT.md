# PR #1762 (`opt03-elitist-lowrate-cos-v1`) 30-Seed Reproduction, Ablation & ML Transfer Report

- **Machine-readable results:** [`docs/rsi_pr1762_ablation_report.json`](./rsi_pr1762_ablation_report.json)
- **Generator:** `bench/rsi_pr1762_study.py --write-contracts` (read-only over `challenges/`, `contracts.json`, `optimisers/*.py`, `checkers/**`, `open_races.json`, `events/ledger.jsonl`; `267.39s` total wall-clock).
- **Environment:** Python `3.14.11` (`/home/hilbert/miniconda3/envs/cubeans/bin/python3`), `numpy 2.5.5`, `scikit-learn 1.10.0`.
- **CuBeans PT-EMC status:** **Genuine upstream adapter** (`cubeans_adapter.CuBeansPTEMCOptimiser` wrapping `PTEMCSurrogateOptimizer`, commit `570a9ce2`, **`is_fallback: false`**), run on a paired 2-seed representative slice (`seeds=[0, 1]`) so total runtime stayed bounded.
- **Target artifact:** `/data/RaceToZero/repos/open-algorithm-agents/submissions/OPT-03/v1/opt03-elitist-lowrate-cos-v1/candidate.sbean`
  - **Raw SHA-256:** `9365c5a17d5958f0782c093f68ce1f36f06f6f82f78ce05621a9d1f7e7dcf523`
  - **Canonical SHA-256:** `9365c5a17d5958f0782c093f68ce1f36f06f6f82f78ce05621a9d1f7e7dcf523` (exact match)
  - **Header:** `name=opt03_elitist_lowrate_cos_v1`, `race=OPT-03`, `spec_version=1`, `parent=opt_metropolis_v1`
  - **Key parameters:** `population_size=2`, `elite_count=1`, `num_islands=1`, `mutation.rate=0.02`, `mutation.scale=0.08`, `swap_count=1`, `adaptive_step=true`, `kind_weights={coordinate:1.0, gaussian:0.2, scramble:0.0, swap:2.0}`, `acceptance.kind=metropolis`, `schedule={kind:cosine, temp_start:0.3, temp_end:0.005}`, `warmup_fraction=0.01`, `explore_fraction=0.0`, `stale_steps=80`.
- **Disclaimer:** Finite-budget empirical CPU measurements only. Never establishes formal optimality, Lean-verified work reduction, or GPU wall-clock speedup. Production promotion remains `disabled_by_policy`.

## 1. Honest Verdict

| Claim / Question | Verdict at 30 Paired Seeds | Key Evidence |
|---|---|---|
| Does PR `#1762` genuinely beat baselines on **`OPT-03`**? | **YES (robust 30-seed win)** | **`#1`** on both `alpha-r3 OPT-03` (`0.4360`, `+0.0576` vs `gen0`, `CI95 [+0.0356, +0.0805]`) and `alpha-r4 OPT-03` (`0.4983`, `+0.0398` vs `gen0`, `CI95 [+0.0185, +0.0635]`), beating `hill_climbing`, `simulated_annealing`, `uniform_random`, and PR `#1786` (`sig=True` on every pair). |
| Is the **claimed mechanism** (`elitist + low-rate + cosine`) accurate? | **NO — misattributed** | 2×3×3 factorial ablation proves **cosine scheduling = `0.0000` effect**, **low mutation rate (`0.02`) = the real driver** (`+0.0494` on `program`, **`+0.2468` on `A01`** via 1-flip fallback in `library.py:67-76`), and **elitism actually *hurts* slightly at `rate=0.02`** (`fac_elit_off_r002_const`: `prog=0.5012` vs PR `#1762` `0.4983`!). |
| Does PR `#1762` generalize to **other races & novel instances**? | **Mixed (specialist, NOT generalist)** | Wins **`A01`** (`0.2674` vs `0.1062` `gen0`, unseen `r=1024`: `0.321` vs `0.049`) and novel **`NK-16`** (`0.789` vs `0.724` `gen0`), but **severely regresses** on continuous `OPT-01` (`-0.0864` vs `gen0`, `-0.1652` vs PR `#1786`), `OPT-04` proxy (`-0.0182` vs `gen0`), and overall `unseen_novel` (`-0.0251` vs PR `#1786`, `-0.0219` vs `gen0`). |
| Did the earlier 2-seed `#1` rank on **real RtZ `N03/I01/ML111 v1`** hold at 30 seeds? | **NO (2-seed noise flip)** | At 30 seeds, PR `#1762` drops to **`#3` (`0.6862`)** behind PR `#1786` (`0.6923`) and PR `#1788` (`0.6896`), indistinguishable from `gen0` (`+0.0009`, `CI95 [-0.0098, +0.0118]`). On harder **`ML111 v2` (`N=28,44,64`)**, PR `#1762` **loses significantly** to PR `#1786` (`-0.0739`, `CI95 [-0.1143, -0.0326]`) and `gen0` (`-0.0453`, `CI95 [-0.0862, -0.0042]`). |

## 2. 30-Seed Reproduction: `alpha-r3`, `alpha-r4`, and Genuinely Unseen Novel Suite

| Suite (budget, primary threshold) | PR `#1762` NAUC (Rank) | Best Competitor (NAUC) | `Δ` vs `gen0` (`95% CI`, W/T/L) | `Δ` vs `hill_climbing` (`95% CI`) | `Δ` vs PR `#1786` (`95% CI`) |
|---|---:|---|---|---|---:|
| **`alpha-r3 OPT-01`** (`b=80, t0.50`) | `0.2575` (`#6/9`) | PR `#1786` (`0.4227`) | `-0.0864` (`[-0.1110, -0.0622]`, `89/13/168`) | `-0.0887` (`[-0.1132, -0.0638]`) | `-0.1652` (`[-0.1917, -0.1392]`) |
| **`alpha-r3 OPT-02`** (`b=80, t0.50`) | `0.7935` (`#4/8`) | PR `#1788` (`0.8001`) | `+0.0131` (`[+0.0010, +0.0255]`, `52/30/38`) | `-0.0015` (`[-0.0163, +0.0140]`) | `+0.0167` (`[+0.0034, +0.0314]`) |
| **`alpha-r3 OPT-03`** (`b=80, t0.50`) | **`0.4360` (`#1/8`)** | PR `#1788` (`0.4283`) | **`+0.0576`** (`[+0.0356, +0.0805]`, `79/18/53`) | **`+0.0555`** (`[+0.0340, +0.0781]`) | **`+0.0610`** (`[+0.0395, +0.0851]`) |
| **`alpha-r3 OPT-04`** (`b=80, t0.50, proxy`) | `0.8545` (`#2/8`) | PR `#1788` (`0.8637`) | `+0.0009` (`[-0.0138, +0.0168]`, `98/0/82`) | `+0.0043` (`[-0.0104, +0.0202]`) | `+0.0126` (`[-0.0028, +0.0299]`) |
| **`alpha-r4 OPT-01`** (`b=80, t0.50`) | `0.3364` (`#6/9`) | PR `#1786` (`0.4984`) | `-0.0834` (`[-0.1077, -0.0601]`, `83/7/180`) | `-0.0371` (`[-0.0645, -0.0115]`) | `-0.1620` (`[-0.1907, -0.1332]`) |
| **`alpha-r4 OPT-02`** (`b=80, t0.85`) | `0.8754` (`#5/8`) | PR `#1788` (`0.9006`) | `-0.0021` (`[-0.0192, +0.0140]`, `59/18/43`) | `-0.0053` (`[-0.0227, +0.0103]`) | `+0.0006` (`[-0.0144, +0.0137]`) |
| **`alpha-r4 OPT-03`** (`b=80, t0.40`) | **`0.4983` (`#1/8`)** | PR `#1788` (`0.4793`) | **`+0.0398`** (`[+0.0185, +0.0635]`, `75/19/56`) | **`+0.0605`** (`[+0.0363, +0.0873]`) | **`+0.0528`** (`[+0.0290, +0.0769]`) |
| **`alpha-r4 OPT-04`** (`b=80, t0.92, proxy`) | `0.8682` (`#7/8`) | PR `#1788` (`0.8965`) | `-0.0182` (`[-0.0313, -0.0058]`, `86/1/93`) | `-0.0176` (`[-0.0308, -0.0056]`) | `-0.0042` (`[-0.0196, +0.0107]`) |
| **`alpha-r4 OPT-05 inner`** (`b=48, t0.40`) | `0.4779` (`#3/8`) | PR `#1772` (`0.4947`) | `+0.0312` (`[+0.0040, +0.0592]`, `67/26/57`) | `+0.0423` (`[+0.0145, +0.0721]`) | `+0.0212` (`[-0.0063, +0.0504]`) |
| **`unseen_novel` (13 tasks)** (`b=80, t0.50`) | `0.4841` (`#3/8`) | PR `#1786` (`0.5093`) | `-0.0219` (`[-0.0401, -0.0039]`, `156/61/173`) | `+0.0078` (`[-0.0076, +0.0228]`) | `-0.0251` (`[-0.0450, -0.0059]`) |

*Unseen novel per-family contrast (PR `#1762` vs `gen0` vs PR `#1786`):* **wins** `A01 r=1024` (`0.321` vs `0.049` / `0.007`), `NK-16` (`0.789` vs `0.724` / `0.707`), `M03` (`0.550` vs `0.537` / `0.536`); **loses** `levy_d7` (`0.047` vs `0.259` / `0.267`), `rosenbrock_d7` (`0.466` vs `0.746` / `0.748`), `rastrigin_d7` (`0.086` vs `0.153` / `0.239`), `N03` (`0.544` vs `0.596` / `0.573`).

*Failures / invalid candidates:* `0` invalid proposals across all optimisers on `OPT-01`, `OPT-02`, `OPT-04`, and `unseen` discrete/continuous. On `alpha-r3 OPT-03` (`program` tasks), invalid count is `795` for PR `#1762` (comparable to `727–761` for all other optimisers — normal rejection rate of random program edits).

## 3. 2×3×3 Factorial & Single-Factor Ablations (30 Seeds, `b=80`, 12 Tasks)

### Marginal Main Effects (`elitism ∈ {on, off}` × `rate ∈ {0.02, 0.25, 0.50}` × `schedule ∈ {cos, lin, const}`)

| Metric | Elitism `on / off` (`Δ`) | Rate `0.02 / 0.25 / 0.50` (`0.02−0.50`) | Schedule `cos / lin / const` (`cos−const`) |
|---|---|---|---|
| **`A01` NAUC** | `0.4094 / 0.3561` (`+0.0532`) | **`0.4921 / 0.4109 / 0.2453` (`+0.2468`)** | **`0.3828 / 0.3828 / 0.3828` (`+0.0000`)** |
| **`OPT-03` (`program`)** | `0.4846 / 0.4711` (`+0.0136`) | **`0.4997 / 0.4835 / 0.4504` (`+0.0494`)** | **`0.4778 / 0.4778 / 0.4779` (`-0.0001`)** |
| **`OPT-02` (`discrete`)** | `0.8753 / 0.8883` (`-0.0130`) | `0.8824 / 0.8844 / 0.8785` (`+0.0039`) | `0.8817 / 0.8816 / 0.8820` (`-0.0003`) |
| **`OPT-01` (`continuous`)** | `0.1663 / 0.1681` (`-0.0017`) | **`0.1454 / 0.1496 / 0.2066` (`-0.0611`)** | `0.1675 / 0.1686 / 0.1654` (`+0.0020`) |
| **All 12 tasks** | `0.5353 / 0.5344` (`+0.0009`) | `0.5387 / 0.5336 / 0.5321` (`+0.0066`) | `0.5348 / 0.5351 / 0.5345` (`+0.0004`) |

### Key Factorial Cells & Mechanistic Root Cause

- **Best cell on `program` / `A01` / `discrete`:** `fac_elit_off_r002_const` (`prog=0.5012`, `a01=0.5064`, `disc=0.8898`) — **beats PR `#1762`** (`fac_elit_on_r002_cos`: `prog=0.4983`, `a01=0.4778`, `disc=0.8754`).
- **Worst cell on `program` / `A01`:** `fac_elit_off_r050_cos` (`prog=0.4381`, `a01=0.1915`), whereas `fac_elit_on_r050_const` rescues it partially (`prog=0.4626`, `a01=0.2990`).
- **Exact code root cause:**
  1. In `optimisers/obean.py` (`SbeanOptimiser._propose_one`), when `population_size >= 2` and `elite_count = 1`, parent selection always uses `isl_pop[0][1]` (the best-so-far elite) — **completely bypassing** `_island_cur` controlled by `schedule.kind` / Metropolis acceptance. That is why `cos`, `lin`, and `const` produce **identical** `OPT-03`/`A01` scores (`0.4983` / `0.4778`!).
  2. In `optimisers/library.py` lines 67–76, on `discrete` spaces `rate=0.02` almost never triggers multi-coordinate flips, falling through to `if not changed:` — producing **exact 1-coordinate mutations** instead of scrambling 50% of the vector. That single change drives `+0.2468` on `A01` and `+0.0494` on `OPT-03` — while hurting continuous spaces (`-0.0611`).
- **Single-factor ablations vs PR `#1762` (`prog=0.4983`, `cont=0.1465`):**
  - `temp_start=0.8`, `stale_steps=64`, `scramble=0.2`, `swap_count=2`, `default_kw`, `scale=0.15`: all `0.0000` to `-0.0001` on `program`.
  - `adaptive_step=False`: `0.0000` on `program`, **`-0.0525`** on `continuous` (`-0.0131*` overall).
  - `warmup=0.10`: `-0.0009` on `program`, `-0.0149` on `continuous`.
  - `explore=0.20`: `-0.0048` on `program`, `+0.0084` on `continuous`.
  - `acceptance=greedy`: `-0.0060` on `program` (`a01=0.4606`, `m03=0.5560`).

## 4. Real RtZ & ML Workload Transfer (30 Paired Seeds, `b=48`, Real Evaluators Only)

### Official `N03 v2` / `I01 v1` / `ML111 v1` (`transfer_eval.py`)

| Optimiser | Mean Gain | Unseen Gain | `I01` | `ML111 v1` | `N03` | `Δ` (PR `#1762` − opt) (`95% CI`) |
|---|---:|---:|---:|---:|---:|---|
| **`opt01-pop8-coord-decay-v1` (PR #1786)** | **`0.6923`** | **`0.6363`** | `0.775` | **`0.909`** | **`0.225`** | `-0.0061` (`[-0.0195, +0.0069]`, n.s.) |
| `opt04-mapelites-greedy-r12-v1` (PR #1788) | `0.6896` | `0.6266` | `0.769` | `0.907` | `0.204` | `-0.0034` (`[-0.0139, +0.0076]`, n.s.) |
| **`opt03-elitist-lowrate-cos-v1` (PR #1762)** | `0.6862` | `0.6234` | `0.773` | `0.891` | `0.206` | — |
| `opt_metropolis_v1` (`gen0`) | `0.6854` | `0.6241` | `0.773` | `0.900` | `0.200` | `+0.0009` (`[-0.0098, +0.0118]`, n.s.) |
| `simulated_annealing` | `0.6837` | `0.6225` | `0.775` | `0.898` | `0.195` | `+0.0026` (`[-0.0112, +0.0170]`, n.s.) |
| `hill_climbing` / `local_search` | `0.6749` | `0.6081` | `0.771` | `0.841` | `0.212` | `+0.0113` (`[-0.0019, +0.0254]`, n.s.) |
| `opt02-mapelites-greedy-1flip-v1` (PR #1772) | `0.6696` | `0.6040` | `0.775` | `0.839` | `0.198` | **`+0.0167`** (`[+0.0034, +0.0316]`, sig) |
| `uniform_random` | `0.6153` | `0.5440` | `0.775` | `0.735` | `0.122` | **`+0.0710`** (`[+0.0564, +0.0873]`, sig) |

### Extended ML Frontier: `ML111 v2` (`N=28, 44, 64`) + `ML109-2` (Real Checker-Verified)

| Optimiser | Mean Gain | `ML111 v2-1` (`N=28`) | `ML111 v2-2` (`N=44`) | `ML111 v2-3` (`N=64`) | `ML109-2` | `Δ` (PR `#1762` − opt) (`95% CI`) |
|---|---:|---:|---:|---:|---:|---|
| **`opt01-pop8-coord-decay-v1` (PR #1786)** | **`0.5379`** | **`0.5363`** | **`0.4002`** | **`0.2151`** | `1.000` | **`-0.0739`** (`[-0.1143, -0.0326]`, sig) |
| `opt_metropolis_v1` (`gen0`) | `0.5093` | `0.4589` | `0.3820` | `0.1962` | `1.000` | **`-0.0453`** (`[-0.0862, -0.0042]`, sig) |
| `hill_climbing` / `local_search` | `0.4778` | `0.4357` | `0.3020` | `0.1735` | `1.000` | `-0.0138` (`[-0.0472, +0.0193]`, n.s.) |
| `simulated_annealing` | `0.4729` | `0.3792` | `0.3594` | `0.1532` | `1.000` | `-0.0090` (`[-0.0432, +0.0263]`, n.s.) |
| `opt03-elitist-lowrate-cos-v1` (PR #1762) | `0.4640` | `0.3759` | `0.3265` | `0.1536` | `1.000` | — |
| `opt04-mapelites-greedy-r12-v1` (PR #1788) | `0.4537` | `0.4259` | `0.2731` | `0.1158` | `1.000` | `+0.0103` (`[-0.0287, +0.0508]`, n.s.) |
| `opt02-mapelites-greedy-1flip-v1` (PR #1772) | `0.4400` | `0.3440` | `0.2643` | `0.1516` | `1.000` | `+0.0240` (`[-0.0120, +0.0579]`, n.s.) |
| `uniform_random` | `0.3865` | `0.2619` | `0.2002` | `0.0839` | `1.000` | **`+0.0775`** (`[+0.0360, +0.1181]`, sig) |

*Honest scope exclusions (no fake/proxy evaluators substituted):*
- **`ML109 v1`:** Verified end-to-end through `ArithmeticCircuitChecker.verify_linear_dag` using the exact FWHT prefix + residual signed-pair CSE compiler. Only `ML109-2` had a valid identity pair-order compile (4 residual pairs, reaching exact `93` ops = `ref`, so saturated at `1.000` across all optimisers); `ML109-1` and `ML109-3` exceeded `max_ops` under identity order and were excluded rather than altered.
- **`ML104 v1`:** `unsupported_in_fast_python_pair_compiler` — degree-3 multivariate `ArithDAGWitness` (`cost_metric="muls"`) has no fast exact Python search representation in `optimisers/`. Honestly excluded.
- **`A01 v1`:** Real `challenges/A01/v1` is a discrete `MemorySchedule` node DAG (36/46/56 nodes); fast exact Python evaluation below uses `get_a01_causal_band_task` (`score_demo_causal`).

### Direct `M03` / `A01` (`r=512, 1024`) / `O02` (30 Seeds, `b=48`)

| Optimiser | Mean NAUC | `A01` | `M03` | `O02` | `Δ` (PR `#1762` − opt) (`95% CI`) |
|---|---:|---:|---:|---:|---|
| **`opt03-elitist-lowrate-cos-v1` (PR #1762)** | **`0.4507`** | **`0.2674`** | `0.5102` | `0.7578` | — |
| `opt02-mapelites-greedy-1flip-v1` (PR #1772) | `0.4422` | `0.2404` | **`0.5318`** | `0.7562` | `+0.0085` (`[-0.0173, +0.0336]`, n.s.) |
| `opt04-mapelites-greedy-r12-v1` (PR #1788) | `0.4271` | `0.2116` | `0.5280` | `0.7569` | **`+0.0237`** (`[+0.0015, +0.0474]`, sig) |
| `opt_metropolis_v1` (`gen0`) | `0.3748` | `0.1062` | `0.5279` | `0.7588` | **`+0.0759`** (`[+0.0455, +0.1070]`, sig) |
| `uniform_random` | `0.3697` | `0.1008` | `0.5166` | **`0.7605`** | **`+0.0810`** (`[+0.0521, +0.1112]`, sig) |
| `simulated_annealing` | `0.3629` | `0.0869` | `0.5173` | `0.7604` | **`+0.0878`** (`[+0.0580, +0.1188]`, sig) |
| `opt01-pop8-coord-decay-v1` (PR #1786) | `0.3575` | `0.0815` | `0.5065` | `0.7605` | **`+0.0932`** (`[+0.0621, +0.1243]`, sig) |
| `hill_climbing` / `local_search` | `0.3506` | `0.0627` | `0.5166` | `0.7605` | **`+0.1001`** (`[+0.0713, +0.1313]`, sig) |

## 5. Genuine CuBeans `PTEMCSurrogateOptimizer` Paired 2-Seed Slice (`is_fallback: false`, commit `570a9ce2`)

| Race slice (`b=80, seeds=[0,1]`) | `cubeans_pt_emc` NAUC / Fin (`ms/run`) | PR `#1762` NAUC / Fin (`ms/run`) | `gen0` NAUC / Fin (`ms/run`) | `SA` NAUC / Fin (`ms/run`) |
|---|---|---|---|---|
| `OPT-01` (`rastrigin, rosenbrock, ackley`) | `0.1384 / 0.3751` (`647.8 ms`) | `0.0700 / 0.1274` (`3.8 ms`) | **`0.2100 / 0.4023`** (`3.7 ms`) | `0.1763 / 0.3594` (`1.4 ms`) |
| `OPT-02` (`N03, bin_packing`) | `0.7888 / 0.8333` (`638.6 ms`) | `0.7710 / 0.8333` (`4.1 ms`) | `0.7901 / 0.8750` (`3.9 ms`) | **`0.7936 / 0.9167`** (`1.7 ms`) |
| `OPT-03` (`A01, M03, cse_expr`) | `0.4775 /` **`0.6600`** (`725.8 ms`) | **`0.5390`** `/ 0.6023` (`12.7 ms`) | `0.4394 / 0.5407` (`12.7 ms`) | `0.4560 / 0.5758` (`7.9 ms`) |
| `OPT-04` (`gpu_tile, sdpa_kv`, proxy) | `0.9320 / 0.9853` (`641.8 ms`) | `0.8884 /` **`0.9901`** (`3.6 ms`) | **`0.9400`** `/ 0.9674` (`3.4 ms`) | `0.9165 / 0.9787` (`0.9 ms`) |

*Note:* CuBeans `PTEMCSurrogateOptimizer` achieves the highest final score on `OPT-03` (`0.6600`), demonstrating genuine surrogate upside by eval 80, at **`57×–713×` higher CPU wall-clock overhead** (`639–726 ms/run`).
