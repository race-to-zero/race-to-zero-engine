# Catalogue Expressiveness & Saturation Audit (P1 + P6)

- **Generated:** `2026-12-30T18:10:33Z`
- **HEAD:** `9ba10f4effad` · **Live Ledger:** `origin/competition-data@a032325690cd` (`946` non-fixture `plan_evaluated` events across `613` / `705` cases, `209` / `235` races, `3` contributors)
- **Machine-readable data:** [`challenges/catalogue_expressiveness_audit.json`](../challenges/catalogue_expressiveness_audit.json)
- **Read-only guarantee:** `open_races.json`, `events/ledger.jsonl`, and existing tests were NOT modified.

## 1. Executive Summary

- **Catalogue size:** `235` races (`221` open + `14` Lean-certified `PROVEN_OPTIMAL`) / `705` cases across `17` active Lean `4.14.0` verifier families (`2` live verifier modules remain unused in `open_races.json`: `BitwiseCodec` and `GraphDP`).
- **Expressiveness reality:** Only **`23` / `235`** races (`9.8%`) offer open-ended genuine algorithmic discovery; **`100`** are pure scheduling/data-movement abstractions; **`50`** are exact finite-instance circuits; **`41`** are restricted/surrogate instances of broader named algorithms; and **`21`** are formally optimal, computationally exhausted, degenerate (`cost=0/1`), or verified exact duplicates.
- **Discrepancies:** **`61`** explicit race-level naming-vs-contract mismatches (**`12`** critical, **`27`** high) across ALL `CL*` (`8/8`), `AD*`/`SP*` (`2`), `A–V`, and `ML*` races, plus `4` systemic metadata drifts (`requires_backward=false` on `235/235` races; `17/22` `complete_problem` labels overclaim circuit/cache abstractions; `headroom_report.json` lags `188` live-ledger-beating cases; VCM/Gen2 baseline summaries still cite `229` instead of `235`).
- **Saturation reality:** `44` cases are Lean-certified `formally_optimal`, **`16` cases are `computationally_exhausted` WITHOUT Lean proofs** (`ML105 v1` `110/220/336`, `ML111 v1` `24/34/35`, and **10 `PolyDAGApprox v1` cases at literal `cost=0`**!), `2` are `lower_bound_proof_pending` (`ML013-2/3` at `cost=1`), `2` are `verifier_limited`/`potentially_verifier_limited` (`O02-2`, `O02-3`), `34` show diminishing-return `suspected_plateau`, `172` are in live `active_discovery`, `353` remain `demonstrated_headroom`, and `82` are `unexplored` (absent from verified ledger — *not* zero off-ledger search).

## 2. Expressiveness Classification (235 Active + Optimal Races)

| Category | Races | Share | Dominant Verifier Families |
| --- | ---: | ---: | --- |
| `genuine_algorithmic_discovery` | **23** | 9.8% | BilinearTensor (12), QuantizedLinear (9), GraphElimination (2) |
| `algebraic_or_arithmetic_circuit` | **50** | 21.3% | ArithmeticCircuit (35), BitwiseCircuit (9), TropicalCircuit (6) |
| `scheduling_and_data_movement` | **100** | 42.6% | MemorySchedule (40), FusionRematDAG (21), CoupledHierarchySchedule (12), CommunicationSchedule (10) |
| `restricted_instance_of_broader_algorithm` | **41** | 17.4% | PermutationCache (12), TropicalCircuit (10), ComparatorNetwork (7), ArithmeticCircuit (5) |
| `trivial_redundant_or_exhausted` | **21** | 8.9% | ExactTilingSchedule (7), PolyDAGApprox (4), BitwiseCircuit (2), CertifiedPolyApprox (2) |
| **Total** | **235** | **100.0%** | 17 active verifier families (`BitwiseCodec`, `GraphDP` unused) |

**Breakdown of `trivial_redundant_or_exhausted` (21 races):**
- `PROVEN_OPTIMAL` (14): `A03`, `A04`, `A06`, `C05`, `ML051`, `ML061`, `ML062`, `P02`, `P03`, `P05`, `Q05`, `S04`, `V07`, `V08`
- Computationally exhausted Gen2 v1 (2): `ML105` (exact BnB `110/220/336`), `ML111` (exact 2^N DP `24/34/35`)
- Degenerate `PolyDAGApprox` v1 missing parity/anti-triviality gate (4): `ML013`, `ML029`, `ML063`, `ML064` (10/12 cases at live ledger `cost=0`, 2/12 at `cost=1`)
- Verified exact tensor duplicate (1): `ML101` (`<3,4,3>`=`<3,3,4>`=`ML003-3`, `<4,4,2>`=`ML002-3`)

## 3. Intelligent 8-State Saturation Breakdown (705 Cases)

> **Discipline:** `formally_optimal` includes **ONLY** Lean-certified `PROVEN_OPTIMAL`. Computational exhaustion (`ML105`, `ML111`, `PolyDAGApprox cost=0`) is tracked separately. `unexplored` means *no record in verified ledger or local witness audit* — **never** interpret absent telemetry as zero search activity.

| Saturation State | Cases | Share | Key Evidence & Notes |
| --- | ---: | ---: | --- |
| `demonstrated_headroom` | **353** | 50.1% | `HEADROOM_DEMONSTRATED` in `headroom_report.json` (excl. 33 moved to `suspected_plateau`; raw total = `386`, all backed by live ledger). |
| `active_discovery` | **172** | 24.4% | `HEADROOM_UNKNOWN` in `headroom_report.json` that **already beat `reference_cost` in live ledger** (excl. 10 `cost=0`, 2 `cost=1`, 3 `ML105`, 1 `ML008-1` plateau). |
| `unexplored` | **82** | 11.6% | Zero `plan_evaluated` events in live ledger & no local witness (incl. 3 `ML101` exact duplicates of `ML003-3`/`ML002-3`). |
| `formally_optimal` | **44** | 6.2% | **Lean-certified `PROVEN_OPTIMAL` ONLY** (14 full races + `H08-1`, `O03-1`; 39 in ledger, 5 shipped optimal with 0 PRs: `H08-1`, `ML051-1/2/3`, `O03-1`). |
| `suspected_plateau` | **34** | 4.8% | `>= 4` accepted live evals AND final step delta `== 1` (e.g. `H03-3` 10 evals, `T04-3` 8, `D05-3` 8, `ML008-1` 4). |
| `computationally_exhausted` | **16** | 2.3% | **`ML105-1/2/3`** (`110/220/336` exact BnB), **`ML111-1/2/3`** (`24/34/35` exact 2^N DP), + **10 `PolyDAGApprox` cases at literal `cost=0`** (`ML013-1`, `ML029-*`, `ML063-*`, `ML064-*`). **NOT Lean-certified.** |
| `lower_bound_proof_pending` | **2** | 0.3% | Primary: `ML013-2`, `ML013-3` (live ledger `cost=1`). *(Plus all 16 `computationally_exhausted` cases carry secondary flag `lower_bound_proof_pending`, total `18`.)* |
| `verifier_limited` | **2** | 0.3% | `O02-2` (`VERIFIER_LIMITED`: 1) + `O02-3` (`POTENTIALLY_VERIFIER_LIMITED`: 1). |
| **Total** | **705** | **100.0%** | Cross-checks cleanly against `open_races.json` (`705` cases). |

- **Additional Gen2 live-ledger check:** `ML108-1/2/3` have live verified records **`28 / 48 / 68`** (PRs `#1817`, `#1821`, `#1822`, `#1820`), already beating the `ml_frontier_gen2_backlog.json` greedy upper bounds (`33 / 55 / 90`).

## 4. Naming-vs-Contract Discrepancies (Highlights — All 61 Documented in JSON)

| Race | Group | Severity | Checker / Submode | What IS inside `.sbean` | What is OUTSIDE `.sbean` |
| --- | --- | --- | --- | --- | --- |
| `CL01` | CL | **critical** | `TropicalCircuit` (`min_plus`) | Exact (min,+) tropical single-source distance contraction DAGs over Z^N (10x10, 12x12, 16x16 matrices; cost = tropical ops). | A*, Dijkstra, admissible heuristics, priority queues, dynamic branching, early exit, CSR sparse graphs, path reconstruction. |
| `CL02` | CL | **critical** | `TropicalCircuit` (`min_plus`) | Exact (min,+) tropical APSP distance contraction DAGs over Z^N (10x10, 12x12, 16x16 matrices; cost = tropical ops). | Johnson sparse reweighting, binary/Fibonacci heaps, negative-cycle witnesses, general-size N algorithms. |
| `CL03` | CL | **critical** | `TropicalCircuit` (`min_plus`) | Exact signed-weight (min,+) Bellman-Ford distance contraction DAGs over Z^N (10x10, 12x12, 16x16; cost = tropical ops). | SPFA/Goldberg-Radzik queue heuristics, negative-cycle detection witnesses, dual potentials, sparse CSR traversal. |
| `CL04` | CL | **critical** | `CommunicationSchedule` | Discrete BSP multi-round collective communication routing schedule (CommunicationSchedule) on layered corridors (P=8,10,12; C=8,12,16 chunks; cost = alpha*rounds + link bytes). | Residual graphs, augmenting paths, level graphs, push-relabel heights, s-t min-cut duality proofs, continuous LP flow solvers. |
| `CL05` | CL | **critical** | `BitwiseCircuit` (`nonlinear`) | Nonlinear Boolean circuit (BitwiseCircuit:nonlinear) computing Hall-condition / augmenting-path indicators over all 2^8 8-edge subgraphs (M=6,7,8 outputs). | Hopcroft-Karp, Kuhn augmenting-path loops, arbitrary graph sizes, Konig dual vertex-cover certificates. |
| `CL06` | CL | **critical** | `PermutationCache` | Offline LRU adjacency-block visit permutation (PermutationCache) on N=64,96,128 vertices (cap=5,6,7; cost = misses + perm table + restoration). | Tarjan/Kosaraju DFS algorithms, explicit DFS stacks, lowlink updates, condensation DAG construction, reachability witnesses. |
| `CL13` | CL | **high** | `ComparatorNetwork` (`stable_sort`) | Fixed-width oblivious 0-1 stable comparator network (ComparatorNetwork:stable_sort) for N=8,10,12 (cost = compare-exchanges). | LSD/MSD radix sort, counting sort, histogram passes, key-value data movement, adaptive/branching sorting. |
| `CL19` | CL | **high** | `MemorySchedule` | Discrete 2D DP-grid fast-memory pebbling & recomputation schedule (MemorySchedule; 36/46/56 cells, SRAM cap 6..8). | Myers bit-parallel word ops, Ukkonen banded pruning, edit-script replay, DP optimality certificates. |
| `AD01` | AD | **low** | `GraphElimination` (`jacobian`) | Exact Griewank-Naumann structural Markowitz vertex-elimination permutation on 3 frozen concrete DAGs (checkJacobianElim_sound). | Dynamic branching/tape construction, numerical cancellation exploitation, memory/live-edge caps, floating-point stability, parametric N. |
| `SP01` | SP | **low** | `GraphElimination` (`fill_in`) | Exact chordal fill-in edge minimization on 3x3, 3x4, 4x4 2D grids (checkFillInElim_sound; FLOPs sum d_v*(d_v+1) checked in Lean). | Larger irregular sparse graphs (beyond 16 vertices), supernodal/cache effects, numerical pivoting, general nested-dissection heuristics. |
| `N05` | A-V | **high** | `ArithmeticCircuit` (`arith`) | Exact integer ArithmeticCircuit:arith batched complex radix-2 FFT butterfly multiplications (Gauss 3-mul vs 4-mul). | Cache/memory layout, global block transfers, full Cooley-Tukey/split-radix/Rader/Bluestein DFT, twiddle accuracy/rounding. |
| `P05` | A-V | **high** | `ExactTilingSchedule` | ExactTilingSchedule grouped tile-height bucket packing (allowed_heights=[2,4,8,16,32], 4/6/8 ranks). Already PROVEN_OPTIMAL. | Directed link routing, round latency, network topology, NCCL all-to-all transport. |
| `ML013` | ML | **critical** | `PolyDAGApprox` (`spectral_filter`) | Univariate rational-coeff polynomial DAG (PolyDAGApprox:spectral_filter) approximating x/(x^2+lam) on [0,1]. Live ledger hit cost=0 (ML013-1) and cost=1 (ML013-2/3). | SVD/matrix-norm truncation error, actual low-rank matrix factorization, odd-parity constraint, GPU latency. |
| `ML024` | ML | **high** | `CoupledHierarchySchedule` (`block_sparse_tile_hier`) | CoupledHierarchySchedule with alg_submode='block_sparse_tile_hier' (3-tier reg/SRAM/HBM scheduling DAG with tile-header overhead). | Attention softmax arithmetic, exact mask leakage verification (DynamicMaskCover), FP kernel timing. |
| `ML029` | ML | **critical** | `PolyDAGApprox` (`smooth_clip`) | Univariate polynomial DAG (PolyDAGApprox:smooth_clip) approximating x/(1+\|x\|) on [0,1]/[-0.8,0.8]/[-1,1]. Live ledger hit literal cost=0 on ALL 3 cases (PRs #1635/#1638/#1639)! | KV-cache quantization/eviction/low-rank reconstruction error, attention perplexity bounds, memory bytes. |
| `ML031` | ML | **high** | `CoupledHierarchySchedule` (`kv_paging_remat_hier`) | CoupledHierarchySchedule with alg_submode='kv_paging_remat_hier' (3-tier HBM/SRAM/reg KV-paging + reduction staging DAG). | Floating-point online-softmax numerical stability (m, l, O rescaling), split-KV merge arithmetic. |
| `ML038` | ML | **critical** | `BitwiseCircuit` (`nonlinear`) | Small 4/5/6-input Boolean circuits (BitwiseCircuit:nonlinear) for toy 2x2 mantissa / scale-gated ops. | Real E2M1 + UE4M3/E8M0 sub-byte NVFP4/MXFP4 packing, shared-exponent scaling, IEEE rounding (requires SBEAN-EXT-03 / P-CAP-03). |
| `ML053` | ML | **high** | `CoupledHierarchySchedule` (`fused_rmsnorm_swiglu_hier`) | CoupledHierarchySchedule with alg_submode='fused_rmsnorm_swiglu_hier' (3-tier HBM/SRAM/reg DAG mixing RMSNorm/GEMM/SwiGLU + O-proj). | Actual attention/SwiGLU arithmetic or BF16 fused kernel equivalence. |
| `ML063` | ML | **critical** | `PolyDAGApprox` (`sign_one`) | Univariate non-rational polynomial DAG (PolyDAGApprox:sign_one) on POSITIVE intervals [0.55,1]/[0.45,1]/[0.42,1]. NO division nodes, NO adaptive branching, NO odd-parity check -> live ledger hit literal cost=0 on ALL 3 cases (PRs #1712/#1714/#1715)! | Rational (Pade/Zolotarev) division nodes, adaptive data-dependent step selection, odd parity P(-x)=-P(x), matrix-norm/BF16 rounding. |
| `ML064` | ML | **critical** | `PolyDAGApprox` (`inv_sqrt`) | Univariate polynomial DAG (PolyDAGApprox:inv_sqrt) approximating x^(-1/2) on [0.60,1]/[0.55,1]/[0.50,1]. Live ledger hit literal cost=0 on ALL 3 cases (PRs #1716/#1717/#1718)! | Matrix inverse p-th root, symmetric matrix eigenspace drift, rational approximations, FP rounding. |
| `ML065` | ML | **high** | `CoupledHierarchySchedule` (`adamw_state_hier`) | CoupledHierarchySchedule with alg_submode='adamw_state_hier' (3-tier reg/SRAM/HBM optimizer state paging DAG). | Row/column factored second-moment arithmetic, FP/BF16 state rounding. |
| `ML066` | ML | **high** | `CoupledHierarchySchedule` (`muon_momentum_hier`) | CoupledHierarchySchedule with alg_submode='muon_momentum_hier' (3-tier DAG mixing momentum, Lion, and Newton-Schulz Gram staging). | Elementwise sign(x) update arithmetic, Muon orthogonalization error, kernel latency. |
| `ML093` | ML | **high** | `PermutationCache` | Offline full-trace LRU block permutation (PermutationCache; knows all future accesses in advance). | Online future-blind continuous batching, dynamic request arrival times, preemption, SLO latency (requires SBEAN-EXT-02). |
| `ML094` | ML | **high** | `PermutationCache` | Offline full-trace LRU permutation (PermutationCache). | Online future-blind eviction policies (Belady/LRU/LFU/adaptive), shared radix-tree prefix refcounting. |
| `ML095` | ML | **medium** | `ComparatorNetwork` (`topk`) | Unrestricted oblivious top-3 selection comparator networks (widths 10, 12, 14; checkTopKHammingLeK_sound). | Nucleus (top-p) cumulative probability truncation, softmax normalization, random token sampling. |
| `ML101` | ML | **high** | `BilinearTensor` | BilinearTensor decompositions for <3,4,3>, <3,3,4>, <4,4,2>. | Not distinct from existing catalogue: verified entry-by-entry identical (up to operand rotation) to ML003-3 (<4,3,3>) and ML002-3 (<2,4,4>). |
| `ML103` | ML | **medium** | `BilinearTensor` | Polarized bilinear form S(A,B) over TWO distinct inputs A, B (evaluates to diag(A*A^T) and 2*upper(A*A^T) only when B=A). | True quadratic Gram A*A^T rank (BilinearTensor quantifies universally over independent A, B and cannot enforce A=B). |
| `ML105` | ML | **critical** | `DynamicMaskCover` | DynamicMaskCover with docQ[q] == docK[k] disjoint equivalence classes (each branch duplicates its own KV prefix replica; live ledger 110/220/336 matches exact BnB minima). | True shared-root radix-tree parent[u] < u ancestor DAG, cross-branch KV-prefix deduplication, coupled SRAM/HBM prefix-eviction pressure. |
| `ML111` | ML | **high** | `GraphElimination` (`jacobian`) | GraphElimination v1 with only N=6/8/10 intermediates (14/16/18 total nodes), scalar unit multiply cost, zero memory cap. Held-Karp 2^N DP (<=1024 states) exhausts all 3 cases at shipped refs 24/34/35. | Realistic transformer block DAGs (N=28..64), heterogeneous tensor block dims dim[u]*dim[v]*dim[t], peak live-edge memory budgets. |

*(Full list of all **61** race-level mismatches — including `B02/B04/Q05/Q07/Q08/D02/R05/T01/T06/G01–G08/H03/H06/L02/V01/K01/K05/K06/O04–O06/Q03` — is in `challenges/catalogue_expressiveness_audit.json`.)*

### Systemic Metadata Discrepancies

- **`SYS-01` (high):** requires_backward=false across ALL 235 races in open_races.json (including training/backward-titled races A01, A02, B01, B02, B04, B06, C01, C05, D02, F05, ML014, ML015, ML017, ML018, ML020, ML023, ML047, ML049, ML050, ML051, ML054, ML055, ML071, ML073, ML077, Q07, R02, R06, V02).
- **`SYS-02` (high):** 22 races are classified contract_classification='complete_problem', yet 17 of them are narrow circuit/cache/tropical/oblivious abstractions (CL01, CL02, CL03, CL05, CL06, CL13, G02, G03, H03, H06, K01, L02, O04, O05, O06, Q03, V01; only O01, O02, O03, S05, S06 cleanly match oblivious comparator-network completeness).
- **`SYS-03` (medium):** headroom_report.json lags live origin/competition-data:events/ledger.jsonl (commit a032325): 188 cases marked HEADROOM_UNKNOWN already have verified live plan_evaluated records beating reference_cost (including all 12 PolyDAGApprox cases at cost 0/1, ML105-1/2/3 at exact minima 110/220/336, and ML108-1/2/3 at 28/48/68).
- **`SYS-04` (medium):** docs/VERIFIER_CAPABILITY_MATRIX.json summary.current_open_race_count=229 and projected_open_plus_wave_c_count=229 lag sum(live_lean_verifier_families[].current_open_race_count)=235; challenges/ml_frontier_gen2_backlog.json catalogue_baseline also retains pre-Batch-1 counts (open_races=229, open_cases=687).

## 5. Staged & Proposed Families Summary

- **Classical backlog (`challenges/classical/backlog.json`):** `42` proposals (`37` `draft_proposal`, `4` `pilot_draft`, `1` `pending_objective_agreement`); `28` `requires_new_primitives`, `14` `partial_bounded_kernel`; `0` linked via `official_race_id` (`CL-01..06`, `CL-13`, `CL-19` currently map to narrowed surrogates).
- **ML Frontier remaining roadmap (`challenges/ml_frontier/roadmap.json`):** `16` non-open families (`3` `needs_new_verifier`: `ML039`, `ML040`, `ML092`; `13` `research_draft`), blocked on FP4/FP8, rounding error budgets, rational ortho, online KV, selective scan, stochastic rounding, error feedback, whole-model dynamic graphs.
- **ML Frontier Gen2 backlog (`challenges/ml_frontier_gen2_backlog.json`):** `6` activated Batch 1 (`ML101/102/103/105/108/111`), `6` `ready_gen2_wave` (`ML104/106/107/109/110/112`), `4` `verifier_extension_needed` (`ML113–ML116`), `8` `verifier_blocked` capability buckets.
- **ML Frontier Gen2 v2 staged (`challenges/ml_frontier_gen2_v2_staged.json`):** `3` harder successors (`ML105 v2` radix tree + coupled KV hierarchy, `ML111 v2` N=28..64 weighted Jacobian DAG + memory cap, `ML108 v2` 32x32..64x64 mixed-bit chunked Lean replay) + `6` queued v1 candidates (`auto_activate: false`).

## 6. Top Recommendations for Complementary General Formulations

1. **`REC-01` — OddPolyDAGApprox + RationalApprox (ML063/ML064/ML013/ML029 v2 / ML115)**: Closes 10 cost=0 + 2 cost=1 degenerate PolyDAGApprox v1 cases; unlocks genuine Paterson-Stockmeyer, rational Pade/Zolotarev, and rectangular gram_l/gram_r matrix orthogonalization discovery. *(Needs: Structural odd-parity tag P(-x)=-P(x), symmetric interval [-1,-sigma] U [sigma,1], anti-triviality degree-0/1 gate, and P-CAP-06 division/rational enclosure.)*
2. **`REC-02` — RadixTreeMaskHierarchy (ML105 v2)**: Replaces computationally exhausted ML105 v1 (110/220/336, disjoint doc_id replicas) with true shared-root ancestor DAG parent[u]<u and coupled reg/SRAM/HBM KV-prefix eviction pressure (N=64..256). *(Needs: DynamicMaskCover v2 ancestor predicate + CoupledHierarchySchedule deduplicated shared-KV accounting.)*
3. **`REC-03` — WeightedMemoryGraphElimination (ML111 v2 & AD01 v2)**: Replaces computationally exhausted ML111 v1 (N<=10, exact DP 24/34/35) with N=28..64 transformer Jacobian DAGs, heterogeneous block dimensions, and peak live-edge memory budgets. *(Needs: GraphElimination v2 weighted edge costs + live-set memory ceiling M_max.)*
4. **`REC-04` — Chunked QuantizedLinear v2 (ML108 v2)**: Scales ML108 from 8x8..16x16 (already at 28/48/68 in live ledger) to 32x32..64x64 mixed W2/W4/W8 asymmetric zero-point matrices with outlier channels under strict depth and L1 ceilings. *(Needs: Chunked Lean replay for 1,024..4,096 shift-add ops.)*
5. **`REC-05` — Primal-Dual GraphDP & Classical Algorithm Tracks (CL-01..CL-06, CL-13, CL-19)**: Separates honest circuit/cache/network micro-tasks from genuine classical algorithms (Dijkstra/A*, max-flow/min-cut, Hopcroft-Karp/Konig, Tarjan SCC, edit distance) using already-live GraphDP certificate theorems. *(Needs: Activate GraphDP (currently 0 open races!) and BitwiseCodec (currently 0 open races!) + SBEAN decision-tree/CSR/bounded-while extensions.)*
6. **`REC-06` — Metadata & Telemetry Reconciliation**: Eliminates stale headroom_report.json (188 live-ledger-beating cases still HEADROOM_UNKNOWN), stale VCM summary (229 vs 235), mislabelled complete_problem (17/22), N05/P05 stale work_unit strings, and all-false requires_backward flags. *(Needs: Sync headroom_report.json + VCM summary against live ledger and enforce naming/contract linting in CI.)*
7. **`REC-07` — Unblock High-Value ML Frontier Verifier Gaps (SBEAN-EXT-01..06)**: Unlocks the 16 remaining ML Frontier roadmap families: FP4/FP8 block-scaled arithmetic (ML036/037/039/040), certified rounding error budgets (ML030/033/043/044/046/060/068), online future-blind KV eviction (ML092/093/094), selective scan (ML070), stochastic rounding expectation (ML045), error-feedback comm (ML088). *(Needs: SBEAN-EXT-01..06 and P-CAP-01..13.)*
