# Race to Zero — Long-Term Research Roadmap

> **Permanent Principle:** *"Race to Zero must never turn the limitations of its representation or verification machinery into assumptions about the limits of computation."*
>
> Machine-readable companions (generated deterministically by `tools/reconcile_research_expansion.py`):
> - [`challenges/research_expansion_roadmap.json`](../challenges/research_expansion_roadmap.json) (`70` deduplicated candidates, `18` research areas `A–R`, `18` Wave D IDs, all `32` non-open ML Frontier IDs)
> - [`challenges/grand_challenges.json`](../challenges/grand_challenges.json) (`GC01–GC05`, strictly separating published bounds from bounds Lean-certified inside Race to Zero)

---

## 1. Current Portfolio Baseline (Grounded in Repo State)

- **Open instance races (`challenges/open_races.json`):** `211` races, `633` cases across `13` active checker families (`14` `alg_block` labels; `ExactTilingSchedule` covers `tiles` and `groups`).
- **Scientific health (`challenges/challenge_health_report.json`, snapshot `2026-12-30T08:28:00Z`):** `111` `UNEXPLORED`, `427` `ACTIVE_SEARCH`, `13` `HEADROOM_DEMONSTRATED`, `4` `SEARCH_PLATEAU`, `62` `SUSPECTED_OPTIMAL`, `8` `PROVEN_OPTIMAL` (`H08-1`, `ML061-1..3`, `ML062-1..3`, `O03-1`), `1` `VERIFIER_LIMITED` (`O02-2`), `7` `REPRESENTATION_LIMITED`. `625` cases still lack a merged Lean lower-bound proof.
- **Equivalence audit (`challenges/equivalence_registry.json`, `155` races / `465` cases audited):** `3` `proven_equivalent` groups (`0.65%` exact duplicate rate), `8` `constraint_variant` groups, `70` `heuristic_similar` groups.
- **ML Frontier (`challenges/ml_frontier/roadmap.json`):** `100` families (`68` open, `12` `needs_new_verifier`, `20` `research_draft`); all `32` non-open families are reconciled in `challenges/research_expansion_roadmap.json`.
- **Lean & `.sbean` footprint:** `28` Lean `4.14.0` modules in `checkers/lean/RaceToZero/Families/`; `21` `#@kind alg` keywords parsed in `checkers/bean/sbean.py`. Three Wave D verifiers (`poly_dag_approx`, `hier_schedule`, `comm_comp_schedule`) are standalone-implemented and tested via isolated temp `.olean` compilation (`tests/test_wave_d_verifiers.py`), **not yet** imported in `RaceToZero.lean` / `AxiomCheck.lean` and with `0` open races. `GraphElimination.lean` (`AD01` / `SP01` / `GC04`, theorems `checkJacobianElim_sound` and `checkFillInElim_sound`) exists standalone, **not yet** wired into `sbean.py`, `semantic.py`, `replay.py`, `RaceToZero.lean`, or `AxiomCheck.lean`. `causal_bilin_tensor` (`ML014-v2`) remains design-only.
- **GPU execution:** `bench/suites.py` holds metadata drafts for `A01`, `M01`, `M02` only; `gpu_dispatch_enabled = False`. No proxy schedule reduction is a measured GPU speedup.

---

## 2. Central Limitation Audit: *"What Becomes Cheaper If We Win?"*

> **Audit question:** *If someone achieves a 50% reduction under this verifier, what real-world computation could plausibly become cheaper, and why?*

| Race ID (Verifier / `alg_block`) | Exact Mathematical Quantity Minimized | Real Workload Approximated | Omitted Costs | Deployment Assumptions | Bean Translatability | Stronger Successor Design |
|---|---|---|---|---|---|---|
| **`ML016`** (`MemorySchedule`, `memsched`) | `load_cost * loads + store_cost * stores + recompute_cost * recomputes` over a `39/50/61`-node DAG, unit-slot SRAM cap `7/8/9`, `load=6, store=5, recompute=1` | Tiled FlashAttention-style forward online-softmax SDPA (`3x3`, `3x4`, `3x5` Q×KV tiles) | Initial (1st) compute charged `0`; uniform tile size `1` (Q/K/V/O/S/P/stats all cost equal slots); no warp/CTA barriers, bank conflicts, async `cp.async`/TMA overlap, register spills, or FP32/BF16 online-softmax rounding | Single static head/tile graph; offline known access pattern; synthetic `11:1` round-trip-to-recompute ratio | **Partial (structural only):** schedule ordering maps to tiled loops in Bean, **not** arithmetic or numerical equivalence; requires `softmax`/`rsqrt` lowering and FP error verification | **`ML016-v2` on `hier_schedule` (`CoupledHierarchySchedule`):** 3-tier register/SRAM/HBM capacities, heterogeneous byte-weighted tile sizes, charged first-compute, realistic HBM:SRAM:Reg bandwidth ratios, plus separate FP error-bound track |
| **`ML025`** (`DynamicMaskCover`, `dyn_mask_cover`) | Sum of tile areas + `build_cost_per_tile=2` + `meta_read_cost=1` + `partial_pred_overhead=1` over exact disjoint multiplicity-1 cover of `16x16`/`20x20`/`24x24` non-causal masks | Block-sparse attention with sliding windows and global sink keys (e.g., Longformer / FlashMask / FlexAttention workloads) | No softmax/QK/PV arithmetic, no online-softmax running-max merging overhead, no backward `dQ/dK/dV` tile-skipping asymmetry, no GPU warp divergence on partial tiles, no HBM memory latency for `doc_ids`/`global_k` | Static frozen mask known before kernel launch (`num_q, num_k <= 64`); fixed small allowed tile shapes; `tile_plan_only` | **Partial (mask plan only):** tile rectangles lower to `MaskExpr`/skip loops in Bean, **not** full FlashAttention numerical semantics | **FlashMask-style `O(N)` column-interval mask descriptor** (`EA01`) removing `num_q <= 64` pre-expansion, adding ragged sequence lengths, asymmetric fwd/bwd tile costs, and `score_mod` integration (`EA02`) |
| **`ML055`** (`MemorySchedule`, `memsched`) | `6*loads + 5*stores + 1*recomputes` over `48/56/62`-node DAG, unit-slot SRAM cap `7/8/8` | Whole transformer block fwd+bwd fusion (RMSNorm + QKV + Attn + O-proj + residual + RMSNorm + SwiGLU + mirrored backward) | First compute charged `0`; all tensors (activations, weights, KV, attention scores, norms) have unit size `1`; synthetic `11:1` IO:recompute ratio; no optimizer state, gradient reduction, register pressure, kernel-launch overhead, BF16/FP32 rounding, or real autograd derivatives | Fixed single-block DAG with tiny SRAM cap `7..8`; ignores multi-layer 1F1B pipelining and async DMA overlap | **Low-to-partial:** captures coarse checkpoint/remat intent only; cannot prove real transformer block forward+backward equivalence inside `memsched` | **`ML055-v2` on `hier_schedule` (`CoupledHierarchySchedule`)** with realistic tensor sizes (e.g., `B*S*D` vs `B*H*S^2`), charged compute, register spills, and separate `.cbean` / Lean backward numerical verification |
| **`ML093`** (`PermutationCache`, `perm_schedule`) | Exact LRU cache misses + permutation-table block overhead + output restoration cost over offline trace of `20/28/36` requests (cap `6/7/7`, `perm_table_blocks=1`, `restore_rows_per_block=4`) | Dynamic batching / bucketed KV-page request reordering during LLM serving | No arrival timestamps or future-blindness (full batch known offline); no queueing/TTFT/p99 tail-latency penalty; fully-associative LRU only (no paged-block allocator fragmentation, preemption, or KV eviction vs recomputation trade-off); no GPU batch-padding FLOPs | Entire request trace of `20..36` items is known upfront and freely reorderable; exact `id` output restoration | **Low:** offline bijection does not directly lower to a streaming online serving scheduler (vLLM/SGLang) | **`ML092` / `ML094-v2` `OnlinePolicyReplay` (`P-CAP-08`):** strictly causal no-lookahead policy AST evaluated across frozen + commit-reveal traces, charging TTFT, preemption IO, and padded compute vs Belady MIN oracle |
| **`L04`** (`PermutationCache`, `perm_schedule`) | Exact LRU cache misses + permutation-table blocks (`1/2/3`) + restore rows (`8`/block) over `32/64/96` tiles (cap `4/5/6`) | Bank-aware GPU tile-layout ordering and cache-friendly tiling | Real GPU shared memory uses modular bank conflicts (e.g., 32 banks × 4B), NOT a fully-associative LRU cache; omits coalesced cache-line alignment, sector transactions, warp shuffle costs, and register/shared `ldmatrix` swizzling | Offline static tile access trace with unit-cost LRU misses and simple block restoration charge | **Low:** LRU permutation misses do not model real XOR/F₂ bank-conflict arithmetic in Triton/CUDA kernels | **`GL01` `LinearLayoutF2` (`arXiv:2505.23819`)** modeling register/shared/warp layouts as `F_2` binary matrices with exact bank-conflict and swizzle-instruction counts, paired with `GL02` `hier_schedule` |
| **`T03`** (`TropicalCircuit`, `tropdag/max_plus`) | Exact `(max, +)` tropical operation count (`max`, `+`, bounded integer constants `|c| <= 10,000`) over `6x6`/`8x8`/`10x10` impulse matrices | Static speculative-decoding draft threshold prefix evaluation | No stochastic token distributions, rejection-sampling acceptance conservation, dynamic tree branching, KV-cache rollback/commit memory, or target-model attention verification latency; fixed static DAG with `N <= 10` | Oblivious static max-plus matrix with exact integers (no floating-point log-probs or RNG) | **Medium (sub-kernel only):** static `max`/`+` DAGs translate cleanly to straight-line integer/FP Bean expressions, **not** to probabilistic speculative decoding | **`ML090` + `FS01` (SpecTr optimal transport) + `FS02` (OPT-Tree):** exact rational acceptance-mass coupling certificates + KV/attention-mask-coupled draft-tree verification budgets |

**Bottom line:** A 50% reduction on **`ML016`, `ML025`, `ML055`, `ML093`, or `L04`** reduces a *discrete proxy objective* (modeled IO slots, tile-plan metadata, or offline LRU misses) — it suggests plausible algorithmic ideas (better tiling, remat, or locality), **never** a guaranteed 50% GPU speedup without stronger successors (`hier_schedule`, `LinearLayoutF2`, `OnlinePolicyReplay`) and paired isolated GPU benchmarking. A 50% reduction on **`T03`** genuinely cuts exact `(max, +)` prefix operations, yet only for the small static threshold sub-kernel, not end-to-end speculative decoding throughput.

---

## 3. 10-Stage Verifier Capability Matrix

Legend: **`YES`** = implemented and live in repo · **`PARTIAL`** = limited scope / temp-only / draft metadata · **`NO`** = not yet implemented.

*(All `bench/suites.py` GPU execution remains `disabled_by_policy`; `draft` means metadata schema only, zero live runs.)*

| `.sbean` `#@kind alg` Block / Family | Lean Module | 1. Parseable | 2. Type-checkable | 3. Resource-checkable | 4. Canonically lowerable | 5. Semantically checkable | 6. Lean soundness | 7. Lean replay | 8. Production intake | 9. Bean translational validation | 10. Benchmarkable (GPU) |
|---|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `perm` / `schedule` (`perm_schedule`) | `PermutationCache` | YES | YES | YES | YES | YES | YES | YES | YES (`21`) | PARTIAL (`adapter.py` / `convert.py` legacy) | NO |
| `network` (`topk`/`sort`/`merge`) | `ComparatorNetwork` | YES | YES | YES | YES | YES | YES | YES (`O02-2` limited) | YES (`6`) | NO | NO |
| `cert` (`TopKCert` proof helper) | `ComparatorNetwork` | YES | YES | YES | YES | YES | YES | YES (`leaf<=8`) | PARTIAL (sub-block) | NO | NO |
| `dag` (`linear` / `poly`) | `ArithmeticCircuit` | YES | YES | YES | YES | YES | YES | YES | YES (`40`) | PARTIAL (`adapter.py` / `convert.py`) | NO |
| `tiles` (2D exact mask cover) | `ExactTilingSchedule` | YES | YES | YES | YES | YES | YES | YES | YES (`5`) | PARTIAL (`adapter.py` tiles) | NO |
| `groups` (padded bucket packing) | `ExactTilingSchedule` | YES | YES | YES | YES | YES | YES | YES | YES (`4`) | NO | NO |
| `codec` (`bitpack`/`delta`/`rle`) | `BitwiseCodec` | YES | YES | YES | YES | PARTIAL (no `families/*.py`) | YES | YES | NO (`0` open) | NO | NO |
| `witness` (10 graph/DP kinds) | `GraphDP` | YES | YES | YES | YES | YES | YES | YES | NO (`0` open) | NO | NO |
| `bitdag` (Boolean `N<=8`) | `BitwiseCircuit` | YES | YES | YES | YES | YES | YES | YES | YES (`14`) | NO | NO |
| `tropdag` (`min_plus`/`max_plus`) | `TropicalCircuit` | YES | YES | YES | YES | YES | YES | YES | YES (`16`) | NO | NO |
| `memsched` (unit-slot SRAM/HBM) | `MemorySchedule` | YES | YES | YES | YES | YES | YES | YES | YES (`41`) | NO (separate `.cbean` `A01` draft) | PARTIAL (`A01` draft only) |
| `fusion_remat_dag` (weighted 2-tier) | `FusionRematDAG` | YES | YES | YES | YES | YES | YES | YES | YES (`26`) | NO | NO |
| `commsched` (synchronous BSP) | `CommunicationSchedule` | YES | YES | YES | YES | PARTIAL (replay only) | YES | YES | YES (`16`) | NO | NO |
| `bilin_tensor` (exact 3-tensor) | `BilinearTensor` | YES | YES | YES | YES | YES | YES | YES | YES (`10`) | NO | NO |
| `poly_approx` (seq. odd poly `d<=9`) | `CertifiedPolyApprox` | YES | YES | YES | YES | YES | YES | YES | YES (`2`) | NO | NO |
| `quant_linear` (shift-add integer) | `QuantizedLinear` | YES | YES | YES | YES | YES | YES | YES | YES (`8`) | NO | NO |
| `dyn_mask_cover` (dynamic mask) | `DynamicMaskCover` | YES | YES | YES | YES | YES | YES | YES | YES (`2`) | NO | NO |
| **`poly_dag_approx`** *(Wave D)* | `PolyDAGApprox` | YES | YES | YES | YES | YES | YES | PARTIAL *(temp `.olean`)* | NO (`0` open) | NO | NO |
| **`hier_schedule`** *(Wave D)* | `CoupledHierarchySchedule` | YES | YES | YES | YES | YES | YES | PARTIAL *(temp `.olean`)* | NO (`0` open) | NO | NO |
| **`comm_comp_schedule`** *(Wave D)* | `JointCommComputeSchedule` | YES | YES | YES | YES | YES | YES | PARTIAL *(temp `.olean`)* | NO (`0` open) | NO | NO |
| **`graph_elim`** *(Wave D / `AD01`, `SP01`)* | `GraphElimination` *(standalone)* | NO | NO | NO | NO | NO | YES *(standalone file)* | NO | NO | NO | NO |

*Additional staged successor (not a Wave D core-4 block):* `causal_bilin_tensor` (`CausalJointBilinear`, `ML014-v2` in `challenges/successors/proposals.json`) is `NO` across all 10 stages (design-ready for Lean formalization). Notice `ExactTilingLowerBound`, `FusionRematLowerBound`, `BitwiseDegreeLowerBound`, `CommPortLowerBound`, `ArithmeticLowerBound`, `BilinearLowerBound`, `PebblingLowerBound`, `CommCutLowerBound`, and `PolyApproxLowerBound` are Lean lower-bound proof modules (not `.sbean` intake blocks).

---

## 4. Three Distinct Evidence Levels & Zero Duplicate-Credit Invariant

### Three Evidence Levels (Never Conflated)

1. **Instance Record** (`instance_record`): A formally Lean-replayed strict improvement over the incumbent on a single frozen finite problem instance (`spec_version`) over all admissible inputs. Does not prove asymptotic superiority or performance on unseen shapes.
2. **Generalization Result** (`generalisation_result`): A bounded declarative generator (`rtz-gen-algo-v1`, e.g., `GEN01–GEN05` in `challenges/generalisation/tracks.json`) evaluated over disjoint `public_dev`, `frozen_validation`, and commit-reveal `fresh_confirmation` suites. Strictly labeled `empirical_sampled_generalisation` — never a universal Lean proof, and never inflates competitive instance-race counts.
3. **Parametric Theorem** (`parametric_theorem`): An unbounded mathematical theorem or lower bound proved for all `n` (or an entire parametric class) in pure-core Lean `4.14.0` using `{propext, Classical.choice, Quot.sound}` only (e.g., `ExactTilingLowerBound.exactTiling_cost_ge_activeCells`, `CommPortLowerBound.commSchedule_cost_ge_portLowerBound`, `PolyApproxLowerBound.checkPolyOptLowerBound_sound`).

### Zero Duplicate-Credit Invariant (`challenges/equivalence_registry.json`)

| Relationship | Credit Policy | Current Repo Groups |
|---|---|---:|
| **`proven_equivalent`** | **Zero duplicate discovery points** across aliases; route contributors directly to the canonical race ID. | `3` |
| **`constraint_variant`** | Credit **only** genuine improvements satisfying the tighter/distinct constraint envelope, never verbatim copies from looser siblings. | `8` |
| **`heuristic_similar`** | Independent problems sharing surface motivation; full normal discovery credit applies. | `70` |

---

## 5. Summary of 18 Research Areas (`A–R`), Wave D, and Grand Challenges (`GC01–GC05`)

All `70` reconciled candidates live in [`challenges/research_expansion_roadmap.json`](../challenges/research_expansion_roadmap.json):

- **Status counts:** `RESEARCHED: 20`, `NEEDS_VERIFIER: 23`, `IMPLEMENTED: 11`, `DESIGN_READY: 3`, `EXISTING_WORK_REUSED: 5`, `DUPLICATE_SKIPPED: 3`, `LIVE: 2`, `STAGED: 2`, `NEEDS_UPSTREAM_BEAN: 1`.
- **Deduplication codes (`A–I`):** `A: 3` (exact duplicate), `B: 3` (constraint variant), `C: 22` (reused/strengthened contract), `D: 9` (partial existing coverage), `E: 2` (verifier grammar ceiling), `F: 18` (new verifier family), `G: 10` (upstream Bean/FP/runtime gap), `H: 1` (literature calibration), `I: 2` (deferred/probabilistic/policy track).
- **Wave D (`18` tracked IDs):** `ML013, ML029, ML038, ML063, ML064, ML083, ML084, ML087, ML088, ML090, ML091, ML094, ML095, ML096, ML097, ML099, AD01, SP01`.

### Grand Challenges (`challenges/grand_challenges.json`)

| GC ID | Problem | Published Bounds | RtZ-Lean-Certified Status |
|---|---|---|---|
| **`GC01`** | Exact `<4,4,4>` matrix-multiplication rank over `Q` | Strassen (1969) `49` (`Z/Q`); AlphaEvolve (2025) `48` (`C`); Moran-Schwartz-Yuan (2026) `48` (`Q`); Blaser (1999) LB `>= 28` | **Not yet certified** (`UB: null`, `LB: null`) |
| **`GC02`** | Exact `<3,3,3>` matrix-multiplication rank over `Q` | Laderman (1976) `23` (`Z/Q`); Blaser (2003) LB `>= 19` (any field); Tomar (`arXiv:2610.11823`) `F_2` LB `23` (implies `Z`, not `Q` with even denoms) | **UB `23` certified** (`ML001-3`); **no LB certified** (`LB: null`) |
| **`GC03`** | Unrestricted top-k networks (`O02-2` `(32,5)`, `O02-3` `(64,8)`) | Restricted `w<=4`: `102`/`292`; local dev Python-only: `96`/`276` | **Unrestricted `96`/`276` NOT Lean-certified**; `O02-2` is `VERIFIER_LIMITED`; no unrestricted LB |
| **`GC04`** | Cross-country Jacobian accumulation (`AlphaGrad` / `AD01`) | NP-complete (Naumann 2008); AlphaGrad (`arXiv:2406.05027`) | Standalone `GraphElimination.lean` exists; **`graph_elim` parser/semantic/replay/Lake NOT yet wired** |
| **`GC05`** | Matrix polynomial DAG orthogonalization (`PolyDAGApprox`) | v1 `CertifiedPolyApprox` `PROVEN_OPTIMAL` on `ML061` (`5/5/7`), `ML062` (`6/7/8`); Polar Express / CANS / Polar Switch | **v1 optimality does NOT transfer to v2 DAGs**; `PolyDAGApprox.lean` standalone only (not in Lake/`AxiomCheck`) |

---

## 6. Reproducible Commands

```bash
python3 -m tools.reconcile_research_expansion --write
python3 -m tools.reconcile_research_expansion --check
python3 -m unittest tests/test_research_expansion_roadmap.py -v
```
