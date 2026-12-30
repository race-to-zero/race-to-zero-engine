# Race to Zero — Verifier Capability Matrix (`VERIFIER_CAPABILITY_MATRIX`)

> Machine-readable companion: [`docs/VERIFIER_CAPABILITY_MATRIX.json`](VERIFIER_CAPABILITY_MATRIX.json) (`rtz-verifier-capability-matrix-v1`).
> Generated directly from `challenges/open_races.json`, `challenges/ml_frontier/roadmap.json`, `challenges/wave_c/manifest.json`, `checkers/bean/sbean.py`, `checkers/families/*.py`, and `checkers/lean/RaceToZero/Families/*.lean`.

## 1. Executive Summary

| Metric | Count | Notes |
|---|---:|---|
| Live pure-core Lean `4.14.0` verifier families | `19` | `17` active in `open_races.json` + `BitwiseCodec` & `GraphDP` live in Lean/`replay.py` |
| Current open races (`challenges/open_races.json`) | `229` | `135` primary + `10` classical (`8` `CL*` + `AD01`/`SP01`) + `84` ML Frontier (Wave A+B `32`, Wave C `36`, Wave D `16`) = `687` cases (prior Wave C base was `175` + `36` = `211`) |
| Wave C staged families (`challenges/wave_c/manifest.json`) | `36` | `108` cases (`11` Workstream A + `25` Workstream B), `0` overlap with `175` pre-Wave-C open |
| Wave D + P1 families (`challenges/wave_d/manifest.json`) | `18` | `54` cases (`16` ML Frontier Wave D + `2` P1 `GraphElimination`: `AD01`, `SP01`) |
| Remaining `ML001`–`ML100` roadmap families | `16` | `{'needs_new_verifier': 3, 'research_draft': 13}` |
| Planned unimplemented verifier capability gaps | `13` | Marked `planned_not_yet_implemented` |

> **Scope honesty note:** An external `§5 C01–C20` verifier table is not stored inside this repository. Rather than guessing external rows, this matrix audits every live Lean `4.14.0` verifier module in the repository plus all `13` concrete capability gaps extracted from `roadmap.json` `needed_verifier_semantics` and repo expressiveness audits.

## 2. Live Pure-Core Lean `4.14.0` Verifier Families (`19` Modules / `17` Active)

| Verifier Family | `alg_block` | Soundness Theorem | Open (`229`) | Wave C Staged (`36`) | Key Resource Ceilings | Complexity |
|---|---|---|---:|---:|---|---|
| `ArithmeticCircuit` | `dag` | `checkLinearDAG_sound` | `40` | `4` | `MAX_ALG_DAG_IO=1024`, `MAX_ALG_DAG_NODES=4096`, `MAX_ALG_SCALE_ABS=1000000` | O(ops * n_in) symbolic linear replay (16-op chunks when ops > 64); exponential in degree for multivariate polynomial expansion. |
| `BilinearTensor` | `bilin_tensor` | `checkBilinearTensor_sound` | `10` | `5` | `MAX_ALG_BILIN_DIM=64`, `MAX_ALG_BILIN_RANK=128`, `MAX_ALG_BILIN_DENOM=1000000`, `MAX_ALG_BILIN_COEFF_ABS=1000000` | O(n_c * R * |u| * |v|) checked in 4-slice Lean chunks. |
| `BitwiseCircuit` | `bitdag` | `checkBitDAG_sound` | `15` | `0` | `MAX_ALG_BITDAG_INPUTS=8`, `MAX_ALG_BITDAG_OUTPUTS=16`, `MAX_ALG_BITDAG_OPS=256` | O(ops * 2^N) bit-sliced evaluation. |
| `BitwiseCodec` | `codec` | `checkBitPack_sound` | `0` | `0` | `MAX_ALG_CODEC_ITEMS=4096`, `MAX_ALG_CODEC_WORD_MAX=18446744073709551615`, `MAX_ALG_CODEC_INT_ABS=1000000000000` | O(n_items) linear scan. |
| `CertifiedPolyApprox` | `poly_approx` | `checkPolyApproxSchedule_sound` | `2` | `0` | `MAX_ALG_POLY_SCALE=1000000000`, `MAX_ALG_POLY_STEPS=20`, `MAX_ALG_POLY_DEGREE=9`, `MAX_ALG_POLY_COEFF_ABS=1000000000000`, `MAX_POLY_INTERVALS=512` | O(intervals * steps * degree^2) exact rational/integer interval arithmetic. |
| `CommunicationSchedule` | `commsched` | `checkCommSchedule_sound` | `14` | `6` | `MAX_ALG_COMMSCHED_RANKS=16`, `MAX_ALG_COMMSCHED_CHUNKS=32`, `MAX_ALG_COMMSCHED_ROUNDS=64`, `MAX_ALG_COMMSCHED_TRANSFERS=512` | O(rounds * transfers_per_round) state-mask transition replay. |
| `ComparatorNetwork` | `network` | `checkTopKCert_sound` | `7` | `0` | `MAX_ALG_NET_WIDTH=256`, `MAX_ALG_WIRES=4096`, `MAX_ALG_CERT_NODES=64`, `MAX_ALG_LEAF_WIDTH=8`, `MAX_ALG_LEAF_WIRES=64`, `MAX_ALG_MERGE_WIRES=128` | O(2^leaf * wires) per leaf certificate node; O(C(k1+k2, k) * wires) per merge node. |
| `CoupledHierarchySchedule` | `hier_schedule` | `checkHierSchedule_sound` | `12` | `0` | `MAX_ALG_HIER_REG_CAP=512`, `MAX_ALG_HIER_SRAM_CAP=4096`, `MAX_ALG_HIER_INSTRS=1024`, `MAX_ALG_HIER_ID=511` | O(instrs * (reg_cap + sram_cap)) three-tier simulation replay. |
| `DynamicMaskCover` | `dyn_mask_cover` | `checkDynamicMaskCover_sound` | `2` | `0` | `MAX_ALG_DYN_MASK_DIM=64`, `MAX_ALG_DYN_MASK_TILES=512`, `MAX_ALG_DYN_MASK_RESIDUAL=4096`, `MAX_ALG_DYN_MASK_COST=1000000000` | O(num_q * num_k + sum(h * w)). |
| `ExactTilingSchedule` | `tiles|groups` | `checkExactMaskCover_sound` | `7` | `2` | `MAX_ALG_GRID_DIM=65536`, `MAX_ALG_TILES=4096`, `MAX_ALG_GROUPS=1024`, `MAX_ALG_GROUP_ROWS=1048576`, `MAX_ALG_GROUP_TILE_H=1024`, `MAX_ALG_GROUP_TILE_COUNT=65536` | O(rows * cols * tiles) for `tiles`; O(num_groups) for `groups`. |
| `FusionRematDAG` | `fusion_remat_dag` | `checkFusionRematDAG_sound` | `22` | `15` | `MAX_ALG_FUSION_CAPACITY=256`, `MAX_ALG_FUSION_INSTRS=512`, `MAX_ALG_FUSION_ID=255` | O(N + instrs) incremental SRAM-byte simulation replay. |
| `GraphDP` | `witness` | `checkShortestPathCert_sound` | `0` | `0` | `MAX_ALG_WITNESS_ITEMS=4096`, `MAX_ALG_WITNESS_MATRIX_DIM=128`, `MAX_ALG_WITNESS_INT_ABS=1000000000000` | Polynomial in witness dimensions (|V|^2 or |E| or |src|*|tgt|). |
| `GraphElimination` | `graph_elim` | `checkJacobianElim_sound` / `checkFillInElim_sound` | `2` | `0` | `MAX_ALG_GRAPH_ELIM_LEN=256` | O(len * deg^2) exact combinatorial graph elimination replay. |
| `JointCommComputeSchedule` | `comm_comp_schedule` | `checkCommCompSchedule_sound` | `6` | `0` | `MAX_ALG_COMM_COMP_RANKS=32`, `MAX_ALG_COMM_COMP_CHUNKS=64`, `MAX_ALG_COMM_COMP_TASKS=256`, `MAX_ALG_COMM_COMP_EVENTS=1024`, `MAX_ALG_COMM_COMP_SLOT=100` | O(events * (ranks + tasks)) timeline dependency and interval verification. |
| `MemorySchedule` | `memsched` | `checkMemSchedule_sound` | `41` | `0` | `MAX_ALG_MEMSCHED_CAPACITY=64`, `MAX_ALG_MEMSCHED_INSTRS=512`, `MAX_ALG_MEMSCHED_ID=255` | O(instrs * capacity). |
| `PermutationCache` | `perm_schedule` | `checkPermCache_sound` | `21` | `2` | `MAX_ALG_PERM_LEN=4096` | O(total_accesses * cache_capacity). |
| `PolyDAGApprox` | `poly_dag_approx` | `checkPolyDAGApprox_sound` | `4` | `0` | `MAX_ALG_POLY_DAG_NODES=256`, `MAX_ALG_POLY_DAG_OUTPUTS=16`, `MAX_ALG_POLY_DAG_TERMS=64`, `MAX_ALG_POLY_DAG_COEFF_ABS=10`, `MAX_ALG_POLY_DAG_DENOM=10` | O(intervals * nodes * degree^2) exact rational/integer interval arithmetic. |
| `QuantizedLinear` | `quant_linear` | `checkQuantLinearDAG_sound` | `8` | `2` | `MAX_ALG_QUANT_IO=128`, `MAX_ALG_QUANT_OPS=1024`, `MAX_ALG_QUANT_SHIFT=12` | O(ops * avg_nnz_per_node). |
| `TropicalCircuit` | `tropdag` | `checkMinPlusDAG_sound` | `16` | `0` | `MAX_ALG_TROPDAG_INPUTS=16`, `MAX_ALG_TROPDAG_OUTPUTS=16`, `MAX_ALG_TROPDAG_OPS=256`, `MAX_ALG_TROPDAG_CONST_ABS=10000` | O(ops * n_inputs). |

### Detailed Limitations & Proof Obligations

#### `ArithmeticCircuit` (`RaceToZero.Families.ArithmeticCircuit`)
- **Semantics:** Exact symbolic integer linear DAGs (add/sub, L1 bounded) and exact multivariate polynomial DAGs (add/sub/mul, bounded degree/coeff/ops) over Int.
- **Discovery space:** Arbitrary acyclic straight-line CSE/factoring DAGs over Z for dense, sparse, Toeplitz, recurrence, delta-rule, retention, and small polynomial maps.
- **Proof obligations:** Acyclic DAG indexing (operands strictly earlier than node index).; Per-node L1 norm / coefficient magnitude ceiling.; Exact symbolic row vector or multivariate polynomial equality on all outputs.; Exact op/mul/add cost accounting matching claimed cost.
- **Limitations:** Exact integer arithmetic only; no floating-point rounding or transcendental functions.; Direct `by decide` practical up to ~64 ops; larger DAGs (>64 ops) use chunked witness proofs (`checkLinearDAGWitness_sound`).; Single concrete finite matrix/polynomial instance per submission (Level A).

#### `BilinearTensor` (`RaceToZero.Families.BilinearTensor`)
- **Semantics:** Exact integer rank-R bilinear tensor decomposition: sum_{r=1..R} u[r,a] * v[r,b] * w[r,c] == denom * T[a,b,c] for denom >= 1.
- **Discovery space:** Arbitrary non-commutative bilinear algorithms over Q (cleared to Z via denom) for dense GEMM (incl. <3,3,3>, <4,4,4>), rectangular GEMM, multi-output/batched shared-operand GEMM, triangular/2:4/block-sparse GEMM, and joint fwd+bwd contractions.
- **Proof obligations:** Strictly increasing nonzero sparse indices in every factor vector u, v, w.; Bounded denom, rank, add_ops (anti-cost-shifting), and |coeff|.; Slice-by-slice exact tensor residual == 0 across all c in 0..n_c-1.
- **Limitations:** Pre-expanded sparse target tensor entry list; mask-parameterized sparse specs remain planned.; Dimensions bounded to n_a,n_b,n_c <= 64 and rank <= 128.; Does not verify floating-point stability, cache locality, or AlphaTensor mod-p decompositions unless lifted to Z.

#### `BitwiseCircuit` (`RaceToZero.Families.BitwiseCircuit`)
- **Semantics:** Exact bit-sliced Boolean DAG verification (and/or/xor/not/const) across all 2^N input vectors under total or nonlinear (AND/OR) gate cost.
- **Discovery space:** Boolean synthesis, S-boxes, prefix/comparator gadgets, bit-level packing/unpacking primitives up to N=8 inputs.
- **Proof obligations:** Acyclic Boolean DAG with allowed gate arities.; Exact truth-table match across all 2^N Boolean assignments for all M outputs.; Exact total or nonlinear gate count cost.
- **Limitations:** Exponential truth-table size 2^N restricts inputs to N <= 8.; No probabilistic unbiasedness proofs (e.g., stochastic rounding) or wide-width FP4/MXFP4/NVFP4 block-scaled arithmetic.

#### `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Semantics:** Exact lossless round-trip stream codec verification for fixed-width integer bit-packing, zigzag delta encoding, and run-length encoding.
- **Discovery space:** Lossless compressed stream representations (bitpack, delta, rle) for fixed frozen sequences.
- **Proof obligations:** Bit-width/word/run positivity and ceiling checks.; Exact lossless decode equality back to frozen target values.; Exact word/bit/run transfer cost.
- **Limitations:** Fixed codec modes only (no entropy/ANS/Huffman coding).; Currently 0 active open races use BitwiseCodec directly; wired in Lean and replay.py.

#### `CertifiedPolyApprox` (`RaceToZero.Families.CertifiedPolyApprox`)
- **Semantics:** Universal continuous-domain interval-arithmetic proof using Taylor-centered Lipschitz + rounding bounds for composed polynomial schedules F = p_T o ... o p_1 approximating a target on [a, b] within eps_num/eps_den.
- **Discovery space:** Non-stationary odd/general polynomial schedules (e.g., Muon and Newton-Schulz matrix orthogonalization) minimizing exact matmul count.
- **Proof obligations:** Complete covering of [domain_lo, domain_hi] by <= max_intervals sub-intervals.; Universal supremum error |F(s) - g(s)| <= eps_num / eps_den across every sub-interval.; Odd-only constraint (when enabled), degree/step/coeff caps, exact matmul cost.
- **Limitations:** Polynomial compositions only (no rational Pade/Zolotarev approximants or adaptive runtime branches).; Does not certify BF16/FP8 floating-point matrix-multiplication rounding error.

#### `CommunicationSchedule` (`RaceToZero.Families.CommunicationSchedule`)
- **Semantics:** Exact Bulk Synchronous Parallel (BSP) multi-rank collective schedule verification with directed link costs, send/reduce port limits, disjoint reduction bitmasks, and universal algebraic value conservation forall initVals.
- **Discovery space:** AllReduce, AllGather, ReduceScatter, joint RS+AG, HaloExchange, hierarchical island collectives, and personalized skewed All-to-All schedules on arbitrary directed topologies.
- **Proof obligations:** Edge existence, src != dst, chunk in range, per-rank send/recv port limits.; Exclusive send per (dst, chunk) and disjoint bitmasks on reduce.; Exact target mask match and alpha*rounds + sum edge_cost accounting.
- **Limitations:** Discrete synchronous BSP rounds only; excludes async compute-comm overlap, NCCL congestion, and floating-point non-associativity.; Rank bitmasks limit num_ranks <= 16 and chunks <= 32.

#### `ComparatorNetwork` (`RaceToZero.Families.ComparatorNetwork`)
- **Semantics:** Zero-one principle and compositional leaf/merge/partition_merge certified verification for sorting, median, merge, and top-k comparator networks (including stable tie-breaking).
- **Discovery space:** Fixed oblivious compare-exchange networks with direct 0-1 verification (small N) or compositional TopKCert trees (leaf <= 8, strided partition_merge).
- **Proof obligations:** Valid wire indices 0 <= i < j < width.; Exact 0-1 exhaustive or certified leaf+merge+partition_merge top-k/sort proof.; Exact comparator count matching claimed cost.
- **Limitations:** Unrestricted uncertified top-k networks beyond leaf=8 fail closed with `unsupported_proof_strategy` (VERIFIER_LIMITED for arbitrary non-compositional designs).; Oblivious comparator networks only; no data-dependent branching selection algorithms.

#### `DynamicMaskCover` (`RaceToZero.Families.DynamicMaskCover`)
- **Semantics:** Compact metadata-defined attention mask tile compiler verifying zero leakage, disjoint exact multiplicity-1 coverage via full and partial tiles, and build/metadata/predicate overhead cost.
- **Discovery space:** Arbitrary packed-document, causal/non-causal, sliding-window, and global-sink attention mask covers over allowed (h, w) tile shapes.
- **Proof obligations:** Allowed tile shapes and in-bounds coordinates.; Zero leakage against exact metadata predicate maskPred(q, k).; Exact disjoint multiplicity-1 coverage of all active cells.; Exact modeled tile-area + build + metadata + partial-overhead cost.
- **Limitations:** tile_plan_only: does not verify floating-point softmax or attention kernel lowering.; Dimensions bounded to num_q, num_k <= 64.

#### `ExactTilingSchedule` (`RaceToZero.Families.ExactTilingSchedule`)
- **Semantics:** Exact 2D mask tile-cover slot minimization (`tiles`: causal, full, lower_band, explicit) and grouped expert/head padded-row tile packing (`groups`).
- **Discovery space:** 2D rectangular covers of masked attention grids and per-group tile-height selection over allowed discrete multiples.
- **Proof obligations:** Tile bounds and exact multiplicity-1 coverage of required mask cells (`tiles`), or exact group order, allowed tile height, and padded >= actual (`groups`).; Exact summed tile area or padded row count.
- **Limitations:** tile_plan_only: excludes floating-point rounding, softmax numerical stability, backward numerical equivalence, and GPU latency.; No per-tile metadata/predicate cost penalty (use DynamicMaskCover when metadata charges matter).

#### `FusionRematDAG` (`RaceToZero.Families.FusionRematDAG`)
- **Semantics:** Weighted-SRAM DAG execution simulator with heterogeneous tensor sizes (size >= 1), per-node recomputation costs, strict dependency residency, and byte-weighted HBM load/store + rematerialization cost.
- **Discovery space:** Whole-operator and multi-layer fusion, selective activation checkpointing, MQA/GQA/MLA, SwiGLU/GeGLU, optimizer state updates, SSM/DeltaNet, gradient accumulation, and 1F1B pipeline activation schedules.
- **Proof obligations:** Acyclic spec with unique resident set and residentBytes <= capacity at every step.; All node dependencies resident on every compute; slow-mem residency on every load; no recompute if disallowed.; Every isOutput node stored to slow memory; exact weighted IO + recompute cost.
- **Limitations:** tile_plan_only scheduling abstraction: does not verify floating-point kernel arithmetic or hardware wall-clock latency.; Single linear instruction stream (no asynchronous DMA/compute overlap or multi-device bandwidth modeling).; Fixed capacity <= 256, max_instrs <= 512, num_nodes <= 256.

#### `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Semantics:** Primal-dual witness certificate checking for shortest paths, APSP, Bellman-Ford, max-flow/min-cut, bipartite matching, SCC, triangle count, MST, stable sort, and optimal edit distance.
- **Discovery space:** Algorithmic output certificates verified via dual potentials/cuts/covers/DP tables without trusting the producer algorithm.
- **Proof obligations:** Exact primal feasibility and dual optimality/complementarity certificate conditions.
- **Limitations:** Witness verification checks optimality of a single frozen graph/string instance (not general algorithm time complexity).; Currently 0 open races in open_races.json route through GraphDP directly; modules and replay paths are live.

#### `MemorySchedule` (`RaceToZero.Families.MemorySchedule`)
- **Semantics:** Unit-slot fast-memory pebbling / rematerialization DAG schedule verifying SRAM slot count capacity, dependency residency, output stores, and uniform load/store/recompute costs.
- **Discovery space:** FlashAttention-style tiled SDPA, Cut Cross-Entropy, single-block transformer fusion, KV prefix reuse, and pipeline activation pebbling with uniform tile sizes.
- **Proof obligations:** Unique resident set with |resident| <= capacity at every step.; Dependency residency on compute, slow-mem residency on load, mandatory output stores.; Exact uniform load/store/recompute cost equality.
- **Limitations:** Unit tensor size only (use FusionRematDAG for heterogeneous byte-weighted tensors and per-node recompute costs).; Scheduling abstraction only; no floating-point kernel or GPU timing guarantees.; Practical pure-core Lean replay envelope ~62 nodes / ~212 instructions under < 8s budget.

#### `PermutationCache` (`RaceToZero.Families.PermutationCache`)
- **Semantics:** Exact bijection permutation + fully-associative LRU cache miss replay + permutation-table & output-restoration overhead accounting.
- **Discovery space:** Row/request reordering for sparse matrices (SpMV) and offline paged KV-cache prefix/bucket request traces.
- **Proof obligations:** Strict bijection on 0..num_rows-1 and identity output restoration.; Exact LRU miss count plus displaced-row reordering overhead.
- **Limitations:** Offline trace knowledge only; online future-blind batching/eviction constraints are NOT yet enforced.; Fully-associative LRU only (no set-associative, Belady, or learned eviction policies).

#### `QuantizedLinear` (`RaceToZero.Families.QuantizedLinear`)
- **Semantics:** Exact sparse shift-add linear DAG verification (add/sub/neg/shl) over signed integer weight matrices with bounded circuit depth, shift amount, and intermediate L1 norm (overflow freedom).
- **Discovery space:** Ternary (BitNet), binary, INT2, INT4, INT5/INT8 CSD, sparse ternary, and outlier-column linear circuits with arbitrary shared-CSE subexpressions.
- **Proof obligations:** Acyclic shift-add DAG with 0 <= shift <= max_shift.; Per-node L1 norm <= max_l1_norm and circuit depth <= max_depth.; Exact sparse integer target row match on all n_out outputs.; Exact shift-add op count.
- **Limitations:** Does not verify bit-packing/unpacking layout instructions or floating-point dequantization scales.; Pure-core Lean replay stays under <8s roughly up to ~260 ops; dense 32x32+ matrices require structured sparsity or larger verifier budgets.

#### `TropicalCircuit` (`RaceToZero.Families.TropicalCircuit`)
- **Semantics:** Exact symbolic impulse-matrix verification for (min, +) and (max, +) tropical semiring DAGs including +inf/-inf identities and bounded additive constants.
- **Discovery space:** Viterbi/DP recurrences, selective scan abstractions, shortest-path relaxations, and speculative-decoding max-plus verification graphs.
- **Proof obligations:** Acyclic semiring DAG with bounded constants |c| <= 10,000.; Exact M x N impulse-matrix match over Z union {inf}.
- **Limitations:** Static oblivious tropical DAGs only (no runtime branching).; Inputs <= 16, outputs <= 16, ops <= 256.

### Reusable Lower-Bound Helper Module

- **`RaceToZero.Families.ArithmeticLowerBound`** (`live_lean_4_14_0_helper`): theorems `checkArithRankLowerBound_sound`, `checkLinearDistinctLowerBound_sound`, `checkBilinearFlatteningLB_sound`, `checkBilinearFlatteningLB_witness_sound`. Reusable Lean 4.14.0 lower-bound proof lemmas (not a competitive submission intake family; #@kind bound verifier remains disabled in production).

## 3. Planned Verifier Capabilities (`planned_not_yet_implemented`)

| ID | Capability | Status | Target `ML*` IDs | Gap Reason |
|---|---|---|---|---|
| `P-CAP-01` | Mask-parameterized sparse bilinear tensor verifier | `planned_not_yet_implemented` | `ML009`, `ML011`, `ML012` | Current BilinearTensor requires pre-expanded entry triples instead of compact support/block/2:4 masks coupled with metadata bit-cost accounting. |
| `P-CAP-02` | Chunked multi-tensor bilinear verifier (rank > 128, dims > 64) | `planned_not_yet_implemented` | `ML003`, `ML078` | Current BilinearTensor caps dims at 64 and rank at 128; larger multi-batch/multi-head tensors need sharded chunked Lean proofs. |
| `P-CAP-03` | Block-scaled FP4/MXFP4/NVFP4/FP8 bitwise arithmetic verifier | `planned_not_yet_implemented` | `ML036`, `ML037`, `ML038`, `ML039`, `ML040` | BitwiseCircuit caps inputs at N=8; IEEE-like sub-byte FP4/FP8 pack/unpack and E8M0/UE4M3 shared-scale arithmetic need dedicated Lean float-bit specs. |
| `P-CAP-04` | Certified floating-point rounding & accumulation error-bound verifier | `planned_not_yet_implemented` | `ML030`, `ML033`, `ML043`, `ML044`, `ML046` | Exact integer models cannot certify BF16/FP16/FP8/INT8 rounding error propagation, summation reordering bounds, or mixed-precision bit allocation. |
| `P-CAP-05` | Certified low-rank / KV-compression reconstruction bound verifier | `planned_not_yet_implemented` | `ML013`, `ML029` | Requires certified matrix-norm / SVD residual error inequalities over Q/R intervals rather than scalar polynomial sup-norms. |
| `P-CAP-06` | Rational / adaptive matrix orthogonalization & preconditioning verifier | `planned_not_yet_implemented` | `ML060`, `ML063`, `ML064`, `ML068` | CertifiedPolyApprox supports fixed odd/general polynomials only; rational Pade/Zolotarev, Shampoo inverse-root, and quantized optimizer bounds need new Lean theorems. |
| `P-CAP-07` | Stochastic rounding probability / unbiasedness certificate verifier | `planned_not_yet_implemented` | `ML045` | BitwiseCircuit checks single fixed random inputs only; proving exact E[SR(x)] = x requires a formal finite-measure expectation checker. |
| `P-CAP-08` | Online future-blind request batching & KV eviction trace verifier | `planned_not_yet_implemented` | `ML093`, `ML094` | PermutationCache models offline reordering of the full trace; genuine online scheduling needs causal no-lookahead enforcement. |
| `P-CAP-09` | Async multi-stream / multi-device compute+communication overlap verifier | `planned_not_yet_implemented` | `ML084`, `ML087`, `ML097`, `ML098` | CommunicationSchedule uses synchronous BSP rounds without concurrent compute DAG overlap; FusionRematDAG models single-device SRAM only. |
| `P-CAP-10` | Certified gradient-compression error-feedback verifier | `planned_not_yet_implemented` | `ML088` | Needs formal convergence/residual norm tracking across multi-step distributed gradient compression + error feedback. |
| `P-CAP-11` | Dynamic / sparse conditional execution & whole-model inference graph verifier | `planned_not_yet_implemented` | `ML089`, `ML091`, `ML092`, `ML099`, `ML100` | Requires heterogeneous dynamic sequence lengths, conditional routing branches, and full decode-loop state beyond static DAGs. |
| `P-CAP-12` | General lower-bound (#@kind bound) & Level-B/C parametric proof verifiers | `planned_not_yet_implemented` | `ML001`, `ML002`, `ML014`, `ML078`, `ML095` | Production `#@kind bound` verification remains disabled (`lower_bound_verifier_disabled`) pending reviewed race-specific lower-bound verifiers and parametric Level-B/C induction bridges. |
| `P-CAP-13` | End-to-end FP forward+backward kernel equivalence & hardware lowering | `planned_not_yet_implemented` | `ML016`, `ML017`, `ML018`, `ML047`, `ML055`, `ML056` | Upstream bean-lang Lean v4.36.0 workspace and formal BF16/softmax/autograd backward theorems are not yet bridged into CPU Lean 4.14.0. |

## 4. Remaining `ML001`–`ML100` Roadmap Families (`32` Families)

| ML ID | Status | Existing Verifier Sufficient? | Roadmap Verifier | Title |
|---|---|---|---|---|
| `ML013` | `research_draft` | `False` | `CertifiedPolyApprox` | Low-rank matrix factorization under certified error bounds |
| `ML029` | `research_draft` | `False` | `CertifiedPolyApprox` | KV-cache compression with certified reconstruction bounds |
| `ML030` | `research_draft` | `False` | `CertifiedPolyApprox` | Quantized attention score computation |
| `ML033` | `research_draft` | `False` | `CertifiedPolyApprox` | INT8 mixed-precision accumulation |
| `ML036` | `research_draft` | `False` | `CertifiedPolyApprox` | FP8 scaling and accumulation |
| `ML037` | `research_draft` | `False` | `CertifiedPolyApprox` | FP4 scaling and accumulation |
| `ML038` | `needs_new_verifier` | `False` | `BitwiseCircuit` | NVFP4 block-scaled arithmetic |
| `ML039` | `needs_new_verifier` | `False` | `BitwiseCircuit` | MXFP4 block-scaled arithmetic |
| `ML040` | `needs_new_verifier` | `False` | `BitwiseCircuit` | Exact low-precision operand packing into wider arithmetic units |
| `ML043` | `research_draft` | `False` | `CertifiedPolyApprox` | Certified approximate matrix products |
| `ML044` | `research_draft` | `False` | `CertifiedPolyApprox` | Optimal accumulation order under rounding-error bounds |
| `ML045` | `research_draft` | `True` | `BitwiseCircuit` | Stochastic rounding with formally established properties |
| `ML046` | `research_draft` | `False` | `CertifiedPolyApprox` | Mixed-precision allocation under certified error budgets |
| `ML060` | `research_draft` | `False` | `CertifiedPolyApprox` | Low-memory AdamW under specified approximation bounds |
| `ML063` | `needs_new_verifier` | `False` | `CertifiedPolyApprox` | Adaptive polynomial/rational matrix orthogonalization |
| `ML064` | `needs_new_verifier` | `False` | `CertifiedPolyApprox` | Shampoo matrix preconditioning |
| `ML068` | `research_draft` | `False` | `CertifiedPolyApprox` | Quantized optimizer-state updates |
| `ML070` | `research_draft` | `True` | `TropicalCircuit` | Selective state-space scan |
| `ML083` | `research_draft` | `False` | `MemorySchedule` | Grouped expert GEMM |
| `ML084` | `needs_new_verifier` | `False` | `CommunicationSchedule` | Joint MoE communication and compute scheduling |
| `ML087` | `needs_new_verifier` | `False` | `CommunicationSchedule` | Sequence and context parallelism |
| `ML088` | `research_draft` | `False` | `CommunicationSchedule` | Gradient compression with certified error-feedback properties |
| `ML089` | `needs_new_verifier` | `False` | `MemorySchedule` | Autoregressive transformer decode scheduling |
| `ML090` | `research_draft` | `True` | `TropicalCircuit` | Speculative decoding verification |
| `ML091` | `needs_new_verifier` | `False` | `MemorySchedule` | Multi-token decoding |
| `ML092` | `needs_new_verifier` | `False` | `MemorySchedule` | Batched decoding with heterogeneous sequence lengths |
| `ML095` | `research_draft` | `True` | `ComparatorNetwork` | Exact top-k and nucleus sampling primitives |
| `ML096` | `research_draft` | `True` | `MemorySchedule` | Vocabulary projection and logit processing |
| `ML097` | `needs_new_verifier` | `False` | `CommunicationSchedule` | Model loading and weight-transfer scheduling |
| `ML098` | `needs_new_verifier` | `False` | `CommunicationSchedule` | Joint model partitioning under constrained device memory |
| `ML099` | `research_draft` | `False` | `MemorySchedule` | Sparse and conditional neural network execution |
| `ML100` | `research_draft` | `False` | `MemorySchedule` | Whole-model inference graph optimization |
