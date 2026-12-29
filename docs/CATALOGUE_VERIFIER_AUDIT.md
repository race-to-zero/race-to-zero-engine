# Catalogue Verifier Audit: Frozen Math vs Verifier Limits

> The limitations of our verifier must never be mistaken for the limits of computation. When a search space is exhausted, investigate whether we have solved the problem or merely exhausted our representation of it.

> **Speed up every computer on the planet.** · **Don't trust us. Verify every discovery yourself.**

This document separates two things that are easy to confuse:

1. **Deliberate frozen mathematical constraints** — rules that *define* a versioned challenge (`race_id` + `spec_version`). Changing them creates a different problem and requires a new `spec_version`.
2. **Accidental verifier or certificate restrictions** — limits in our parser, certificate constructors, Lean proof strategy, or IR that block valid solutions even though they satisfy the mathematical specification.

Whenever search stalls inside a restricted certificate family, the race is **not** solved — it is **`verifier_limited`** (or **`potentially_verifier_limited`**) until either the verifier covers the full admissible space or a full-space lower bound meets the best valid solution. See [`docs/OPTIMALITY_AND_CLOSURE.md`](OPTIMALITY_AND_CLOSURE.md) and [`docs/SBEAN_CATALOGUE_AUDIT.md`](SBEAN_CATALOGUE_AUDIT.md).

---

## 1. Honest `search_space_status` taxonomy

Keep search-space status orthogonal to `lifecycle_state` (`draft`, `open`, `optimal`, `closed`, `quarantined`) and never auto-close a verifier-limited case as globally optimal:

| Status | Meaning | Public guidance |
|---|---|---|
| **`open`** | Valid improvements can still be discovered and verified against the full admissible space. | Keep searching; improve upper or lower bounds. |
| **`potentially_verifier_limited`** | Search has slowed or stopped inside a restricted certificate/IR subset; global exhaustion is not proved. | Investigate whether the bottleneck is mathematical or representational. |
| **`verifier_limited`** | Verified evidence shows the best achievable plan inside our current verifier/certificate grammar has hit its ceiling, while valid solutions outside that grammar remain unverifiable. | **Do not declare optimal.** Build a stronger verifier or proof strategy. |
| **`globally_optimal`** | Formally verified upper and lower bounds meet (`upper == lower`) over the **entire** admissible space of the frozen contract. | Eligible for `optimal` / `closed` archive status. |
| **`closed`** | Permanently archived after full-space optimality (subject to reopening if a soundness bug is found). | Continue in a successor challenge. |

---

## 2. Deep audit of priority families (`O02`, `N03`, `M03`, `A01`)

### 2.1 `O02 v1` — Top-`k` comparator network *(OPEN — active verifier expansion)*

- **Exact frozen math** ([`checkers/lean/RaceToZero/O02TopK.lean`](../checkers/lean/RaceToZero/O02TopK.lean), refs `pb`/`cc`, non-`gm`):
  - Minimise compare-exchanges over comparator networks on wires `0 <= i < j < N` placing the larger `(key, -orig_idx)` pair on wire `i` (deterministic duplicate-key tie-breaking by ascending original input index via `TaggedItem`).
  - Frozen cases and baselines vs shipped zero-point reference floors:

| Case | `(N, k)` | Frozen baseline (`extractMax`) | Shipped reference floor (`splitMerge`) | All Boolean inputs ($2^N$) | Hamming-weight `<= k` inputs | Direct Lean 4.14.0 enumeration feasibility |
|---|---:|---:|---:|---:|---:|---|
| **`O02-1`** | `(16, 3)` | `42` | `35` (`-16.7%`) | `65,536` | **`697`** | **Feasible** (`697` monotone 0–1 vectors; cert-free verification targeted in active wave) |
| **`O02-2`** | `(32, 5)` | `145` | `102` (`-29.7%`) | `4,294,967,296` | **`242,825`** | **Marginal / slow** (requires benchmarking; strong candidate for SAT/LRAT or BDD) |
| **`O02-3`** | `(64, 8)` | `476` | `292` (`-38.7%`) | `18,446,744,073,709,551,616` | **`5,130,659,561`** | **Infeasible** (~5.13 billion vectors; requires SAT/LRAT, BDD/symbolic, or richer certificates) |

- **Deliberate frozen constraint:** solutions must be *oblivious comparator networks* (compare-exchange wires `(i, j)` with `0 <= i < j < N`, fixed independent of data). Adaptive branching / radix / heap selection is a separate future family, not `O02 v1`.
- **Accidental verifier / certificate restriction (critical finding):**
  - On disk today, [`checkers/lean/RaceToZero/Families/ComparatorNetwork.lean`](../checkers/lean/RaceToZero/Families/ComparatorNetwork.lean) (`inductive TopKCert`) accepts only **4 compositional constructors**:
    1. `leaf (width, k, wires)` — hard-capped at **`w <= 8`** (`(k <= w) && (w <= 8)`).
    2. `extractMax (width, k)` — sequential bubble-select baseline.
    3. `splitMerge (left, right, k, mergeWires)` — contiguous split-and-merge blocks.
    4. `partitionMerge (leftWires, rightWires, left, right, k, mergeWires)` — arbitrary wire partition into two recursive sub-certificates plus merge wires.
  - Because `O02TopK.lean` requires a `TopKCert` flattening to the submitted wire list, **arbitrary valid comparator networks that do not decompose into `leaf(<=8)` + `splitMerge`/`partitionMerge` are currently rejected with `unsupported_proof_strategy`**, even when they are mathematically correct and strictly smaller than `35`, `102`, or `292`!
  - Furthermore, `35` (`O02-1`), `102` (`O02-2`), and `292` (`O02-3`) are pruned `splitMerge` candidates (`leaf4` = 5, `merge33to3` = 5, `merge44to5` = 8, `merge55to5` = 10, `merge44to8` = 9, `merge88to8` = 20). **Exhausting `TopKCert` would NOT prove global comparator-network optimality** unless an independent proof rules out all non-decomposable networks too.
- **Active engineering response (not yet claimed complete until measured and reviewed):**
  - Decouple computational representation (`network topk_net(...)`) from proof strategy (`cert` optional when a full-space verifier applies, binding the same `canonical_network_sha256`).
  - Prove the universal Hamming-weight `<= k` Top-`k` 0–1 principle in Lean 4.14.0 (`checkTopKHammingLeK_sound`) to unlock **unrestricted** arbitrary comparator networks on `O02-1` (and benchmark `O02-2`).
  - Independently compute exact restricted `TopKCert` minima (`O02RestrictedBound.lean` / DP + BFS) and run unrestricted search for `< 35`, `< 102`, and `< 292` — **never** mistaking a restricted minimum for a global optimum.

### 2.2 `N03 v2` — Sparse matrix times vector *(OPEN — deliberately scoped contract)*

- **Exact frozen math** ([`checkers/lean/RaceToZero/N03Competitive.lean`](../checkers/lean/RaceToZero/N03Competitive.lean), refs `ra`/`sc`, non-`gm`):
  - Reorder fixed sparse block rows (`N03-1`: 16 rows / `64×64`, `C=5`, base `72`, ref `28`; `N03-2`: 32 rows / `256×256`, `C=6`, base `155`, ref `62`; `N03-3`: 64 rows / `1024×1024`, `C=7`, base `297`, ref `118`) and restore original row order (`restore identity`).
  - Cost metric: `lruMisses(cap, rows, plan) + reorderingCost` (`0` for identity; otherwise `permTableBlocks + ceil(displacedRows / restoreRowsPerBlock)`).
- **Deliberate frozen constraint (NOT a verifier bug):** restricting `N03 v2` to **row permutations on fixed CSR-block rows with exact order restoration** is the intended competition contract. Every legal bijection `Fin R` is expressible directly in `#@kind alg` (`perm` / `schedule` / `restore identity`) and verified cleanly in Lean 4.14.0 — **so `N03 v2` is NOT `verifier_limited` inside its frozen contract.**
- **Separate broader strategies for a future `N03 v3`:**
  - 2D row + column permutations (including `x`-vector permutation reuse without per-row restore assumptions).
  - Format conversion (CSR → BCOO / SELL-C-σ / ELLPACK / variable block sizes).
  - Sparse tiling, register blocking, cache-bypass streaming, and matrix-specific SIMD/GPU kernels.
  - Keep those out of `N03 v2` so incomparable cost models never mix; introduce them cleanly as `N03 v3` or separate families with matched baselines and memory/prep accounting.

### 2.3 `M03 v1` — Fixed ternary GEMV *(DRAFT — `gm` licence hold)*

- **Exact frozen intent** ([`challenges/M03/v1/README.md`](../challenges/M03/v1/README.md)): exact signed integer add/sub sharing over a fixed ternary matrix (`demo-ternary`: `16×32`, `80 → 48` ops; competitive `M03-1..3` sizes and signed overflow limits not yet frozen).
- **Deliberate constraints:** exact integer coefficient matrix equivalence with no overflow on the declared input range; binary additions and subtractions only.
- **Verifier / operational limits:**
  - **Hard licence hold:** `M03` cites `gm` (`gpu-mode/reference-kernels`, June 9 Researcher Reciprocity License, `"excluded_pending_legal_review"` — see [`docs/LICENCE_PROVENANCE.md`](LICENCE_PROVENANCE.md)). Must **not** be activated until qualified human legal clearance completes.
  - **Representation & toolchain limits:** `#@kind bean` enforces bounded AST (`30/35` `bean_ast` nodes) and host Lean is `4.14.0` while upstream Bean `strict_v1` targets `v4.36.0` (wheel omits `lean/` workspace).
  - **Optimality caution:** greedy/tree partial-sum heuristics or restricted CSE passes never establish a global minimum addition-chain/matrix-factorisation count (general ternary linear-circuit minimisation is hard; `lower_bound` remains unknown).

### 2.4 `A01 v1` — Causal SDPA training *(DRAFT — `tile_plan_only`)*

- **Exact frozen intent** ([`challenges/A01/v1/README.md`](../challenges/A01/v1/README.md), refs `cu`/`fi`, non-`gm`): contiguous BHSD, `B=2, H=8, N ∈ {512, 1024, 2048}, D ∈ {64, 128}`, dropout `0`, BF16, forward `O` + backward `dQ, dK, dV` with causal diagonal included.
- **Deliberate constraints:** no dropout, exact causal masking, matched forward + backward training obligation (forward-only `demo-causal` `147,456 → 143,360` slots never scores the training race).
- **Major verifier restrictions today (`TILE_PLAN_ONLY_DRAFT`):**
  - `checkers/lean/RaceToZero/A01Training.lean` is strictly **`tile_plan_only`**: it verifies causal coverage, multiplicity, reduction order, SRAM/launch caps, and scalar MAC count **only**.
  - **Unproved today:** BF16/FP32 rounding & error bounds, softmax (`exp`/`max`/`sum`/`div`) and numerical stability, `1/sqrt(D)` scaling, `dS` elementwise backward, full mathematical `dQ/dK/dV` equivalence, HBM traffic, and CUDA/PTX lowering.
  - **Optimality caution:** any tile-plan minimum under `A01Training` covers only allowed dense tile schedules — never arbitrary low-rank, algebraic, flash/online-softmax rescaling, or floating-point algorithms.

---

## 3. Full 144-family catalogue summary

Recomputed from [`docs/SBEAN_CATALOGUE_AUDIT.md`](SBEAN_CATALOGUE_AUDIT.md) and `challenges/registry/problems.json` (**144 families**, **433 cases**: `301` ML + `132` General; **`36`** `requires_backward`; **`2`** timing-only; **`8`** `gm`-held `L05`, `L06`, `M01`–`M06`):

| Audit status bucket | Families | Representative IDs | Dominant bottleneck: frozen math vs verifier/IR limit | Honest `search_space_status` posture |
|---|---:|---|---|---|
| `FORMALISED_OPEN_V2` | `1` | `N03` | Deliberate row-permutation CSR-block contract; all bijections expressible in `#@kind alg`. | **`open`** (v2 contract); broader SpMV reserved for future `N03 v3`. |
| `FORMALISED_OPEN_V1` | `1` | `O02` | **Verifier/cert limit:** `TopKCert` restricts proofs to `leaf<=8` / `splitMerge` / `partitionMerge`. | Active `#422` transition: `O02-1` → **`open`** once cert-free Lean check lands; `O02-2`/`O02-3` stay **`potentially_verifier_limited`** / **`verifier_limited`** until unrestricted verification lands. |
| `FORMALISED_DRAFT_V1` | `1` | `M03` | `gm` licence hold + unfrozen competitive cases + Bean `v4.36.0` gap. | `draft` (not open; do not activate). |
| `TILE_PLAN_ONLY_DRAFT` | `4` | `A01`, `A02`, `K03`, `M04` | **Verifier limit:** discrete tile/group schedules only; no FP rounding, softmax, or full backward proofs. | `draft` (`verifier_limited` if judged against full kernel math). |
| `EXECUTABLE_P1` | `5` | `G02`, `N01`, `N02`, `O01`, `O03` | Draft CPU-verifiable families awaiting frozen specs, baseline, and reviewed Lean/IR promotion. | `draft` (strong near-term non-`gm` candidates). |
| `EXPRESSIBLE_NEEDS_CHECKER` | `3` | `O04`, `O05`, `O06` | **Verifier limit:** expressible compression/coding tasks lacking formal Lean checkers. | `draft`. |
| `NEEDS_GRAPH_PRIMITIVES` | `7` | `G01`, `G03`–`G08` | **IR + verifier limit:** needs typed CSR graph slices, relaxation schedules, primal-dual witnesses. | `draft`. |
| `PARTIAL_NEEDS_PRIMITIVES` | `36` | `H01`–`H08`, `I01`–`I06`, `K01`–`K08` (excl. `K03`), `L01`–`L06`, `N04`–`N06`, `S01`–`S06` | **IR + verifier limit:** bit-level, layout, sequence, numerical, and imaging primitives absent from current `#@kind alg`. | `draft` (`L05`, `L06` also `gm`-held). |
| `NEEDS_QUANT_FP_PRIMITIVES` | `8` | `Q01`–`Q08` | **Verifier limit:** quantised/low-precision rounding & error-bound semantics unformalised. | `draft`. |
| `NEEDS_FP_AND_BWD_PROOFS` | `28` | `A03`, `B02`–`B04`, `B06`, `C01`/`C05`/`C08`, `D01`–`D08` (incl. `D05`), `E02`/`E04`/`E07`, `F01`–`F05`, `M02`, `M05`, `R02`/`R06`, `V02`/`V03` | **Verifier limit:** floating-point forward + backward gradient (`bwd_dag`) proofs unformalised (`M02`, `M05` also `gm`-held). | `draft`. |
| `NEEDS_FP_OR_SPARSE_PROOFS` | `40` | `A04`–`A06`, `B01`/`B05`/`B07`/`B08`, `C02`–`C07`, `D03`/`D06`, `E01`/`E03`/`E05`/`E06`, `F06`, `M06`, `R01`–`R08` (excl. `R02`/`R06`), `T01`–`T08`, `V01`/`V04`–`V08` | **Verifier limit:** floating-point or sparse equivalence proofs unformalised (`M06` also `gm`-held). | `draft`. |
| `NEEDS_DISTRIBUTED_IR` | `8` | `P01`–`P08` | **IR + verifier + licence limit:** multi-rank collective topology, communication overlap, and NCCL reference review unformalised. | `draft`. |
| `TIMING_ONLY_CLOSED` | `2` | `E08`, `M01` | Deliberate `proposed_work_unit: null` (timing-only; GPU benchmarking currently `disabled_by_policy`; `M01` also `gm`-held). | `draft` / `disabled_by_policy`. |
| **Total** | **`144`** | **`433` cases** | **Zero** families currently have proved global optimality. | **Source of truth: [`challenges/open_races.json`](../challenges/open_races.json) & `challenges/readiness_matrix.json` (Wave 1 audit: `22` open = `21` primary + `1` classical `CL13`, `66` cases; `44` demoted to `draft`).** |

---

## 4. Prioritised remediation roadmap

| Priority | Scope | Concrete engineering action | Why it matters |
|---|---|---|---|
| **P0** | **`O02-1` + governance gates** | Decouple `network` IR from optional `cert`; verify arbitrary `O02-1` networks via Lean 4.14.0 `checkTopKHammingLeK_sound` (`697` inputs); enforce `search_space_status` and CI saturation gate (`tools/saturation_audit.py` planned in `#422`) so exhausted restricted verifiers never advertise as solved. | Eliminates false exhaustion on an active public race immediately. |
| **P1** | **`O02-2` & `O02-3` unrestricted verification** | Add **SAT/UNSAT equivalence checking with independently verified DRAT/LRAT proof certificates** (e.g., checked inside Lean-verified LRAT checker or tiny audited checker), **BDD / symbolic Boolean threshold equivalence** (avoiding `242,825` / `5.13B` explicit enumerations), and compositional symmetry-breaking + LP/combinatorial lower-bound verifiers. | Closes the verifier gap on `O02-2` (`242,825` inputs) and `O02-3` (`5.13B` inputs) where direct kernel enumeration cannot scale. |
| **P2** | **Non-`gm` CPU-verifiable general families** | Promote `EXECUTABLE_P1` (`G02`, `N01`, `N02`, `O01`, `O03`), classical pilots (`CL-13`, `CL-01`, `CL-19`), and `EXPRESSIBLE_NEEDS_CHECKER` (`O04`–`O06`), plus typed graph/DP/prefix-code/bit-layout `#@kind alg` primitives (`G01`–`G08`, `S01`–`S06`, `L01`–`L04`). | Expands open, licence-clean, GPU-free races where both upper- and lower-bound verification are mathematically clean. |
| **P3** | **ML FP/backward/quant/distributed stack** | Build verified BF16/FP16/FP32 interval & rounding error-bound proofs, softmax/transcendental specs, backward `dQ/dK/dV` & `dX/dW` proofs, quantisation IR (`Q01`–`Q08`), distributed collective IR (`P01`–`P08`), and resolve pinned Lean `v4.36.0` / Bean `0.5.3` integration. | Unlocks the remaining `~80` ML families honestly without passing off `tile_plan_only` checks as full kernel proofs. |
| **P4** | **Successor contracts & legal clearance** | Design `N03 v3` (2D reordering, format conversion, tiling) as a separate versioned race; define non-comparator Top-`k` selection families outside `O02`; complete qualified human legal review on `gm` (`L05`, `L06`, `M01`–`M06`) before activating any of those 8 families. | Lets science progress past frozen scopes and licence holds cleanly with zero silent rule changes. |

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.

*(See [`docs/OPTIMALITY_AND_CLOSURE.md`](OPTIMALITY_AND_CLOSURE.md), [`docs/SBEAN_CATALOGUE_AUDIT.md`](SBEAN_CATALOGUE_AUDIT.md), [`docs/SBEAN_EXPRESSIVENESS_AUDIT.md`](SBEAN_EXPRESSIVENESS_AUDIT.md), [`docs/LICENCE_PROVENANCE.md`](LICENCE_PROVENANCE.md), and [`docs/ADR.md`](ADR.md).)*
