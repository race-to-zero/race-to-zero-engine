# Grand Challenges: `ML118` & `ML119`

> **Status:** `research_package_staged` (does **NOT** modify `open_races.json`, `readiness_matrix.json`, `licence_provenance.json`, `headroom_report.json`, or any active race).
>
> **Core Principle:** Never assume joint bilinear savings exist! Both proving a strict rank reduction *and* proving an exact lower bound / impossibility result are first-class scientific outcomes—and heuristic search failure **never** establishes a lower bound.

Machine-readable companion: [grand_challenges_ml118_ml119.json](file:///data/RaceToZero/repos/race-to-zero-engine/challenges/grand_challenges_ml118_ml119.json).

---

## 1. `ML118`: Multi-Output Shared-Operand Q/K/V GEMM Bilinear Rank

**Problem:** Given shared activations `X ∈ ℤ^{m×k}` and three independent weight matrices `W_Q, W_K, W_V ∈ ℤ^{k×n}`, compute the triplet `(X W_Q, X W_K, X W_V)` with minimum exact non-commutative bilinear rank (number of rank-1 products).

### Exact Algebraic Structure

Concatenating weights horizontally into `W_stack = [W_Q | W_K | W_V] ∈ ℤ^{k×3n}` yields an **exact 3-tensor isomorphism** with single rectangular matrix multiplication **`⟨m, k, 3n⟩`**:

- Mode A (`X`): dimension `m·k`
- Mode B (`W_stack`): dimension `3·k·n`
- Mode C (`[Y_Q | Y_K | Y_V]`): dimension `3·m·n`
- Exact flattening lower bound (pairwise disjoint row supports verified computationally): `max(m·k, 3·k·n, 3·m·n)`.

### Concrete Computational Verification Table (`ℤ`, Non-Commutative Bilinear Rank)

| Shape `(m, k, n) × 3` | Isomorphic Tensor | Flattening LB `(A, B, C)` | Naive `3mkn` | Separate `3 × R(⟨m,k,n⟩)` | Best Verified / Known | Cross-Q/K/V Saving? | Evidence Status |
|---|---|---|---|---|---|---|---|
| `(1, 1, 1) × 3` | `⟨1, 1, 3⟩` | `(1, 3, 3)` → `3` | `3` | `3` | **`3`** | **No (0 — impossible)** | Exact flattening LB = naive |
| `(1, 2, 2) × 3` | `⟨1, 2, 6⟩` | `(2, 12, 6)` → `12` | `12` | `12` | **`12`** | **No (0 — impossible)** | Exact flattening LB = naive |
| `(2, 2, 1) × 3` | `⟨2, 2, 3⟩` | `(4, 6, 6)` → `6` | `12` | `12` | **`11`** | **Yes (`-1` vs sep/naive)** | Verified explicit rank-11 over `ℤ` (matches Hopcroft–Kerr `⌈7·3/2⌉ = 11`) |
| `(2, 2, 2) × 3` | `⟨2, 2, 6⟩` | `(4, 12, 12)` → `12` | `24` | `21` (`3×7`) | **`21`** | **No (`0` vs `3×Strassen`)** | Verified explicit rank-21 over `ℤ`; Hopcroft–Kerr (1971) exact bound `⌈7·6/2⌉ = 21` |
| `(2, 2, 3) × 3` | `⟨2, 2, 9⟩` | `(4, 18, 18)` → `18` | `36` | `33` (`3×11`) | **`32`** | **Yes (`-1` vs sep, `-4` vs naive)** | Verified explicit rank-32 (`4×Strassen + 1×⟨2,2,1⟩`) over `ℤ`; matches Hopcroft–Kerr `⌈7·9/2⌉ = 32` |
| `(2, 3, 2) × 3` | `⟨2, 3, 6⟩` | `(6, 18, 12)` → `18` | `36` | `33` (`3×11`) | `30` (`2×15`) | **Yes (`-3` vs sep, `-6` vs naive)** | Literature upper bound (Hopcroft–Kerr `2 × R(⟨3,2,3⟩)`); explicit witness **pending** Lean verification |
| `(3, 2, 2) × 3` | `⟨3, 2, 6⟩` | `(6, 12, 18)` → `18` | `36` | `33` (`3×11`) | Open (≤ `33`) | Open | Needs verification / search |
| `(3, 3, 3) × 3` | `⟨3, 3, 9⟩` | `(9, 27, 27)` → `27` | `81` | `69` (`3×23`) | Open (≤ `69`) | Open Grand Challenge | Target for `BilinearTensor.lean` |

### Key Analytical Results (No Overclaiming!)

1. **Exact impossibility regimes:**
   - All `(1, k, n) × 3 = ⟨1, k, 3n⟩`: mode-B flattening rank = `3kn` = naive `3mkn`. Zero bilinear savings exist over any field or ring.
   - All `(m, 1, n) × 3 = ⟨m, 1, 3n⟩`: mode-C flattening rank = `3mn` = naive `3mkn`. Zero bilinear savings exist.
   - `(2, 2, 2k') × 3 = ⟨2, 2, 6k'⟩`: by Hopcroft–Kerr (1971), exact non-commutative bilinear rank is `⌈7·(6k')/2⌉ = 21k' = 3 · R(⟨2, 2, 2k'⟩)`. **No extra cross-Q/K/V bilinear rank saving exists** beyond applying Strassen independently to Q, K, and V (even though stacking `[W_Q | W_K | W_V]` can still reduce memory traffic / kernel-launch overhead on GPUs).
2. **Exact cross-Q/K/V savings regimes:**
   - Odd-`n` blocks `(2, 2, 2k'+1) × 3` save **1** multiplication over `3 × R(⟨2, 2, 2k'+1⟩)` by pairing the three residual columns together (`3` naive-4 blocks = `12` → `1` Strassen-7 + `1` naive-4 = `11`). Verified explicitly over `ℤ` for `(2, 2, 1) × 3` (`12 → 11`) and `(2, 2, 3) × 3` (`33 → 32`).
   - Rectangular `(2, 3, 2) × 3 = ⟨2, 3, 6⟩`: Hopcroft–Kerr formula `⌈(3pn + max(n,p))/2⌉` applied to `2 × ⟨3, 2, 3⟩` predicts `2 × 15 = 30` vs `3 × 11 = 33` (explicit 15-mul witness flagged `literature_upper_bound`, awaiting exact Lean `BilinearTensor` check before any claim).
3. **Open Grand Challenge:** `(3, 3, 3) × 3 = ⟨3, 3, 9⟩` (separate `3 × 23 = 69`, flattening LB = `27`). Note that `BilinearTensor.lean` handles rank up to ~`50` directly in kernel `decide`; rank `~69` requires modular/sparse Lean verifier scaling before competitive activation.

### Input, Memory, and Dependency Assumptions

- **Simultaneous availability:** `X, W_Q, W_K, W_V` are all available simultaneously (valid during both prefill and decode projections).
- **Backward compatibility:** A Q/K/V forward rank-`R` decomposition does **not** count as training performance unless backward gradients `(dX, dW_Q, dW_K, dW_V)` are explicitly accounted for.
- **Arithmetic model:** Exact integer (`ℤ`) or exact rational (`ℚ` with bounded positive denominator `D ≥ 1`), non-commutative bilinear rank. Real-arithmetic rank does **not** imply floating-point numerical stability or FP16/BF16 equivalence.
- **Memory traffic vs rank:** Recombination additions, intermediate tensor storage, and register pressure are tracked separately from multiplication rank (never collapsed into one metric).

---

## 2. `ML119`: Joint Forward + Backward Linear Triplet `(Y = XW, dX = dYWᵀ, dW = XᵀdY)`

**Problem:** Compute the full training linear triplet:
- `Y  = X W`     (shape `m × n`, bilinear in `X, W`)
- `dX = dY Wᵀ`   (shape `m × k`, bilinear in `dY, W`)
- `dW = Xᵀ dY`   (shape `k × n`, bilinear in `X, dY`)

### Critical Mathematical Distinction: Four Non-Equivalent Regimes

`ML119` **must never conflate** these four distinct contracts:

| Regime | Inputs Available at `t=0` | Allowed Products | Relation to `R_sep = 3 × R(⟨m,k,n⟩)` | Verifier Representation |
|---|---|---|---|---|
| **R1. Simultaneous quadratic/commutative** | `X, W, dY` together | `(αX + βW + γdY)·(α'X + β'W + γ'dY)` (must cancel spurious `X², W², dY², ...`) | `R_R1 ≤ R_R2 ≤ R_sep` | Needs quadratic-form cancellation verifier (NOT `BilinearTensor`) |
| **R2. Simultaneous 3-tensor relaxation** | `A = (X, dY_L)`, `B = (W, dY_R)` treated as *independent* variables | `w[r] · (u[r]·A)(v[r]·B)` with zero `(dY_L, dY_R)` block | Any valid R2 rank-`R` decomposition soundly specializes to R1 by setting `dY_L = dY_R = dY`; reverse can fail | Directly encodable in `BilinearTensor.lean` |
| **R3. Causal forward-then-backward training** | `t=0`: `(X, W)` → `Y`; `t=1`: `dY` arrives → `(dX, dW)` | `dY` **cannot** enter any product used for `Y`; saved forward intermediates allowed | `R_R3 = R(⟨m,k,n⟩) + R_bwd(dX, dW | saved)` | Staged two-phase verifier required |
| **R4. Memory-/recomputation-constrained training** | Same causal order as R3 | Saving `X, W`, or forward intermediates incurs activation SRAM/HBM cost; recompute incurs ops | Multi-axis Pareto frontier `(muls, adds, peak_bytes, io_bytes)` | Requires `FusionRematDAG` + `BilinearTensor` coupling |

### Key Structural Discovery: Backward Pair Is *Transposed-Shared*, Not `⟨m, n, 2k⟩`

In the causal backward pass, `(dX, dW)` both consume `dY`:
- `dX_{i,j} = Σ_l dY_{i,l} W_{j,l}` contracts along **rows** of `dY`.
- `dW_{j,l} = Σ_i X_{i,j} dY_{i,l}` contracts along **columns** of `dY`.

Verified computationally for `(2,2,2)`, `(2,3,2)`, and `(2,2,3)`: the `dY`-variable support partitions differ (`[[0,1],[2,3]]` vs `[[0,2],[1,3]]` for `2×2`). Therefore, `(dX, dW)` is a **transposed-shared** 2-output tensor `⟨m, n, k⟩ ⊔_T ⟨n, m, k⟩`, **not** trivially isomorphic to stacked matmul `⟨m, n, 2k⟩` (except for `m = n = 1`).

### Concrete Computational Verification Table (`R2` 3-Tensor Encoding `A=(X, dY_L), B=(W, dY_R)`)

| Shape `(m, k, n)` | Encoded Dims `(nA, nB, nC)` | Flattening LB `max(nA,nB,nC)` | Naive `3mkn` | Separate `3 × R(⟨m,k,n⟩)` | Status / Lower Bound |
|---|---|---|---|---|---|
| `(1, 1, 1)` | `(2, 2, 3)` | **`3`** | `3` | `3` | **EXACT `3` — ZERO savings** in BOTH R2 bilinear AND R1 commutative quadratic (`xw, dy·w, x·dy` are linearly independent in `Sym²(ℚ³)`) |
| `(1, 2, 2)` | `(4, 6, 8)` | `8` | `12` | `12` | Open gap `[8, 12]` in R1/R2; causal R3 has `R(⟨1,2,2⟩)=4` + backward pair |
| `(2, 1, 2)` | `(6, 6, 8)` | `8` | `12` | `12` | Open gap `[8, 12]` in R1/R2 |
| `(2, 2, 1)` | `(6, 4, 8)` | `8` | `12` | `12` | Open gap `[8, 12]` in R1/R2 |
| `(2, 2, 2)` | `(8, 8, 12)` | `12` | `24` | `21` (`3×7`) | Open gap `[12, 21]` in R1/R2; **no joint saving assumed** |
| `(2, 2, 3)` | `(10, 12, 16)` | `16` | `36` | `33` (`3×11`) | Open gap `[16, 33]` in R1/R2 |
| `(3, 3, 3)` | `(18, 18, 27)` | `27` | `81` | `69` (`3×23`) | Grand Challenge; requires sparse/modular Lean scaling beyond rank ~50 |

### Relation to Baur–Strassen (1983)

The scalar loss `f(X, W, dY) = Tr(dYᵀ X W)` has exact partial derivatives `∂f/∂dY = Y`, `∂f/∂X = dX`, `∂f/∂W = dW`. Baur–Strassen guarantees that **all** partial derivatives can be computed simultaneously within a small constant factor (~`5×` total arithmetic ops) of computing `f` itself—which explains asymptotic equivalence (`O(n^ω)`), but does **not** automatically imply a strict constant-factor multiplication reduction below `3 × R(⟨m, k, n⟩)`.

---

## 3. Separate Lower-Bound & Impossibility Recognition Track (`#@kind bound`)

To reward genuine mathematical closure without inflating discovery scores or allowing heuristic search failures to masquerade as proofs, we propose a **strictly separate recognition track** (founder-approval gated; unpaid; zero monetary value):

| Track | Artifact Kind | Accepted Proof Basis | Points (Proposed Policy) | Scope Label Required |
|---|---|---|---|---|
| **Record Discovery** | `#@kind alg` | Strictly lower verified cost on open instance | `100` (existing pilot rule) | `exact_single_instance` |
| **LB-Tier 1: Flattening / Minor Cert** | `#@kind bound` | Pure-core Lean `4.14.0` certificate (`BilinearLowerBound.lean` invertible minor) tightening proven LB above prior LB | `25` (distinct LB-credit ledger) | `full_contract` |
| **LB-Tier 2: Exact Closure / Impossibility** | `#@kind bound` | Pure-core Lean `4.14.0` proof closing `LB == UB` over full admissible space (e.g., substitution / Adler–Strassen / Hopcroft–Kerr) | `100` (distinct LB-credit ledger; moves case to `PROVEN_OPTIMAL`) | `full_contract` |
| **LB-Tier 3: Restricted-Grammar Bound** | `#@kind bound` | Formal proof valid only inside a restricted representation (e.g., non-commutative 3-tensor without `dY_L = dY_R` cancellation) | `10` (clearly tagged; NEVER closes global race) | `restricted_grammar` (`VERIFIER_LIMITED`) |
| **Heuristic / Search Failure** | — | Timeout, beam/SA stall, or SAT/ILP resource limit | **`0`** (**rejected** as a bound!) | N/A |

### Mandatory Integrity Rules

1. **Zero axiom escapes:** every `#@kind bound` certificate must pass `check_axioms.py` with axioms strictly inside `{propext, Classical.choice, Quot.sound}` (no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).
2. **Non-inflation of open races:** lower-bound recognition entries never count toward `open_races.json` active race counts and never double-count with algorithmic record submissions.
3. **Explicit scope honesty:** a bound proved in `R2` (3-tensor with independent `dY_L, dY_R`) must be labelled `restricted_grammar` relative to `R1` (general quadratic/commutative circuits), and a bound proved in `R1` must never be cited as closing causal training `R3` without explicitly accounting for temporal dependencies.
4. **Foundational prior-art attribution:** known literature theorems (Hopcroft–Kerr 1971, Winograd 1971, Brockett–Dobkin 1978, Adler–Strassen 1981, Baur–Strassen 1983) are recorded as `0`-pt shipped baseline references, never misattributed as community discoveries.

---

## 4. Recommended Next Safe Steps

1. Construct and Lean-verify the explicit `15`-multiplication `⟨3, 2, 3⟩` witness before upgrading `ML118 (2, 3, 2) × 3` from `literature_upper_bound` (`30`) to `lean_verified`.
2. Add formal substitution-method / slice-rank certificate support to `BilinearLowerBound.lean` (flattening alone leaves huge gaps: `12` vs `21` on `⟨2,2,6⟩`, `27` vs `69` on `⟨3,3,9⟩`).
3. Extend `BilinearTensor.lean` with sparse/modular verification scaling for ranks `60–100` before activating `(3, 3, 3)` Grand Challenge cases.
4. Keep `R1`, `R2`, `R3`, and `R4` as separate versioned race specs for `ML119` so forward-only or non-causal shortcuts can never score against causal training workloads.
