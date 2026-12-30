# Staged v2 Successor Challenge Proposals (`PolyDAGApprox`, `CausalJointBilinear`, and Design-Stage Queue)

> **Status:** `staged_proposal` (`active: false`, `auto_activate: false`).
> Machine-readable companion: [`challenges/successors/proposals.json`](../challenges/successors/proposals.json) generated deterministically by [`tools/generate_successors.py`](../tools/generate_successors.py).
>
> **Immutability guarantee:** No frozen v1 challenge (`challenges/ML061/v1/*`, `challenges/ML062/v1/*`, `challenges/ML014/v1/*`, `challenges/open_races.json`, `challenges/registry/problems.json`, or `challenges/wave_c/manifest.json`) is modified, archived, or deactivated. All v1 scores and records stay strictly separate from v2 proposals.

---

## 1. Summary Table

| Proposal ID | Race / Version | Checker Family (`alg_block`) | Readiness Status | Contract Classification | Core Upgrade vs v1 |
|---|---|---|---|---|---|
| `ML061-v2-polydag` | `ML061 v2` (`spec_version=2`) | `PolyDAGApprox` (`poly_dag_approx`) | `ready_for_lean_formalization` | `mathematical_subproblem` | Arbitrary 3-sort odd-polynomial DAGs, rectangular `G^T G` vs `G G^T` costs, peak live memory, `[10^-3, 1]` & bimodal spectra, stability bounds |
| `ML062-v2-polydag` | `ML062 v2` (`spec_version=2`) | `PolyDAGApprox` (`poly_dag_approx`) | `ready_for_lean_formalization` | `mathematical_subproblem` | Extreme conditioning `[10^-3, 1]` / `[10^-4, 1]` / bimodal, Pareto frontier, research-stage BF16 operator-norm perturbation sub-track |
| `ML014-v2-causal-bilinear` | `ML014 v2` (`spec_version=2`) | `CausalJointBilinear` (`causal_bilin_tensor`) | `ready_for_lean_formalization` | `mathematical_subproblem` | Strict two-phase causal partition (`phase1UsesNoDY`, `forwardUsesOnlyPhase1`), matching `(2,2,2)`, `(2,3,2)`, `(2,3,3)` shapes + `(3,2,4)` + storage-weighted variant |
| `ML042-v2-hadamard-conference` | `ML042 v2` (`spec_version=2`) | `ArithmeticCircuit` (`dag`) | `design_stage` | `mathematical_subproblem` | Hadamard orders `24, 28, 36` + Paley conference matrices `C_14, C_18, C_26` via chunked witnesses |
| `ML005-v2-heldout-ternary` | `ML005 v2` (`spec_version=2`) | `QuantizedLinear` (`quant_linear`) | `design_stage` | `mathematical_subproblem` | Held-out structured ternary families (block-circulant, Kronecker, low-rank+sparse) |
| `ML034-v2-heldout-int4` | `ML034 v2` (`spec_version=2`) | `QuantizedLinear` (`quant_linear`) | `design_stage` | `mathematical_subproblem` | Held-out signed INT4 matrices (outlier-column, block-correlated) up to `32x32` |
| `A01-v2-live-range-attn` | `A01 v2` (`spec_version=2`) | `FusionRematDAG` (`fusion_remat_dag`) | `design_stage` | `scheduling_abstraction` | Upgrades unit-slot `MemorySchedule` to heterogeneous byte-weighted live-range causal SDPA fwd+bwd |
| `O02-v2-general-topk-cert` | `O02 v2` (`spec_version=2`) | `ComparatorNetworkExt` (`network`) | `design_stage` | `mathematical_subproblem` | Lifts `O02-2` (`VERIFIER_LIMITED`) & `O02-3` (`POTENTIALLY_VERIFIER_LIMITED`) via bounded LRAT/BDD certificates |
| `H08-v2-scaled-pebbling` | `H08 v2` (`spec_version=2`) | `MemorySchedule` (`memsched`) | `design_stage` | `scheduling_abstraction` | Moves beyond solved `H08-1` (`PROVEN_OPTIMAL`, cost `6`) to fresh `36..60`-node topologies |

> **Deferral note (`ML017 v2`):** `ML017 v1` (`HEADROOM_UNKNOWN`, `384/580/776 -> 297/374/388`) already uses `FusionRematDAG` with weighted tile sizes. `A01 v2` is queued ahead of `ML017 v2` because `A01 v1` still uses unit-slot `MemorySchedule` with demonstrated headroom; a future `ML017 v2` targeting multi-head variable-sequence live-range pressure is deferred until `ML017 v1` approaches saturation. Also note `O03-1` is `PROVEN_OPTIMAL` at cost `3`, while `O03-2/3` remain open (`HEADROOM_UNKNOWN`), and `H07` is already at `v2` in `open_races.json`.

---

## 2. `PolyDAGApprox` (`ML061 v2` & `ML062 v2`)

### 2.1 Bitter-Lesson Rationale & Why `v1` Is Insufficient

`CertifiedPolyApprox` (`ML061 v1` / `ML062 v1`) constrains submissions to sequential compositions `F = p_T ∘ ... ∘ p_1` with `deg(p_t) <= 9` and charges a hardcoded naive cost `(deg(p_t) + 1) / 2` per step. That blocks genuine algorithmic discovery:

1. **No shared-intermediate polynomial DAGs:** A degree-9 odd polynomial `X * P_4(G)` (`G = X^T X`) costs `5` matmuls in `v1`, yet Knuth's method computes it in **`4` matmuls** (`G`, `H = G(G + alpha I)`, `K = H(H + beta I + gamma G)`, `X * P`). A degree-15 odd polynomial `X * P_7(G)` is unrepresentable in `v1` (extrapolated naive cost `8`), yet Paterson-Stockmeyer computes it in **`6` matmuls** (`G, G^2, G^3, G^4, G^4 * A, X * P`) — verified directly by our prototype checker in [`tests/test_successor_proposals.py`](../tests/test_successor_proposals.py).
2. **No rectangular matrix cost asymmetry:** For `X in R^{m x n}` with `m != n`, `G = X^T X` (`n x n`) and `H = X X^T` (`m x m`) have fundamentally different costs and buffer sizes. On tall `m = 4, n = 1` with one Muon quintic step, `gram_r` costs **`9` FLOP units and `9` peak live elements**, whereas `gram_l` costs **`96` FLOP units and `52` peak live elements** (`10.67x` FLOPs, `5.78x` memory).
3. **No peak live matrix buffer accounting** (`max_live_mem`) to prevent unbounded DAG reuse from exploding SRAM/HBM footprint.
4. **Narrow spectral regimes:** `v1` stops at `sigma_min = 0.08` (`ML061`) and `0.06` (`ML062`) on single intervals. `v2` tests `[10^-2, 1]`, `[10^-3, 1]`, `[10^-4, 1]`, and gapped bimodal/clustered spectra.
5. **No numerical stability or rounding-error controls:** High-degree aggressive schedules can suffer huge derivatives `|F'(s)|` and intermediate norm blowup causing BF16/FP16 overflow.

### 2.2 Type System & Exact Semantics (`3-Sort Matrix Algebra`)

Given SVD `X = U Sigma V^T` with singular values `s` in a finite disjoint union of closed rational intervals `S = union_j [lo_j, hi_j] subset (0, 1]`, every SSA DAG node carries one of three sorts:

- `rect` (`m x n`): `U diag(phi(Sigma)) V^T` with **odd** `phi(-s) = -phi(s)`.
- `gram_l` (`m x m`): `U diag(psi(Sigma^2)) U^T + c (I_m - U U^T)` with **even** `psi(s^2)`.
- `gram_r` (`n x n`): `V diag(psi(Sigma^2)) V^T + c (I_n - V V^T)` with **even** `psi(s^2)`.

Allowlisted opcodes (`.sbean v2`, `#@kind alg`, `alg_block: poly_dag_approx`, zero arbitrary code, zero floats):

| Opcode | Signature | Normalized FLOP Cost | Buffer Size |
|---|---|---|---|
| `input` (node 0 only) | `-> rect` | `0` | `m * n` |
| `scale_id(c)` | `-> gram_l \| gram_r` | `0` | `0` (scalar multiple of `I`) |
| `lin_comb(terms)` | `sort* -> sort` | `0` (bounded by `max_lin_ops`) | `buf(sort)` |
| `gram_right(a)` / `gram_right_ab(a, b)` | `(rect[, rect]) -> gram_r` | `m * n^2` | `n^2` |
| `gram_left(a)` / `gram_left_ab(a, b)` | `(rect[, rect]) -> gram_l` | `m^2 * n` | `m^2` |
| `mul_gg(a, b)` | `(gram_s, gram_s) -> gram_s` | `n^3` (`gram_r`) / `m^3` (`gram_l`) | `n^2` / `m^2` |
| `mul_gr(g, r)` | `(gram_l, rect) -> rect` | `m^2 * n` | `m * n` |
| `mul_rg(r, g)` | `(rect, gram_r) -> rect` | `m * n^2` | `m * n` |

The designated output node must have sort `rect`, so **odd parity is enforced statically by typing rules** — non-odd polynomial outputs are unrepresentable.

### 2.3 Cost Model, Pareto Frontier, and Honest Proxy Disclaimer

- **Primary record metric (single fixed constraint tuple):** `total_matmul_flops_normalized = sum_i flops(node_i)` subject to hard constraints `sup_error <= eps_max`, `max_deriv <= L_max`, `max_intermediate_norm <= M_max`, and `peak_live_matrix_elements <= max_live_mem`.
- **Peak live memory:** Each non-`scale_id` node stays live from definition through its final consumer (or explicit `free`), and `peak_live_mem = max_t sum_{v in live(t)} buf_size(v)`. Separate memory-weighted variants add `memory_weight * peak_live_mem` only in explicitly tagged contracts (never combined with unweighted scores).
- **Pareto frontier (non-scalarized view):** Reports exact certified tuples `(total_matmul_flops_normalized, sup_error, max_deriv, max_intermediate_norm, peak_live_mem)` without blending unrelated units.
- **Cross-shape generalization track:** Follows [`challenges/generalisation/tracks.json`](../challenges/generalisation/tracks.json) (`proof_scope: "empirical_sampled_generalisation"`) — parameterized generators tested on held-out `(aspect_ratio_class, spectral_class, eps_max)` instances (`public_dev`, `frozen_validation`, `commit_reveal_fresh_confirmation`), strictly separate from single-instance Lean records.
- **Proxy disclaimer:** Normalized FLOP units and live matrix elements are discrete algebraic proxy metrics, **not** GPU wall-clock latency or speedup claims.

### 2.4 BF16/FP16 Rounding-Error Certificate Boundary

| Layer | Status | Scope |
|---|---|---|
| Scalar rational perturbation propagation `(m_i, lin_i, r_i, e_i)` with assumed `\|\|E\|\|_2 <= gamma_d \|\|A\|\|_2 \|\|B\|\|_2`, `gamma_d = d_eff * u / (1 - d_eff * u)` | **Pure-core Lean 4.14.0 feasible** | Propagates `e_out = \|\|A\|\| e_b + \|\|B\|\| e_a + e_a e_b + gamma_d (\|\|A\|\| + e_a)(\|\|B\|\| + e_b)` alongside Taylor-model enclosures and proves `\|\phi_out(s) - 1\| + e_out <= eps_max`. |
| Bit-exact IEEE-754 BF16/FP16 rounding, subnormals, overflow/saturation, tensor-core FP32-accumulate FMA semantics, and non-commuting eigenbasis drift under nearly degenerate singular values | **Research stage (NOT pure-core Lean yet)** | Explicitly excluded from core record claims; tagged `track_mode: "research_stage_bf16_model"` on `ML062-v2-3`. |

### 2.5 Proposed Case Suites

- **`ML061 v2` (`ready_for_lean_formalization`):**
  - `ML061-v2-1`: `m=1, n=1`, `[0.01, 1.0]`, `eps=1/20`, `L_max=12`, `M_max=4`, `max_live_mem=6`
  - `ML061-v2-2`: `m=4, n=1`, `[0.001, 1.0]`, `eps=1/20`, `L_max=20`, `M_max=8`, `max_live_mem=20`
  - `ML061-v2-3`: `m=1, n=4`, `[0.001, 0.05] union [0.5, 1.0]`, `eps=1/25`, `L_max=20`, `M_max=8`, `max_live_mem=20`
- **`ML062 v2` (`ready_for_lean_formalization`; `ML062-v2-3` rounding sub-track is `research_stage`):**
  - `ML062-v2-1`: `m=1, n=1`, `[0.001, 1.0]`, `eps=1/50`, `L_max=15`, `M_max=4`, `max_live_mem=6`
  - `ML062-v2-2`: `m=1, n=1`, `[0.0001, 1.0]`, `eps=1/20`, `L_max=25`, `M_max=6`, `max_live_mem=8`
  - `ML062-v2-3`: `m=2, n=1`, `[0.0001, 0.02] union [0.4, 1.0]`, `eps=1/50`, `L_max=25`, `M_max=6`, `max_live_mem=12` (+ optional `bf16`, `u=1/128`, `d_eff=128` research-stage model)

### 2.6 Lean 4.14.0 Verification Roadmap

1. Generalize `CertifiedPolyApprox.stepEnclosure` (pure core, zero Mathlib, zero `sorry`, zero `native_decide`) from single-step scalars to DAG-indexed Taylor-model tuples `(m_i, lin_i, r_i)` over `RatQ`/scaled `Int`, reducing the interval wrapping effect on shared nodes.
2. Add lockstep derivative Taylor-model propagation `(dm_i, dlin_i, dr_i)` via exact sum/product rules.
3. Add multi-interval disjoint cover checking (`checkUnionPartitionCovers`) generalizing `checkPartitionCovers`.
4. Add 3-sort static typing and liveness peak-memory checker theorems.
5. Target replay budget: `< 8s` CPU, `< 4 GiB` RSS for `<= 32` DAG nodes and `<= 512` subintervals (per-interval chunked theorems when needed).

---

## 3. `CausalJointBilinear` (`ML014 v2`)

### 3.1 Why `ML014 v1` Allows Non-Causal `dY`-in-Forward Mixing

`ML014 v1` (`challenges/ML014/v1/`, `BilinearTensor`) stacks all three GEMMs into one unrestricted 3-tensor over `xA = [X | dY]`, `xB = [W | dY]`, `C = [Y | dX | dW]`. Because `checkBilinearTensor_sound` checks only global polynomial equality, a submission can leak `dY` into products that contribute to `Y`:

- **Concrete verified counterexample** (tested in [`tests/test_successor_proposals.py`](../tests/test_successor_proposals.py)):
  - Start from `ML014-1`'s valid 21-term Strassen `(2,2,2)` split (`max_rank = 24`).
  - Add 3 terms: `m_leak = (X_0 + dY_0) * W_0 -> +Y_0`, `m_cancel_y = dY_0 * W_0 -> -Y_0`, `m_cancel_x = X_0 * W_0 -> -Y_0` (total rank **`24 <= 24`**).
  - Net polynomial sum is **identical** to `(Y = XW, dX = dY W^T, dW = X^T dY)` — **ACCEPTED** by `check_bilinear_tensor` (`ML014 v1`)!
  - Yet at runtime, `m_leak` cannot be evaluated in the forward pass because `dY = dL/dY` does not exist before the loss is differentiated!
  - A cross-`(Y, dX)` leaking bundle (`(X_0 + dY_0) * W_0 -> +Y_0, +dX_0` plus cancellations) is likewise algebraically valid under unrestricted `BilinearTensor` semantics yet physically non-causal.

`ML014 v1` and all its historical records remain **completely immutable**; `ML014 v2` introduces a separate `spec_version = 2` contract with non-comparable causal cost.

### 3.2 Two-Phase Causal Partition Architecture

```mermaid
flowchart LR
    subgraph Inputs_Fwd["Forward Inputs"]
        X["X (0..B*I-1)"]
        W["W (0..I*O-1)"]
    end
    subgraph Phase1["Phase 1: Forward Products (phase1UsesNoDY)"]
        P1["m_r = (u_r . X) * (v_r . W)"]
    end
    subgraph Out_Fwd["Forward Output"]
        Y["Y = XW (0..B*O-1)"]
    end
    subgraph Inputs_Bwd["Backward Input"]
        dY["dY (offset B*I in xA, I*O in xB)"]
    end
    subgraph Phase2["Phase 2: Backward Products (forwardUsesOnlyPhase1)"]
        P2["n_s = (u_s . [X|dY]) * (v_s . [W|dY])"]
    end
    subgraph Out_Bwd["Backward Outputs"]
        dX["dX = dY W^T"]
        dW["dW = X^T dY"]
    end

    X --> P1
    W --> P1
    P1 --> Y
    P1 -. "optional saved_p1_prod_slots" .-> dX
    P1 -. "optional saved_p1_prod_slots" .-> dW
    X -. "saved_x_slots" .-> P2
    W -. "saved_w_slots" .-> P2
    dY --> P2
    P2 --> dX
    P2 --> dW
```

Note that `dY` has **no path** to `Phase 1` or `Y` (enforced by both decidable predicates below). Meanwhile, Phase-1 products `m_r` *may* legally be carried linearly into `(dX, dW)` — allowing causally valid cross-phase reuse while explicitly charging every saved intermediate in `saved_p1_prod_slots`.

### 3.3 Decidable Lean 4.14.0 Predicates & Theorems

Reusing `RaceToZero.Families.BilinearTensor`'s sparse vectors and sorted-accumulator soundness proof directly (zero Mathlib, zero `sorry`, zero `native_decide`):

```lean
def sparseInRange (lo hi : Nat) (v : SparseVec) : Bool :=
  v.all (fun p => decide (lo ≤ p.1 ∧ p.1 < hi))

def sparseDisjointRange (lo hi : Nat) (v : SparseVec) : Bool :=
  v.all (fun p => decide (p.1 < lo ∨ hi ≤ p.1))

def phase1UsesNoDY (xLen wLen : Nat) (phase1 : List BilinTerm) : Bool :=
  phase1.all (fun t => sparseInRange 0 xLen t.u && sparseInRange 0 wLen t.v)

def forwardUsesOnlyPhase1 (yLen : Nat) (phase2 : List BilinTerm) : Bool :=
  phase2.all (fun t => sparseDisjointRange 0 yLen t.w)
```

Planned soundness theorems:
- `checkCausalJointBilinear_sound`: `phase1UsesNoDY = true`, `forwardUsesOnlyPhase1 = true`, exact tensor match on `phase1 ++ phase2` via `BilinearTensor.checkBilinearTensor_sound`, exact `causal_rank = phase1.length + phase2.length`, and optional `saved_activation_slots <= max_saved_activation_slots`.
- `causal_forward_independent_of_dY`: for all `X, W, dY_1, dY_2` and all `c < B*O`, `evalBilinTerms phase1 [X|dY_1] [W|dY_1] c = evalBilinTerms phase1 [X|dY_2] [W|dY_2] c`.

### 3.4 Exact Cost Metric & Apples-to-Apples Cases

Index layout is **100% identical** to `ML014 v1` (`xA = [X | dY]`, `xB = [W | dY]`, `C = [Y | dX | dW]`):

- Primary metric: `causal_rank = |phase1_terms| + |phase2_terms|` (directly comparable against `ML014 v1` unrestricted rank!).
- Activation storage accounting: `saved_activation_slots = |saved_x_slots| + |saved_w_slots| + |saved_p1_prod_slots|`.
- Storage-weighted variant (`ML014-v2-5` only): `total_cost = causal_rank + activation_penalty_weight * saved_activation_slots`.

| Case ID | `(B, I, O)` | `(n_a, n_b, n_c)` | Naive Split (`|P1|+|P2|`) | `v1` Reference | `activation_penalty_weight` | Notes |
|---|---|---|---:|---:|---:|---|
| `ML014-v2-1` | `(2, 2, 2)` | `(8, 8, 12)` | `24` (`8+16`) | `21` (`7+14`, causal) | `0` | Matches `ML014-1` exactly |
| `ML014-v2-2` | `(2, 3, 2)` | `(10, 10, 16)` | `36` (`12+24`) | `33` | `0` | Matches `ML014-2` exactly |
| `ML014-v2-3` | `(2, 3, 3)` | `(12, 15, 21)` | `54` (`18+36`) | `45` | `0` | Matches `ML014-3` exactly |
| `ML014-v2-4` | `(3, 2, 4)` | `(18, 20, 26)` | `72` (`24+48`) | — | `0` | Harder rectangular shape |
| `ML014-v2-5` | `(2, 3, 3)` | `(12, 15, 21)` | `54 + 15 = 69` | `45 + 15 = 60` | `1` | `max_saved_activation_slots = 24` |

---

## 4. Security Invariants & Reproducible Validation

Every proposal in `challenges/successors/proposals.json` enforces:
- `submission_format: "sbean_v2_only"` (no arbitrary code, executables, externs, imports, or hooks)
- `verification_backend: "pure_core_lean_4_14_0_cpu"` (CPU-first; zero GPU requirement for proof checking)
- `claims_gpu_speedup_from_proxy_metric: false`
- `status: "staged_proposal"`, `active: false`, `auto_activate: false`, `preserves_v1_immutable: true`
- `0` ID/version/case collisions with `challenges/open_races.json` (`175` open races) and `challenges/wave_c/manifest.json` (`36` staged Wave C families)

Reproducible verification commands:

```bash
python3 -m tools.generate_successors --check
python3 -m unittest tests/test_successor_proposals.py -v
```
