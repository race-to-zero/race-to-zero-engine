# Race to Zero — Parametric Algorithm Discovery Specification

> **Status:** `staged_design` (specification only; does not modify `open_races.json`, `events/ledger.jsonl`, or any frozen challenge package).
>
> **Policy:** `autonomous_production_optimiser_promotion: "disabled_by_policy"`. Fixed-instance (`#@kind alg`) and parametric (`#@kind alg_param`) tracks remain strictly separated.

---

## 1. Purpose and Design Goals

Single-instance submissions (`#@kind alg`) prove an improvement for one frozen input shape (for example, a single `4x4` matrix or one `16`-token mask). To turn empirical discovery into reusable mathematical knowledge, Race to Zero needs a safe, bounded, formally verifiable extension—**`#@kind alg_param`** (versioned Safe Bean v2.x profile)—where one submitted declarative algorithm covers an entire family of sizes, ranks, or topologies.

Core invariants:

1. **Zero arbitrary code execution:** submissions are pure declarative data/ASTs interpreted by a total, positive-allowlist evaluator (never `eval`, `exec`, imports, network, filesystem, or host hooks).
2. **No silent generalization claims:** finite test suites *never* establish universal correctness. Every result is tagged explicitly with its proof level (Section 3).
3. **Strict cost separation:** algorithm generation cost, instance arithmetic work, memory traffic, communication, footprint, certified approximation error, and empirical wall-clock timing are reported as separate axes—never collapsed into one untyped scalar.
4. **Pure-core Lean `4.14.0` TCB:** universal certificates check in pure-core Lean `4.14.0` using only `{propext, Classical.choice, Quot.sound}`—no `Mathlib`, no `sorry`, no `axiom`, no `native_decide`.

---

## 2. Declarative Envelope (`#@kind alg_param`, Versioned Profile)

A parametric submission extends the existing `#@sbean version=2` header with an explicit shape domain and optional proof attachment:

```text
#@sbean version=2
#@kind alg_param
#@profile rtz-alg-param-v1
#@race GEN01
#@spec_version 1
#@parent none
#@proof_level level_b_empirical   # or level_c_lean_universal
#@capabilities generate_solution
{
  "schema_version": "rtz-alg-param-v1",
  "family_kind": "matrix_chain",
  "domain": {
    "params": {
      "k": { "min": 3, "max": 64 },
      "dim_max": { "min": 2, "max": 256 }
    }
  },
  "algorithm": {
    "strategy_kind": "memo_dp",
    "params": { "tie_break": "balanced", "band_width": 8 }
  },
  "cost_claim": {
    "metric": "scalar_multiplications",
    "symbolic_upper_bound": "k * dim_max^3"
  }
}
```

### Supported Target Family Classes

| Family Class | Symbolic Parameters | Generated Instance Output | Target Instance Verifier |
|---|---|---|---|
| **GEMM decompositions** | `(m, n, k)` tile/recursion factors | Block bilinear/Strassen-like factor tree | `BilinearTensor` / `CausalJointBilinear` |
| **Attention schedules** | `(B, H, N, d, W, tree_depth)` | Tile cover & hierarchical split-KV schedule | `DynamicMaskCover` v2 / `CoupledHierarchySchedule` |
| **Quantized linear transforms** | `(n_in, n_out, bits[], group_size)` | Shift-add CSE DAG generator with depth/L1 caps | `QuantizedLinear` / `BlockScaledFloatDAG` |
| **Recurrence algorithms** | `(seq_len, state_dim, chunk_size)` | Associative prefix-scan tree / chunk schedule | `AssociativeScanCircuit` / `TropicalCircuit` |
| **Checkpointing schedules** | `(num_layers, act_bytes[], sram_cap)` | Rematerialization / offload instruction stream | `FusionRematDAG` / `CoupledHierarchySchedule` |
| **Collective-compute schedules** | `(num_ranks, chunks, links, overlap)` | Multi-rank dependency-ordered event timeline | `JointCommComputeSchedule` |

---

## 3. Strict Separation: Finite-Instance Verification vs Universal Lean Proofs

Every evaluation report and leaderboard entry **must** carry an immutable `proof_scope` tag:

| Level | `proof_scope` Tag | What Is Actually Proved | Allowed Claims |
|---|---|---|---|
| **Level A** | `exact_single_instance` | Exact mathematical semantics on one frozen shape `x_0` in Lean `4.14.0` (`#@kind alg`). | Record on concrete case `x_0` only. |
| **Level B** | `empirical_sampled_generalisation` | Every *generated* instance solution across finite `public_dev`, `frozen_validation`, and commit-reveal `fresh_confirmation` partitions passes exact per-instance verification (`rtz-gen-algo-v1`). | Empirical ranking on tested partitions. **Forbidden:** claiming correctness, termination, or optimality for untested shapes. |
| **Level C** | `universal_lean_theorem` | A Lean `4.14.0` theorem of the form `∀ p ∈ D, valid p → Verifier (G p) = true ∧ cost (G p) ≤ B p` over the entire declared domain `D`, audited by `check_axioms.py`. | Universal parametric correctness and/or asymptotic/explicit upper bound on `D`. |

Hard enforcement rules:

1. **No promotion by sampling:** passing `N` random or fresh instances—even `10,000`—keeps `proof_scope = "empirical_sampled_generalisation"`. Only a Lean-verified, axiom-checked theorem promotes an entry to `universal_lean_theorem`.
2. **Domain honesty:** a Level C theorem proved over `n = 2^k` or `m = n = k` applies *only* to that exact predicate `D`. The contract header exposes `D` verbatim.
3. **Anti-memorization (Level B):** reject lookup keys (`instance_id`, `seed`, `hash`, `table`, `lut`, `rom`, hex digests), cap leaf constants, and enforce MDL compression: canonical `descriptor_bytes(strategy) < canonical_json_bytes(partition_instances)`.
4. **Commit-reveal freshness (Level B):** `fresh_confirmation` requires precommitted `candidate_sha256`, precommitted `seed_commitment_sha256` disjoint from dev/val seeds, and strict timestamp ordering `revealed_at_utc > committed_at_utc`.
5. **No fake universal lower bounds:** parametric lower-bound claims require Level C `#@kind bound` proofs over the full admissible space, never failure of a heuristic search.

---

## 4. Bounded Execution & Explicit Cost Accounting

### Interpreter Ceilings (Fail-Closed with `BudgetExceededError`)

Reuses and extends `checkers/generalisation.py`:

- **Static limits:** `<= 16 KiB` source (or `<= 64 KiB` with verified AST profile), `<= 256` lines, JSON depth `<= 10`, duplicate keys / `NaN` / `Infinity` / BOM / NUL / CRLF rejected.
- **Runtime limits per instance:** `max_steps = 250_000`, `max_memory_items = 65_536`, `max_output_bytes = 262_144`, wall timeout enforced externally via isolated worker process cgroup.
- **AST expression safety:** arithmetic priority expressions allow only `+`, `-`, `*`, `/`, `**`, unary `+/-`, declared feature identifiers, and clamped scalar helpers with static arity checks.
- **Termination:** recursion depth is strictly bounded (or replaced by structurally decreasing iteration over input size `n`), guaranteeing total termination.

### Explicit Multi-Axis Cost Vector

Every parametric evaluation outputs a structured vector—never a blended opaque score:

- `instance_work_cost`: exact verifier-checked work metric on instance `p` (e.g., FLOPs, multiplications, shift-add ops, tile-cover area, Markowitz muls).
- `gen_ops`: deterministic interpreter operation count charged to generate the solution for `p` (independent of host CPU speed).
- `memory_bytes_peak` / `io_bytes` / `comm_bytes`: separate columns when the target verifier tracks them.
- `certified_error_bound`: exact rational enclosure `eps_num / eps_den` for approximate families (`0` for exact families).
- `combined_ranking_score` (Level B convenience only, clearly marked): `total_eval_cost + gen_op_weight * total_gen_ops`, reported alongside raw `mean_cost`, `median_cost`, `worst_case_cost`, and `worst_instance_ratio` vs reference.
- **Symbolic cost claims (Level C):** upper bound expression `B(p)` must be proved inside Lean; empirical curve fitting is never accepted as `symbolic_upper_bound`.

---

## 5. Coexistence of Fixed-Instance vs Parametric Competitions

| Dimension | Fixed-Instance (`#@kind alg`) | Parametric Empirical (`#@kind alg_param`, Level B) | Parametric Universal (`#@kind alg_param`, Level C) |
|---|---|---|---|
| **Race namespace** | Existing IDs (`N03`, `ML105`, `ML111`, ...) | `GEN01`–`GEN05`+ (`counts_toward_open_instance_races: false`) | Versioned `*-PARAM` / `GEN*-L3` tracks |
| **Contract file** | `challenges/<ID>/v<k>/cases.json` | `challenges/generalisation/tracks.json` | Separate reviewed `param_contract.json` + Lean domain `D` |
| **Submission ledger** | Independent fixed-case record table | Separate empirical partition table | Separate universal-theorem record table |
| **Cross-track transfer** | A Level B/C generator *may* emit a concrete `.sbean` artifact submitted explicitly to a fixed-instance race | Verified independently as a Level A candidate | Verified independently as a Level A candidate |
| **Scoring & credit** | Fixed-instance pilot rules (`100` proved step, etc.) | Separate non-inflating track credit; never double-counted with emitted Level A records | Separate highest-tier proof credit (founder-reviewed policy) |
| **Saturation behavior** | Individual exhausted cases move to `PROVEN_OPTIMAL` (`0` pts) | Unseen partitions prevent single-case overfitting | Closed only by a matching Level C `#@kind bound` proof |

---

## 6. Prioritized General-Purpose Verifier Roadmap (9 Capabilities)

Ordered by scientific leverage, unblocked draft families, and Lean `4.14.0` feasibility:

| Priority | Capability | Existing Ref / Status | Unlocks | Key Formal Obligations & Complexity Target |
|---:|---|---|---|---|
| **P1** | **`CertifiedErrorBudgetDAG`** | `SBEAN-EXT-01` / `P-CAP-04` (blocked) | `ML030`, `ML033`, `ML043`, `ML044`, `ML046`, `ML060`, `ML068` | Exact interval/affine error propagation over rational enclosures modeling IEEE/BF16/FP8/INT8 rounding `|fl(x) - x| <= u|x| + eta`; summation reordering bounds; forbids claiming real-arithmetic equality implies FP equivalence. |
| **P2** | **`BlockScaledFloatDAG`** | `SBEAN-EXT-03` / `P-CAP-03` (blocked) | `ML036`, `ML037`, `ML038`, `ML039`, `ML040` | Bit-exact sub-byte FP4 (`E2M1`), FP8 (`E4M3`/`E5M2`), and shared exponent (`E8M0`/`UE4M3`) pack/unpack/dequant semantics without `2^N` truth-table blowup (symbolic algebraic + per-format range proofs). |
| **P3** | **Certified polynomial / rational approximation** | `OddPolyDAGApprox` (Wave F #1), `PolyDAGApprox` ext (`ML114`), `P-CAP-06` | `ML061 v2`–`ML063 v2`, `ML064`, `ML114`, `ML115` | Structural odd-parity tag (`P(-x) = -P(x)`) closing the `const(1,1)` loophole; rectangular `gram_l`/`gram_r` costs; activation enclosures (`gelu`, `silu`, `exp`, `log`, `rsqrt`); division nodes with certified nonzero denominator enclosures for Padé/Zolotarev rational forms. |
| **P4** | **Coupled rematerialization & memory hierarchy** | `CoupledHierarchySchedule` & `FusionRematDAG` (live; scale for `ML113`) | `ML105 v2` KV tiers, `ML106`, `ML110`, `ML111 v2`, `ML113` | 3-tier (`reg`/`SRAM`/`HBM`) heterogeneous byte-weighted residency, per-node recompute costs, capacity enforcement at every step, and scaling past `MAX_ALG_FUSION_ID=255` for 12-layer transformer checkpointing DAGs. |
| **P5** | **`OnlineCausalSchedule`** | `SBEAN-EXT-02` / `P-CAP-08` (blocked) | `ML092`, online `ML093`/`ML094` | Causal no-lookahead policy interpreter verifying that action at step `t` depends strictly on prefix observations `0..t` (zero access to future arrivals or request lengths), separating online regret from offline Belady/LRU bounds. |
| **P6** | **`AssociativeScanCircuit`** | `SBEAN-EXT-04` (blocked) | `ML070` (selective SSM / Mamba-style scans) | Parametric associative binary operator verification `(a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)` with data-dependent `(A_t, B_t)` symbolic affine pairs; depth vs work accounting and chunked scan equivalence against sequential recurrence. |
| **P7** | **Joint computation / communication / memory optimization** | `JointCommComputeSchedule` (live) + `SBEAN-EXT-06` / `P-CAP-09` | `ML084`, `ML087`, `ML088`, `ML097`, `ML098`, `ML112` | Unified multi-rank timeline DAG with per-link bandwidth/serialization, async DMA/compute overlap, per-rank peak SRAM+HBM memory ceilings, and (for `ML088`) error-feedback residual tracking (`ErrorFeedbackCommDAG`). |
| **P8** | **First-class lower-bound certificates (`#@kind bound`)** | `SBEAN-EXT-05` / `P-CAP-12` (disabled in prod) | Rigorous closure / headroom proofs across `ML001`, `ML002`, `ML014`, `ML078`, `ML095`, `ML105`–`ML111` | Hardened Lean `4.14.0` proof-checker dispatch for flattening rank, substitution method, cut/critical-path bounds, branch-and-bound / LRAT unsat witnesses, and restricted-vs-global separation labels (`PROVEN_OPTIMAL` vs `VERIFIER_LIMITED`). |
| **P9** | **Parametric algorithm families (`#@kind alg_param`)** | `rtz-gen-algo-v1` (Level B preview); Level C induction bridge pending | `GEN01`–`GEN05`+, universal theorems across GEMM, attention, quant, scan, checkpointing, and collectives | Safe bounded declarative generator IR (Level B) paired with an optional pure-core Lean `4.14.0` induction/refinement checker (Level C) linking `G(p)` directly to existing per-instance soundness theorems. |

---

## 7. Implementation Checklist Before Opening Any `#@kind alg_param` Track

- [ ] Pure-core Lean `4.14.0` checker + positive/negative test fixtures + `check_axioms.py` clean (`{propext, Classical.choice, Quot.sound}` only).
- [ ] Strict `proof_scope` separation (`exact_single_instance` | `empirical_sampled_generalisation` | `universal_lean_theorem`) verified by contract linter.
- [ ] Interpreter `max_steps` / `max_memory_items` / `max_output_bytes` / wall-time ceilings tested with adversarial inputs.
- [ ] Anti-memorization and commit-reveal partition disjointness verified by unit tests.
- [ ] Explicit non-overlap check confirming zero duplication of fixed-instance `open_races.json` entries and zero inflation of open instance counts.
- [ ] Founder approval recorded in reviewed decision log before enabling public submission intake.
