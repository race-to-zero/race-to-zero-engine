# Generation IV Registry & Grand Challenges

**Status:** Provisional staging registry (no existing JSON registry, Lean verifier, or `open_races.json` entry modified; autonomous activation disabled).

Machine-readable sources:
- [generation4_registry.json](file:///data/RaceToZero/repos/race-to-zero-engine/challenges/generation4_registry.json) (`rtz-generation4-registry-v1`)
- [grand_challenges_gen4.json](file:///data/RaceToZero/repos/race-to-zero-engine/challenges/grand_challenges_gen4.json) (`rtz-grand-challenges-gen4-v1`)

## Reconciled Catalogue Baseline

Live state verified against `challenges/open_races.json`, `challenges/headroom_report.json`, and `challenges/saturation_classification.json`:
- **`242` open races** (`228` active open, `14` solved optimal), **`726` total open cases** (`679` assignable, `44` `PROVEN_OPTIMAL`), **`97` ML Frontier open races**.
- Gen III portfolio (`ml_frontier_gen3_portfolio.json`, `ML113–ML131`): **5 live** (`ML113`, `ML117`, `ML120`, `ML122`, `ML126`), **5 staged draft dirs** (`ML118`, `ML123`, `ML124`, `ML125`, `ML127`), **9 unpackaged** (`ML114`, `ML115`, `ML116`, `ML119`, `ML121`, `ML128`, `ML129`, `ML130`, `ML131`).
- Prior snapshot drift noted (left untouched): `research_expansion_roadmap.json` & `ml_frontier_gen2_backlog.json` (`229`), `catalogue_expressiveness_audit.json` (`235`), `ml_frontier_gen3_portfolio.json` (`237`).
- `checkers/bean/parametric.py` (`rtz-alg-param-v1`) contains zero references to `ML113–ML116`.

## Historical `ML113–ML116` ID Collision Resolutions

Already-published `open_races.json` IDs are **immutable**. The Gen III meanings retain `ML113–ML116`; the older Gen II backlog entries are re-homed to provisional IDs `G2-RES-113..116` until founder-approved public IDs are allocated.

| ID | Canonical / Reserved Owner (Kept Untouched) | Re-homed Gen II Backlog Entry | Provisional ID |
|---|---|---|---|
| `ML113` | **LIVE** Gen III (`MemorySchedule`): Shared-prefix multi-layer paged KV radix-tree scheduling (`challenges/ML113/v1`) | Gen II (`FusionRematDAG`): Deep 4L/8L/12L transformer checkpointing & remat | `G2-RES-113` (`ML132` unallocated) |
| `ML114` | Reserved Gen III (`DynamicMaskCover`): Speculative decoding tree-verification mask cover | Gen II (`PolyDAGApprox`): GELU/SiLU/exp/log/rsqrt multi-output activation DAGs | `G2-RES-114` (`ML133` unallocated) |
| `ML115` | Reserved Gen III (`GraphElimination`): Hierarchical online-softmax attention-state merging DAGs | Gen II (`OddPolyDAGApprox`): Parity-tagged odd matrix polynomial orthogonalization | `G2-RES-115` (or `ML061–063 v2`) |
| `ML116` | Reserved Gen III (`FusionRematDAG`): Exact deterministic FlashAttention backward reduction order | Gen II (`ExactTilingSchedule+CoupledHierarchySchedule`): Token permute + grouped-GEMM packing | `G2-RES-116` (`ML135` unallocated) |

Non-collision versioning confirmed clean: `ML111 v1` vs `v2` (live), `ML105 v1` (live) vs `v2` (staged), `ML118/ML119` alignment with `grand_challenges_ml118_ml119.json`, and `ML101` symmetry disclosures (`ML101-1/2 = ML003-3`, `ML101-3 = ML002-3`).

## Generation IV Provisional Families (`G4-01` – `G4-14`)

Summary: **14 families** (`8` P1, `6` P2) — `2` `NEW_FAMILY`, `6` `EXISTING_CONTRACT_EXTENSION`, `1` `HARDER_VERSION`, `1` `PARAMETRIC_GENERALISATION`, `4` `VERIFIER_EXTENSION_REQUIRED`.
Honest 12-stage lifecycle: **`proposed: true`, `deduplicated: true`** for all 14; remaining 10 stages (`mathematically_specified` through `end_to_end_verified`) are **`false`**.

| ID | Title | Priority | Disposition | Verifiers | Key Overlap Audit |
|---|---|---|---|---|---|
| `G4-01` | Exact Integer Arithmetic via Low-Precision HW | P1 | `VERIFIER_EXTENSION_REQUIRED` | `V1` | Distinct from `ML014` (bilinear rank) & `G4-11` (opposite direction) |
| `G4-02` | Certified Unbiased Sparse Backprop | P1 | `VERIFIER_EXTENSION_REQUIRED` | `V2, V1` | Distinct from `ML014` (deterministic exact); extends `ML045` |
| `G4-03` | Recurrent Speculative Decoding & State Recovery | P1 | `VERIFIER_EXTENSION_REQUIRED` | `V3, V7` | Distinct from KV-based `ML090/ML114`; extends `ML070` |
| `G4-04` | Universal & Cache-Oblivious Attention | P1 | `PARAMETRIC_GENERALISATION` | `V4` | Generalizes `A01`, `ML024`, `ML031 v2` via `PilotTheorems.lean` |
| `G4-05` | Shared-Prefix Training & Gradient Reuse | P1 | `EXISTING_CONTRACT_EXTENSION` | `V6, V8` | Audited vs `ML027`, `ML090`, `ML105`, live `ML113` (none cover prefix bwd grad reuse) |
| `G4-06` | Distributed Matrix Optimisers | P1 | `EXISTING_CONTRACT_EXTENSION` | `V6, V1` | Distinct from `ML014` & single-node `ML061–066/ML128` |
| `G4-07` | Lookup-Table Algebra & Low-Bit Inference | P1 | `NEW_FAMILY` | `V5, V1` | Distinct from `ML014` & shift-add `ML108/ML126` |
| `G4-08` | Memory-Bounded MoE Execution | P2 | `EXISTING_CONTRACT_EXTENSION` | `V6` | Audited vs `ML081 v2`, `ML082`, `ML083`, `ML084`, staged `ML124` (adds peak VRAM cap) |
| `G4-09` | Lossless Cross-Tokenizer Speculative Decoding | P2 | `VERIFIER_EXTENSION_REQUIRED` | `V2, V7` | Distinct from same-tokenizer `ML090/ML114` |
| `G4-10` | Lossless Activation Compression | P2 | `EXISTING_CONTRACT_EXTENSION` | `V5, V8` | Extends static `LC01` (`BitwiseCodec`) into dynamic fwd+bwd DAGs |
| `G4-11` | Integer-Exact Microscaling | P1 | `EXISTING_CONTRACT_EXTENSION` | `V1` | Audited vs `G4-01`, `ML036–040`, staged `ML127`, `ML014` |
| `G4-12` | Sparse Attention Query Coalescing | P2 | `HARDER_VERSION` | `V7, V4` | Harder successor to `ML025`, `ML026`, `ML105 v1/v2` |
| `G4-13` | Heterogeneous Diffusion & Multimodal Training | P2 | `EXISTING_CONTRACT_EXTENSION` | `V8, V6` | Audited vs inference-oriented `ML130` & `ML131` (adds full training bwd + VRAM) |
| `G4-14` | Sparse Convolution & Geometric Computation | P2 | `NEW_FAMILY` | `V8, V4` | No existing race coverage (distinct from `N03` SpMV, `SP01/02`) |

> **Literature provenance note:** External Generation IV directive arXiv IDs were not bundled in this local workspace/prompt, so no arXiv IDs were fabricated. Every entry is marked `cited_reference_not_yet_independently_reproduced`; repo-recorded refs (`arXiv:2411.05239`, `arXiv:2505.16932`, `arXiv:2506.10935`, `arXiv:2610.26742`, `OCP MX v1.0 (2023)`) are preserved as cited-not-yet-reproduced context.

## Grand Challenges (`GC01–GC05` + `GC-A..GC-J`)

Existing `GC01–GC05` (`challenges/grand_challenges.json`) and staged `ML118/ML119` (`challenges/grand_challenges_ml118_ml119.json`) are referenced unchanged. All `GC-A..GC-J` carry `best_known_improvement: null` and `certified_lower_bound: null`.

| GC ID | Theme | Linked Families | Verifiers | Status |
|---|---|---|---|---|
| `GC-A` | Exact High-Precision Matmul via Low-Precision HW & Integer-Exact Microscaling | `G4-01, G4-11` (`ML036–040, ML108, ML127`) | `V1` | `verifier_extension_needed` |
| `GC-B` | Certified Unbiased Sparse & Stochastic Backprop | `G4-02` (`ML045, ML088`) | `V2, V1` | `verifier_extension_needed` |
| `GC-C` | Recurrent Speculative Decoding & Exact State Recovery | `G4-03` (`ML070, ML090, ML114`) | `V3, V7` | `verifier_extension_needed` |
| `GC-D` | Universal & Cache-Oblivious Attention (I/O Proofs) | `G4-04` (`A01, ML024, ML031`) | `V4` | `staged_infra_in_progress` |
| `GC-E` | Shared-Prefix End-to-End Training & Gradient Reuse | `G4-05` (`ML027, ML090, ML105, ML113`) | `V6, V8` | `staged_infra_in_progress` |
| `GC-F` | Distributed Matrix Optimisers (Muon/Shampoo/SOAP) | `G4-06` (`ML061–066, ML128`) | `V6, V1` | `staged_infra_in_progress` |
| `GC-G` | Lookup-Table Algebra & Ultra-Low-Bit Inference | `G4-07` (`ML005–007, ML108, ML126, ML127`) | `V5, V1` | `verifier_extension_needed` |
| `GC-H` | Peak-Memory-Bounded MoE Execution & Routing | `G4-08` (`ML081–084, ML124`) | `V6` | `staged_infra_in_progress` |
| `GC-I` | Lossless Cross-Tokenizer Speculative Decoding & Activation Compression | `G4-09, G4-10` (`LC01, ML058, ML090, ML114`) | `V2, V5, V7, V8` | `verifier_extension_needed` |
| `GC-J` | Sparse Query Coalescing, Multimodal Training & Geometric Convolutions | `G4-12, G4-13, G4-14` (`ML025, ML026, ML105, ML130, ML131, N03`) | `V4, V6, V7, V8` | `verifier_extension_needed` |

## Verifier Dependencies (`V1–V8`)

| ID | Capability | Status | Existing Repo Anchors |
|---|---|---|---|
| `V1` | Bounded-error & low-precision slice / microscaling arithmetic | Extension needed | `SBEAN-EXT-01/03`, `BitwiseCircuit.lean`, `QuantizedLinear.lean` |
| `V2` | Finite-measure expectation & unbiasedness (`E[g_hat] = g`) | New verifier needed | `P-CAP-07` / `BLOCKED-SR-MEASURE` (`ML045`) |
| `V3` | Recurrent state-space & associative-scan rollback equivalence | New verifier needed | `SBEAN-EXT-04` (`ML070`) |
| `V4` | Parametric & universal cache-oblivious proof track | Prototype (not prod) | `checkers/bean/parametric.py`, `PilotTheorems.lean`, `SBEAN-EXT-05` |
| `V5` | Lossless codec bijection & lookup-table algebra | Extension needed | `BitwiseCodec.lean` (`LC01`) |
| `V6` | Memory-bounded multi-rank collective & optimiser schedules | Extension needed | `JointCommComputeSchedule.lean`, `CommunicationSchedule.lean`, `CoupledHierarchySchedule.lean` |
| `V7` | Cross-tokenizer automaton & dynamic query-coalescing masks | Extension needed | `DynamicMaskCover.lean`, staged `ML105 v2` |
| `V8` | Sparse-conv, geometric & heterogeneous multimodal training DAGs | Extension needed | `GraphElimination.lean`, `FusionRematDAG.lean`, `MemorySchedule.lean` (`ML129`) |
