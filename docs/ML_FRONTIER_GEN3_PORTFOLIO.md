# ML Frontier Gen III Portfolio

**Purpose:** Sustain a deep, non-duplicate supply of scientifically meaningful, formally verifiable optimization challenges resistant to rapid saturation.

See machine-readable source: [ml_frontier_gen3_portfolio.json](file:///data/RaceToZero/repos/race-to-zero-engine/challenges/ml_frontier_gen3_portfolio.json).

## Deduplication & Anti-Saturation Design

- Audited against `challenges/open_races.json` (`ML001–ML111`, 237 races / 711 cases), `challenges/ml_frontier/roadmap.json` (100 Gen I families), and `challenges/ml_frontier_gen2_backlog.json` (24 Gen II entries incl. `ML101–ML112`).
- **19 genuinely distinct families (`ML113–ML131`)**: **15** reuse existing pure-core Lean 4.14.0 verifiers immediately; **4** require targeted verifier extensions (`ML116`, `ML121`, `ML128`, `ML129`).
- **Difficulty distribution:** 8 Competitive, 8 Frontier, 3 Grand Challenge (with Accessible warm-up Case 1s inside packages upon implementation).
- **Anti-saturation lesson from `JointCommComputeSchedule` audit:** 12/18 existing JCCS cases (`ML032-v2`, `ML084`, `ML085-v2`, `ML087`) match the trivial rank-work lower bound `max_r ceil(sum min_dur * slots / compute_slots)`. **Every future scheduling family (starting with `ML121` and `ML124`) MUST pass a strict positive gap check against relaxed work/critical-path lower bounds before activation.**

## Portfolio Summary (A–G)

| ID | Category | Focus | Tier | Verifier | Status |
|---|---|---|---|---|---|
| `ML113` | A. Attention / Long-Context | Shared-prefix radix-tree paged KV attention scheduling | Competitive | `MemorySchedule` | Portfolio ready |
| `ML114` | A. Attention / Long-Context | Speculative decoding tree-verification mask cover | Frontier | `DynamicMaskCover` | Portfolio ready |
| `ML115` | A. Attention / Long-Context | Hierarchical online-softmax attention-state merging DAGs | Competitive | `GraphElimination` | Portfolio ready |
| `ML116` | A. Attention / Long-Context | Exact deterministic FlashAttention backward reduction order | Frontier | `FusionRematDAG` | Extension needed |
| `ML117` | B. Matrix / Tensor | Winograd F(4x4,3x3) & F(6x6,3x3) minimal-addition transform circuits | Frontier | `ArithmeticCircuit` | Portfolio ready |
| `ML118` | B. Matrix / Tensor | Multi-output shared-operand Q/K/V GEMM bilinear rank | Grand Challenge | `BilinearTensor` | Portfolio ready |
| `ML119` | B. Matrix / Tensor | Joint forward+backward linear triplet `(XW, dYW^T, X^TdY)` rank | Grand Challenge | `BilinearTensor` | Portfolio ready |
| `ML120` | B. Matrix / Tensor | 2:4 structured-sparse GEMM exact recombination circuits | Competitive | `ArithmeticCircuit` | Portfolio ready |
| `ML121` | C. LLM Training / Inference | Zero-Bubble F/B/W pipeline scheduling under memory cap | Frontier | `JointCommComputeSchedule` | Extension needed |
| `ML122` | C. LLM Training / Inference | Joint LoRA forward+backward activation checkpointing DAG | Competitive | `FusionRematDAG` | Portfolio ready |
| `ML123` | C. LLM Training / Inference | KV-cache compaction & multi-layer sink/sliding eviction | Competitive | `MemorySchedule` | Portfolio ready |
| `ML124` | D. MoE / Distributed | Contention-limited MoE expert token-dispatch routing | Frontier | `CommunicationSchedule` | Portfolio ready |
| `ML125` | D. MoE / Distributed | Asymmetric AllReduce/ReduceScatter on heterogeneous clusters | Frontier | `CommunicationSchedule` | Portfolio ready |
| `ML126` | E. Quantization | Asymmetric INT4/INT2 group-quantized GEMV w/ zero-point circuits | Frontier | `QuantizedLinear` | Portfolio ready |
| `ML127` | E. Quantization | FP8/MXFP4 block-scale dequantization & rotation bit circuits | Competitive | `BitwiseCircuit` | Portfolio ready |
| `ML128` | F. Optimizers / AD | Higher-degree Muon/polar-factor odd polynomials (deg <= 15) | Grand Challenge | `CertifiedPolyApprox` | Extension needed |
| `ML129` | F. Optimizers / AD | Memory-bounded mixed-mode AD (`dim[v]` + `M_max` in Lean) | Frontier | `GraphElimination` | Extension needed |
| `ML130` | G. Recurrent / Diffusion / Other | DiT timestep feature-reuse & block-skip DAG | Competitive | `FusionRematDAG` | Portfolio ready |
| `ML131` | G. Recurrent / Diffusion / Other | Multimodal vision-audio-text heterogeneous SRAM scheduling | Competitive | `MemorySchedule` | Portfolio ready |

## Next Implementation Priority

1. Run `python3 -m tools.difficulty_audit` and relaxed lower-bound checks on every candidate before activation.
2. Implement first Gen III Lean-verified starter batch reusing live verifiers: **`ML117` (Winograd transforms)**, **`ML120` (2:4 sparse GEMM)**, **`ML122` (Joint LoRA F/B checkpointing)**, **`ML126` (Asymmetric INT4/INT2 GEMV)** — all target real ML workloads with massive open headroom.
3. Build targeted Lean verifier extensions for `ML128` (higher-degree `CertifiedPolyApprox`), `ML129` (`dim[v]` + `M_max` in `GraphElimination`), `ML116` (deterministic reduction order), and `ML121` (Zero-Bubble memory-capped JCCS).
4. Pair with `docs/PARAMETRIC_DISCOVERY_SPEC.md` (`#@kind alg_param`) and `docs/SBEAN_EXPRESSIVENESS_AND_ROADMAP.md` so discoveries generalize across instance sizes instead of saturating fixed shapes.
