# ML Frontier Generation II — Public Research Backlog

Canonical machine-readable backlog: [`challenges/ml_frontier_gen2_backlog.json`](../challenges/ml_frontier_gen2_backlog.json)

## Baseline Catalogue (2026-12-30)

- **229 open races / 687 cases** (`640` assignable; `568/640` with verified same-version records, `72` remaining)
- **84 open ML Frontier races / 252 cases** (`241` assignable; `185/241` with verified records, `56` remaining)
- **14 `PROVEN_OPTIMAL` races / 44 formally optimal cases** (`A03`, `A04`, `A06`, `C05`, `ML051`, `ML061`, `ML062`, `P02`, `P03`, `P05`, `Q05`, `S04`, `V07`, `V08`)
- **16 remaining `ML*` roadmap drafts** (13 `research_draft`, 3 `needs_new_verifier`)

All existing open races, Wave E Batch 1 v2 upgrades (`ML024`, `ML031`, `ML032`, `ML053`, `ML065`, `ML066`, `ML081`, `ML085`), and `PROVEN_OPTIMAL` races are retained untouched with zero duplication.

## Ready Gen II Wave (Existing Pure-Core Lean 4.14.0 Verifiers — 12 Families / 36 Cases)

| ID | Category | Family | Verifier (`alg_block`) | Regimes (Accessible / Advanced / Frontier) |
|---|---|---|---|---|
| `ML101` | A. Matrix | Larger rectangular GEMM exact bilinear rank | `BilinearTensor` (`bilin_tensor`) | `<3,4,3>` / `<3,3,4>` / `<4,4,2>` |
| `ML102` | A. Matrix | Direct-sum & Kronecker matrix-product rank | `BilinearTensor` (`bilin_tensor`) | `<2,2,2>⊕<2,2,2>` / `<2,3,2>⊕<2,2,3>` / `(2×2)⊗(2×2)` |
| `ML103` | A. Matrix | Gram / SYRK symmetric matmul (`A·Aᵀ`) | `BilinearTensor` (`bilin_tensor`) | `3×3` / `4×3` / `4×4` upper triangle |
| `ML104` | A. Matrix | Joint 3-factor matrix-chain contraction & CSE | `ArithmeticCircuit` (`dag`) | `2×2×2×2` / `3×2×3×2` / `3×3×2×3` |
| `ML105` | B. Attention | Prefix-tree / radix attention mask cover | `DynamicMaskCover` (`dyn_mask_cover`) | 2-branch 16t / 4-branch 32t / 6-branch 48t |
| `ML106` | B. Attention | Attention-state merge & decoupled RoPE split-KV | `CoupledHierarchySchedule` (`hier_schedule`) | 2-split / 4-split RoPE+NoPE / 8-split heterogeneous |
| `ML107` | B. Attention | KV-cache compaction & defragmentation layout | `PermutationCache` (`perm_schedule`) | 16 / 32 / 64 blocks |
| `ML108` | C. Low-Prec | W4A8 / W2A16 asymmetric bit-plane linear circuits | `QuantizedLinear` (`quant_linear`) | `8×8 W2A16` / `12×12 W4A8` / `16×16 mixed` |
| `ML109` | C. Low-Prec | Fused Hadamard/Walsh rotation + quantized proj | `ArithmeticCircuit` (`dag`) | `N=8` / `N=16` / `N=32` |
| `ML110` | D. Training | LoRA joint fwd+bwd linear DAG (`dX, dA, dB`) | `FusionRematDAG` (`fusion_remat_dag`) | rank-1 / rank-2 / rank-4 multi-adapter |
| `ML111` | D. Training | Mixed-mode AD Jacobian elimination (transformer blocks) | `GraphElimination` (`graph_elim`) | RMSNorm+lin / SwiGLU / coupled GQA+SwiGLU |
| `ML112` | F. MoE/Dist | Overlapping TP+EP+PP+ZeRO-3 makespan | `JointCommComputeSchedule` (`comm_comp_schedule`) | 4-rank / 8-rank / 16-rank heterogeneous |

## Minimal General-Purpose Verifier Extensions (4 Families / 12 Cases)

- **`ML113`** (`FusionRematDAG`): deep 4L/8L/12L heterogeneous checkpointing & rematerialization under peak-byte budgets.
- **`ML114`** (`PolyDAGApprox`): add `gelu`, `silu`, `exp`, `log` rational/Taylor enclosure predicates for shared multi-output activation DAGs.
- **`ML115`** (`OddPolyDAGApprox`, Wave F #1): parity-tagged odd matrix polynomial orthogonalization (`ML061 v2` / `ML062 v2` / `ML063 v2`) closing the `const(1,1)` loophole.
- **`ML116`** (`ExactTilingSchedule` + `CoupledHierarchySchedule`): coupled token permute/unpermute + irregular grouped-GEMM tile packing.

## Honestly `verifier_blocked` Clusters

- **FP4/FP8 block-scaled & packing** (`ML036`, `ML037`, `ML039`, `ML040`) — needs `SBEAN-EXT-03` (`BlockScaledFloatDAG`).
- **Certified rounding / summation order / mixed-prec error budgets** (`ML030`, `ML033`, `ML043`, `ML044`, `ML046`, `ML060`, `ML068`) — needs `SBEAN-EXT-01` (`CertifiedErrorBudgetDAG`).
- **Rational (Padé/Zolotarev) orthogonalization & spectral Shampoo bounds** — needs `P-CAP-06`.
- **Online future-blind KV eviction & heterogeneous dynamic decode** (`ML092`) — needs `SBEAN-EXT-02` (`OnlineCausalSchedule`).
- **Data-dependent selective SSM scan** (`ML070`) — needs `SBEAN-EXT-04` (`AssociativeScanCircuit`).
- **Unbiased stochastic rounding** (`ML045`) — needs `P-CAP-07`.
- **Error-feedback gradient compression & whole-model dynamic inference** (`ML088`, `ML100`) — needs `SBEAN-EXT-06` & `P-CAP-11`.
- **First-class lower-bound certificates (`#@kind bound`) & parametric tracks (`GEN01`–`GEN05`)** — needs `SBEAN-EXT-05`.
