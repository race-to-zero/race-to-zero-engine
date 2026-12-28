# Race to Zero · Benchmark & Upstream Source Inventory

This inventory maps Race to Zero's launch-pilot and next-priority families to public upstream benchmark sources, records exact verification status for licences and commit pins, and outlines high-value non-ML families for expansion.

> **Important status:** All 144 catalogue families remain `draft` with `record_enabled: false` and `dispatch_enabled: false`. Listing an upstream source here does **not** assert licence clearance, mathematical equivalence, Bean/CuBeans adapter support, or permission to import scripts.

## 1. Verification Status of Primary Upstream Sources

| Source ID | Upstream Repository / Dataset | Licence Status | Revision Pin | Verification Basis & Caveats |
|---|---|---|---|---|
| `cu` | `https://github.com/Chokyotager/CuBeans` | Reported as **MIT** in session briefing; **needs direct `LICENSE` inspection at pinned checkout** | Briefing pin: `99bbba880dfc271e740c230f0dfe268a6eadc125` (includes PR #1 `4b9441b0`/`9dfd6bf2` + `dd25878a` PT-EMC replica-exchange sign fix) | Briefing reports `specs/attention/` (18 `.bean` specs, including `gqa_flex_attn_bwd_dq.bean`, `dk`, `dv`, `fwd_lse`, and `gqa_flash_attn_fwd.bean`) and `specs/gemm/` (8 `.bean` specs). **Action required:** Inspect the exact repository tree, full filenames, `LICENSE`, `DESIGN.md`, Bean dependency pin, and PT-EMC adapter support directly before importing or citing individual specs in executable pipelines. Note also that web search during this session did not surface the exact `Chokyotager/CuBeans` URL in search indices; direct checkout/mirror verification is required. |
| `kb` | `https://github.com/ScalingIntelligence/KernelBench` | **MIT License** (verified via GitHub search result: `Copyright (c) 2023 Anne Ouyang, Simon Guo, Azalia Mirhoseini, Scaling Intelligence Lab, Stanford University`) | Unpinned — **needs upstream review** | Contains single operators, fused operators, and complete models. **Rule:** Split whole-model tasks into standalone operator contracts before admission; never admit arbitrary Python benchmark scripts onto checker or worker paths. |
| `tb` | `https://github.com/meta-pytorch/tritonbench` | **BSD 3-Clause License** (verified via GitHub search result) | Unpinned — **needs upstream review** | Useful for operator definitions and representative input shapes. Exact shapes, reference implementations, and commit SHA remain uninspected. |
| `fi` | `https://huggingface.co/datasets/flashinfer-ai/flashinfer-trace` | **Apache License 2.0** (verified via Hugging Face search result) | Unpinned — **needs upstream review** | Useful for inference workload shapes and input distributions. Exact dataset card, schema, split hashes, and revision SHA remain uninspected. |
| `gm` | `https://github.com/gpu-mode/reference-kernels` | **June 9 Researcher Reciprocity License** (verified via GitHub search result; Open RAIL adaptation) | Unpinned — **needs upstream review** | **LICENCE WARNING:** Contains AI training/fine-tuning/model-service reciprocity restrictions ("Researcher Reciprocity"). Do **not** assume Apache-2.0 compatibility or redistribute files/tests without explicit founder & legal review. Reference ideas and independently authored contracts may still be written cleanly from scratch. |

### Secondary Catalogue Sources (All Need Upstream Review)

The following sources appear in `challenges/registry/problems.json` (`references`) and have **not** been inspected for revision SHA, exact licence text, or item-level mapping during this session:

- ML / GPU frameworks & kernels: `lg` (`linkedin/Liger-Kernel`), `fl` (`fla-org/flash-linear-attention`), `ct` (`NVIDIA/cutlass`), `ao` (`pytorch/ao`), `pg` (`pyg-team/pytorch_geometric`), `nc` (`NVIDIA/nccl`), `sk` (`scikit-learn/scikit-learn`), `nn` (`PyTorch nn docs`), `op` (`PyTorch optim docs`), `on` (`ONNX operators`).
- General computing & scientific primitives: `cc` (`NVIDIA/cccl`), `pb` (`cmuparlay/pbbsbench`), `ga` (`sbeamer/gapbs`), `ra` (`LLNL/RAJAPerf`), `la` (`LAPACK`), `sc` (`scipy/scipy`).

## 2. Pilot & Next-Priority Family Mapping

All fields below match `challenges/registry/problems.json` verbatim.

| Family ID | Title | Domain | Phase | Cases | Registry `reference_ids` | Proposed Work Unit | Observed / Briefing Upstream Mapping | Draft Spec Status |
|---|---|---|---|---:|---|---|---|---|
| `A01` | Causal SDPA training | Machine learning | `launch_benchmark` | 6 | `cu`, `fi` | Scalar multiply-adds in all scored contractions including padding and recomputation | Briefing cites CuBeans `specs/attention/` (18 specs: `gqa_flex_attn_bwd_dq.bean`, `dk`, `dv`, `fwd_lse`, `gqa_flash_attn_fwd.bean` — direct verification needed); FlashInfer Trace (`fi`) for workload shapes; PyTorch SDPA backward reference (FlashAttention logged separately). | `challenges/specs/drafts/A01.json` (draft, blocked) |
| `M01` | Streaming GEMV for decoding | Machine learning | `launch_benchmark` | 2 | `ct`, `gm` | `null` (**timing only**) | `ct` (CUTLASS) and `gm` (GPU MODE — reciprocity licence warning above) listed as research leads; PyTorch `torch.mv` reference with L2 weight rotation. Direct CuBeans GEMV coverage uninspected. | `challenges/specs/drafts/M01.json` (draft, timing-only, blocked) |
| `M02` | GEMM training projection | Machine learning | `launch_benchmark` | 2 | `ct`, `gm` | Temporary tensor bytes read and written under a scratch cap | Briefing cites CuBeans `specs/gemm/` (8 specs — filenames and backward coverage need direct inspection); `ct` and `gm` (licence review required) listed in registry; PyTorch `linear` (bias=None) + dX/dW reference. | `challenges/specs/drafts/M02.json` (draft, blocked) |
| `M03` | Fixed ternary GEMV | Machine learning | `backlog` | 3 | `ct`, `gm` | Binary additions and subtractions | No verified upstream exact-integer DAG benchmark mapped yet; tutorial `demo-ternary` anchors `M03-1` (16×32, 80 → 48). | `challenges/specs/drafts/M03.json` (draft, blocked) |
| `N03` | Sparse matrix times vector | General computing | `backlog` | 3 | `ra`, `sc` | Block transfers including reordering | `ra` (RAJAPerf) and `sc` (SciPy) listed as leads; tutorial `demo-spmv` anchors `N03-1` (64×64 as 8×8 blocks, 21 → 12 x-block reads only). | `challenges/specs/drafts/N03.json` (draft, blocked) |
| `A03` | Window plus prefix attention | Machine learning | `backlog` | 3 | `cu`, `fi` | Padded score slots evaluated | Candidate reuse of A01 mask-coverage checker; briefing cites CuBeans `specs/attention/` (`flex_attn` specs — needs upstream check for window+prefix equivalence) and `fi`. | `challenges/specs/drafts/A03.json` (draft, blocked) |
| `F02` | SwiGLU projection | Machine learning | `backlog` | 3 | `cu`, `lg` | Temporary reads and writes | `cu` and `lg` (Liger Kernel — uninspected) listed; `kb`/`tb` also relevant for fused MLP references after upstream review. | Not yet drafted |
| `F03` | Linear cross-entropy | Machine learning | `backlog` | 3 | `cu`, `lg` | Intermediate tensor bytes with a recomputation cap | `cu` and `lg` (uninspected) listed; needs chunked backward contract and log-sum-exp numerical model before drafting. | Not yet drafted |
| `S01` | Inclusive prefix sum | General computing | `backlog` | 3 | `cc` | Additions | `cc` (CCCL — uninspected) listed as reference lead; exact addition-network depth limit needed. | Not yet drafted |
| `O02` | Top-k network | General computing | `backlog` | 3 | `pb`, `cc` | Compare-exchanges | `pb` (PBBS) and `cc` (CCCL) uninspected; pure CPU-verifiable combinational contract. | `challenges/specs/drafts/O02.json` (draft, blocked) |
| `I01` | Image edge filters | General computing | `backlog` | 3 | `sc` | Binary additions and subtractions | `sc` (SciPy — uninspected) listed as lead; 3×3 Sobel dual-direction CSE is verifiable over exact integers. | Not yet drafted |

## 3. Provenance, Licensing, and Security Caveats

1. **Never execute imported scripts.** Upstream benchmark harnesses, notebooks, setup scripts, and test runners must **never** be executed on the Race to Zero checker, builder, or GPU worker paths. Extract only mathematical specifications, shapes, and independently verified reference definitions.
2. **Pin exact revisions before reuse.** Every borrowed workload shape, constant, or spec requires a full 40-character commit SHA (or immutable Hugging Face dataset revision hash), file path, copyright notice, and verified SPDX licence identifier.
3. **Preserve licence boundaries.** Original Race to Zero code, checkers, and schemas use **Apache-2.0**. Do not silently relicense MIT, BSD-3-Clause, or especially non-permissive/reciprocity-licensed material (notably `gpu-mode/reference-kernels` under the June 9 Researcher Reciprocity License). Retain notices for any approved permissive third-party component.
4. **Independently specify every reference.** Upstream kernels are comparison points and research leads, never ground truth. Each Race to Zero version freezes its own inputs, seeds, precision, reduction order, backward obligations, tolerances, exclusions, and independent checker.
5. **CuBeans & Bean proof boundary.** Even when CuBeans `.bean` specs are directly inspected and pinned, a successful Bean compile or schedule tune is insufficient on its own. Pin both Bean and CuBeans SHAs, inspect Bean's `VERIFICATION_REPORT.md`, verify strict flags, exclude untrusted host hooks, and disclose where formal verification ends and vendor compiler/hardware trust begins.

## 4. Recommended High-Value Non-ML Families

General computing comprises 44 of the 144 draft families (`challenges/registry/problems.json`), offering cheap CPU-only Lean verification, broad reuse outside ML accelerators, and zero GPU-access blockers for early community participation:

- **Sorting & Selection (`Ordering and compression`)**: `O02` Top-k network, `O03` Merge two sorted runs, and `O01` Median filter network — clean compare-exchange circuits where exact work reductions are clear and independent of hardware clocks (needs tractable Lean proof encoding beyond brute-force 0–1 enumeration for `N=64`).
- **Compression & Bit-Level Codecs (`Ordering and compression`)**: `O04` Integer bit packing (exact shift/mask DAGs over fixed-width words), `O05` Delta decoding, and `O06` Run-length encoding — widely deployed across storage, telemetry, and columnar databases with crisp exact-semantics checkers.
- **Rendering & Imaging (`Imaging and rendering`)**: `I01` Image edge filters (Sobel common-subexpression sharing), `I03` Small separable blur (line-buffer transfer model), and `I05` Bilinear resampling (fixed-point term sharing) — strong synergy with `M03`'s exact arithmetic DAG checker.
- **Numerical Solvers & Sparse Kernels (`Numerical and scientific computing`, `Scientific computing and signals`)**: `N03` Sparse matrix times vector (extends `demo-spmv`), `N01` Stencil sweep (space-time tiling), `N04` Triangular solve, `H01` Blocked Cholesky, and `H04` Conjugate gradient step — directly connect cache/memory-hierarchy work models to real HPC bottlenecks (`H01`–`H04` require careful floating-point vs structural proof boundaries).
- **Hardware & Layout Primitives (`Layout and hardware primitives`)**: `L03` Warp lane broadcast (shuffle synthesis), `L04` Bank-aware tile layout (bijective shared-memory address maps minimizing bank conflicts), `L05` Population count, `L06` Saturating integer addition, and `L01` Rectangular transpose — high real-world payoff across GPUs, CPUs, and FPGAs, with compact exact combinational or bijective proof obligations.

## 5. Immediate Next Steps Before Any Admission

1. Perform a read-only local checkout and inspection of `Chokyotager/CuBeans` at `99bbba880dfc271e740c230f0dfe268a6eadc125` (verify exact file listing under `specs/attention/` and `specs/gemm/`, `LICENSE`, and Bean compatibility).
2. Pin commit SHAs and record `LICENSE` text review for `ScalingIntelligence/KernelBench` (MIT), `meta-pytorch/tritonbench` (BSD-3-Clause), and `flashinfer-ai/flashinfer-trace` (Apache-2.0).
3. Record an explicit legal/founder policy decision on `gpu-mode/reference-kernels` (June 9 Researcher Reciprocity License) before touching any code or test data from that repository.
4. Pin upstream revisions and licences for the general-computing leads (`cc`, `pb`, `ga`, `ra`, `la`, `sc`) as each next-wave family moves from `backlog` to spec drafting.
