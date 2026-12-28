# Upstream Requirements for Bean & CuBeans

Living, prioritised handoff list for upstream `Chokyotager/Bean` (`bean-lang==0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) and `Chokyotager/CuBeans` (`cubeans==0.1.0a1`, commit `1e50b009b4e177789c77592bb48b115f80156b9e`). No edits were made to either upstream repository.

Ranked by how many of the **144 proposed Race to Zero catalogue families** each item unblocks or strengthens.

## Priority 0 — Bugs & Verified Blockers

| # | Target | Observed Issue | Families Affected | Workaround / Verification Impact |
|---|---|---|---|---|
| 1 | **Bean** (`bean_cbean.py:1474`) | `verify_cbean_strict(..., verify_leaves_strict_v1=True)` crashes with `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'`. | **All training/multi-stage `.cbean` families (~35+)** incl. `A01`, `M02`, `F01`, `C08` | `verify_sbean_strict` keeps `verify_hybrid_plan=True` and fails closed (`status="failed"`). Blocks verified multi-stage fwd+bwd capsules. |
| 2 | **Bean** (packaging) | PyPI wheel `bean-lang==0.5.3` omits `lean/` Lake workspace (`LEAN_DIR` missing). | All `strict_v1` users (144) | Must clone `Chokyotager/Bean` at pinned commit and build `Bean.Verified` + `Bean.Verified.CBean` separately with `leanprover/lean4:v4.36.0`. |
| 3 | **Bean** (`bean_verify_strict.py`) | `verify_alg_src_strict` raises `"Unsupported Alg stmt in strict_v1: ParStmt"`. | All `ParStmt` algorithmic kernels | `sbean.py` routes `ParStmt` programs to `verify_ml_strict` (`BeanCert.strict_ml_correct`), which passed on `M03`. |
| 4 | **Race to Zero / Bean** (`M02` probe) | Genuine `M02` fwd + `dX` + `dW` `gbean_v2` capsule compiles cleanly in `bean-lang==0.5.3`, **but** `M02-2` (`M=2048, K=4096, N=11008`) has `76,021,760` declared elements > default `max_tensor_elements = 67,108,864`. `challenges/M02/v1/` omitted honestly until Complexity Class `M` limits are adopted. | Large-tensor ML families (`M02`, `A01`, `F03`, `P06`, etc. — ~20+) | Needs contract Complexity Class `M`/`L` backed by cgroup/container RSS caps plus fix #1. |
| 5 | **Race to Zero / Bean** (`M01` probe) | `m01_gemv_ref(W: bf16[M, K], x: bf16[1, K]) -> (y: bf16[M])` parses/typechecks cleanly, **but** `bean_ast` rejects integer literals in `par row in 0..4096` and rejects `par row in 0..M` with concrete `[4096, 4096]`; `problems.json` uses `{"out","in"}` rather than `{"M","K"}` and `sbean.py` only injects case dims for `cbean`. `challenges/M01/v1/` omitted honestly. | Constant-shape / decode kernels (`M01`, `M03`, etc.) | Support integer-literal `par` bounds upstream in Bean, and inject normalised race case dims into `#@kind bean` resource bounds. |
| 6 | **Bean / Lean 4** (runtime isolation) | Lean 4 multi-GB virtual thread arenas trigger `EAGAIN` / `failed to create thread` under POSIX `RLIMIT_NPROC`, `RLIMIT_AS` (8 GiB), and `RLIMIT_DATA` (4 GiB). | All `strict_v1` deployments | Use `RLIMIT_CPU` + `RLIMIT_FSIZE` + subprocess timeout locally; require cgroups/container RSS + PID caps in production workers. |

## Priority 1 — Missing Language & Verification Primitives (by Catalogue Coverage)

| # | Missing Primitive | Approx. Families Unlocked | Discoverability & Verification Impact |
|---|---|---|---|
| 7 | **Verified floating-point / BF16 / softmax / LSE error bounds** (beyond real-arithmetic `FPRefinement` stubs) | **~60–80 ML families** (`A01`–`A08`, `F01`–`F05`, `D01`–`D08`, `B01`–`B06`, `Q01`–`Q08`) | Prevents claiming bitwise FP equivalence from real arithmetic; enables separate proved-error approximate races. |
| 8 | **General sparse CSR/CSC/COO & cache-movement cost model** (block transfers, row permutations) | **~15–20 families** (`N03`, sparse attention, graph algorithms) | Enables expressive sparse reordering, blocking, and transfer-cost proofs directly in Bean rather than custom JSON schemas. |
| 9 | **Verified `ScanSort` / `SortExpr` & bounded `WhileTileStmt` termination bridge** | **~15–20 families** (sorting networks `O02`, top-k, radix sort, adaptive sparse skipping, iterative solvers) | Allows enabling `SortExpr` and constant-`max_iters` `WhileTileStmt` inside `.sbean` positive allowlist. |
| 10 | **Complex arithmetic / FFT primitives** | **~6–10 families** (spectral/FFT, RoPE/signal transforms) | Unlocks exact/bounded-error transform factoring (Cooley–Tukey / Rader / Winograd) without manual real/imag boilerplate. |
| 11 | **First-class `ScheduleIR` strict schema + declarative zero-code data transforms** | **All schedule & training families** (`M01`, `M02`, `A01`, etc.) | Replaces opaque `prepare_hook` / `custom_inits` with side-effect-free registered transforms charged honestly to cost. |
| 12 | **Stateful bounded ask/tell controller profile for `.obean` meta-optimisers** | Cross-cutting (all 144 families) | Lets `.obean` v1 evolve richer stateful strategies natively without relying on a JSON wrapper + Python expression AST interpreter. |

## Priority 2 — CuBeans Search & Infrastructure

| # | Requirement | Impact |
|---|---|---|
| 13 | **CPU-only / pure-stdlib packaging option for `CuBeans` PT-EMC + MAP-Elites** (no mandatory CUDA/torch import at discovery time) | Allows reproducible CPU-only comparison of PT-EMC vs our 16 reference optimisers (`optimisers/library.py`). Currently `cubeans==0.1.0a1` is `not_installed_cpu_only`. |
| 14 | **Stable `strict_v1` certificate receipt binding** (canonical input SHA-256 + pinned Bean commit + Lean toolchain + core axiom list) | Simplifies direct cross-verification between `BeanCert.strict_ml_correct` and Race to Zero's independent task-contract Lean checkers. |
| 15 | **Content-addressed sub-DAG / lemma reuse** (no arbitrary filesystem imports) | Enables larger multi-stage discoveries (`M03-3` 64×128, fused transformers) within Complexity Classes `M`/`L`. |

## Priority 3 — Classical Algorithms `.sbean` / Bean Expressibility Gaps (42 Curated Draft Proposals)

Across the 42 curated classical-algorithm draft proposals (7 areas, `official_race_id: null`; see [`docs/ADR.md`](ADR.md), ADR-020), the following constructs are **not yet expressible cleanly in `.sbean` v1 / `bean-lang==0.5.3`**. Unsupported constructs remain explicit gaps—**never invent proofs, substitute toy stand-ins, or weaken the mathematics to fit Bean.**

| # | Missing Construct / Expressibility Gap | Representative Classical Proposals | Why Current `.sbean` / Bean Blocks It & Honest Impact |
|---|---|---|---|
| 16 | **Priority queues / mutable heaps** | Shortest paths, MST, event-driven scheduling, greedy codecs | `.sbean` lacks mutable indexed heap/decrease-key state with provable invariant and exact comparison/swap accounting. |
| 17 | **Dynamic & irregular graph traversal** | BFS/DFS frontiers, connected components, irregular sparse adjacency | Fixed dense tensor shapes and static loop bounds cannot yet express variable-length frontier queues or data-dependent neighbour degrees cleanly. |
| 18 | **Arbitrary-length strings crossing machine-word boundaries** | Substring search, edit distance, pattern matching, lexers/parsers | Word-crossing slices, unbounded byte buffers, and streaming boundary state fall outside fixed-shape numeric tensors. |
| 19 | **Opaque comparator callbacks for comparison sorting** | General sorting, partial ordering, custom-key selection | Higher-order callbacks/function pointers are forbidden in `.sbean` v1 for safety; requires declarative total-order primitives and verified compare-exchange accounting. |
| 20 | **Exact arbitrary-precision rationals** | Exact geometry, linear/rational solvers, exact simplex/pivoting | Fixed-width integer and real-stub types cannot represent unbounded numerator/denominator rationals with exact bit-cost charges. |
| 21 | **Variable-length bitstreams** | Huffman coding, LZ77, range / entropy coding | Bit-level append/peek cursors, variable-width prefix codes, and exact round-trip invertibility proofs lack native primitives. |
| 22 | **BVH / spatial tree ray traversal** | Ray tracing, collision detection, k-d / spatial acceleration | Recursive pointer-based trees and divergent ray-traversal stacks fall outside acyclic fixed-depth DAGs and bounded flat loops. |
| 23 | **General multi-iteration convergence loops** | Iterative solvers, clustering (e.g., `CL-10` E-Means research item), optimisation loops | Unbounded convergence termination lacks a verified fuel/measure bridge and separate `quality_at_fixed_budget` / `approximate_proved_bound` error-bound contracts. |
