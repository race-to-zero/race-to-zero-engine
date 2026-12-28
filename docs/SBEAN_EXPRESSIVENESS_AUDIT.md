# Race to Zero · `.sbean` v1 Expressiveness Audit

> **Founding Principle — Maximum Mathematical Expressiveness through The Bitter Lesson:**
> *Maximum freedom of mathematical expression, minimum authority over the execution environment.*

This audit compares **every** primitive and restriction of `.sbean` v1 ([`checkers/bean/sbean.py`](../checkers/bean/sbean.py)) against installed **`bean-lang==0.5.3`** (`bean_ast`, `bean_typecheck`, `bean_cbean`, `bean_verify_strict`) and pinned **`CuBeans`** (`1e50b009b4e177789c77592bb48b115f80156b9e`, `cubeans==0.1.0a1` — not installed locally; only metadata recorded in [`checkers/bean/upstream_pins.json`](../checkers/bean/upstream_pins.json) is cited).

No restriction is excused merely because it is convenient today, and no security gate is weakened before an equal or stronger resource control exists.

---

## 1. Expressiveness vs Authority

| May EXPRESS (Mathematical Freedom) | May NEVER ACCESS (Execution Authority) |
|---|---|
| Pure integer, fixed-point, and declared floating-point arithmetic (`BinOp`, `UnaryOp`) | Filesystem, network, URIs (`file://`, `http://`, `https://`), path traversal (`..`) |
| Arbitrary CSE, DAG reuse, signed-digit factoring, algebraic reformulation | Shell commands, dynamic loaders, compiler flags (`--allow-`, `--no-verify`, `-Xptxas`) |
| Sparsity, predication, masking, clamping, safe indexing, gathers, permutations | Unverified vendor binaries / opaque externs (`MegaExternNode`, `cublaslt_gemm`, `custom_c_abi`) |
| Loop tiling, fusion, reductions, prefix scans, outer products, block scaling | Host hooks outside the proof (`prepare_hook`, `custom_inits`, `init_kind: "custom"`) |
| Low-precision pack/unpack, quant/dequant, bitwise ops, popcount | Inline assembly / CUDA / PTX (`__asm__`, `asm`, `__global__`, `__device__`, `ptx`) |
| Multi-stage forward + backward DAGs (`gbean_v2` stages, acyclic) | Unchecked assumptions (`assume`, `AssumeClause`), oracles (`OracleDecl`, `OracleCallExpr`), randomness (`RandExpr`), `NaN`/`Infinity` |
| Alternative precision / recomputation strategies under versioned contracts | Secrets, credentials, GPU controllers, worker environment variables, arbitrary Python imports |

---

## 2. Observed Upstream Facts (`bean-lang==0.5.3` & Lean `v4.36.0`)

Verified directly against installed `bean-lang==0.5.3` and pinned commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`:

- **`bean_ast` dataclasses (35 non-abstract/non-token classes checked)**:
  - **28 allowed** in `ALLOWED_BEAN_AST_NODES`.
  - **5 explicitly rejected**: `OracleDecl`, `OracleCallExpr`, `AssumeClause`, `RandExpr`, `AbsentExpr`.
  - **2 excluded by omission from positive allowlist**: `WhileTileStmt`, `SortExpr`.
- **`bean_typecheck.SUPPORTED_DTYPES` (11)**: `bf16`, `f16`, `f32`, `f4e2m1x2`, `f8e4m3`, `f8e5m2`, `i32`, `i4x2`, `i8`, `u32`, `u8`.
- **`bean_typecheck.SUPPORTED_BIN_OPS` (32)**: arithmetic, comparisons, boolean, bitwise, shifts, `floordiv`, `mod`, `pow`, `min`, `max`, `quant_*`, `dequant*`, `pack_f4e2m1x2`, `pack_i4x2`, `straight_through`.
- **`bean_typecheck.SUPPORTED_UNARY_OPS` (42)**: arithmetic, casts, math intrinsics (`exp`, `expm1`, `log`, `log1p`, `logsigmoid`, `rsqrt`, `sigmoid`, `softplus`, `sin`, `cos`, `tanh`, `erf`), `lift_lse`, `stop_grad`, `popc`, `e8m0_scale`, `unpack_f4_hi/lo`, `unpack_i4_hi/lo`, `isfinite`/`isinf`/`isnan`.
- **`bean_cbean.VALID_CAPSULE_EXTERN_KINDS` (5)**: `cublaslt_gemm`, `cusparselt_matmul`, `custom_c_abi`, `cute_kernel`, `flash_attn_ext`.
- **`bean_cbean.VALID_STATE_INITS` (4)**: `copy`, `custom`, `ones`, `zeros`.
- **Observed `bean-lang==0.5.3` upstream bugs & gaps**:
  1. **Upstream `cbean` bug (`bean_cbean.py:1474`)**: `verify_cbean_strict(..., verify_leaves_strict_v1=True)` crashes with `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'`. Our `verify_sbean_strict()` keeps `verify_hybrid_plan=True` and fails closed with `status: "failed"` rather than silently skipping hybrid verification.
  2. **Lean `strict_v1` split**: `bean_verify_strict.verify_alg_src_strict` rejects `ParStmt` (`"Unsupported Alg stmt in strict_v1: ParStmt"`), whereas `bean_verify_strict.verify_ml_strict` **passes** (`BeanCert.strict_ml_correct`, axioms `["Classical.choice", "Quot.sound", "propext"]`) on `SAMPLE_SBEAN_BEAN` and `m03_candidate_48ops.sbean` under `leanprover/lean4:v4.36.0` + built `Bean.Verified`.
  3. **POSIX rlimit incompatibility with Lean 4**: `RLIMIT_NPROC` (per-UID on Linux), `RLIMIT_AS` (even 8 GiB), and `RLIMIT_DATA` (4 GiB) trigger spurious `EAGAIN` / `failed to create thread` due to Lean 4's multi-GB virtual arena reservations per worker thread. Only `RLIMIT_CPU` and `RLIMIT_FSIZE` plus subprocess timeout work reliably inside POSIX `preexec_fn`; production workers must enforce RSS/PID caps via cgroups/container isolation.
  4. **PyPI wheel gap**: `bean-lang==0.5.3` omits the `lean/` Lake workspace; `BEAN_LEAN_DIR` must point to a pinned checkout built with `leanprover/lean4:v4.36.0`.
  5. **CuBeans (`1e50b009b4e177789c77592bb48b115f80156b9e` / `cubeans==0.1.0a1`)**: Per pins/API metadata only (no local install or clone), CuBeans separates evolutionary schedule search (PT-EMC + MAP-Elites, 18 `specs/attention/` and 8 `specs/gemm/` specs) from Bean's language/`strict_v1` verifier. CuBeans is **not** evaluated in `.sbean` v1 and remains unavailable CPU-only.

---

## 3. Primitive-by-Primitive Expressiveness Audit

Origin taxonomy: **`.sbean`** | **`Bean`** | **`verification infrastructure`** | **`current implementation`** | **`genuine security requirement`** | **`convenience`**.

| Feature / Primitive | Status in `.sbean` v1 | Origin | Why Restricted & Necessary? | Legitimate Discoveries Potentially Blocked | Safe Enablement Path | Alternative Representation? |
|---|---|---|---|---|---|---|
| `BeanProgram`, `Param`, `ParStmt`, `ForStmt`, `IfStmt`, `LetStmt`, `LetExpr`, `StoreStmt`, `BinOp`, `UnaryOp`, `VarRef`, `NumLit`, `IndexExpr`, `SliceRange`, `TupleExpr` | **Allowed** | — | Core pure math, CSE, tiling, control flow | None (subject to complexity caps below) | Already enabled; add contract-scoped complexity classes | Also expressible in JSON plan templates where schema exists |
| `MaskExpr`, `ClampExpr`, `SafeIdxExpr`, `GatherExpr`, `PermuteExpr` | **Allowed** | — | Sparsity, causal masking, safe indexing, layout permutations | None structurally; index-bounds proof needed per race | Already allowed in AST; Lean race checker must prove index safety | Bounded JSON permutation/tile schemas (N03, A01) |
| `TileFoldExpr`, `ContractExpr`, `ContractSp24Expr`, `OuterExpr`, `BlockScaleExpr`, `BitOpExpr`, `PopOpExpr`, `ScanFoldExpr` | **Allowed** | — | Fusion, tiling, 2:4 sparsity, block scaling, parallel scans, bit tricks | None in AST; `ScanFoldExpr` requires symbolic bound in `limits` | Allow per-race symbolic dims in `challenges/contracts` | Partial JSON templates only |
| `WhileTileStmt` (bounded `max_iters`) | **Blocked** (omitted from allowlist) | `.sbean` + `verification infrastructure` | Unbounded/dynamic termination & expanded-work analysis harder than `for` | Adaptive causal/sparse tile skipping, early-exit iterative solvers, variable-trip loops | Require constant `max_iters`, prove `max_iters * body_ops <= cap`, verify Lean termination measure | Unroll into fixed `ForStmt` + `IfStmt` mask (wastes AST nodes) |
| `SortExpr` | **Blocked** (omitted from allowlist) | `.sbean` + `current implementation` | Not yet audited for cost model / Lean `ScanSort` bridge | Top-k, radix/bitonic sorting, sparse reordering, median/percentile ops | Audit `Bean.Verified.ScanSort`, bound input length, add explicit cost metric | Sorting networks via `Min`/`Max` `BinOp` (O02) |
| `AbsentExpr` | **Blocked** | `.sbean` + `current implementation` | Optional/missing AST semantics not audited for silent omission | Conditional optional biases/masks, fused dropout-off variants | Explicit separate race version or `IfStmt` boolean flag | Explicit separate `bean` entrypoints per variant |
| `RandExpr` | **Blocked** | `genuine security requirement` + `verification infrastructure` | Non-determinism breaks exact reproducible Lean proofs | Stochastic rounding, randomized sketching, dropout training | Separate deterministic PRNG-seed contract with fixed counter-based hash (`Philox`) | Pass explicit deterministic noise tensor input |
| `AssumeClause` (`assume`) | **Blocked** | `genuine security requirement` | Unchecked assumptions let submitters smuggle false preconditions (`B = 0`, `D = 1`) | Exploiting real shape invariants (e.g., `D % 64 == 0`, aligned strides) | Never accept user `assume`; derive preconditions **only** from frozen contract | Hardcode or read verified contract dimensions |
| `OracleDecl` / `OracleCallExpr` | **Blocked** | `genuine security requirement` | Calls opaque external oracle outside math/proof boundary | None legitimate in pure algorithm discovery | Keep permanently banned; propose new primitive via reviewed PR | Express mathematically in Bean |
| `MegaExternNode` / `kind: "extern"` (`cublaslt_gemm`, `cusparselt_matmul`, `custom_c_abi`, `cute_kernel`, `flash_attn_ext`) | **Blocked** | `genuine security requirement` + `verification infrastructure` | External vendor kernels sit outside Lean proof and introduce unverified ABI/code | Hybrid fused pipelines mixing vendor GEMM with custom epilogues/unpackers | Separate trusted-ABI capsule tier with pinned library version, independent reference, and explicit TCB disclosure (never earn pure-proof records silently) | Express leaf kernel as pure `gbean_v2` |
| `prepare_hook`, `custom_inits`, `init_kind: "custom"` | **Blocked** | `genuine security requirement` | Arbitrary host Python hooks execute outside the Lean TCB | Offline weight packing, precomputed LUTs, rotated/swizzled static tables | Allow declarative, side-effect-free registered transforms (e.g., fixed transpose/pack op IDs) proved equivalent | Express pack/unpack inside `fwd_dag` (charged honestly!) |
| `schedule_ir` (non-null), `fallback_bean_spec` | **Blocked** | `current implementation` + `verification infrastructure` | Unreviewed nested schedule objects and fallback code strings widen parser attack surface | Joint algorithm + schedule co-design, SMEM swizzling, warp layout search | Add strict positive schema for `ScheduleIR` once `Bean` pins stabilize; separate schedule-only track | Separate CuBeans/schedule-search manifest |
| `cbean` `metadata` arbitrary keys | **Blocked** (4-key allowlist) | `convenience` + `genuine security requirement` | Prevent hidden hooks/notes/prompt-injection payloads | Richer human annotations, structured provenance | Keep prose outside `.sbean` (in GitHub issue / event log); keep capsule metadata strictly typed | Issue notes field |
| `cbean` `verify_leaves_strict_v1=True` | **Blocked at runtime** (`status="failed"`) | `Bean` (upstream `0.5.3` bug) | `bean_cbean.py:1474` accesses missing `hv.tile_strict_v1_passed` | Full machine-checked multi-stage `cbean` capsule verification | Pin patched Bean release (> `0.5.3`) once upstream fixes `MegaHybridVerifyResult` | Verify leaf `.sbean` `#@kind bean` programs individually |
| `cbean` mandatory `bwd_dag` on training races | **Enforced** | `genuine security requirement` (scientific validity) | Prevents forward-only savings from masquerading as training improvements | None valid for training; forward-only ideas belong in separate inference versions | Never waive for training races; open separate inference race if desired | Separate inference race ID |
| Integer literal loop bounds in `par p in 0..1` | **Blocked by parser** | `Bean` (`bean_ast` grammar) | `bean_ast` requires symbolic `IDENT` for `par` / `scan_fold` bounds | Concise constant-size straight-line DAGs without fake batch dim `B` | Upstream Bean grammar update OR dedicated straight-line syntax adapter | Add outer `par p in 0..B` with contract `B` bound (used in M03 corpus) |
| Alternative precision / `f8*` / `f4*` / `quant_*` / `straight_through` | **Allowed in AST** (contract-gated semantically) | `verification infrastructure` | `i32`/`bf16` contracts reject mismatched dtypes to prevent unapproved approximation | Quantized GEMM, FP8 attention, MXFP4/NVFP4 kernels, STE training | Separate versioned approximate races with proved error bounds | Explicit separate approximation race version |
| Symbolic loop bounds not in `limits["symbolic_dim_bounds"]` | **Blocked** (fail-closed) | `genuine security requirement` (DoS / resource bound) | Cannot statically bound expanded work of unknown symbol `Z` | Generic shape-polymorphic algorithms across arbitrary `N` | Inject concrete frozen case max dims from `challenges/registry/problems.json` per race | Instantiate shape-bounded versions per case |
| Floating-point bitwise equivalence from real arithmetic | **Disallowed claim** | `verification infrastructure` + `genuine security requirement` | Real-arithmetic proofs do not imply IEEE/BF16 rounding equivalence | Reordering reductions (`a + b + c`) where FP rounding changes slightly | Require `FPRefinement` / error-bound theorems + matched hardware numerical tests | Separate exact-integer vs bounded-error FP contracts |
| `verify_alg_src_strict` on `ParStmt` | **Rejected upstream** | `Bean` | `bean_verify_strict.verify_alg_src_strict` only accepts `ForStmt` alg IR | Using alg-only proofs on `ParStmt` kernels | Dispatch `ParStmt` to `verify_ml_strict` (implemented in `sbean.py`!) | Express pure sequential alg in `ForStmt` |
| Inline `__asm__`, `asm`, `__global__`, `__device__`, `ptx`, `import`, `#include`, URIs, flags | **Blocked** | `genuine security requirement` | Arbitrary native code, memory corruption, sandbox escape, unverified vendor instructions | Hand-written PTX intrinsics / tensor-core MMA micro-kernels | Permanently banned in `.sbean`; new hardware intrinsics enter only as reviewed Bean AST primitives | Add typed AST intrinsic upstream in pinned Bean |
| Non-finite literals (`NaN`, `Infinity`, `-Infinity`) | **Blocked** | `genuine security requirement` | Silent masking/poisoning breaks numerical contracts | Explicit `isnan` / `-inf` causal softmax mask sentinel (`-1e30` works) | Allow sentinel via typed `MaskExpr` / finite `-1e30` or explicit `neg_inf` AST constant | Use `MaskExpr` / finite sentinel as Bean examples do |
| Duplicate JSON keys in `capsule_json` | **Blocked** | `genuine security requirement` | Parser-differential attacks (security scanner sees first key, `json.loads` uses last) | None | Keep permanently banned | Canonical sorted unique JSON |
| Multi-file / cross-submission library reuse | **Blocked** (single-file `.sbean`) | `convenience` + `genuine security requirement` | Prevents hidden external imports and unhashed dependencies | Composing verified helper lemmas/sub-DAGs across discoveries | Content-addressed verified sub-DAG registry (`#@include sha256:...` — future) | Inline sub-DAG within complexity class budget |

---

## 4. Fixed Complexity Limits vs Proposed Submission Complexity Classes

Current fixed defaults in `challenges/contracts/races.json` (`32,768` bytes, `400` lines, nesting depth `16`, `2,048` AST nodes, `16` capsule stages, `8,192–1,000,000` expanded ops, `256 MiB` intermediates) work well for small tutorials (`m03_baseline_80ops`: **516** AST nodes; `m03_candidate_48ops`: **388** AST nodes), **but** can block larger real families (e.g., `M03-3` 64×128 ternary GEMV or multi-pass FlashAttention backward DAGs).

Recommended replacement: **versioned, contract-scoped Complexity Classes** backed by enforceable cgroup/container resource ceilings (CPU time, RSS, disk, PIDs, wall-clock timeout):

| Class | Target Use Case | Max Bytes | Max Lines | Max AST Nodes | Max Stages | Max Expanded Ops | Max Intermediates | Required Enforcement |
|---|---|---|---|---|---|---|---|---|
| **`S`** (pilot default) | Tutorials, M03-1 (16×32), small kernels | `32 KiB` | `400` | `2,048` | `16` | `10^6` (`8,192` for M03-1) | `256 MiB` | Pure-stdlib static gate + isolated `python3 -I` (30 s CPU) |
| **`M`** (launch races) | M03-2 (32×64), A01/M02 fused fwd+bwd capsules | `128 KiB` | `1,600` | `8,192` | `32` | `10^7` | `1 GiB` | Isolated cgroup worker (120 s CPU, RSS + PID caps) |
| **`L`** (frontier research) | M03-3 (64×128), full multi-layer operator graphs, large algebraic factorings | `512 KiB` | `6,400` | `32,768` | `64` | `10^8` | `4 GiB` | Dedicated reviewed disposable worker + operator approval + fair-share budget |

**Rule:** Never raise a race's class limit globally or drop a static check until the corresponding cgroup/container runtime cap is tested and active.

---

## 5. Restriction-Removal Roadmap

| Horizon | Change | Prerequisite Safety Control |
|---|---|---|
| **Short-term (next sprint)** | 1. Fix `cbean` `verify_leaves_strict_v1` once upstream Bean > `0.5.3` patches `MegaHybridVerifyResult.tile_strict_v1_passed`.<br>2. Inject frozen `challenges/registry/problems.json` case dims into `bean` resource analysis (not just `cbean`).<br>3. Add strict positive schema for `ScheduleIR` so schedule search can live cleanly alongside algorithmic `.sbean`.<br>4. Adopt `S` / `M` / `L` complexity classes in `challenges/contracts/`. | Upstream commit pin + regression corpus tests + active cgroup RSS/PID worker template. |
| **Medium-term (pilot v1 → v2)** | 1. Enable `WhileTileStmt` with mandatory constant `max_iters` and Lean termination check.<br>2. Enable `SortExpr` bridged to `Bean.Verified.ScanSort`.<br>3. Enable declarative, zero-code host data transforms (registered pack/transpose IDs charged to cost).<br>4. Add separate versioned approximate-arithmetic races (`fp8`, `fp4`, `straight_through`) with proved error bounds.<br>5. Add deterministic counter-based PRNG primitive replacing raw `RandExpr`. | Sound Lean theorem per primitive + updated positive allowlist + matched independent numerical reference. |
| **Long-term (multi-race platform)** | 1. Content-addressed verified sub-DAG reuse (no arbitrary paths/imports).<br>2. Separate trusted-ABI hybrid extern tier with pinned vendor library hashes, isolated runners, and explicit TCB disclosure (distinct from pure-proof records).<br>3. Support constant-bound `par`/straight-line grammar upstream in Bean. | Two-reviewer governance, reproducible signed supply-chain manifests, and independent multi-operator replication. |

---

## 6. Measuring Expressiveness Empirically

See [`search/expressiveness_bench.py`](../search/expressiveness_bench.py) for a reproducible, CPU-only Bitter Lesson benchmark on exact `M03-1` (`y = Wx`, 16×32 matrix from `RaceToZero.M03.m03W`) comparing:
- **Tier A (`restricted_template`)**: row-private trees (theoretical minimum = `80` ops).
- **Tier B (`sbean_cse_straightline`)**: arbitrary cross-row pairwise CSE + DCE.
- **Tier C (`sbean_expressive_factoring`)**: signed-digit negation reuse + multi-term algebraic factoring + CSE + DCE.
- **Tier D (`upstream_cubeans_probe`)**: real CuBeans availability probe (honestly reports `unavailable` CPU-only).

Every tier uses the exact same proposal budget and independent symbolic matrix verifier (`M == W`). Run:

```bash
python3 -m search.expressiveness_bench --seed 42 --budget 40 --markdown
```
