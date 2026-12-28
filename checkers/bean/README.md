# Race to Zero · Bean Adapter and Strict Verification Boundary

This directory pins upstream Bean and CuBeans revisions and provides a bounded JSON-to-template adapter (`adapter.py`) with a **fail-closed** `verify_with_bean_strict` wrapper.

## Pinned Upstream Dependencies

Exact pins live in [`upstream_pins.json`](upstream_pins.json):

| Dependency | Repository | Commit | Date | Licence | Notes |
|---|---|---|---|---|---|
| Bean | `Chokyotager/Bean` (`v0.4.0`) | `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` | 2026-12-25 | MIT | Verifier mode `strict_v1`; requires `leanprover/lean4:v4.36.0` |
| CuBeans | `Chokyotager/CuBeans` | `1e50b009b4e177789c77592bb48b115f80156b9e` | 2026-12-25 | MIT | Evolutionary optimizer (`PT-EMC` + `MAP-Elites`); 18 `specs/attention/` specs, 8 `specs/gemm/` specs |

Per CuBeans `DESIGN.md`, **Bean** (language, compiler, `strict_v1` verifier, autodiff) is strictly separated from **CuBeans** (PT-EMC, MAP-Elites, kernel library, dispatch).

## Host Toolchain Gap (`4.14.0` vs `v4.36.0`)

- Observed host Lean: **`4.14.0`**
- Pinned Bean `v0.4.0` requirement: **`leanprover/lean4:v4.36.0`**
- Observed host `beanc`: **not installed**
- Observed host CuBeans: **not installed**

Because `beanc` is absent and host Lean `4.14.0` does not match `v4.36.0`, `verify_with_bean_strict(...)` **always fails closed** with `status="unavailable"`, `verified=False`, and `downgraded=False`. It never falls back to non-strict compilation and never fakes success.

## Supported Reviewed Templates

`adapter.lower_plan(template, raw_input)` accepts only bounded, duplicate-key-free, finite JSON conforming to an allowlisted schema:

| Template | Race | Purpose | Changes Work Metric? | Timing Only? |
|---|---|---|---|---|
| `a01_causal_tile` | `A01` | Causal SDPA training tile plan (`fwd` + `dQ`/`dK`/`dV`, BF16, recompute/workspace checks) | Yes (requires Lean proof) | No |
| `m01_gemv_sched` | `M01` | Streaming GEMV schedule plan (workspace & launch caps) | **No** | **Yes** |
| `m02_gemm_sched` | `M02` | Training GEMM schedule projection (`fwd` + `dX` + `dW`, scratch & shared-memory caps) | **No** (modelled temp bytes reported unverified) | **Yes** |
| `m03_ternary_dag` | `M03` | Bounded straight-line add/sub DAG (acyclicity, op count, coefficient magnitude, peak live registers) | Yes (requires Lean proof) | No |

### Explicitly Rejected Inputs

The adapter rejects:
- Raw uploaded `.bean`, `.gbean`, `.cbean`, `.lean`, `.olean`, `.cu`, `.hip`, `.py`, `.so`, `.o`, `.a`, `.dll`, `.dylib`, `.ptx`, `.cubin`, `.sh`, `.exe` files or references
- Duplicate JSON keys, non-finite numbers (`NaN`, `Infinity`), null bytes, excessive byte size/nesting/array lengths/integer ranges
- Arbitrary externs, imports, tactics, plugins, custom initialisers, host hooks, callbacks, compiler flags, paths/URLs, oracles, certificates, and cache blobs

## Why Compilation ≠ Proof

A successful Bean compile — or even a terminating lowered program — **never proves correctness or safety**:

1. Bean's verification report (`strict_v1`) explicitly places the parser, downstream compilers (CUDA/HIP/LLVM/ptxas), target hardware behavior, and floating-point assumptions inside the trusted computing base.
2. Operator capsules (`.cbean`) place host preparation hooks outside the proof boundary.
3. Real-arithmetic proofs do **not** establish bitwise floating-point equivalence.
4. Race to Zero requires an independent, pinned Lean proof replay over the exact frozen task contract before any record can be awarded.
