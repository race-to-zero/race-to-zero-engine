# Race to Zero · Bean Adapter and Strict Verification Boundary

This directory pins upstream Bean and CuBeans revisions and provides a bounded JSON-to-template adapter (`adapter.py`) with a **fail-closed** `verify_with_bean_strict` wrapper.

## Pinned Upstream Dependencies

Exact pins live in [`upstream_pins.json`](upstream_pins.json):

| Dependency | Repository / PyPI | Commit | Date | License | Notes |
|---|---|---|---|---|---|
| Bean | `Chokyotager/Bean` (`v0.5.3`) / `bean-lang==0.5.3` | `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` | 2026-12-25 | MIT | Pure stdlib wheel (`dependencies = []`), CLI `beanc = beanc:main`, verifier mode `strict_v1`, requires `leanprover/lean4:v4.36.0` |
| CuBeans | `Chokyotager/CuBeans` / `cubeans==0.1.0a1` (`not_installed_cpu_only`) | `570a9ce2dcc81889913fdd00e5ddeadc2eee25cf` | 2026-12-29 | MIT | Evolutionary optimizer (`PT-EMC` + `MAP-Elites`, incl. PR #1 sign fix, PR #2 `pareto_front(fidelity=...)`, PR #3 failed-proposal replica guard); 18 `specs/attention/` specs, 8 `specs/gemm/` specs |

Per CuBeans `DESIGN.md`, **Bean** (language, compiler, `strict_v1` verifier, autodiff) is strictly separated from **CuBeans** (PT-EMC, MAP-Elites, kernel library, dispatch).

## Host Toolchain Status (`bean-lang==0.5.3` vs Lean `4.14.0` / `v4.36.0`)

- Installed PyPI package: **`bean-lang==0.5.3`** (`beanc 0.5.3`, zero dependencies)
- Observed host Lean: **`4.14.0`**
- Pinned Bean `v0.5.3` requirement: **`leanprover/lean4:v4.36.0`** (`bean/lean/lean-toolchain`)
- Bean `lean/` Lake workspace in PyPI wheel: **not bundled** (`BEAN_LEAN_DIR` must point to a pinned Bean checkout)
- Observed host CuBeans: **not installed** (`not_installed_cpu_only`)

Confirmed `beanc compile` subcommand options in `0.5.3`: `--verify-strict` (`strict_v1`), `--allow-structural-dsl-cert`, `--check-lean`, `--fp-contract {auto,exact,ieee,mixed,fast}`, `--hw-contract {auto,cpu,cuda,rocm_cdna,rocm_rdna}`, `--targets`, `--sched`, `--auto-sched`, `--zero-spill`, `--max-spill-bytes`, `--cuda-arch`, `--out-dir`, `--opt`.

Because host Lean `4.14.0` does not match `v4.36.0` and the `lean/` Lake workspace is absent from the wheel, `verify_with_bean_strict(...)` **always fails closed** with `status="unavailable"`, `verified=False`, `downgraded=False`, `beanc_installed=True`, `bean_version="0.5.3"`, and `lean_version_mismatch=True`. It never falls back to non-strict compilation and never fakes success.

## Supported Reviewed Templates

`adapter.lower_plan(template, raw_input)` accepts only bounded, duplicate-key-free, finite JSON conforming to an allowlisted schema:

| Template | Race | Purpose | Internal CPU Typecheck | Changes Work Metric? | Timing Only? |
|---|---|---|---|---|---|
| `a01_causal_tile` | `A01` | Causal SDPA training tile plan (`fwd` + `dQ`/`dK`/`dV`, BF16, recompute/workspace checks) | Not enabled (needs reviewed fwd+bwd emitter) | Yes (requires Lean proof) | No |
| `m01_gemv_sched` | `M01` | Streaming GEMV schedule plan (workspace & launch caps) | `bean_ast` + `bean_typecheck` on internal `bf16` semantics-only template (NOT a proof) | **No** | **Yes** |
| `m02_gemm_sched` | `M02` | Training GEMM schedule projection (`fwd` + `dX` + `dW`, scratch & shared-memory caps) | Not enabled (needs reviewed fwd+dX+dW emitter) | **No** (modeled temp bytes reported unverified) | **Yes** |
| `m03_ternary_dag` | `M03` | Bounded straight-line add/sub DAG (acyclicity, op count, coefficient magnitude, peak live registers) | `bean_ast` + `bean_typecheck` on internal `i32` DAG template (NOT a proof) | Yes (requires Lean proof) | No |

### Safe Bean (`.sbean` v1)

Race to Zero also accepts bounded `.sbean` v1 files (see [`SBEAN_SPEC.md`](SBEAN_SPEC.md) and [`sbean.py`](sbean.py)) for both pure `#@kind bean` programs (explicit positive AST allowlist `ALLOWED_BEAN_AST_NODES`) and safe `#@kind cbean` operator capsules (explicit positive JSON allowlist, mandatory non-empty `bwd_dag` whenever `challenges.contracts` sets `requires_backward: true`). Resource bounds are enforced by `analyze_sbean_resources()`, and `verify_sbean_strict()` executes pinned `bean_verify_strict` inside an isolated `python3 -I` subprocess only when `bean-lang==0.5.3`, `elan` `leanprover/lean4:v4.36.0`, and the pinned Bean `lean/` workspace are all available (failing closed with `status="unavailable"` otherwise). Raw `.bean`, `.cbean`, `.gbean`, `.lean`, and `.cu` uploads remain strictly rejected.

Shared conformance fixtures live in `challenges/corpus/sbean/`.

```bash
python3 -m checkers.bean.sbean check challenges/corpus/sbean/m03_candidate_48ops.sbean
```

### Explicitly Rejected Inputs

The adapter rejects:
- Raw uploaded `.bean`, `.gbean`, `.cbean`, `.lean`, `.olean`, `.cu`, `.hip`, `.py`, `.so`, `.o`, `.a`, `.dll`, `.dylib`, `.ptx`, `.cubin`, `.sh`, `.exe` files or references
- Duplicate JSON keys, non-finite numbers (`NaN`, `Infinity`), null bytes, excessive byte size/nesting/array lengths/integer ranges
- Arbitrary externs, imports, tactics, plugins, custom initializers, host hooks, callbacks, compiler flags, paths/URLs, oracles, certificates, and cache blobs

## Why Compilation ≠ Proof

A successful Bean compile or typecheck — or even a terminating lowered program — **never proves correctness or safety**:

1. Bean `0.5.3` `METADATA`/README still documents `docs/VERIFICATION_REPORT.md` as covering `strict_v1` proofs (`ALLOWED_LEAN_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}`) and its trusted computing base: parser, downstream compilers (CUDA/HIP/LLVM/ptxas), target hardware behavior, and floating-point assumptions.
2. Operator capsules (`.cbean`) place host preparation hooks outside the proof boundary.
3. Real-arithmetic proofs do **not** establish bitwise floating-point equivalence.
4. Race to Zero requires an independent, pinned Lean proof replay over the exact frozen task contract before any record can be awarded.
