# Race to Zero · Safe Bean (`.sbean` v1/v2) Expressiveness Audit

> **Permanent Principle:**
> *"Race to Zero must never inadvertently turn the limitations of its representation or verification machinery into assumptions about the limits of computation."*

This audit classifies **every** concrete primitive and restriction of Safe Bean (`.sbean` v1 & v2, [`checkers/bean/sbean.py`](../checkers/bean/sbean.py)) against installed **`bean-lang==0.5.3`** (`5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) and pinned **`CuBeans`** (`99bbba880dfc271e740c230f0dfe268a6eadc125`, `cubeans==0.1.0a1`, incl. PR #1 `4b9441b0`/`9dfd6bf2` and `dd25878a` PT-EMC replica-exchange sign fix).

**Restriction bucket taxonomy (exact 5 buckets + `allowed`):**
- `allowed` — permitted in `.sbean` (with contract/resource checks where noted).
- `essential_security` — genuinely required to prevent code execution, unverified oracles, forged preconditions, non-determinism, parser differentials, or sandbox escape.
- `resource_bound` — DoS/memory/time cap protecting workers; should be scaled via complexity classes as cgroup enforcement grows, never removed blindly.
- `missing_formal_verification` — safe to represent in principle, awaiting a sound Lean theorem (e.g., termination, `ScanSort`, FP rounding bounds, `O02` cert strategy).
- `missing_implementation` — upstream or local parser/lowerer/packaging feature gap rather than a security objection.
- `unnecessary_restriction` — friction that can be safely removed without weakening security or soundness.

---

## 1. Summary of Changes Since `.sbean` v1 Audit

1. **Concrete `bean_ast` AST coverage raised from `28/35` to `30/35`:**
   - **`WhileTileStmt`**: newly **allowed** with mandatory strict constant positive integer `max_iters` (`1 <= max_iters <= max_loop_trip_count`), included in loop nesting depth and worst-case expanded-ops product. Missing/non-int `max_iters` fails closed (`invalid_syntax`); exceeding `max_loop_trip_count` fails closed (`resource_limit_exceeded`).
   - **`SortExpr`**: newly **allowed** for `op in {"sort_asc", "sort_desc", "argsort_asc", "argsort_desc"}`, charged bounded `N * ceil(log2(max(2, N)))` against `max_expanded_ops`.
   - The **5** `essential_security` exclusions remain strictly rejected: `OracleDecl`, `OracleCallExpr`, `AssumeClause`, `RandExpr`, `AbsentExpr`.
2. **Safe Bean v2 `#@kind alg` and `#@kind bound` profiles:**
   - `#@kind alg` is Race to Zero's bounded declarative profile for combinatorial structures not yet in upstream `bean-lang==0.5.3` (`perm`, `schedule`, `network`, `dag`, `cert` with `leaf<=8`, `merge`, `partition_merge`, `extract_max`) — **not** a competing general-purpose language.
   - `#@kind bound` parses bounded lower-bound proof declarations (`exhaustive_finite | inequality | combinatorial | sat_unsat | compositional | lean_theorem`) while failing closed in production (`lower_bound_verifier_disabled`) until a reviewed verifier exists for that race/strategy.
3. **Reduced O02 verifier-induced search bias:**
   - `TopKCert.leaf` width ceiling raised from `6` to `8` (`2^8 = 256` inputs).
   - Added non-contiguous strided **`partition_merge`** (`left_wires`, `right_wires` forming any strictly increasing disjoint partition covering `0..N-1`).
   - Added distinct `rejection_category` values: valid uncertified comparator networks fail closed with **`unsupported_proof_strategy`** rather than being mislabelled `mathematically_incorrect`.
4. **Live pinned CuBeans integration (`99bbba880dfc271e740c230f0dfe268a6eadc125`):**
   - Verified `resolve_optimizer(None)` (`PTEMCSurrogateOptimizer`) vs `make_schema_proposer(..., optimizer=None)` (`SurrogateMAPElites`) divergence; Race to Zero explicitly passes `optimizer="pt_emc"`.
   - Documented RTX 5070 `sm_120` dev results honestly in [`docs/CUBEANS_RTX5070_RESULTS.md`](CUBEANS_RTX5070_RESULTS.md) (`private_development_evidence_non_competitive`).

---

## 2. Complete Classification of All 35 Concrete `bean_ast` Classes (`bean-lang==0.5.3`)

*(38 dataclasses exist in `bean_ast`; 3 are abstract base/lexer classes: `Expr`, `Stmt`, `Token`. All 35 concrete AST classes are accounted for below.)*

| # | `bean_ast` Class | Bucket | Status in `.sbean` v1/v2 | Notes / Safe Enablement Path |
|---:|---|---|---|---|
| 1 | `BeanProgram` | `allowed` | Allowed | Root module node |
| 2 | `Param` | `allowed` | Allowed | Typed tensor/scalar parameter |
| 3 | `ParStmt` | `allowed` | Allowed (dispatched to `verify_ml_strict`) | Upstream `verify_alg_src_strict` rejects `ParStmt` (`missing_implementation` upstream) |
| 4 | `ForStmt` | `allowed` | Allowed (`resource_bound` trip cap) | Requires bounded symbolic or constant dim |
| 5 | `WhileTileStmt` | `allowed` (bounded) / `resource_bound` + `missing_formal_verification` | **Newly allowed** with strict int `1 <= max_iters <= cap` | Lean termination bridge still needed upstream for `strict_v1` |
| 6 | `IfStmt` | `allowed` | Allowed | Conditional execution |
| 7 | `LetStmt` | `allowed` | Allowed | Statement binding / CSE |
| 8 | `LetExpr` | `allowed` | Allowed | Expression-level let binding |
| 9 | `StoreStmt` | `allowed` | Allowed | Output / accumulator store |
| 10 | `BinOp` | `allowed` | Allowed (32 ops audited in §3) | Contract dtype rules enforced semantically |
| 11 | `UnaryOp` | `allowed` | Allowed (42 ops audited in §3) | Contract dtype rules enforced semantically |
| 12 | `VarRef` | `allowed` | Allowed | Variable reference |
| 13 | `NumLit` | `allowed` | Allowed (finite only) | Non-finite `NaN`/`Infinity` remain `essential_security` |
| 14 | `IndexExpr` | `allowed` | Allowed | Tensor indexing (bounds proved per race) |
| 15 | `SliceRange` | `allowed` | Allowed | Bounded slice range |
| 16 | `TupleExpr` | `allowed` | Allowed | Multi-value tuple |
| 17 | `MaskExpr` | `allowed` | Allowed | Predication / causal masking |
| 18 | `ClampExpr` | `allowed` | Allowed | Bounded clamping |
| 19 | `SafeIdxExpr` | `allowed` | Allowed | Bounds-checked safe indexing |
| 20 | `GatherExpr` | `allowed` | Allowed | Indirect gather (index bounds per race) |
| 21 | `PermuteExpr` | `allowed` | Allowed | Layout/row permutation |
| 22 | `TileFoldExpr` | `allowed` | Allowed | Tile reduction / fusion |
| 23 | `ContractExpr` | `allowed` | Allowed | Tensor contraction |
| 24 | `ContractSp24Expr` | `allowed` | Allowed | 2:4 structured sparsity contraction |
| 25 | `OuterExpr` | `allowed` | Allowed | Outer product |
| 26 | `BlockScaleExpr` | `allowed` | Allowed | Blockwise scaling (MX/NVFP formats) |
| 27 | `BitOpExpr` | `allowed` | Allowed | Bitwise manipulation |
| 28 | `PopOpExpr` | `allowed` | Allowed | Population count |
| 29 | `ScanFoldExpr` | `allowed` | Allowed (`resource_bound` dim cap) | Parallel prefix scan |
| 30 | `SortExpr` | `allowed` (bounded) / `resource_bound` + `missing_formal_verification` | **Newly allowed** (`sort_asc`, `sort_desc`, `argsort_asc`, `argsort_desc`) | Charged `N * ceil(log2(max(2, N)))`; upstream `Bean.Verified.ScanSort` bridge pending |
| 31 | `OracleDecl` | `essential_security` | Rejected | Opaque external oracle outside math/proof boundary |
| 32 | `OracleCallExpr` | `essential_security` | Rejected | Calls unverified external oracle |
| 33 | `AssumeClause` | `essential_security` | Rejected | Lets submitters smuggle false preconditions (`B = 0`, `D = 1`) |
| 34 | `RandExpr` | `essential_security` | Rejected | Non-determinism breaks reproducible Lean proofs (use deterministic PRNG tensor input) |
| 35 | `AbsentExpr` | `essential_security` + `missing_implementation` | Rejected | Unaudited optional/missing AST semantics risking silent omission |

---

## 3. Dtypes (11), Binary Ops (32), Unary Ops (42)

All **11** `bean_typecheck.SUPPORTED_DTYPES`, **32** `SUPPORTED_BIN_OPS`, and **42** `SUPPORTED_UNARY_OPS` are syntactically expressible in `.sbean` (semantic/contract gating applies per race):

| Set | Count | Exact Members (`bean-lang==0.5.3`) | Bucket / Gating |
|---|---:|---|---|
| **Dtypes** | 11 | `bf16`, `f16`, `f32`, `f4e2m1x2`, `f8e4m3`, `f8e5m2`, `i32`, `i4x2`, `i8`, `u32`, `u8` | `allowed` syntactically; approximate/low-precision dtypes gated per versioned contract (`missing_formal_verification` for BF16/FP8/FP4 rounding error bounds) |
| **BinOps** | 32 | `!=`, `&&`, `*`, `+`, `-`, `/`, `<`, `<=`, `==`, `>`, `>=`, `bit_and`, `bit_or`, `bit_xor`, `dequant`, `dequant_mxfp4`, `dequant_nvfp4`, `floordiv`, `max`, `min`, `mod`, `pack_f4e2m1x2`, `pack_i4x2`, `pow`, `quant_f4e2m1`, `quant_f8e4m3`, `quant_f8e5m2`, `quant_i8`, `shl`, `shr`, `straight_through`, `||` | `allowed` syntactically; `quant_*`/`dequant*`/`straight_through` require versioned approx contract (`missing_formal_verification`) |
| **UnaryOps** | 42 | `!`, `-`, `abs`, `bf16`, `bit_not`, `ceil`, `cos`, `e8m0_scale`, `erf`, `exp`, `expm1`, `f16`, `f32`, `f4e2m1`, `f8e4m3`, `f8e5m2`, `floor`, `i32`, `i8`, `isfinite`, `isinf`, `isnan`, `lift_lse`, `log`, `log1p`, `logsigmoid`, `popc`, `round`, `rsqrt`, `sigmoid`, `sin`, `softplus`, `sqrt`, `stop_grad`, `tanh`, `trunc`, `u32`, `u8`, `unpack_f4_hi`, `unpack_f4_lo`, `unpack_i4_hi`, `unpack_i4_lo` | `allowed` syntactically; transcendental/FP intrinsics require explicit error-bound contract (`missing_formal_verification`) |

*(Note: `encode_bean_to_gbean_v2` in `bean-lang==0.5.3` has an upstream `missing_implementation` bug casting exact `i32` `+`/`-`/`*` through `f32`; local draft fix `ef63e77` is tracked in [`UPSTREAM_CONTRIBUTIONS.md`](UPSTREAM_CONTRIBUTIONS.md).)*

---

## 4. `cbean` Control, Schedule, Layout & Safe Bean v2 `alg`/`bound` Primitives

| Primitive / Constraint | Bucket | Status & Reasoning |
|---|---|---|
| `cbean` `gbean_v2` acyclic `fwd_dag` | `allowed` | Pure staged operator composition |
| `cbean` mandatory `bwd_dag` on 36 training races | `essential_security` | Scientific validity: prevents forward-only savings from masquerading as training records |
| `MegaExternNode` / `extern` (`cublaslt_gemm`, `cusparselt_matmul`, `custom_c_abi`, `cute_kernel`, `flash_attn_ext`) | `essential_security` + `missing_formal_verification` | Unverified opaque vendor code outside Lean TCB |
| `prepare_hook`, `custom_inits`, `init_kind: "custom"` | `essential_security` | Arbitrary host Python hooks execute outside TCB |
| `cbean` `verify_leaves_strict_v1=True` runtime crash | `missing_implementation` | Upstream `bean_cbean.py:1474` `AttributeError` (`tile_strict_v1_passed`); patched locally in `e599c88` |
| `schedule_ir` (non-null) / `fallback_bean_spec` | `missing_implementation` | Needs strict positive `ScheduleIR` schema before enabling |
| `cbean` 4-key `metadata` allowlist | `unnecessary_restriction` (minor) / `essential_security` (anti-injection) | Keeps untrusted prose out of `.sbean`; human notes belong in PR `notes.md` / event log |
| Duplicate JSON keys in `capsule_json`, non-finite `NaN`/`Infinity`, inline `__asm__`/`ptx`/`import`/`#include`/URIs/`..`/flags | `essential_security` | Permanently rejected (parser differentials, native code, sandbox escape) |
| Fixed `65,536 B` / `1,200 lines` / `8,192 AST nodes` / `max_loop_trip_count` / `max_expanded_ops` | `resource_bound` | Adopt contract-scoped Complexity Classes `S`/`M`/`L` backed by cgroup RSS/PID caps |
| Unknown symbolic loop dims not in contract | `resource_bound` | Inject concrete frozen case max dims per race |
| Constant literal `par` / `scan_fold` bounds | `missing_implementation` | Upstream `bean_ast` requires symbolic `IDENT` |
| Safe Bean v2 `alg` `perm`, `schedule`, `network`, `dag` (`add`/`sub`/`mul`/`min`/`max`/`xor`/`select`/`neg`) | `allowed` | Clean declarative combinatorial profile bridging `bean-lang==0.5.3` gaps |
| Safe Bean v2 `alg` `cert` (`leaf<=8`, `merge`, `partition_merge`, `extract_max`) | `allowed` (`missing_formal_verification` for other strategies) | Valid uncertified O02 networks return `unsupported_proof_strategy`, never `mathematically_incorrect` |
| Safe Bean v2 `#@kind bound` (`exhaustive_finite`, `inequality`, `combinatorial`, `sat_unsat`, `compositional`, `lean_theorem`) | `missing_formal_verification` | Parser ready; production fails closed with `lower_bound_verifier_disabled` until reviewed verifier exists |
| Safe Bean v2 `alg` **`commsched`** (`CommunicationSchedule`, BSP collective rounds: `send u -> v chunk c`, `reduce u -> v chunk c`, `ranks`/`chunks`/`port_limit`/`alpha`) | `allowed` *(Milestone 3 Wave A)* | Locked `#609`/`#610` interface for `P01`–`P04`, `P06`, `P07` (`scheduling_abstraction`; `P01`/`P06` BWD-inclusive). Exact BSP cost `alpha * num_rounds + sum edge_cost(src, dst)` verified via `RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound`. Models collective schedules only — not NCCL hardware timings or bitwise FP rounding. |
| Safe Bean v2 **`memsched`**, **`bitdag`**, **`tropdag`** | `allowed` | Pure-core Lean `4.14.0` Milestone 2/3 verifiers (`MemorySchedule`, `BitwiseCircuit`, `TropicalCircuit`) enabling deeper pebbling, Boolean/multiplicative synthesis, and tropical matrix races without GPU requirements. |
| Explicit-constructor Lean elaboration + 16-op chunked `arith` witness checking | `resource_bound` *(resolved for `E04-3`)* | `PR #271` (`E04-3`, 16 inputs, 100 ops, cost 24) moved from `std::bad_alloc` under `8 GiB` `RLIMIT_AS` to **`6.74s` / `346 MB` RSS** (`#610`). Empirical safe `arith` authoring envelope: `n_in <= 16..20`, baseline `ops <= 120`, degree `<= 2`. |
| Single-file `.sbean` (no cross-submission imports) | `unnecessary_restriction` (future) / `essential_security` (unhashed paths) | Future: content-addressed verified sub-DAG/lemma registry (`sha256:...`) |
| `json` disguised as `.sbean` / `plan.json` public submission | `essential_security` + contract policy | Sole public submission format is typed declarative `candidate.sbean` |

---

## 5. Live Measured 5-Domain Expressiveness Benchmark

Reproduce directly via:
```bash
/usr/bin/python3 -m search.expressiveness_bench --five-domain --markdown
/usr/bin/python3 -m search.expressiveness_bench --seed 42 --budget 40 --markdown
```

### 5-Domain Summary (`cpu_only`, `gpu_time_claimed=False`, `seed=42`, `budget=40`)

| Domain | Workload | Round-Trip Rate | Key Objective | Byte Ratio (`.sbean` / JSON) | Key Rejection / Block Note |
|---|---|---:|---|---:|---|
| `numerical_linear_algebra` | `M03-1` (16×32 exact integer ternary GEMV) | `1.00` | `A=80 / B=64 / C=48` | `2.618×` (`2,325` / `888` B) | `m03_compute_bomb=resource_limit_exceeded`, `unsafe_oracle=invalid_syntax` |
| `sparse_scheduling_permutations` | `N03 v2` (`N03-1/2/3`, `64/256/1024`) | `1.00` (`3/3`) | `524 -> 208` | `2.063×` (`1,054` / `511` B) | `non_identity_restore=mathematically_incorrect` |
| `combinatorial_sorting_topk` | `O02 v1` (`N=16,k=3`; `32,5`; `64,8`) | `1.00` (`split_merge` + strided `leaf<=8` `partition_merge`) | `663 -> 429` | `2.880×` (`962` w/ cert / `334` wires-only B) | `uncert=unsupported_proof_strategy`, `mismatch=certificate_mismatch`, `json=invalid_syntax` |
| `ml_training_adaptive_control_flow` | `A01 cbean` + `WhileTileStmt` + `SortExpr` + `ScanFoldExpr` | `1.00` | `30/35` AST nodes allowed | `3,553` B (`cbean` fixture) | `unbounded_while=invalid_syntax`, `over_cap_while=resource_limit_exceeded`, `invalid_sort=invalid_syntax`, `missing_bwd=invalid_syntax` |
| `graph_classical_dags_and_cubeans` | Safe Bean v2 `#@kind alg dag` (8 ops) + CuBeans `99bbba88` probe | `1.00` | dev RTX 5070 (3 workloads, non-competitive) | `395` B (`dag` demo) | `self_cycle=invalid_syntax`; CuBeans `False` in stdlib `/usr/bin/python3` |

### `M03-1` Equal-Budget Tier Comparison (`seed=42`, `budget=40`, `baseline=80` ops)

| Tier | Status | Best Cost | Strict Gains | Valid Ratio | Unique DAGs | First Gain (prop) | Previously Inaccessible (<80) | Negative? |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `restricted_template` | `completed` | `80` | `0` | `1.00` | `40` | `—` | `0` | `True` |
| `sbean_cse_straightline` | `completed` | `64` | `11` | `1.00` | `40` | `1` | `40` | `False` |
| `sbean_expressive_factoring` | `completed` | `48` | `11` | `1.00` | `34` | `1` | `34` | `False` |
| `upstream_cubeans_probe` | `unavailable` | — | — | — | — | — | — | n/a (stdlib CI; pinned `99bbba880dfc`) |

*(Note: RTX 5070 `sm_120` development experiments with live CuBeans `99bbba88` — `N03-dev-64` `pt_emc` min `19.0`, `N03-dev-256` `local_search` `117.667`, `O02-dev-16-3` `local_search` `36.333`, `rmsnorm_fwd` `1.0756×` — are documented strictly as `private_development_evidence_non_competitive` in [`docs/CUBEANS_RTX5070_RESULTS.md`](CUBEANS_RTX5070_RESULTS.md).)*

---

## 6. Prioritised Upstream & Downstream Roadmap

| Priority | Action | Owner | Prerequisite |
|---|---|---|---|
| **P0** | Merge upstream `Bean` `e599c88` (`tile_strict_v1_passed`) & `ef63e77` (`gbean` v2 exact `i32` bank) | Upstream PR (founder-approved) | Revalidate all affected `.cbean`/`.gbean` races before bumping pin |
| **P1** | Ship `lean/` Lake workspace alongside `bean-lang` releases + thread-cap flag for `RLIMIT_AS` | Upstream `Bean` | SHA-256 verified offline archive |
| **P1** | Add Lean termination bridge for bounded `WhileTileStmt` & `Bean.Verified.ScanSort` bridge for `SortExpr` | Upstream `Bean` | Keep static bounds enforced in `sbean.py` |
| **P2** | Align `#@kind alg` (`perm`, `schedule`, `network`, `dag`, `cert`, `partition_merge`) with upstream Bean IR | `Bean` + `race-to-zero-engine` | Avoid long-term fork into competing general-purpose language |
| **P2** | Adopt `S` / `M` / `L` Complexity Classes + positive `ScheduleIR` schema + declarative pack transforms | `race-to-zero-engine` | Active cgroup RSS/PID worker enforcement |
| **P2** | Allow `-std=c++20` / `CXXFLAGS` in `CuBeans` `cubeans/runtime/native.py` + optional CPU-only extra | Upstream `CuBeans` | Preserves PyTorch `2.16+` C++ dispatcher |
| **P3** | Formalized BF16/FP8/LSE error-bound theorems + deterministic PRNG primitive + content-addressed sub-DAG lemma cache | Upstream `Bean` + `race-to-zero-engine` | Separate versioned approximate races; zero silent weakening |

### Remaining expressiveness gaps after Milestone 3 (`commsched` added)

- **Floating-point & transcendental proofs:** BF16/FP16/FP8/FP4 rounding, softmax/exp/LSE stability, and full numeric backward (`dQ/dK/dV`, `dX/dW`) equivalence beyond discrete `tile_plan_only` and `commsched` abstractions.
- **Hardware-level execution & collective lowering:** `commsched` models abstract BSP round latency + edge transfers (not NCCL topology quirks, PCIe/NVLink contention, or async overlap).
- **Parameterized Level B / C proofs:** submitting a single `.sbean` artifact proves one concrete case (`Level A`); general family constructions (`Level B`) and cross-family theorems/lower bounds (`Level C`) need dedicated proof-checker extensions and `#@kind bound` verifiers.
- **Upstream `bean-lang` / `Lean` alignment & `gm` licence hold:** `lean/` Lake workspace omitted from `bean-lang` PyPI wheel; Lean `4.14.0` vs `v4.36.0` gap; `8` `gm`-citing families (`L05`, `L06`, `M01`–`M06`) stay held pending qualified human legal review.
