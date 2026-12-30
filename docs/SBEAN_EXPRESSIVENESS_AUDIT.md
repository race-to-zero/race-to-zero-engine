# Race to Zero · Safe Bean (`.sbean` v1/v2) Expressiveness Audit

> **Permanent Principle:**
> *"Race to Zero must never inadvertently turn the limitations of its representation or verification machinery into assumptions about the limits of computation."*

This audit classifies **every** concrete primitive and restriction in [`checkers/bean/sbean.py`](../checkers/bean/sbean.py) (`7,663` lines) against the actually installed **`bean-lang==0.5.3`** (`5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) in the `racetozero` conda environment and locally present **`CuBeans`** (`99bbba880dfc271e740c230f0dfe268a6eadc125`, `cubeans==0.1.0a1` editable at `/datab/CuBeans` in the `cubeans` conda environment; `bean-lang==0.5.2` there). See [`docs/UPSTREAM_BEAN_PROPOSALS.md`](UPSTREAM_BEAN_PROPOSALS.md) for upstream fixes and proposals.

---

## 1. Classification Taxonomy (5 Restriction Categories + `allowed`)

Every restriction in `checkers/bean/sbean.py` is assigned to exactly one primary category:

| Category | Meaning | Prior 5-Bucket Crosswalk |
|---|---|---|
| `security` | Required to prevent arbitrary code execution, unverified oracles, parser differentials, prompt/prose injection, non-determinism, path/URI traversal, or sandbox escape | `essential_security` |
| `soundness` | Required to preserve formal proof validity, prevent false preconditions, prevent forward-only claims masquerading as training records, or block unverified semantics (e.g., FP rounding, uncertified networks, `#@kind bound` until reviewed verifier exists) | `essential_security` (scientific validity) + `missing_formal_verification` |
| `resource_bound` | Static size, depth, dimension, op-count, or Lean elaboration ceiling protecting workers from DoS/OOM; should scale via Complexity Classes `S`/`M`/`L` under cgroup enforcement rather than being removed blindly | `resource_bound` |
| `mathematical_semantics` | Expressiveness boundary where a problem representation omits valid mathematical structures (e.g., sequential degree-9 `poly_approx` blocking shared-intermediate DAGs, non-causal `bilin_tensor` allowing `dY` in forward, `TopKCert` `leaf<=8`, missing complex/FFT or sparse CSR semantics) | `missing_implementation` + `missing_formal_verification` (semantic gap) |
| `unnecessary` | Friction that could be relaxed or cleaned up safely without weakening security, soundness, or worker isolation | `unnecessary_restriction` |

*(Items marked `allowed` are accepted by `.sbean` subject to per-race contract gating.)*

---

## 2. Encoding, Header & Regex Safety Restrictions (`parse_sbean`, `_decode_sbean_text`, `_FORBIDDEN_PATTERNS`)

| Restriction in `checkers/bean/sbean.py` | Line(s) | Category | Rationale & Remediation |
|---|---:|---|---|
| Reject UTF-8 BOM (`\xef\xbb\xbf` / `\ufeff`) | 1321, 1338 | `security` | Prevents parser differentials and hidden header prefix mismatches across tools |
| Reject NUL byte (`\x00`) | 1323, 1340 | `security` | Prevents C-string truncation differentials in downstream tools |
| Reject invalid UTF-8 bytes | 1335 | `security` | Deterministic canonical text representation & SHA-256 hashing |
| Reject raw JSON starting with `{` or `[` | 1399–1404 | `security` | Enforces mandatory `#@sbean` header block; blocks legacy `plan.json` disguise |
| Exact ordered v2 header (`sbean`, `kind`, `race`, `spec_version`, `[case]`, `parent`) & no duplicate/extra `#@` directives | 1419–1520 | `security` | Prevents header smuggling and ambiguous metadata overrides |
| `_RACE_ID_RE`, `_CASE_ID_RE`, `_ENTRY_ID_RE`, reject `..` in `case`/`parent` | 387–390, 1455, 1525 | `security` | Prevents path traversal and identifier injection |
| `_POSITIVE_INT_RE` (`1..999999`) for `spec_version` | 389, 1515 | `soundness` | Exact positive integer spec version binding |
| `MAX_SBEAN_BYTES = 32,768`, `MAX_SBEAN_LINES = 400` (v1); `MAX_SBEAN_V2_BYTES = 65,536`, `MAX_SBEAN_V2_LINES = 1,200` (v2) | 69–72 | `resource_bound` | DoS protection; consider Complexity Class `M`/`L` ceilings for larger Wave D DAGs once cgroup caps are enforced |
| `_FORBIDDEN_EXTERN_RE` (`\bextern\b`) | 403 | `security` | Blocks opaque external ABI calls outside Lean TCB |
| `_FORBIDDEN_PATTERNS`: `oracle`, `assume`, `MegaExternNode`, `prepare_hook`, `custom_inits`, `import`, `#include`, `file://`, `https?://`, `ftp/ssh/git/data/javascript://`, `__asm__`, `asm`, `__global__`, `__device__`, `ptx`, `--allow-`, `--no-verify`, `-Xptxas` (18 patterns) | 405–424 | `security` | Permanently required: blocks external oracles, false preconditions, host hooks, network/file URIs, inline assembly/PTX, and verification-bypass flags |
| `_FORBIDDEN_PATTERNS`: `prepare` (bare word) | 411 | `unnecessary` | Subsumed in `.cbean` by positive JSON key allowlist (`prepare_hook`); bare-word regex can reject harmless variable/identifier names like `prepare_tile` (false-positive friction inside `#@kind alg` / `#@kind bean`) |
| `_FORBIDDEN_PATTERNS`: `NaN`, `Infinity` / `-Infinity` (2 patterns) | 425–426 | `soundness` | Non-finite literals break exact integer/rational semantics and Lean soundness |
| Duplicate JSON keys in `.cbean` `capsule_json` | JSON loader | `security` | Eliminates parser-differential attacks |
| `cbean` 4-key `metadata` allowlist (`description`, `author_note`, `target_race`, `is_parser_fixture`) | 379–381 | `security` | Keeps untrusted prose out of machine-parsed `.sbean` (human notes belong in PR `notes.md`); slightly restrictive only for structured provenance tags (`unnecessary` for harmless typed version labels if ever needed) |

---

## 3. Complete Classification of All 35 Concrete `bean_ast` Classes (`bean-lang==0.5.3`)

Verified directly against `bean-lang==0.5.3`: `38` dataclasses exist in `bean_ast` (`3` abstract/lexer classes `Expr`, `Stmt`, `Token`; `35` concrete AST classes). `.sbean` allows **`30/35`** concrete classes.

| # | `bean_ast` Class | Category / Status | Notes |
|---:|---|---|---|
| 1 | `BeanProgram` | `allowed` | Root module |
| 2 | `Param` | `allowed` | Typed tensor/scalar parameter |
| 3 | `ParStmt` | `allowed` (`mathematical_semantics` upstream) | Dispatched to `verify_ml_strict`; upstream `bean_verify_strict.py:898` rejects `ParStmt` in `verify_alg_src_strict` |
| 4 | `ForStmt` | `allowed` (`resource_bound`) | Bounded loop trip count |
| 5 | `WhileTileStmt` | `resource_bound` + `soundness` (allowed when bounded) | Requires strict constant positive int `max_iters <= cap`; upstream Lean termination bridge still pending |
| 6 | `IfStmt` | `allowed` | Conditional |
| 7 | `LetStmt` | `allowed` | Statement binding / CSE |
| 8 | `LetExpr` | `allowed` | Expression let binding |
| 9 | `StoreStmt` | `allowed` | Output/accumulator store |
| 10 | `BinOp` | `allowed` (32 ops in §4) | Contract dtype gating applies |
| 11 | `UnaryOp` | `allowed` (42 ops in §4) | Contract dtype gating applies |
| 12 | `VarRef` | `allowed` | Variable reference |
| 13 | `NumLit` | `allowed` (`soundness` finite-only) | `NaN`/`Infinity` rejected |
| 14 | `IndexExpr` | `allowed` | Bounds checked per race |
| 15 | `SliceRange` | `allowed` | Bounded slice |
| 16 | `TupleExpr` | `allowed` | Tuple |
| 17 | `MaskExpr` | `allowed` | Predication/causal masking |
| 18 | `ClampExpr` | `allowed` | Clamping |
| 19 | `SafeIdxExpr` | `allowed` | Safe indexing |
| 20 | `GatherExpr` | `allowed` | Indirect gather |
| 21 | `PermuteExpr` | `allowed` | Layout/row permutation |
| 22 | `TileFoldExpr` | `allowed` | Tile reduction/fusion |
| 23 | `ContractExpr` | `allowed` | Tensor contraction |
| 24 | `ContractSp24Expr` | `allowed` | 2:4 structured sparsity contraction |
| 25 | `OuterExpr` | `allowed` | Outer product |
| 26 | `BlockScaleExpr` | `allowed` | Blockwise scaling |
| 27 | `BitOpExpr` | `allowed` | Bitwise op |
| 28 | `PopOpExpr` | `allowed` | Popcount |
| 29 | `ScanFoldExpr` | `allowed` (`resource_bound`) | Parallel prefix scan |
| 30 | `SortExpr` | `resource_bound` + `soundness` (allowed when bounded) | Only `sort_asc`/`sort_desc`/`argsort_asc`/`argsort_desc`, charged `N * ceil(log2(max(2, N)))`; upstream `Bean.Verified.ScanSort` bridge pending |
| 31 | `OracleDecl` | `security` (rejected) | Opaque external oracle outside proof boundary |
| 32 | `OracleCallExpr` | `security` (rejected) | Calls unverified external oracle |
| 33 | `AssumeClause` | `soundness` / `security` (rejected) | Lets submitters smuggle false preconditions (`B = 0`, `D = 1`) |
| 34 | `RandExpr` | `soundness` (rejected) | Non-determinism breaks reproducible Lean proofs |
| 35 | `AbsentExpr` | `soundness` + `mathematical_semantics` (rejected) | Unaudited optional/missing AST semantics risking silent omission |

---

## 4. Dtypes (11), Binary Ops (32), Unary Ops (42)

Verified directly in `bean_typecheck` (`bean-lang==0.5.3`):

- **11 Dtypes (`allowed` syntactically; `soundness` gated per contract):** `bf16`, `f16`, `f32`, `f4e2m1x2`, `f8e4m3`, `f8e5m2`, `i32`, `i4x2`, `i8`, `u32`, `u8`. Low-precision FP rounding error bounds (`bf16`/`f16`/`f8*`/`f4*`) lack formal Lean proofs (`soundness` / `mathematical_semantics` gap).
- **32 BinOps (`allowed` syntactically):** `!=`, `&&`, `*`, `+`, `-`, `/`, `<`, `<=`, `==`, `>`, `>=`, `bit_and`, `bit_or`, `bit_xor`, `dequant`, `dequant_mxfp4`, `dequant_nvfp4`, `floordiv`, `max`, `min`, `mod`, `pack_f4e2m1x2`, `pack_i4x2`, `pow`, `quant_f4e2m1`, `quant_f8e4m3`, `quant_f8e5m2`, `quant_i8`, `shl`, `shr`, `straight_through`, `||`. Quantization/dequantization and `straight_through` require versioned approximate contracts (`soundness`).
- **42 UnaryOps (`allowed` syntactically):** `!`, `-`, `abs`, `bf16`, `bit_not`, `ceil`, `cos`, `e8m0_scale`, `erf`, `exp`, `expm1`, `f16`, `f32`, `f4e2m1`, `f8e4m3`, `f8e5m2`, `floor`, `i32`, `i8`, `isfinite`, `isinf`, `isnan`, `lift_lse`, `log`, `log1p`, `logsigmoid`, `popc`, `round`, `rsqrt`, `sigmoid`, `sin`, `softplus`, `sqrt`, `stop_grad`, `tanh`, `trunc`, `u32`, `u8`, `unpack_f4_hi`, `unpack_f4_lo`, `unpack_i4_hi`, `unpack_i4_lo`. Transcendental and FP intrinsics require explicit error-bound contracts (`soundness`).

---

## 5. `.cbean` Control, Stage & Toolchain Restrictions

| Restriction | Category | Status / Notes |
|---|---|---|
| Mandatory non-empty `bwd_dag` on training races | `soundness` | Prevents forward-only savings from masquerading as training records |
| `MegaExternNode` / `extern_kind` / vendor kernels | `security` | Opaque unverified binaries outside Lean TCB |
| `prepare_hook`, `custom_inits`, `init_kind: "custom"` | `security` | Arbitrary host Python hooks outside TCB |
| `schedule_ir` non-null / `fallback_bean_spec` | `mathematical_semantics` | Positive `ScheduleIR` schema not yet implemented |
| `MAX_SBEAN_CAPSULE_STAGES = 16`, `MAX_SBEAN_DEPTH = 16`, `MAX_SBEAN_ARRAY_LEN = 256`, `DEFAULT_MAX_LOOP_NESTING_DEPTH = 4` | `resource_bound` | Structural DoS ceilings |
| `DEFAULT_SYMBOLIC_DIM_BOUNDS = {"B": 16}` (for non-`cbean` symbolic dims) | `resource_bound` | Prevents unbounded symbolic expansion; per-race frozen case dims override on `cbean` |
| Constant literal `par` / `scan_fold` bounds rejected by `bean_ast` | `mathematical_semantics` | Upstream parser requires symbolic `IDENT` |
| Single-file `.sbean` (no content-addressed cross-submission imports) | `unnecessary` (for verified SHA-256 lemma reuse) / `security` (for arbitrary paths) | Arbitrary paths stay banned; future content-addressed lemma cache is safe |
| `verify_sbean_strict` fails closed on missing `bean-lang`, missing `BEAN_LEAN_DIR`, Lean version mismatch (`4.14.0` vs `v4.36.0`), or disallowed axioms | `soundness` | Allows only `{"propext", "Classical.choice", "Quot.sound"}` |
| `#@kind bound` rejected with `lower_bound_verifier_disabled` unless race enables `"bound"` | `soundness` | Parser ready (`ALLOWED_BOUND_STRATEGIES`: 6 strategies); fails closed pending reviewed Lean bound verifier |

---

## 6. Safe Bean v2 `#@kind alg` Structural Ceilings (`checkers/bean/sbean.py:80–134`)

All 16 `#@kind alg` blocks (`perm`, `schedule`, `network`, `cert`, `dag`, `tiles`, `groups`, `codec`, `witness`, `bitdag`, `tropdag`, `memsched`, `fusion_remat_dag`, `commsched`, `bilin_tensor`, `poly_approx`, `quant_linear`, `dyn_mask_cover`) are pure declarative combinatorial profiles verified by Lean 4.14.0 checkers.

| Constant(s) | Value(s) | Category | Expressiveness Note |
|---|---|---|---|
| `MAX_ALG_PERM_LEN` | `4,096` | `resource_bound` | Ample for `N03` (`<=1024`) and current cache races |
| `MAX_ALG_NET_WIDTH`, `MAX_ALG_WIRES` | `256`, `4,096` | `resource_bound` | Sufficient for `O02` / sorting networks |
| `MAX_ALG_CERT_NODES`, `MAX_ALG_LEAF_WIDTH`, `MAX_ALG_LEAF_WIRES`, `MAX_ALG_MERGE_WIRES` | `64`, `8`, `64`, `128` | `resource_bound` + `soundness` + **`mathematical_semantics`** | `TopKCert` `leaf<=8` (`2^8 = 256` patterns) + `merge`/`partition_merge`/`extract_max` leaves valid uncertified `O02-2`/`O02-3` comparator networks unverified (`VERIFIER_LIMITED` / `POTENTIALLY_VERIFIER_LIMITED`; returns `unsupported_proof_strategy`, never `mathematically_incorrect`) |
| `MAX_ALG_DAG_IO`, `MAX_ALG_DAG_NODES`, `MAX_ALG_SCALE_ABS` | `1,024`, `4,096`, `1,000,000` | `resource_bound` | Lean `arith` witness elaboration envelope is tighter (`n_in <= ~16..20`, `ops <= ~120`, degree `<= 2`) |
| `MAX_ALG_GRID_DIM`, `MAX_ALG_TILES` | `65,536`, `4,096` | `resource_bound` | Covers `tiles` exact mask covers |
| `MAX_ALG_GROUPS`, `MAX_ALG_GROUP_ROWS`, `MAX_ALG_GROUP_TILE_H`, `MAX_ALG_GROUP_TILE_COUNT` | `1,024`, `1,048,576`, `1,024`, `65,536` | `resource_bound` | Covers `groups` alignment tiling |
| `MAX_ALG_CODEC_ITEMS`, `MAX_ALG_CODEC_WORD_MAX`, `MAX_ALG_CODEC_INT_ABS` | `4,096`, `2^64-1`, `10^12` | `resource_bound` | `bitpack`, `delta`, `rle` |
| `MAX_ALG_WITNESS_ITEMS`, `MAX_ALG_WITNESS_MATRIX_DIM`, `MAX_ALG_WITNESS_INT_ABS` | `4,096`, `128`, `10^12` | `resource_bound` | 10 classical graph/DP/sort witness kinds |
| `MAX_ALG_BITDAG_INPUTS`, `OUTPUTS`, `OPS` | `8`, `16`, `256` | `resource_bound` | `2^8 = 256`-entry exhaustive truth table fits cleanly in Lean 4.14.0 |
| `MAX_ALG_TROPDAG_INPUTS`, `OUTPUTS`, `OPS`, `CONST_ABS` | `16`, `16`, `256`, `10,000` | `resource_bound` | `min_plus` / `max_plus` semirings |
| `MAX_ALG_MEMSCHED_CAPACITY`, `INSTRS`, `ID` | `64`, `512`, `255` | `resource_bound` + **`mathematical_semantics`** | Unit-slot capacity omits heterogeneous byte sizes (addressed by `fusion_remat_dag` and proposed `hier_schedule`) |
| `MAX_ALG_FUSION_CAPACITY`, `INSTRS`, `ID` | `256`, `512`, `255` | `resource_bound` + **`mathematical_semantics`** | 2-tier (SRAM/HBM) model omits register-SRAM-HBM 3-tier hierarchy (addressed by proposed Wave D `hier_schedule`) |
| `MAX_ALG_COMMSCHED_RANKS`, `CHUNKS`, `ROUNDS`, `TRANSFERS` | `16`, `32`, `64`, `512` | `resource_bound` + **`mathematical_semantics`** | Models synchronous BSP communication rounds only — omits overlapping compute+communication pipelining (addressed by proposed Wave D `comm_comp_schedule`) and hardware topology contention |
| `MAX_ALG_BILIN_DIM`, `RANK`, `DENOM`, `COEFF_ABS` | `64`, `128`, `10^6`, `10^6` | `resource_bound` + **`soundness`** / **`mathematical_semantics`** | Unrestricted 3-tensor format allows non-causal `dY`-in-forward mixing on `ML014 v1` (addressed by staged `ML014 v2` `CausalJointBilinear`) |
| `MAX_ALG_POLY_SCALE`, `STEPS`, `DEGREE`, `COEFF_ABS` | `10^9`, `20`, **`9`**, `10^12` | `resource_bound` + **`mathematical_semantics`** | **Key limiter:** sequential compositions `p_T o ... o p_1` with `deg(p_t) <= 9` and naive cost `(deg+1)/2` block shared-intermediate DAGs (Knuth, Paterson-Stockmeyer) and rectangular `G^T G` vs `G G^T` asymmetry — addressed by staged Wave D `poly_dag_approx` |
| `MAX_ALG_QUANT_IO`, `OPS`, `SHIFT` + `ALLOWED_QUANT_OPS` | `128`, `1,024`, `12`, `{add,sub,neg,shl}` | `resource_bound` + `soundness` | Exact shift-add integer arithmetic (`shl` cap avoids huge bignum blowup); no approximate rounding |
| `MAX_ALG_DYN_MASK_DIM`, `TILES`, `RESIDUAL`, `COST` | `64`, `512`, `4,096`, `10^9` | `resource_bound` | Dynamic sparse mask cover |

---

## 7. Prioritized Expressiveness Actions

1. **Wave D representations (`mathematical_semantics` — highest impact):** formalizing `poly_dag_approx`, `hier_schedule`, and `comm_comp_schedule` removes the three biggest modeling bottlenecks (`poly_approx` degree-9 sequential cap, 2-tier `fusion_remat_dag`, non-overlapping `commsched`).
2. **`ML014 v2` (`soundness`):** `CausalJointBilinear` closes the non-causal `dY`-in-forward loophole in unrestricted `BilinearTensor`.
3. **`O02 v2` (`mathematical_semantics`):** LRAT/BDD or wider certificate grammar lifts `O02-2` (`VERIFIER_LIMITED`) and `O02-3` (`POTENTIALLY_VERIFIER_LIMITED`).
4. **Tighten bare-word `prepare` regex (`unnecessary`):** scope to key/hook context inside `#@kind alg`/`bean` while keeping `prepare_hook` and positive `.cbean` allowlists permanently strict.
5. **Upstream `Bean` / `CuBeans` fixes (`mathematical_semantics` / `soundness`):** see [`docs/UPSTREAM_BEAN_PROPOSALS.md`](UPSTREAM_BEAN_PROPOSALS.md).
