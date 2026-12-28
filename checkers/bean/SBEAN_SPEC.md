# Safe Bean (`.sbean` v1) Specification

`.sbean` (**Safe Bean**) is Race to Zero's bounded, fail-closed submission wrapper around pure mathematical `.bean` programs and safe `.cbean 1` operator capsules. Raw `.bean`, `.cbean`, `.gbean`, `.lean`, `.olean`, `.cu`, `.hip`, `.py`, `.so`, and `.o` uploads remain **strictly rejected**.

Authoritative race rules (`accepted_kinds`, `requires_backward`, `resource_limits`) are loaded directly from [`challenges/contracts/`](../../challenges/contracts/) — no duplicate hardcoded race lists live in `checkers/bean/`.

## File Encoding and Hard Limits

| Property | Default Limit (overridden by `challenges/contracts`) |
|---|---|
| Encoding | Plain UTF-8, no NUL bytes (`\x00`), no UTF-8 BOM (`EF BB BF`) |
| Size | `<= 32,768` bytes |
| Length | `<= 400` lines |
| Nesting depth | `<= 16` (delimiters, JSON depth, and Bean AST depth) |
| AST node count | `<= 2,048` dataclass nodes (verified real `m03_baseline_80ops`: 516, `m03_candidate_48ops`: 388) |
| Loop nesting depth | `<= 4` |
| Loop trip product | `<= 65,536` (`<= 1,024` for `M03`) |
| Expanded ops | `<= 1,000,000` (`<= 8,192` for `M03`) |
| Tensor elements | `<= 67,108,864` (`<= 8,192` for `M03`) |
| Intermediate bytes | `<= 268,435,456` (256 MiB) |
| Emitted code bytes | `<= 262,144` (256 KiB) |
| Capsule stage count | `<= 16` total stages across `fwd_dag` + `bwd_dag` |

## Mandatory Header Block

Every `.sbean` v1 file begins immediately with these five directives (no blank lines beforehand, no duplicate keys, no unknown `#@` directives anywhere in the file):

```text
#@sbean version=1
#@kind bean | cbean
#@race <RACE_ID>
#@spec_version <INT >= 1>
#@parent none | <ENTRY_ID>
```

`#@kind` must be permitted by `get_race_contract(race)["accepted_kinds"]`.

## Kind 1: `#@kind bean` — Positive AST Allowlist

A pure mathematical `.bean` program declaring `bean <name>(...) -> (...) { ... }`.

- Range expressions `0..B` are allowed (`<int>..<ident_or_int>`); all other `..` path-traversal sequences are rejected.
- When `bean-lang==0.5.3` is installed, the body is parsed via `bean_ast.parse_bean_source`, typechecked via `bean_typecheck.typecheck_program`, and audited recursively against `ALLOWED_BEAN_AST_NODES`:
  - **Allowed**: `BeanProgram`, `Param`, `ParStmt`, `ForStmt`, `IfStmt`, `LetStmt`, `LetExpr`, `StoreStmt`, `BinOp`, `UnaryOp`, `VarRef`, `NumLit`, `IndexExpr`, `SliceRange`, `TupleExpr`, `MaskExpr`, `ClampExpr`, `SafeIdxExpr`, `GatherExpr`, `PermuteExpr`, `TileFoldExpr`, `ContractExpr`, `ContractSp24Expr`, `OuterExpr`, `BlockScaleExpr`, `BitOpExpr`, `PopOpExpr`, `ScanFoldExpr`.
  - **Explicitly rejected** (plus ANY class not in the allowlist, including `WhileTileStmt` and `SortExpr`): `OracleDecl`, `OracleCallExpr`, `AssumeClause`, `RandExpr`, `AbsentExpr`.

## Kind 2: `#@kind cbean` — Positive Capsule Allowlist

A canonical `bean-lang==0.5.3` `.cbean 1` Operator Capsule:

```text
cbean 1
capsule <name>
io_sig (<inputs>) -> (<outputs>)
state_sig (<state>)
capsule_json <<EOF
{ ... }
EOF
```

Enforced rules (pure-stdlib and via `bean_cbean.parse_cbean_text` when installed):

1. `capsule_json` is parsed with duplicate-key and non-finite constant rejection (`NaN`, `Infinity`, `-Infinity`).
2. Every nested object is checked against explicit positive key allowlists (`_CBEAN_TOP_KEYS`, `_CBEAN_STAGE_KEYS`, `_CBEAN_ALLOWED_METADATA_KEYS`, etc.); unknown keys and hook/extern/oracle fields are rejected.
3. `assumptions` must be empty `[]`.
4. `state_sig` / `mut_state` must not use `init_kind: "custom"`.
5. Every stage in `fwd_dag` and `bwd_dag` must have `kind == "gbean_v2"`, `extern_kind: null`, `extern_desc: {}`, `fallback_bean_spec: null`, `schedule_ir: null`, unique `stage_id`, and non-empty safe `gbean_v2_text` (no `oracles`, no `assumptions`, no `MegaExternNode`).
6. Both `fwd_dag` and `bwd_dag` must be acyclic across dataflow and `explicit_edges`.
7. Total stages across `fwd_dag` + `bwd_dag` must be `<= 16`.
8. **Training-race backward obligation:** whenever `challenges.contracts.get_race_contract(race)["requires_backward"]` is `true` (36 catalogue families, derived dynamically from `challenges/contracts/races.json`, including `A01`, `D05`, `M02`, `F01`, `C08`), `bwd_dag` must be present and non-empty.

## Resource Bounds (`analyze_sbean_resources`)

`analyze_sbean_resources(parsed_or_text, limits=None)` computes static worst-case bounds both with `bean-lang` installed (AST walk) and pure-stdlib (loop/shape regex scan):

- loop nesting depth and worst-case loop trip product
- estimated expanded ops
- declared tensor / buffer elements and estimated intermediate bytes
- estimated emitted code bytes
- AST node count and capsule stage count
- Fails closed on any unknown symbolic loop bound / tensor dimension not bounded by `limits["symbolic_dim_bounds"]` (or contract `cases` shapes for `cbean` `io_sig` tensors).

## Isolated Strict Verification (`verify_sbean_strict`)

`verify_sbean_strict(text, *, bean_lean_dir=None, lean_toolchain="leanprover/lean4:v4.36.0", timeout_s=30)` runs static validation + positive allowlists + `analyze_sbean_resources()`, then verifies `bean-lang==0.5.3`, `beanc`, `elan` toolchain `leanprover/lean4:v4.36.0`, and a matching Bean `lean/` workspace (`BEAN_LEAN_DIR` or `~/.cache/rtz-bean-lean/5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7/lean`).

- If preconditions are missing: returns `status: "unavailable"`, `verified: false`, `downgraded: false`.
- If validation or resources fail: returns `status: "failed"`.
- When all preconditions are present: runs `bean_verify_strict.verify_ml_strict` / `verify_alg_src_strict` (or `bean_cbean.verify_cbean_strict`) inside an isolated `python3 -I` subprocess with scrubbed `env`, `tempfile.TemporaryDirectory()`, timeout, and best-effort POSIX `resource.setrlimit`. Returns `status: "verified"` only on exit `0` with matching canonical `sbean_sha256` and core axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Shared Conformance Corpus

Cross-repo Python and TypeScript conformance fixtures live under [`challenges/corpus/sbean/`](../../challenges/corpus/sbean/manifest.json).

## CLI Usage

```bash
python3 -m checkers.bean.sbean check path/to/file.sbean
python3 -m checkers.bean.sbean check - < path/to/file.sbean
```
