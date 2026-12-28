# Safe Bean (`.sbean` v1) Specification

`.sbean` (**Safe Bean**) is Race to Zero's bounded, fail-closed submission wrapper around pure mathematical `.bean` programs and safe `.cbean 1` operator capsules. Raw `.bean`, `.cbean`, `.gbean`, `.lean`, `.olean`, `.cu`, `.hip`, `.py`, `.so`, and `.o` uploads remain **strictly rejected**.

## File Encoding and Hard Limits

| Property | Limit |
|---|---|
| Encoding | Plain UTF-8, no NUL bytes (`\x00`), no UTF-8 BOM (`EF BB BF`) |
| Size | `<= 32,768` bytes |
| Length | `<= 400` lines |
| Nesting depth | `<= 16` (delimiters, JSON depth, and Bean AST depth) |
| AST / array size | `<= 256` AST nodes (or body lines without `bean-lang`), JSON array length `<= 256` |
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

- `version=1` is exact.
- `kind` is `bean` or `cbean`.
- `race` matches `[A-Z][0-9]{2}` (e.g., `A01`, `M02`, `M03`, `C08`) or `demo-spmv`, `demo-causal`, `demo-ternary`.
- `spec_version` is a positive base-10 integer `>= 1`.
- `parent` is `none` or a bounded entry identifier (`[A-Za-z0-9][A-Za-z0-9._-]{0,63}`, no `..`).

## Kind 1: `#@kind bean`

A pure mathematical `.bean` program declaring `bean <name>(...) -> (...) { ... }`.

- Range expressions `0..B` are allowed (`<int>..<ident_or_int>`); all other `..` path-traversal sequences are rejected.
- When `bean-lang==0.5.3` is installed, the body is parsed via `bean_ast.parse_bean_source`, typechecked via `bean_typecheck.typecheck_program`, and recursively audited to reject `OracleDecl`, `OracleCallExpr`, `AssumeClause`, depth `> 16`, and node count `> 256`.

## Kind 2: `#@kind cbean`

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

Enforced rules (both pure-stdlib and via `bean_cbean.parse_cbean_text` when installed):

1. `capsule_json` is parsed with duplicate-key rejection and non-finite constant rejection (`NaN`, `Infinity`, `-Infinity`).
2. `assumptions` must be empty `[]`.
3. `metadata` must contain no hooks, externs, oracles, paths, URLs, flags, or initialiser keys.
4. `state_sig` must not use `init_kind: "custom"`.
5. Every stage in `fwd_dag` and `bwd_dag` must have `kind == "gbean_v2"`, `extern_kind: null`, `extern_desc: {}`, `fallback_bean_spec: null`, unique `stage_id`, and non-empty safe `gbean_v2_text` (no `oracles`, no `assumptions`, no `MegaExternNode`).
6. Both `fwd_dag` and `bwd_dag` must be acyclic across dataflow (producer → consumer buffer bindings) and `explicit_edges`.
7. Total stages across `fwd_dag` + `bwd_dag` must be `<= 16`.
8. **Training-race backward obligation:** for training races (including `A01`, `M02`, `C08`, and all other families in `TRAINING_RACES_REQUIRING_BWD`), `bwd_dag` must be present and non-empty.

## Shared Fail-Closed Static Safety Gate (Always Runs)

Even on clean CI checkouts without `bean-lang`, the pure-stdlib gate rejects:

- `oracle` / `oracles`, `assume`, non-empty `assumptions`
- `extern`, `MegaExternNode` (except canonical empty JSON placeholders `"extern_kind": null` and `"extern_desc": {}`)
- `prepare_hook`, `custom_inits`, `prepare`, `init_kind: "custom"`
- `import`, `#include`
- `..` (outside Bean range syntax `<int>..<ident_or_int>`), `file://`, `http://`, `https://`, and other URI schemes
- `__asm__`, `asm`, `__global__`, `__device__`, `ptx`
- `--allow-`, `--no-verify`, `-Xptxas`
- `NaN`, `Infinity`, `-Infinity`

## CLI Usage

```bash
python3 -m checkers.bean.sbean check path/to/file.sbean
python3 -m checkers.bean.sbean check - < path/to/file.sbean
```

Prints a JSON verdict (`valid`, `kind`, `race`, `sha256`, `bean_lang_checked`, `proof_verified: false`, `compilation_is_proof: false`, `reason`) and exits `0` when valid or `1` when rejected.

## Validation ≠ Proof

Passing `.sbean` validation, `bean_ast`/`bean_typecheck`, or `bean_cbean.parse_cbean_text` **never proves correctness or awards a race record**. `verify_sbean_strict` fails closed with `status: "unavailable"`, `verified: false`, and `downgraded: false` whenever `beanc`, Lean `v4.36.0`, or `BEAN_LEAN_DIR` is missing. A pinned independent Lean proof replay against the frozen race contract is still mandatory.
