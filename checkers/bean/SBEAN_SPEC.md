# Safe Bean (`.sbean` v1 & v2) Specification

`.sbean` (**Safe Bean**) is Race to Zero's sole public computational submission format:

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **"Race to Zero must never inadvertently turn the limitations of its representation or verification machinery into assumptions about the limits of computation."**

> **"Every race has two frontiers. Discover what is possible. Prove what is necessary. When they meet, the race is won."**

Safe Bean provides a bounded, fail-closed, statically typed declarative submission format covering five structured kinds:
- **`#@kind alg`** (v2): Race to Zero's bounded declarative profile for combinatorial structures not yet in upstream `bean-lang==0.5.3` (`perm`, `schedule`, `network`, `dag`, `cert`) — **not** a competing general-purpose language. Validated `#@kind alg` programs canonicalize deterministically and lower via a trusted lowerer into race-specific IR verified by pinned Lean 4.14.0 kernels.
- **`#@kind bound`** (v2): bounded declarative lower-bound / optimality proof certificate envelope (`strategy`, explicit `admissible_space`, `lower_bound`, optional `witness`), gated fail-closed (`disabled_pending_reviewed_verifier`) for any race/strategy lacking an independently reviewed verifier.
- **`#@kind opt`** (v2, **RSI@home**): bounded declarative optimizer strategy profile for `OPT-01..OPT-05` (`opt <ident> { ... }`, `capabilities eval_objective;`, zero raw JSON, zero external code/IO). Strictly isolated from algorithm lowering, Lean proof replay, and `plan_evaluated` records.
- **`#@kind bean`** (v1 & v2): bounded pure mathematical `.bean` programs checked against an explicit positive AST node allowlist (`30/35` upstream `bean_ast` classes allowed, including bounded `WhileTileStmt` and bounded `SortExpr`).
- **`#@kind cbean`** (v1 & v2): bounded safe `.cbean 1` operator capsules containing only `gbean_v2` stages.

Raw `.bean`, `.cbean`, `.gbean`, `.obean` (retired — consolidated into `.sbean` v2 `#@kind opt`), `.lean`, `.olean`, `.cu`, `.hip`, `.py`, `.so`, `.o`, and raw `plan.json` public uploads are **strictly rejected**. Raw JSON renamed to `.sbean` or wrapped inside an opaque container is **strictly rejected**.

Authoritative race rules (`accepted_kinds`, `requires_backward`, `resource_limits`) are loaded directly from [`challenges/contracts/`](../../challenges/contracts/) — no duplicate hardcoded race lists live in `checkers/bean/`.

---

## File Encoding and Hard Limits

| Property | Default Limit (overridden by `challenges/contracts`) |
|---|---|
| Encoding | Plain UTF-8, no NUL bytes (`\x00`), no UTF-8 BOM (`EF BB BF`) |
| Size (`version=1`) | `<= 32,768` bytes |
| Size (`version=2`, e.g. `O02`) | Contract-governed, up to `65,536` bytes |
| Length (`version=1`) | `<= 400` lines |
| Length (`version=2`, e.g. `O02`) | Contract-governed, up to `1,200` lines |
| Nesting depth | `<= 16` (delimiters, JSON depth, and AST depth) |
| AST node count | `<= 2,048` default; `<= 8,192` for `O02` / large `alg` networks |
| Comparator wires (`network`) | `<= 4,096` (further capped by race case `max_comparators`) |
| Certificate nodes (`cert`) | `1..64` nodes (`leaf` width `1..8`, `<= 64` wires; `merge` / `partition_merge` `<= 128` wires) |
| Loop nesting depth (`bean`) | `<= 4` |
| Loop trip product (`bean`) | `<= 65,536` (`<= 1,024` for `M03`) |
| Expanded ops | `<= 1,000,000` (`<= 8,192` for `M03`) |
| Tensor elements | `<= 67,108,864` (`<= 8,192` for `M03`) |
| Intermediate bytes | `<= 268,435,456` (256 MiB) |
| Emitted code bytes | `<= 262,144` (256 KiB) |
| Capsule stage count (`cbean`) | `<= 16` total stages across `fwd_dag` + `bwd_dag` |

---

## Mandatory Header Block

### Version 2 (`#@sbean version=2`) — Strict Order

Every `.sbean` v2 file begins immediately on line 1 with these directives in **exact order** (no leading blank lines, no duplicate keys, no unknown `#@` directives anywhere in the file):

```text
#@sbean version=2
#@kind alg | bound | bean | cbean
#@race <RACE_ID>
#@spec_version <INT >= 1>
#@case <CASE_ID>          (optional for full-race; required for single-case races e.g. N03-1, O02-1)
#@parent none | baseline | <ENTRY_ID>
```

- `#@kind` must be permitted by `get_race_contract(race)["accepted_kinds"]`.
- `#@case` matches `^[A-Za-z0-9][A-Za-z0-9._-]{0,31}$` (no `..`). It is mandatory when lowering single-case competitive races (`N03` v2, `O02` v1).
- `#@parent` accepts `none`, `baseline`, or an entry ID matching `^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$` (no `..`).

### Version 1 (`#@sbean version=1`) — Full Backward Compatibility

All existing `.sbean` v1 files (`#@kind bean` and `#@kind cbean`, 5 header lines without `#@case`) remain 100% supported with identical canonical SHA-256 digests:

```text
#@sbean version=1
#@kind bean | cbean
#@race <RACE_ID>
#@spec_version <INT >= 1>
#@parent none | <ENTRY_ID>
```

---

## Kind 0 (v2): `#@kind alg` — Typed Declarative Algorithmic Language

`#@kind alg` is a strictly bounded, typed declarative algorithmic language — **never** JSON wrapped in `.sbean`. Single-line `//` comments are permitted and stripped during canonicalization. Every syntax, type, bounds, reference, cycle, or safety violation emits an exact `line:col` diagnostic.

### Grammar (EBNF)

```ebnf
program          := "alg" ident "{" decl+ "}" ;
decl             := perm_decl | schedule_decl | network_decl | dag_decl | cert_decl ;

perm_decl        := "perm" ident "[" nat "]" "=" "[" nat ("," nat)* "]" ";"? ;

schedule_decl    := "schedule" ident "(" "rows" ":" nat ")" "{"
                      "visit" ident ";"
                      "restore" ("identity" | ident) ";"
                    "}" ;

network_decl     := "network" ident "(" "width" ":" nat "," "top_k" ":" nat ")" "{"
                      ( "cmp" "(" nat "," nat ")" ";" )*
                    "}" ;

dag_decl         := "dag" ident "(" "inputs" ":" nat "," "outputs" ":" nat ")" "{"
                      ( "node" ident "=" dag_op "(" dag_arg ("," dag_arg)* ")" ";" )*
                      "out" "[" dag_arg ("," dag_arg)* "]" ";"
                    "}" ;
dag_op           := "add" | "sub" | "mul" | "min" | "max" | "xor" | "select" | "neg" ;
dag_arg          := "in" "[" nat "]" | ident ;

cert_decl        := "cert" ident "{"
                      cert_node+
                      "root" ident ";"
                    "}" ;
cert_node        := leaf_node | merge_node | partition_merge_node | extract_max_node ;
leaf_node        := "leaf" ident "(" "width" ":" nat "," "top_k" ":" nat ")" "{"
                      ( "cmp" "(" nat "," nat ")" ";" )*
                    "}" ";"? ;
merge_node       := "merge" ident "(" "left" ":" ident "," "right" ":" ident "," "top_k" ":" nat ")" "{"
                      ( "cmp" "(" nat "," nat ")" ";" )*
                    "}" ";"? ;
partition_merge_node := "partition_merge" ident "("
                      "left" ":" ident "," "right" ":" ident ","
                      "left_wires" ":" "[" nat ("," nat)* "]" ","
                      "right_wires" ":" "[" nat ("," nat)* "]" ","
                      "top_k" ":" nat ")" "{"
                      ( "cmp" "(" nat "," nat ")" ";" )*
                    "}" ";"? ;
extract_max_node := "extract_max" ident "(" "width" ":" nat "," "top_k" ":" nat ")" ";" ;
```

### Static Type, Bounds, and Acyclicity Invariants (`#@kind alg`)

1. **Forbidden tokens (rejected with `line:col`):** `oracle`, `oracles`, `assume`, `extern`, `MegaExternNode`, `prepare_hook`, `custom_inits`, `prepare`, `import`, `#include`, URIs (`file://`, `http://`, `https://`, `ftp://`, `ssh://`, `git://`, `data:`, `javascript:`), inline asm (`asm`, `__asm__`), CUDA/PTX (`__global__`, `__device__`, `ptx`), compiler flags (`--allow-`, `--no-verify`, `-Xptxas`), path traversal (`..`), `NaN`, `Infinity`, NUL bytes, UTF-8 BOM, raw JSON bodies.
2. **Unique identifiers:** No duplicate top-level declaration names inside `alg`, no duplicate node names inside `dag` or `cert`.
3. **`perm <ident>[N]`:** `1 <= N <= 4096`; list length must equal `N`; every index `0 <= idx < N`; all indices must be distinct (valid bijection of `0..N-1`).
4. **`schedule <ident>(rows: N)`:** `visit <perm_ref>` must reference an earlier `perm` of length `N`; `restore` must be `identity` or an earlier `perm` of length `N`.
5. **`network <ident>(width: N, top_k: K)`:** `1 <= N <= 256`, `1 <= K <= N`, `<= 4,096` comparators; every `cmp(i, j)` must satisfy `0 <= i < j < N`. Supports both multiple `cmp(i, j);` per line and one per line.
6. **`dag <ident>(inputs: N, outputs: M)`:** `1 <= N <= 1024`, `1 <= M <= 1024`; arities strictly checked (`neg`: 1, `add`/`sub`/`mul`/`min`/`max`/`xor`: 2, `select`: 3); strict forward-only references (`in[k]` with `0 <= k < N`, or strictly earlier node IDs — cycles impossible); `out [...]` length must equal `M`.
7. **`cert <ident>`:** `1 <= nodes <= 64`; `leaf` requires `1 <= W <= 8`, `1 <= K <= W`, `<= 64` wires with `0 <= i < j < W`; `extract_max` requires `1 <= W <= 64`, `1 <= K <= W`; `merge` and `partition_merge` require `left` and `right` to reference **strictly earlier** declared nodes (rejecting cycles and forward references with `line:col`), `k1 == min(K, width[left])`, `k2 == min(K, width[right])`, `<= 128` merge wires with `0 <= i < j < k1 + k2`; `partition_merge` additionally requires `left_wires` (length `width[left]`) and `right_wires` (length `width[right]`) to be strictly increasing disjoint index lists partitioning `0..width[left]+width[right]-1`; exactly one `root <nid>;` referencing a declared node.

### Examples

#### `N03` v2 (`N03-1`)

```text
#@sbean version=2
#@kind alg
#@race N03
#@spec_version 2
#@case N03-1
#@parent baseline
alg n03_case1 {
  perm row_order[16] = [13, 1, 5, 9, 6, 10, 2, 14, 7, 3, 11, 15, 0, 12, 4, 8];
  schedule spmv_sched(rows: 16) {
    visit row_order;
    restore identity;
  }
}
```

#### `O02` v1 (`O02-1`)

```text
#@sbean version=2
#@kind alg
#@race O02
#@spec_version 1
#@case O02-1
#@parent baseline
alg o02_case1 {
  network topk_net(width: 16, top_k: 3) {
    cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);
    cmp(4, 5); cmp(6, 7); cmp(4, 6); cmp(5, 7); cmp(5, 6);
    cmp(0, 4); cmp(2, 6); cmp(2, 4); cmp(1, 5); cmp(1, 2);
    cmp(8, 9); cmp(10, 11); cmp(8, 10); cmp(9, 11); cmp(9, 10);
    cmp(12, 13); cmp(14, 15); cmp(12, 14); cmp(13, 15); cmp(13, 14);
    cmp(8, 12); cmp(10, 14); cmp(10, 12); cmp(9, 13); cmp(9, 10);
    cmp(0, 8); cmp(2, 10); cmp(2, 8); cmp(1, 9); cmp(1, 2);
  }
  cert topk_cert {
    leaf n0(width: 4, top_k: 3) {
      cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);
    };
    merge n1(left: n0, right: n0, top_k: 3) {
      cmp(0, 3); cmp(2, 5); cmp(2, 3); cmp(1, 4); cmp(1, 2);
    };
    merge n2(left: n1, right: n1, top_k: 3) {
      cmp(0, 3); cmp(2, 5); cmp(2, 3); cmp(1, 4); cmp(1, 2);
    };
    root n2;
  }
}
```

---

## Kind 0b (v2): `#@kind bound` — Bounded Declarative Lower-Bound Certificates

`#@kind bound` declares a non-executable lower-bound / optimality proof certificate bound explicitly to a race's full admissible space:

```text
#@sbean version=2
#@kind bound
#@race <RACE_ID>
#@spec_version <INT >= 1>
#@case <CASE_ID>
#@parent none
bound <ident> {
  strategy exhaustive_finite | inequality | combinatorial | sat_unsat | compositional | lean_theorem;
  admissible_space "<contract-bound admissible space identifier>";
  lower_bound <INT >= 0>;
  witness "<optional non-executable certificate or Lean theorem identifier>";
}
```

- **Production fail-closed gate:** Any race/strategy lacking an independently reviewed lower-bound verifier fails closed with `status="disabled_pending_reviewed_verifier"` and `rejection_category="lower_bound_verifier_disabled"`. No manufactured optimality claims are permitted for `N03` v2 or `O02` v1.

---

## Canonicalization and Trusted Lowering

- `canonicalize_sbean(raw_or_doc) -> tuple[str, str]` returns `(canonical_text, canonical_sbean_sha256)`. For `#@kind alg`, canonicalization formats directly from the typed AST (stripping comments and normalizing whitespace and comparator wrapping to 8 per line), guaranteeing invariance to formatting changes and exact idempotency. For v1 `bean`/`cbean`, canonicalization preserves the exact v1 canonical digest.
- `lower_sbean_to_race_ir(raw_or_doc) -> LoweredRaceIR` lowers a validated `.sbean` v2 `#@kind alg` document into the exact internal Lean-replayable race IR dict (`ir_dict`) and computes `lowered_ir_sha256`:
  - **`N03` v2:** requires `#@case` in `{N03-1, N03-2, N03-3}`, exactly one `schedule` with `restore identity;` and a matching-length `perm`; lowers to `{"race_id": "n03-competitive-v2", "spec_version": 2, "parent_id": ..., "plan": {"case_id": <case>, "order": [...]}}`.
  - **`O02` v1:** requires `#@case` in `{O02-1, O02-2, O02-3}`, exactly one `network` and one `cert` matching case `(width, top_k, max_comparators)`; verifies `cert` DAG acyclicity AND **verifies `cert` flattens to the EXACT submitted `network` wire list** (a valid cert for a different network fails closed!); lowers to `{"race_id": "o02-topk-v1", "spec_version": 1, "parent_id": ..., "plan": {"case_id": <case>, "wires": [...], "cert_nodes": [...]}}`.
  - **`M03` v1 (`#@kind alg`):** optional `dag(inputs: 32, outputs: 16)` with `add`/`sub` ops lowers to `{"race_id": "demo-ternary", "spec_version": 1, "parent_id": ..., "plan": {"ops": [...], "out": [...]}}`.

---

## Kind 1: `#@kind bean` — Positive AST Allowlist

A pure mathematical `.bean` program declaring `bean <name>(...) -> (...) { ... }`.

- Range expressions `0..B` are allowed (`<int>..<ident_or_int>`); all other `..` path-traversal sequences are rejected.
- When `bean-lang==0.5.3` is installed, the body is parsed via `bean_ast.parse_bean_source`, typechecked via `bean_typecheck.typecheck_program`, and audited recursively against `ALLOWED_BEAN_AST_NODES` (`30/35` classes):
  - **Allowed**: `BeanProgram`, `Param`, `ParStmt`, `ForStmt`, `WhileTileStmt` (strict constant integer `1 <= max_iters <= max_loop_trip_count`, counted toward loop nesting depth and worst-case expanded ops; unbounded/missing/non-int `max_iters` rejected), `IfStmt`, `LetStmt`, `LetExpr`, `StoreStmt`, `BinOp`, `UnaryOp`, `VarRef`, `NumLit`, `IndexExpr`, `SliceRange`, `TupleExpr`, `MaskExpr`, `ClampExpr`, `SafeIdxExpr`, `GatherExpr`, `PermuteExpr`, `TileFoldExpr`, `ContractExpr`, `ContractSp24Expr`, `OuterExpr`, `BlockScaleExpr`, `BitOpExpr`, `PopOpExpr`, `ScanFoldExpr`, `SortExpr` (`op in {"sort_asc", "sort_desc", "argsort_asc", "argsort_desc"}`, charged bounded `N * ceil(log2(max(2, N)))` against `max_expanded_ops`).
  - **Explicitly rejected** (plus ANY class not in the allowlist): `OracleDecl`, `OracleCallExpr`, `AssumeClause`, `RandExpr`, `AbsentExpr`.

---

## Kind 2: `#@kind cbean` — Positive Capsule Allowlist

A canonical `bean-lang==0.5.3` `.cbean 1` Operator Capsule (`cbean 1` / `capsule` / `io_sig` / `state_sig` / `capsule_json <<EOF ... EOF`).

Enforced rules (pure-stdlib and via `bean_cbean.parse_cbean_text` when installed):

1. `capsule_json` is parsed with duplicate-key and non-finite constant rejection (`NaN`, `Infinity`, `-Infinity`).
2. Every nested object is checked against explicit positive key allowlists (`_CBEAN_TOP_KEYS`, `_CBEAN_STAGE_KEYS`, `_CBEAN_ALLOWED_METADATA_KEYS`, etc.); unknown keys and hook/extern/oracle fields are rejected.
3. `assumptions` must be empty `[]`.
4. `state_sig` / `mut_state` must not use `init_kind: "custom"`.
5. Every stage in `fwd_dag` and `bwd_dag` must have `kind == "gbean_v2"`, `extern_kind: null`, `extern_desc: {}`, `fallback_bean_spec: null`, `schedule_ir: null`, unique `stage_id`, and non-empty safe `gbean_v2_text`.
6. Both `fwd_dag` and `bwd_dag` must be acyclic across dataflow and `explicit_edges`.
7. Total stages across `fwd_dag` + `bwd_dag` must be `<= 16`.
8. **Training-race backward obligation:** whenever `challenges.contracts.get_race_contract(race)["requires_backward"]` is `true`, `bwd_dag` must be present and non-empty.

---

## Resource Bounds (`analyze_sbean_resources`)

`analyze_sbean_resources(parsed_or_text, limits=None)` computes static worst-case bounds across all three kinds (`alg`, `bean`, `cbean`) with pure Python stdlib (plus `bean-lang` AST walk when installed):

- source bytes, line count, delimiter/AST nesting depth, AST node count
- `alg` comparator wire count, certificate node count, permutation elements, DAG node count
- `bean` loop nesting depth, worst-case loop trip product, expanded ops, tensor elements, intermediate bytes
- `cbean` capsule stage count, tensor elements, workspace & intermediate bytes
- Fails closed on any unknown symbolic bound or exceeded contract limit.

---

## Verification Boundary

Static `.sbean` validation, canonicalization, and lowering are **preliminary safety checks — NEVER a formal proof**. Authoritative mathematical verification runs pinned Lean 4.14.0 kernels (`checkers/semantic.py` + `checkers/replay.py`):

```bash
python3 -m checkers.bean.sbean check path/to/candidate.sbean
python3 -m checkers.replay --input path/to/candidate.sbean
```

## Shared Conformance Corpus

Cross-repo Python and TypeScript conformance fixtures live under [`challenges/corpus/sbean/`](../../challenges/corpus/sbean/manifest.json).
