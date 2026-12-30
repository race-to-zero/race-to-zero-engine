# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Race-specific semantic verifiers for Race to Zero.

Every accepted mathematical proof reuses the pinned pure core Lean 4.14.0
checkers (`RaceToZero.M03`, `RaceToZero.N03`, `RaceToZero.A01Tutorial`,
`RaceToZero.A01Training`) with ZERO `sorry`, ZERO `native_decide`, and ZERO
custom axioms.

Fail-closed contract:
- Static `.sbean` safety validation or Bean compilation NEVER establishes
  mathematical equivalence.
- Families without an implemented, proved semantic checker return
  `status="unimplemented"` and never silently pass.
- For A01 causal SDPA, tile-plan coverage is kept strictly separate from full
  attention forward/backward/numerical correctness.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import math
import re
from typing import Any

from . import replay as lean_replay
from .bean import sbean

try:
    import bean_ast  # type: ignore[import-not-found]
    _HAS_BEAN_AST = True
except ImportError:
    bean_ast = None  # type: ignore[assignment]
    _HAS_BEAN_AST = False

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

A01_UNPROVED_OBLIGATIONS: tuple[str, ...] = (
    "exact softmax semantics",
    "online log-sum-exp numerical stability",
    "BF16/FP16/FP32 floating-point error bounds",
    "causal masking semantics",
    "dQ, dK, dV gradient correctness",
)

_M03_COPY_FIXTURE_STAGES: frozenset[str] = frozenset({"fwd_copy", "bwd_copy"})
_COPY_ONLY_ISA_TOKENS: frozenset[str] = frozenset({
    "enter_par",
    "load_tensor",
    "store_out",
    "end_block",
    "noop",
})

_FALLBACK_BEAN_SIG_RE = re.compile(
    r"^\s*bean\s+[A-Za-z_][A-Za-z0-9_]*\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z0-9_]+)\[([^\]]+)\]\s*\)"
    r"\s*->\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z0-9_]+)\[([^\]]+)\]\s*\)\s*\{",
    re.MULTILINE,
)
_FALLBACK_PAR_RE = re.compile(r"^\s*par\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+0\.\.[A-Za-z0-9_]+\s*\{$")
_FALLBACK_LET_IDX_RE = re.compile(
    r"^\s*let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\[([^\]]+)\]\s*;?\s*$"
)
_FALLBACK_LET_BIN_RE = re.compile(
    r"^\s*let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*([+-])\s*([A-Za-z_][A-Za-z0-9_]*)\s*;?\s*$"
)
_FALLBACK_LET_VAR_RE = re.compile(
    r"^\s*let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*;?\s*$"
)
_FALLBACK_STORE_VAR_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_]*)\[([^\]]+)\]\s*:?=\s*([A-Za-z_][A-Za-z0-9_]*)\s*;?\s*$"
)
_FALLBACK_STORE_BIN_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_]*)\[([^\]]+)\]\s*:?=\s*([A-Za-z_][A-Za-z0-9_]*)\s*([+-])\s*([A-Za-z_][A-Za-z0-9_]*)\s*;?\s*$"
)


class SemanticExtractionError(ValueError):
    """Raised when a candidate program cannot be safely mapped into the race model."""


@dataclass(frozen=True)
class SemanticResult:
    """Structured result of a race-specific semantic verifier."""

    race_id: str
    spec_version: int
    status: str  # "proved" | "passed" | "failed" | "pending" | "unimplemented"
    math_ok: bool
    cost_metric: str | None
    derived_cost: int | None
    theorem: str | None
    lean_version: str | None
    axioms: tuple[str, ...] = ()
    parser_mode: str = "none"
    gradient_status: str = "not_applicable"
    numerical_status: str = "pending"
    numerical_detail: str = ""
    unproved_obligations: tuple[str, ...] = ()
    tile_plan_result: dict[str, Any] | None = None
    replay_receipt: dict[str, Any] | None = None
    detail: str = ""
    extracted_program: dict[str, Any] | None = None
    metadata: dict[str, Any] = field(default_factory=dict)
    isolation_receipt: dict[str, Any] | None = None
    canonical_sbean_sha256: str | None = None
    lowered_ir_sha256: str | None = None
    case_id: str | None = None
    rejection_category: str | None = None
    canonical_network_sha256: str | None = None
    proof_strategy: str | None = None


def _exact_int_from_num(val: Any, label: str) -> int:
    if type(val) is int:
        return val
    # bean-lang==0.5.3 `bean_ast` parses integer index literals like `x[p, 0]` as `0.0`.
    if type(val) is float and math.isfinite(val) and val.is_integer():
        return int(val)
    raise SemanticExtractionError(f"{label} must be an exact integer (got {type(val).__name__}: {val!r}).")


def _parse_shape_dims(raw_shape: list[str] | str) -> tuple[int, bool]:
    """Return `(vector_len, is_batched)` for `[B, N]` or `[N]` shapes."""
    if isinstance(raw_shape, str):
        dims = [d.strip() for d in raw_shape.split(",") if d.strip()]
    else:
        dims = [str(d).strip() for d in raw_shape]
    if len(dims) == 1 and dims[0].isdigit():
        return int(dims[0]), False
    if len(dims) == 2 and dims[1].isdigit():
        return int(dims[1]), True
    raise SemanticExtractionError(
        f"Expected tensor shape [B, N] or [N] with constant integer N, got {dims!r}."
    )


def _resolve_tensor_col(indices: list[Any], par_var: str | None, limit: int, label: str) -> int:
    if par_var is not None:
        if len(indices) != 2:
            raise SemanticExtractionError(f"{label} must index with [{par_var}, const_col].")
        row_idx, col_idx = indices
        if _HAS_BEAN_AST and isinstance(row_idx, bean_ast.VarRef):
            if row_idx.name != par_var:
                raise SemanticExtractionError(f"{label} row index must be '{par_var}', got '{row_idx.name}'.")
        elif isinstance(row_idx, str):
            if row_idx != par_var:
                raise SemanticExtractionError(f"{label} row index must be '{par_var}', got '{row_idx}'.")
        else:
            raise SemanticExtractionError(f"{label} row index must be loop variable '{par_var}'.")
    else:
        if len(indices) != 1:
            raise SemanticExtractionError(f"{label} must index with [const_col].")
        col_idx = indices[0]

    if _HAS_BEAN_AST and isinstance(col_idx, bean_ast.NumLit):
        col = _exact_int_from_num(col_idx.value, f"{label} column")
    elif isinstance(col_idx, str) and col_idx.isdigit():
        col = int(col_idx)
    else:
        raise SemanticExtractionError(f"{label} column index must be a constant integer literal.")

    if col < 0 or col >= limit:
        raise SemanticExtractionError(f"{label} column index {col} out of bounds [0, {limit}).")
    return col


def _extract_m03_with_bean_ast(body: str) -> tuple[dict[str, Any], str, dict[str, Any]]:
    """Extract straight-line M03 add/sub DAG via pinned `bean_ast.parse_bean_source`."""
    try:
        prog = bean_ast.parse_bean_source(body)
    except Exception as exc:
        raise SemanticExtractionError(f"bean_ast parse failed: {exc}") from exc

    if prog.oracles or prog.assumptions or prog.states:
        raise SemanticExtractionError("M03 programs must not declare oracles, assumptions, or state.")
    if len(prog.inputs) != 1 or len(prog.outputs) != 1:
        raise SemanticExtractionError("M03 requires exactly 1 input tensor and 1 output tensor.")

    in_param = prog.inputs[0]
    out_param = prog.outputs[0]
    if in_param.dtype not in ("i32", "i64", "int") or out_param.dtype not in ("i32", "i64", "int"):
        raise SemanticExtractionError(
            f"M03 requires integer input/output dtypes (got {in_param.dtype!r} -> {out_param.dtype!r})."
        )
    in_len, in_batched = _parse_shape_dims(in_param.shape)
    out_len, out_batched = _parse_shape_dims(out_param.shape)
    if in_len != 32 or out_len != 16 or in_batched != out_batched:
        raise SemanticExtractionError(
            f"M03 requires shape [B, 32] -> [B, 16] (or [32] -> [16]), "
            f"got {in_param.shape!r} -> {out_param.shape!r}."
        )

    par_var: str | None = None
    stmts: list[Any]
    if in_batched:
        if len(prog.body) != 1 or not isinstance(prog.body[0], bean_ast.ParStmt):
            raise SemanticExtractionError("Batched M03 program must have a single top-level `par` block.")
        par = prog.body[0]
        par_var = par.var
        stmts = list(par.body)
    else:
        stmts = list(prog.body)

    env: dict[str, int] = {}
    ops: list[list[Any]] = []
    out_map: dict[int, int] = {}

    def _resolve_expr(expr: Any, ctx: str) -> int:
        if isinstance(expr, bean_ast.VarRef):
            if expr.name not in env:
                raise SemanticExtractionError(f"{ctx} references undefined variable '{expr.name}'.")
            return env[expr.name]
        if isinstance(expr, bean_ast.IndexExpr):
            if expr.tensor != in_param.name:
                raise SemanticExtractionError(
                    f"{ctx} reads unexpected tensor '{expr.tensor}' (expected '{in_param.name}')."
                )
            if expr.transposed:
                raise SemanticExtractionError(f"{ctx} transposed indexing is forbidden in M03.")
            return _resolve_tensor_col(expr.indices, par_var, 32, ctx)
        if isinstance(expr, bean_ast.BinOp):
            if expr.op not in ("+", "-"):
                raise SemanticExtractionError(
                    f"{ctx} uses forbidden operator '{expr.op}'; only '+' and '-' are allowed in M03."
                )
            l_reg = _resolve_expr(expr.lhs, f"{ctx}.lhs")
            r_reg = _resolve_expr(expr.rhs, f"{ctx}.rhs")
            kind = "add" if expr.op == "+" else "sub"
            ops.append([kind, l_reg, r_reg])
            return 32 + len(ops) - 1
        raise SemanticExtractionError(
            f"{ctx} contains unsupported AST node {type(expr).__name__} for M03 add/sub DAG."
        )

    for stmt in stmts:
        if isinstance(stmt, bean_ast.LetStmt):
            if len(stmt.targets) != 1:
                raise SemanticExtractionError("M03 `let` must bind exactly one target variable.")
            name = stmt.targets[0]
            if name in env:
                raise SemanticExtractionError(f"SSA violation: variable '{name}' reassigned.")
            reg = _resolve_expr(stmt.rhs, f"let {name}")
            env[name] = reg
        elif isinstance(stmt, bean_ast.StoreStmt):
            if stmt.is_atomic:
                raise SemanticExtractionError("Atomic stores are forbidden in M03.")
            if stmt.target != out_param.name:
                raise SemanticExtractionError(
                    f"Store targets unexpected tensor '{stmt.target}' (expected '{out_param.name}')."
                )
            oi = _resolve_tensor_col(stmt.indices, par_var, 16, f"store {stmt.target}")
            if oi in out_map:
                raise SemanticExtractionError(f"Duplicate output write to index {oi}.")
            out_map[oi] = _resolve_expr(stmt.rhs, f"store {stmt.target}[{oi}]")
        else:
            raise SemanticExtractionError(
                f"Unsupported statement {type(stmt).__name__} in M03 straight-line DAG."
            )

    if len(out_map) != 16:
        missing = sorted(set(range(16)) - set(out_map.keys()))
        raise SemanticExtractionError(f"M03 output incomplete; missing indices {missing}.")

    out_list = [out_map[i] for i in range(16)]
    return {"ops": ops, "out": out_list}, "bean_ast", {
        "input_dtype": in_param.dtype,
        "output_dtype": out_param.dtype,
        "bean_name": prog.name,
    }


def _extract_m03_with_fallback_parser(body: str) -> tuple[dict[str, Any], str, dict[str, Any]]:
    """Strict deterministic fallback parser when `bean-lang` is not installed."""
    m_sig = _FALLBACK_BEAN_SIG_RE.search(body)
    if not m_sig:
        raise SemanticExtractionError("Fallback parser could not match M03 bean signature.")
    in_name, in_dtype, in_shape_raw, out_name, out_dtype, out_shape_raw = m_sig.groups()
    if in_dtype not in ("i32", "i64", "int") or out_dtype not in ("i32", "i64", "int"):
        raise SemanticExtractionError(
            f"M03 requires integer dtypes (got {in_dtype!r} -> {out_dtype!r})."
        )
    in_len, in_batched = _parse_shape_dims(in_shape_raw)
    out_len, out_batched = _parse_shape_dims(out_shape_raw)
    if in_len != 32 or out_len != 16 or in_batched != out_batched:
        raise SemanticExtractionError(
            f"M03 requires shape [B, 32] -> [B, 16] (or [32] -> [16]), "
            f"got [{in_shape_raw}] -> [{out_shape_raw}]."
        )

    inner_lines = body[m_sig.end():].splitlines()
    par_var: str | None = None
    env: dict[str, int] = {}
    ops: list[list[Any]] = []
    out_map: dict[int, int] = {}
    brace_depth = 1

    for raw_line in inner_lines:
        line = raw_line.split("//", 1)[0].strip()
        if not line:
            continue
        if line == "}":
            brace_depth -= 1
            if brace_depth < 0:
                raise SemanticExtractionError("Unbalanced closing brace in fallback parser.")
            continue
        if in_batched and par_var is None:
            m_par = _FALLBACK_PAR_RE.match(line)
            if not m_par:
                raise SemanticExtractionError(f"Expected `par p in 0..B {{` in M03 body, got {line!r}.")
            par_var = m_par.group(1)
            brace_depth += 1
            continue

        m_idx = _FALLBACK_LET_IDX_RE.match(line)
        if m_idx:
            target, tensor, idx_str = m_idx.groups()
            if target in env:
                raise SemanticExtractionError(f"SSA violation: variable '{target}' reassigned.")
            if tensor != in_name:
                raise SemanticExtractionError(f"Unexpected tensor read '{tensor}'.")
            parts = [p.strip() for p in idx_str.split(",")]
            col = _resolve_tensor_col(parts, par_var, 32, f"let {target}")
            env[target] = col
            continue

        m_bin = _FALLBACK_LET_BIN_RE.match(line)
        if m_bin:
            target, lhs, op_sym, rhs = m_bin.groups()
            if target in env:
                raise SemanticExtractionError(f"SSA violation: variable '{target}' reassigned.")
            if lhs not in env or rhs not in env:
                raise SemanticExtractionError(f"Undefined operand in '{line}'.")
            ops.append(["add" if op_sym == "+" else "sub", env[lhs], env[rhs]])
            env[target] = 32 + len(ops) - 1
            continue

        m_var = _FALLBACK_LET_VAR_RE.match(line)
        if m_var:
            target, src = m_var.groups()
            if target in env:
                raise SemanticExtractionError(f"SSA violation: variable '{target}' reassigned.")
            if src not in env:
                raise SemanticExtractionError(f"Undefined variable '{src}'.")
            env[target] = env[src]
            continue

        m_sbin = _FALLBACK_STORE_BIN_RE.match(line)
        if m_sbin:
            target, idx_str, lhs, op_sym, rhs = m_sbin.groups()
            if target != out_name:
                raise SemanticExtractionError(f"Unexpected output store target '{target}'.")
            parts = [p.strip() for p in idx_str.split(",")]
            oi = _resolve_tensor_col(parts, par_var, 16, f"store {target}")
            if oi in out_map:
                raise SemanticExtractionError(f"Duplicate output write to index {oi}.")
            if lhs not in env or rhs not in env:
                raise SemanticExtractionError(f"Undefined operand in '{line}'.")
            ops.append(["add" if op_sym == "+" else "sub", env[lhs], env[rhs]])
            out_map[oi] = 32 + len(ops) - 1
            continue

        m_svar = _FALLBACK_STORE_VAR_RE.match(line)
        if m_svar:
            target, idx_str, src = m_svar.groups()
            if target != out_name:
                raise SemanticExtractionError(f"Unexpected output store target '{target}'.")
            parts = [p.strip() for p in idx_str.split(",")]
            oi = _resolve_tensor_col(parts, par_var, 16, f"store {target}")
            if oi in out_map:
                raise SemanticExtractionError(f"Duplicate output write to index {oi}.")
            if src not in env:
                raise SemanticExtractionError(f"Undefined variable '{src}'.")
            out_map[oi] = env[src]
            continue

        raise SemanticExtractionError(f"Unsupported statement in fallback parser: {line!r}.")

    if brace_depth != 0:
        raise SemanticExtractionError("Unbalanced braces in M03 bean body.")
    if len(out_map) != 16:
        missing = sorted(set(range(16)) - set(out_map.keys()))
        raise SemanticExtractionError(f"M03 output incomplete; missing indices {missing}.")

    return {"ops": ops, "out": [out_map[i] for i in range(16)]}, "stdlib_fallback_parser", {
        "input_dtype": in_dtype,
        "output_dtype": out_dtype,
    }


def extract_m03_program_from_sbean(sbean_text: str | bytes) -> tuple[dict[str, Any], str, dict[str, Any]]:
    """Extract `(prog_dict, parser_mode, meta)` from an M03 `.sbean` submission."""
    doc = sbean.parse_sbean(sbean_text)
    if doc.header.kind != "bean":
        raise SemanticExtractionError(
            f"M03 semantic verifier expects #@kind bean, got {doc.header.kind!r}."
        )
    if _HAS_BEAN_AST:
        return _extract_m03_with_bean_ast(doc.body)
    return _extract_m03_with_fallback_parser(doc.body)


def verify_m03_sbean_semantics(
    sbean_text: str | bytes,
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
) -> SemanticResult:
    """Verify M03 exact integer matrix-vector semantics against `RaceToZero.M03`."""
    if type(replay_lean) is not bool:
        return SemanticResult(
            race_id="M03",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="binary_add_sub_ops",
            derived_cost=None,
            theorem="RaceToZero.M03.checkM03_sound",
            lean_version=None,
            parser_mode="none",
            gradient_status="not_applicable",
            numerical_status="failed",
            numerical_detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
            detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
        )
    try:
        prog, parser_mode, meta = extract_m03_program_from_sbean(sbean_text)
    except (sbean.SBeanError, SemanticExtractionError) as exc:
        return SemanticResult(
            race_id="M03",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="binary_add_sub_ops",
            derived_cost=None,
            theorem="RaceToZero.M03.checkM03_sound",
            lean_version=None,
            parser_mode="bean_ast" if _HAS_BEAN_AST else "stdlib_fallback_parser",
            gradient_status="not_applicable",
            numerical_status="failed",
            numerical_detail=str(exc),
            detail=f"Failed to extract M03 add/sub DAG: {exc}",
        )

    ops_tuples = [(str(k), int(l), int(r)) for k, l, r in prog["ops"]]
    out_list = [int(v) for v in prog["out"]]
    py_ok, py_cost, py_err = lean_replay._m03_eval(ops_tuples, out_list)
    dtype_note = (
        f"Exact arbitrary-precision Int semantics verified (declared dtype "
        f"{meta.get('input_dtype', 'i32')} -> {meta.get('output_dtype', 'i32')}; "
        f"row L1 norm <= 6, so no i32 overflow for |x_j| <= 2^28, though full i32 "
        f"range overflow is NOT ruled out by M03.lean)."
    )

    if not replay_lean:
        from security import sandbox as rtz_sandbox

        skipped_iso = rtz_sandbox.evaluate_isolation_policy(
            rtz_sandbox.development_isolation_policy() if isolation_policy is None else isolation_policy
        ).to_dict()
        if skipped_iso.get("sandbox_status") == "enforced":
            skipped_iso["sandbox_status"] = "not_requested"
            skipped_iso["enforced_isolation"] = {k: False for k in skipped_iso["enforced_isolation"]}
            skipped_iso["note"] = rtz_sandbox.SKIPPED_LIVE_TEST_NOTE
        return SemanticResult(
            race_id="M03",
            spec_version=1,
            status="passed" if py_ok else "failed",
            math_ok=py_ok,
            cost_metric="binary_add_sub_ops",
            derived_cost=py_cost if py_ok else None,
            theorem="RaceToZero.M03.checkM03_sound",
            lean_version=None,
            parser_mode=parser_mode,
            gradient_status="not_applicable",
            numerical_status="pending" if py_ok else "failed",
            numerical_detail=(
                "Lean 4 replay skipped; Python symbolic reference only. " + dtype_note
                if py_ok else (py_err or "M03 check failed.")
            ),
            unproved_obligations=(
                ("Lean 4.14.0 kernel replay not run (replay_lean=False)",)
                if py_ok else ()
            ),
            detail=(
                f"Python symbolic check matched m03W ({py_cost} ops); Lean replay skipped."
                if py_ok else (py_err or "M03 semantic check failed.")
            ),
            extracted_program=prog,
            metadata=meta,
            isolation_receipt=skipped_iso,
        )

    payload = {
        "race_id": "demo-ternary",
        "spec_version": 1,
        "parent_id": None,
        "plan": prog,
    }
    receipt = lean_replay.verify_payload_bytes(
        json.dumps(payload).encode("utf-8"),
        isolation_policy=isolation_policy,
    )
    accepted = receipt.get("accepted") is True
    axioms = tuple(receipt.get("axioms", []))
    bad_axioms = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
    iso_receipt = receipt.get("isolation_receipt")

    if accepted and not bad_axioms:
        return SemanticResult(
            race_id="M03",
            spec_version=1,
            status="proved",
            math_ok=True,
            cost_metric="binary_add_sub_ops",
            derived_cost=receipt["cost"],
            theorem=receipt["theorem"],
            lean_version=receipt["lean_version"],
            axioms=axioms,
            parser_mode=parser_mode,
            gradient_status="not_applicable",
            numerical_status="proved",
            numerical_detail=dtype_note,
            unproved_obligations=(
                "finite-width i32 overflow outside |x_j| <= 2^28",
                "GPU kernel lowering and latency",
            ),
            replay_receipt=receipt,
            detail=(
                f"Proved exact y = W x for all integer vectors x of length 32 "
                f"in {receipt['cost']} binary add/sub ops via Lean 4.14.0 "
                f"(parser={parser_mode})."
            ),
            extracted_program=prog,
            metadata=meta,
            isolation_receipt=iso_receipt,
        )

    err_msg = receipt.get("error") or py_err or "Lean 4 rejected M03 program."
    if bad_axioms:
        err_msg = f"Disallowed Lean axioms: {bad_axioms}."
    return SemanticResult(
        race_id="M03",
        spec_version=1,
        status="failed",
        math_ok=False,
        cost_metric="binary_add_sub_ops",
        derived_cost=None,
        theorem="RaceToZero.M03.checkM03_sound",
        lean_version=receipt.get("lean_version"),
        axioms=axioms,
        parser_mode=parser_mode,
        gradient_status="not_applicable",
        numerical_status="failed",
        numerical_detail=err_msg,
        replay_receipt=receipt,
        detail=f"Lean 4.14.0 rejected M03 program: {err_msg}",
        extracted_program=prog,
        metadata=meta,
        isolation_receipt=iso_receipt,
    )


def verify_n03_semantics(
    submission: dict[str, Any] | list[int] | str | bytes,
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
) -> SemanticResult:
    """Verify N03 (`demo-spmv`) row-permutation LRU miss count via `RaceToZero.N03`."""
    if type(replay_lean) is not bool:
        return SemanticResult(
            race_id="N03",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="lru_block_reads",
            derived_cost=None,
            theorem="RaceToZero.N03.checkN03_full_sound",
            lean_version=None,
            parser_mode="json_plan",
            gradient_status="not_applicable",
            numerical_status="not_applicable",
            detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
        )
    try:
        if isinstance(submission, list):
            payload: dict[str, Any] = {
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": None,
                "plan": {"order": submission},
            }
        elif isinstance(submission, dict):
            payload = submission
        elif isinstance(submission, (bytes, bytearray)):
            payload = json.loads(submission.decode("utf-8"))
        elif isinstance(submission, str):
            payload = json.loads(submission)
        else:
            raise ValueError(f"Unsupported N03 submission type: {type(submission).__name__}.")
    except Exception as exc:
        return SemanticResult(
            race_id="N03",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="lru_block_reads",
            derived_cost=None,
            theorem="RaceToZero.N03.checkN03_full_sound",
            lean_version=None,
            parser_mode="json_plan",
            gradient_status="not_applicable",
            numerical_status="not_applicable",
            detail=f"Invalid N03 JSON submission: {exc}",
        )

    if not replay_lean:
        order = payload.get("plan", {}).get("order") if isinstance(payload.get("plan"), dict) else None
        if not isinstance(order, list) or not all(type(x) is int and x >= 0 for x in order):
            return SemanticResult(
                race_id="N03",
                spec_version=1,
                status="failed",
                math_ok=False,
                cost_metric="lru_block_reads",
                derived_cost=None,
                theorem="RaceToZero.N03.checkN03_full_sound",
                lean_version=None,
                parser_mode="json_plan",
                gradient_status="not_applicable",
                numerical_status="not_applicable",
                detail="N03 plan.order must be a list of non-negative integers.",
            )
        ok, cost, err = lean_replay._n03_eval(order)
        return SemanticResult(
            race_id="N03",
            spec_version=1,
            status="passed" if ok else "failed",
            math_ok=ok,
            cost_metric="lru_block_reads",
            derived_cost=cost if ok else None,
            theorem="RaceToZero.N03.checkN03_full_sound",
            lean_version=None,
            parser_mode="json_plan",
            gradient_status="not_applicable",
            numerical_status="not_applicable",
            unproved_obligations=(
                ("Lean 4.14.0 kernel replay not run (replay_lean=False)",) if ok else ()
            ),
            detail=(
                f"Python LRU check yielded {cost} block reads; Lean replay skipped."
                if ok else (err or "Invalid N03 permutation.")
            ),
        )

    receipt = lean_replay.verify_payload_bytes(
        json.dumps(payload).encode("utf-8"),
        isolation_policy=isolation_policy,
    )
    accepted = receipt.get("accepted") is True
    axioms = tuple(receipt.get("axioms", []))
    bad_axioms = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
    iso_receipt = receipt.get("isolation_receipt")

    if accepted and not bad_axioms:
        return SemanticResult(
            race_id="N03",
            spec_version=1,
            status="proved",
            math_ok=True,
            cost_metric="lru_block_reads",
            derived_cost=receipt["cost"],
            theorem=receipt["theorem"],
            lean_version=receipt["lean_version"],
            axioms=axioms,
            parser_mode="json_plan",
            gradient_status="not_applicable",
            numerical_status="not_applicable",
            replay_receipt=receipt,
            detail=(
                f"Proved valid permutation of 0..7 yielding {receipt['cost']} "
                f"LRU block reads via Lean 4.14.0."
            ),
            isolation_receipt=iso_receipt,
        )

    err_msg = receipt.get("error") or "Lean 4 rejected N03 permutation."
    if bad_axioms:
        err_msg = f"Disallowed Lean axioms: {bad_axioms}."
    return SemanticResult(
        race_id="N03",
        spec_version=1,
        status="failed",
        math_ok=False,
        cost_metric="lru_block_reads",
        derived_cost=None,
        theorem="RaceToZero.N03.checkN03_full_sound",
        lean_version=receipt.get("lean_version"),
        axioms=axioms,
        parser_mode="json_plan",
        gradient_status="not_applicable",
        numerical_status="not_applicable",
        replay_receipt=receipt,
        detail=f"Lean 4.14.0 rejected N03 plan: {err_msg}",
        isolation_receipt=iso_receipt,
    )


def _extract_cbean_json(body: str) -> dict[str, Any]:
    marker = "capsule_json <<EOF"
    if marker not in body:
        raise SemanticExtractionError("Missing `capsule_json <<EOF` block in .cbean.")
    after = body.split(marker, 1)[1]
    if "\nEOF" not in after:
        raise SemanticExtractionError("Unterminated `capsule_json <<EOF` heredoc.")
    raw_json = after.split("\nEOF", 1)[0].strip()
    try:
        parsed = json.loads(raw_json)
    except json.JSONDecodeError as exc:
        raise SemanticExtractionError(f"Malformed capsule_json: {exc}") from exc
    if not isinstance(parsed, dict):
        raise SemanticExtractionError("capsule_json must decode to an object.")
    return parsed


def _is_copy_only_stage(stage: dict[str, Any]) -> bool:
    stage_id = str(stage.get("stage_id", "")).lower()
    if stage_id in _M03_COPY_FIXTURE_STAGES or "copy" in stage_id:
        return True
    gbean = str(stage.get("gbean_v2_text", ""))
    for line in gbean.splitlines():
        s = line.strip()
        if s.startswith("isa_dict "):
            tokens = s[len("isa_dict "):].split()
            op_names = set()
            for tok in tokens:
                parts = tok.split(":")
                if len(parts) >= 2:
                    op_names.add(parts[1])
            if op_names and op_names.issubset(_COPY_ONLY_ISA_TOKENS):
                return True
    return False


def verify_a01_semantics(
    sbean_text: str | bytes,
    *,
    replay_lean: bool = True,
    tile_plan: dict[str, Any] | None = None,
    isolation_policy: Any | None = None,
) -> SemanticResult:
    """Verify A01 causal SDPA `.sbean` submission, rejecting copy/identity fixtures.

    Strictly separates existing tile-plan coverage proofs (`RaceToZero.A01Tutorial`
    147,456 -> 143,360 slots; `RaceToZero.A01Training` lower-triangle coverage &
    contraction MAC count) from full causal SDPA attention forward/backward and
    floating-point numerical correctness, which remain unproved obligations.
    """
    tile_result: dict[str, Any] | None = None
    tile_iso: dict[str, Any] | None = None
    if type(replay_lean) is not bool:
        return SemanticResult(
            race_id="A01",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="fwd_bwd_scalar_macs",
            derived_cost=None,
            theorem=None,
            lean_version=None,
            parser_mode="none",
            gradient_status="failed",
            numerical_status="unimplemented",
            numerical_detail="Full SDPA floating-point/softmax numerical proof unimplemented.",
            unproved_obligations=A01_UNPROVED_OBLIGATIONS,
            detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
        )
    if tile_plan is not None and replay_lean:
        tile_result = lean_replay.verify_payload_bytes(
            json.dumps(tile_plan).encode("utf-8"),
            isolation_policy=isolation_policy,
        )
        tile_iso = tile_result.get("isolation_receipt")

    try:
        doc = sbean.parse_sbean(sbean_text)
    except sbean.SBeanError as exc:
        return SemanticResult(
            race_id="A01",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="fwd_bwd_scalar_macs",
            derived_cost=None,
            theorem=None,
            lean_version=None,
            parser_mode="sbean_parser",
            gradient_status="failed",
            numerical_status="unimplemented",
            numerical_detail="Full SDPA floating-point/softmax numerical proof unimplemented.",
            unproved_obligations=A01_UNPROVED_OBLIGATIONS,
            tile_plan_result=tile_result,
            detail=f"Failed to parse A01 .sbean submission: {exc}",
            isolation_receipt=tile_iso,
        )

    if doc.header.kind == "cbean":
        try:
            capsule = _extract_cbean_json(doc.body)
        except SemanticExtractionError as exc:
            return SemanticResult(
                race_id="A01",
                spec_version=1,
                status="failed",
                math_ok=False,
                cost_metric="fwd_bwd_scalar_macs",
                derived_cost=None,
                theorem=None,
                lean_version=None,
                parser_mode="cbean_json",
                gradient_status="failed",
                numerical_status="unimplemented",
                numerical_detail="Full SDPA numerical proof unimplemented.",
                unproved_obligations=A01_UNPROVED_OBLIGATIONS,
                tile_plan_result=tile_result,
                detail=str(exc),
                isolation_receipt=tile_iso,
            )

        cap_name = str(capsule.get("name", ""))
        fwd_stages = list((capsule.get("fwd_dag") or {}).get("stages") or [])
        bwd_stages = list((capsule.get("bwd_dag") or {}).get("stages") or [])

        fwd_copy = (not fwd_stages) or all(_is_copy_only_stage(st) for st in fwd_stages)
        bwd_copy = (not bwd_stages) or all(_is_copy_only_stage(st) for st in bwd_stages)

        if cap_name == "r2z_safe_pair" or fwd_copy or bwd_copy:
            reasons: list[str] = []
            if cap_name == "r2z_safe_pair":
                reasons.append("Capsule 'r2z_safe_pair' is a parser-safety copy fixture, not causal SDPA.")
            if fwd_copy:
                reasons.append("fwd_dag contains copy/identity or empty stages (no QK^T / softmax / PV).")
            if bwd_copy:
                reasons.append("bwd_dag contains copy/identity or empty stages (no dQ, dK, dV gradients).")
            return SemanticResult(
                race_id="A01",
                spec_version=1,
                status="failed",
                math_ok=False,
                cost_metric="fwd_bwd_scalar_macs",
                derived_cost=None,
                theorem=None,
                lean_version=(tile_result or {}).get("lean_version"),
                parser_mode="cbean_json",
                gradient_status="failed",
                numerical_status="unimplemented",
                numerical_detail=(
                    "Copy fixture cannot satisfy A01 numerical contract; full SDPA "
                    "softmax/LSE/BF16 error bounds remain unproved."
                ),
                unproved_obligations=A01_UNPROVED_OBLIGATIONS,
                tile_plan_result=tile_result,
                detail=" ".join(reasons),
                metadata={
                    "capsule_name": cap_name,
                    "fwd_stage_ids": [s.get("stage_id") for s in fwd_stages],
                    "bwd_stage_ids": [s.get("stage_id") for s in bwd_stages],
                    "tile_plan_separate_note": (
                        "Tile-plan coverage proofs (RaceToZero.A01Tutorial 147,456 -> 143,360 "
                        "and RaceToZero.A01Training) do NOT prove causal SDPA kernel semantics."
                    ),
                },
                isolation_receipt=tile_iso,
            )

    # Non-copy A01 kernel semantics prover is not yet implemented: fail closed!
    return SemanticResult(
        race_id="A01",
        spec_version=1,
        status="unimplemented",
        math_ok=False,
        cost_metric="fwd_bwd_scalar_macs",
        derived_cost=None,
        theorem=None,
        lean_version=(tile_result or {}).get("lean_version"),
        parser_mode="cbean_json" if doc.header.kind == "cbean" else "sbean_bean",
        gradient_status="unimplemented",
        numerical_status="unimplemented",
        numerical_detail=(
            "Only tile-plan coverage proofs exist in Lean 4.14.0 "
            "(RaceToZero.A01Tutorial, RaceToZero.A01Training); full causal SDPA "
            "forward/backward kernel equivalence is not yet proved."
        ),
        unproved_obligations=A01_UNPROVED_OBLIGATIONS,
        tile_plan_result=tile_result,
        detail=(
            "Full A01 causal SDPA kernel semantic verifier is unimplemented. "
            "Tile-plan coverage does not establish attention or gradient correctness."
        ),
        isolation_receipt=tile_iso,
    )


def _is_sbean_text(submission: Any) -> bool:
    if isinstance(submission, bytes):
        return submission.lstrip().startswith(b"#@sbean")
    if isinstance(submission, str):
        return submission.lstrip().startswith("#@sbean")
    return False


def _verify_n03_competitive_legacy_internal(
    submission: str | bytes | dict[str, Any],
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
) -> SemanticResult:
    """Internal historical-only JSON/dict verifier for N03 v2 (NEVER public intake)."""
    try:
        if isinstance(submission, (str, bytes)):
            raw_bytes = submission.encode("utf-8") if isinstance(submission, str) else submission
            payload = lean_replay.parse_bounded_json(raw_bytes)
        elif isinstance(submission, dict):
            payload = submission
        else:
            raise lean_replay.ValidationError("Expected dict or JSON bytes/string for legacy N03 v2.")
        if "race_id" not in payload:
            payload = {"race_id": "n03-competitive-v2", "spec_version": 2, "parent_id": None, "plan": payload}
        raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    except Exception as exc:
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="failed",
            math_ok=False,
            cost_metric="block_transfers_including_reordering",
            derived_cost=None,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            lean_version=None,
            parser_mode="legacy_json_internal",
            rejection_category="invalid_syntax",
            detail=f"Invalid legacy N03 v2 submission: {exc}",
        )

    plan = payload.get("plan", payload)
    cid = plan.get("case_id") if isinstance(plan, dict) else None
    if replay_lean:
        receipt = lean_replay.verify_payload_bytes(raw, isolation_policy=isolation_policy)
        accepted = receipt.get("accepted") is True
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="proved" if accepted else "failed",
            math_ok=accepted,
            cost_metric="block_transfers_including_reordering",
            derived_cost=receipt.get("cost") if accepted else None,
            theorem=receipt.get("theorem"),
            lean_version=receipt.get("lean_version"),
            axioms=tuple(receipt.get("axioms") or ()),
            parser_mode="legacy_json_internal",
            numerical_status="exact",
            numerical_detail="Exact bijection, output restoration, and LRU+reordering transfer count.",
            replay_receipt=receipt,
            detail="" if accepted else str(receipt.get("error") or "N03 v2 Lean replay rejected."),
            isolation_receipt=receipt.get("isolation_receipt"),
            lowered_ir_sha256=receipt.get("canonical_plan_sha256"),
            case_id=cid if isinstance(cid, str) else None,
            rejection_category=None if accepted else receipt.get("rejection_category", "mathematically_incorrect"),
        )

    from checkers.families.permutation_cache import PermutationCacheCase, PermutationCacheChecker
    if cid not in lean_replay._N03_V2_SPECS:
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="failed",
            math_ok=False,
            cost_metric="block_transfers_including_reordering",
            derived_cost=None,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            lean_version=None,
            parser_mode="legacy_json_internal",
            rejection_category="invalid_syntax",
            detail=f"Unknown N03 v2 case_id: {cid!r}.",
        )
    spec = lean_replay._N03_V2_SPECS[cid]
    res = PermutationCacheChecker().verify_case(
        PermutationCacheCase(
            race_id="N03",
            case_id=cid,
            num_rows=spec["num_rows"],
            cache_capacity=spec["cache_capacity"],
            perm_table_blocks=spec["perm_table_blocks"],
            restore_rows_per_block=spec["restore_rows_per_block"],
            rows=spec["rows"],
        ),
        plan.get("order"),
    )
    return SemanticResult(
        race_id="n03-competitive-v2",
        spec_version=2,
        status="passed" if res.valid else "failed",
        math_ok=res.valid,
        cost_metric="block_transfers_including_reordering",
        derived_cost=res.cost if res.valid else None,
        theorem="RaceToZero.N03Competitive.checkCase_sound",
        lean_version=None,
        parser_mode="legacy_json_internal",
        numerical_status="exact",
        detail="" if res.valid else str(res.error),
        case_id=cid,
        rejection_category=None if res.valid else "mathematically_incorrect",
    )


def verify_n03_competitive_semantics(
    submission: str | bytes | dict[str, Any],
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    allow_legacy_json: bool = False,
    contracts_path: Any | None = None,
) -> SemanticResult:
    """Verify competitive N03 v2 (`N03-1`, `N03-2`, `N03-3`) via native Safe Bean v2 + Lean 4.14.0."""
    if type(replay_lean) is not bool:
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="failed",
            math_ok=False,
            cost_metric="block_transfers_including_reordering",
            derived_cost=None,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            lean_version=None,
            rejection_category="invalid_syntax",
            detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
        )
    if type(allow_legacy_json) is not bool:
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="failed",
            math_ok=False,
            cost_metric="block_transfers_including_reordering",
            derived_cost=None,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            lean_version=None,
            rejection_category="invalid_syntax",
            detail=f"allow_legacy_json must be a strict bool (got {type(allow_legacy_json).__name__}).",
        )

    if not _is_sbean_text(submission):
        if allow_legacy_json:
            return _verify_n03_competitive_legacy_internal(
                submission, replay_lean=replay_lean, isolation_policy=isolation_policy
            )
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="failed",
            math_ok=False,
            cost_metric="block_transfers_including_reordering",
            derived_cost=None,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            lean_version=None,
            parser_mode="sbean_v2_alg",
            rejection_category="invalid_syntax",
            detail=(
                "Legacy JSON/dict submission rejected; N03 v2 requires native Safe Bean "
                "(.sbean v2 #@kind alg). Pass allow_legacy_json=True strictly for historical internal replay."
            ),
        )

    raw_bytes = submission.encode("utf-8") if isinstance(submission, str) else bytes(submission)
    doc = None
    canon_sha: str | None = None
    try:
        doc = sbean.parse_sbean(raw_bytes)
        if doc.header.race != "N03" or doc.header.spec_version != 2:
            raise sbean.SBeanError(
                f"Expected #@race N03 and #@spec_version 2, got race={doc.header.race!r} spec_version={doc.header.spec_version}",
                line=3,
                col=1,
            )
        val = sbean.validate_sbean(raw_bytes, contracts_path=contracts_path)
        canon_sha = val.canonical_sbean_sha256 or val.sha256
        lowered = sbean.lower_sbean_to_race_ir(doc)
        canon_sha = lowered.canonical_sbean_sha256
    except sbean.SBeanError as exc:
        if doc is not None and canon_sha is None:
            try:
                _, canon_sha = sbean.canonicalize_sbean(doc)
            except Exception:
                canon_sha = doc.sha256
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="failed",
            math_ok=False,
            cost_metric="block_transfers_including_reordering",
            derived_cost=None,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            lean_version=None,
            parser_mode="sbean_v2_alg",
            numerical_status="failed",
            detail=str(exc),
            canonical_sbean_sha256=canon_sha,
            case_id=doc.header.case if doc is not None else None,
            rejection_category=exc.rejection_category,
        )

    if replay_lean:
        receipt = lean_replay.verify_sbean_bytes(
            raw_bytes,
            isolation_policy=isolation_policy,
            contracts_path=contracts_path,
        )
        accepted = receipt.get("accepted") is True
        axioms = tuple(receipt.get("axioms") or ())
        bad_axioms = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
        if bad_axioms:
            accepted = False
        return SemanticResult(
            race_id="n03-competitive-v2",
            spec_version=2,
            status="proved" if accepted else "failed",
            math_ok=accepted,
            cost_metric="block_transfers_including_reordering",
            derived_cost=receipt.get("cost") if accepted else None,
            theorem=receipt.get("theorem"),
            lean_version=receipt.get("lean_version"),
            axioms=axioms,
            parser_mode="sbean_v2_alg",
            numerical_status="exact",
            numerical_detail="Exact bijection, output restoration, and LRU+reordering transfer count via Safe Bean v2.",
            replay_receipt=receipt,
            detail="" if accepted else str(receipt.get("error") or "N03 v2 Lean replay rejected."),
            isolation_receipt=receipt.get("isolation_receipt"),
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            rejection_category=None if accepted else (receipt.get("rejection_category") or "mathematically_incorrect"),
            canonical_network_sha256=lowered.canonical_network_sha256,
            proof_strategy=lowered.proof_strategy,
        )

    from checkers.families.permutation_cache import PermutationCacheCase, PermutationCacheChecker
    plan = lowered.ir_dict["plan"]
    cid = plan["case_id"]
    spec = lean_replay._N03_V2_SPECS[cid]
    res = PermutationCacheChecker().verify_case(
        PermutationCacheCase(
            race_id="N03",
            case_id=cid,
            num_rows=spec["num_rows"],
            cache_capacity=spec["cache_capacity"],
            perm_table_blocks=spec["perm_table_blocks"],
            restore_rows_per_block=spec["restore_rows_per_block"],
            rows=spec["rows"],
        ),
        plan["order"],
    )
    return SemanticResult(
        race_id="n03-competitive-v2",
        spec_version=2,
        status="passed" if res.valid else "failed",
        math_ok=res.valid,
        cost_metric="block_transfers_including_reordering",
        derived_cost=res.cost if res.valid else None,
        theorem="RaceToZero.N03Competitive.checkCase_sound",
        lean_version=None,
        parser_mode="sbean_v2_alg",
        numerical_status="exact",
        detail="" if res.valid else str(res.error),
        canonical_sbean_sha256=lowered.canonical_sbean_sha256,
        lowered_ir_sha256=lowered.lowered_ir_sha256,
        case_id=cid,
        rejection_category=None if res.valid else "mathematically_incorrect",
    )


def _verify_o02_topk_legacy_internal(
    submission: str | bytes | dict[str, Any],
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
) -> SemanticResult:
    """Internal historical-only JSON/dict verifier for O02 v1 (NEVER public intake)."""
    try:
        if isinstance(submission, (str, bytes)):
            raw_bytes = submission.encode("utf-8") if isinstance(submission, str) else submission
            payload = lean_replay.parse_bounded_json(raw_bytes)
        elif isinstance(submission, dict):
            payload = submission
        else:
            raise lean_replay.ValidationError("Expected dict or JSON bytes/string for legacy O02 v1.")
        if "race_id" not in payload:
            payload = {"race_id": "o02-topk-v1", "spec_version": 1, "parent_id": None, "plan": payload}
        raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    except Exception as exc:
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            parser_mode="legacy_json_internal",
            rejection_category="invalid_syntax",
            detail=f"Invalid legacy O02 v1 submission: {exc}",
        )

    plan = payload.get("plan", payload)
    cid = plan.get("case_id") if isinstance(plan, dict) else None
    if replay_lean:
        receipt = lean_replay.verify_payload_bytes(raw, isolation_policy=isolation_policy)
        accepted = receipt.get("accepted") is True
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="proved" if accepted else "failed",
            math_ok=accepted,
            cost_metric="compare_exchanges",
            derived_cost=receipt.get("cost") if accepted else None,
            theorem=receipt.get("theorem"),
            lean_version=receipt.get("lean_version"),
            axioms=tuple(receipt.get("axioms") or ()),
            parser_mode="legacy_json_internal",
            numerical_status="exact",
            numerical_detail="Universal 0-1 + stable original-index tie-breaking top-k soundness.",
            replay_receipt=receipt,
            detail="" if accepted else str(receipt.get("error") or "O02 v1 Lean replay rejected."),
            isolation_receipt=receipt.get("isolation_receipt"),
            lowered_ir_sha256=receipt.get("canonical_plan_sha256"),
            case_id=cid if isinstance(cid, str) else None,
            rejection_category=None if accepted else receipt.get("rejection_category", "mathematically_incorrect"),
        )

    try:
        _, ok, cost, err, _, _ = lean_replay._validate_and_build_snippet(
            "o02-topk-v1", 1, plan
        )
    except Exception as exc:
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            parser_mode="legacy_json_internal",
            rejection_category="invalid_syntax",
            detail=str(exc),
        )
    return SemanticResult(
        race_id="o02-topk-v1",
        spec_version=1,
        status="passed" if ok else "failed",
        math_ok=ok,
        cost_metric="compare_exchanges",
        derived_cost=cost if ok else None,
        theorem="RaceToZero.O02TopK.checkO02Case_sound",
        lean_version=None,
        parser_mode="legacy_json_internal",
        numerical_status="exact",
        detail="" if ok else str(err),
        case_id=cid if isinstance(cid, str) else None,
        rejection_category=None if ok else "mathematically_incorrect",
    )


def verify_o02_topk_semantics(
    submission: str | bytes | dict[str, Any],
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    allow_legacy_json: bool = False,
    contracts_path: Any | None = None,
) -> SemanticResult:
    """Verify competitive O02 v1 (`O02-1`, `O02-2`, `O02-3`) via native Safe Bean v2 + Lean 4.14.0."""
    if type(replay_lean) is not bool:
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            rejection_category="invalid_syntax",
            detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
        )
    if type(allow_legacy_json) is not bool:
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            rejection_category="invalid_syntax",
            detail=f"allow_legacy_json must be a strict bool (got {type(allow_legacy_json).__name__}).",
        )

    if not _is_sbean_text(submission):
        if allow_legacy_json:
            return _verify_o02_topk_legacy_internal(
                submission, replay_lean=replay_lean, isolation_policy=isolation_policy
            )
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            parser_mode="sbean_v2_alg",
            rejection_category="invalid_syntax",
            detail=(
                "Legacy JSON/dict submission rejected; O02 v1 requires native Safe Bean "
                "(.sbean v2 #@kind alg). Pass allow_legacy_json=True strictly for historical internal replay."
            ),
        )

    raw_bytes = submission.encode("utf-8") if isinstance(submission, str) else bytes(submission)
    doc = None
    canon_sha: str | None = None
    try:
        doc = sbean.parse_sbean(raw_bytes)
        if doc.header.race != "O02" or doc.header.spec_version != 1:
            raise sbean.SBeanError(
                f"Expected #@race O02 and #@spec_version 1, got race={doc.header.race!r} spec_version={doc.header.spec_version}",
                line=3,
                col=1,
            )
        val = sbean.validate_sbean(raw_bytes, contracts_path=contracts_path)
        canon_sha = val.canonical_sbean_sha256 or val.sha256
        lowered = sbean.lower_sbean_to_race_ir(doc)
        canon_sha = lowered.canonical_sbean_sha256
    except sbean.SBeanError as exc:
        if doc is not None and canon_sha is None:
            try:
                _, canon_sha = sbean.canonicalize_sbean(doc)
            except Exception:
                canon_sha = doc.sha256
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            parser_mode="sbean_v2_alg",
            numerical_status="failed",
            detail=str(exc),
            canonical_sbean_sha256=canon_sha,
            case_id=doc.header.case if doc is not None else None,
            rejection_category=exc.rejection_category,
        )

    if replay_lean:
        receipt = lean_replay.verify_sbean_bytes(
            raw_bytes,
            isolation_policy=isolation_policy,
            contracts_path=contracts_path,
        )
        accepted = receipt.get("accepted") is True
        axioms = tuple(receipt.get("axioms") or ())
        bad_axioms = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
        if bad_axioms:
            accepted = False
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="proved" if accepted else "failed",
            math_ok=accepted,
            cost_metric="compare_exchanges",
            derived_cost=receipt.get("cost") if accepted else None,
            theorem=receipt.get("theorem"),
            lean_version=receipt.get("lean_version"),
            axioms=axioms,
            parser_mode="sbean_v2_alg",
            numerical_status="exact",
            numerical_detail="Universal 0-1 + stable original-index tie-breaking top-k soundness via Safe Bean v2.",
            replay_receipt=receipt,
            detail="" if accepted else str(receipt.get("error") or "O02 v1 Lean replay rejected."),
            isolation_receipt=receipt.get("isolation_receipt"),
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            rejection_category=None if accepted else (receipt.get("rejection_category") or "mathematically_incorrect"),
            canonical_network_sha256=lowered.canonical_network_sha256,
            proof_strategy=lowered.proof_strategy,
        )

    try:
        _, ok, cost, err, _, _ = lean_replay._validate_and_build_snippet(
            "o02-topk-v1", 1, lowered.ir_dict["plan"]
        )
    except Exception as exc:
        return SemanticResult(
            race_id="o02-topk-v1",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric="compare_exchanges",
            derived_cost=None,
            theorem="RaceToZero.O02TopK.checkO02Case_sound",
            lean_version=None,
            parser_mode="sbean_v2_alg",
            detail=str(exc),
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            rejection_category="invalid_syntax",
        )
    return SemanticResult(
        race_id="o02-topk-v1",
        spec_version=1,
        status="passed" if ok else "failed",
        math_ok=ok,
        cost_metric="compare_exchanges",
        derived_cost=cost if ok else None,
        theorem="RaceToZero.O02TopK.checkO02Case_sound",
        lean_version=None,
        parser_mode="sbean_v2_alg",
        numerical_status="exact",
        detail="" if ok else str(err),
        canonical_sbean_sha256=lowered.canonical_sbean_sha256,
        lowered_ir_sha256=lowered.lowered_ir_sha256,
        case_id=lowered.case_id,
        rejection_category=None if ok else "mathematically_incorrect",
        canonical_network_sha256=lowered.canonical_network_sha256,
        proof_strategy=lowered.proof_strategy,
    )


def _verify_wave_d_open_race_semantics(
    sbean_text: str | bytes,
    *,
    expected_alg_block: str,
    expected_theorem: str,
    cost_metric: str,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    contracts_path: Any | None = None,
    open_races_path: Any | None = None,
) -> SemanticResult:
    """Shared semantic verification path for Wave D Safe Bean v2 open-race families."""
    if type(replay_lean) is not bool:
        return SemanticResult(
            race_id="",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric=cost_metric,
            derived_cost=None,
            theorem=expected_theorem,
            lean_version=None,
            parser_mode="sbean_v2_alg",
            rejection_category="invalid_syntax",
            detail=f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).",
        )
    try:
        doc = sbean.parse_sbean(sbean_text)
        sbean.validate_sbean(
            sbean_text,
            contracts_path=contracts_path,
            open_races_path=open_races_path,
        )
        lowered = sbean.lower_sbean_to_race_ir(doc, open_races_path=open_races_path)
    except sbean.SBeanError as exc:
        return SemanticResult(
            race_id="",
            spec_version=1,
            status="failed",
            math_ok=False,
            cost_metric=cost_metric,
            derived_cost=None,
            theorem=expected_theorem,
            lean_version=None,
            parser_mode="sbean_v2_alg",
            rejection_category=exc.rejection_category,
            detail=str(exc),
        )

    open_reg = lean_replay._load_open_race_registry(open_races_path)
    entry = open_reg.get(lowered.header_race)
    if entry is None or str(entry.get("alg_block", "")) != expected_alg_block:
        return SemanticResult(
            race_id=lowered.race_id,
            spec_version=lowered.spec_version,
            status="failed",
            math_ok=False,
            cost_metric=cost_metric,
            derived_cost=None,
            theorem=expected_theorem,
            lean_version=None,
            parser_mode="sbean_v2_alg",
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            rejection_category="invalid_syntax",
            detail=f"Race {lowered.header_race!r} is not configured for alg_block={expected_alg_block!r}.",
        )

    if replay_lean:
        receipt = lean_replay.replay_open_race(
            lowered,
            isolation_policy=isolation_policy,
            open_races_path=open_races_path,
        )
        accepted = receipt.get("accepted") is True
        axioms = tuple(receipt.get("axioms", ()))
        bad_axioms = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
        ok = accepted and not bad_axioms
        return SemanticResult(
            race_id=lowered.race_id,
            spec_version=lowered.spec_version,
            status="proved" if ok else "failed",
            math_ok=ok,
            cost_metric=cost_metric,
            derived_cost=receipt.get("cost") if ok else None,
            theorem=expected_theorem,
            lean_version=receipt.get("lean_version"),
            axioms=axioms,
            parser_mode="sbean_v2_alg",
            numerical_status="exact" if expected_alg_block != "poly_dag_approx" else "proved",
            replay_receipt=receipt,
            detail="" if ok else (
                f"Disallowed axioms: {bad_axioms}" if bad_axioms else str(receipt.get("error") or "Lean replay rejected.")
            ),
            isolation_receipt=receipt.get("isolation_receipt"),
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            rejection_category=None if ok else (receipt.get("rejection_category") or "mathematically_incorrect"),
        )

    try:
        ok, cost, err, _, _, _ = lean_replay._build_open_race_snippet(entry, lowered.ir_dict["plan"])
    except Exception as exc:
        return SemanticResult(
            race_id=lowered.race_id,
            spec_version=lowered.spec_version,
            status="failed",
            math_ok=False,
            cost_metric=cost_metric,
            derived_cost=None,
            theorem=expected_theorem,
            lean_version=None,
            parser_mode="sbean_v2_alg",
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            rejection_category="invalid_syntax",
            detail=str(exc),
        )
    return SemanticResult(
        race_id=lowered.race_id,
        spec_version=lowered.spec_version,
        status="passed" if ok else "failed",
        math_ok=ok,
        cost_metric=cost_metric,
        derived_cost=cost if ok else None,
        theorem=expected_theorem,
        lean_version=None,
        parser_mode="sbean_v2_alg",
        numerical_status="pending" if ok else "failed",
        detail="" if ok else str(err),
        canonical_sbean_sha256=lowered.canonical_sbean_sha256,
        lowered_ir_sha256=lowered.lowered_ir_sha256,
        case_id=lowered.case_id,
        rejection_category=None if ok else "mathematically_incorrect",
    )


def verify_poly_dag_approx_semantics(
    sbean_text: str | bytes,
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    contracts_path: Any | None = None,
    open_races_path: Any | None = None,
) -> SemanticResult:
    """Verify a Safe Bean v2 `poly_dag_approx` submission via `PolyDAGApprox`."""
    return _verify_wave_d_open_race_semantics(
        sbean_text,
        expected_alg_block="poly_dag_approx",
        expected_theorem="RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
        cost_metric="dag_mul_gates",
        replay_lean=replay_lean,
        isolation_policy=isolation_policy,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )


def verify_hier_schedule_semantics(
    sbean_text: str | bytes,
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    contracts_path: Any | None = None,
    open_races_path: Any | None = None,
) -> SemanticResult:
    """Verify a Safe Bean v2 `hier_schedule` submission via `CoupledHierarchySchedule`."""
    return _verify_wave_d_open_race_semantics(
        sbean_text,
        expected_alg_block="hier_schedule",
        expected_theorem="RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound",
        cost_metric="weighted_hierarchy_cost",
        replay_lean=replay_lean,
        isolation_policy=isolation_policy,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )


def verify_graph_elim_semantics(
    sbean_text: str | bytes,
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    contracts_path: Any | None = None,
    open_races_path: Any | None = None,
) -> SemanticResult:
    """Verify a Safe Bean v2 `graph_elim` submission via `GraphElimination`."""
    open_reg = lean_replay._load_open_race_registry(open_races_path)
    doc_peek = sbean.parse_sbean(sbean_text)  # type: ignore[arg-type]
    entry = open_reg.get(doc_peek.header.race) or {}
    submode = str(entry.get("alg_submode") or "jacobian")
    if submode == "fill_in":
        thm = "RaceToZero.Families.GraphElimination.checkFillInElim_sound"
        metric = "fill_in_edges"
    else:
        thm = "RaceToZero.Families.GraphElimination.checkJacobianElim_sound"
        metric = "scalar_multiplications"
    return _verify_wave_d_open_race_semantics(
        sbean_text,
        expected_alg_block="graph_elim",
        expected_theorem=thm,
        cost_metric=metric,
        replay_lean=replay_lean,
        isolation_policy=isolation_policy,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )


def verify_comm_comp_schedule_semantics(
    sbean_text: str | bytes,
    *,
    replay_lean: bool = True,
    isolation_policy: Any | None = None,
    contracts_path: Any | None = None,
    open_races_path: Any | None = None,
) -> SemanticResult:
    """Verify a Safe Bean v2 `comm_comp_schedule` submission via `JointCommComputeSchedule`."""
    return _verify_wave_d_open_race_semantics(
        sbean_text,
        expected_alg_block="comm_comp_schedule",
        expected_theorem="RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound",
        cost_metric="coupled_makespan_slots",
        replay_lean=replay_lean,
        isolation_policy=isolation_policy,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )


def verify_race_semantics(
    race_id: str,
    sbean_or_submission: str | bytes | dict[str, Any] | list[int],
    *,
    replay_lean: bool = True,
    tile_plan: dict[str, Any] | None = None,
    isolation_policy: Any | None = None,
    allow_legacy_json: bool = False,
    contracts_path: Any | None = None,
    open_races_path: Any | None = None,
) -> SemanticResult:
    """Dispatch to race-specific semantic verifier; fail closed for all other families."""
    norm = str(race_id).strip()
    if _is_sbean_text(sbean_or_submission):
        try:
            doc_peek = sbean.parse_sbean(sbean_or_submission)  # type: ignore[arg-type]
            if doc_peek.header.kind == "opt":
                _, canon_opt_sha = sbean.canonicalize_sbean(doc_peek)
                return SemanticResult(
                    race_id=doc_peek.header.race,
                    spec_version=doc_peek.header.spec_version,
                    status="failed",
                    math_ok=False,
                    cost_metric=None,
                    derived_cost=None,
                    theorem=None,
                    lean_version=None,
                    parser_mode="sbean_v2_opt",
                    detail="Optimiser profile (.sbean v2 #@kind opt) cannot pass an algorithm semantic verifier.",
                    canonical_sbean_sha256=canon_opt_sha,
                    case_id=doc_peek.header.case,
                    rejection_category="optimiser_profile_not_algorithm_record",
                )
            if doc_peek.header.kind == "bound":
                gate = sbean.evaluate_bound_gate(doc_peek)
                return SemanticResult(
                    race_id=doc_peek.header.race,
                    spec_version=doc_peek.header.spec_version,
                    status="failed",
                    math_ok=False,
                    cost_metric=None,
                    derived_cost=None,
                    theorem=None,
                    lean_version=None,
                    parser_mode="sbean_v2_bound",
                    detail=gate["reason"],
                    canonical_sbean_sha256=gate["canonical_sbean_sha256"],
                    case_id=doc_peek.header.case,
                    rejection_category=gate["rejection_category"],
                )
            if norm == "N03" and doc_peek.header.spec_version == 2 and doc_peek.header.kind == "alg":
                return verify_n03_competitive_semantics(
                    sbean_or_submission,  # type: ignore[arg-type]
                    replay_lean=replay_lean,
                    isolation_policy=isolation_policy,
                    allow_legacy_json=allow_legacy_json,
                    contracts_path=contracts_path,
                )
            if doc_peek.header.kind == "alg":
                open_reg = lean_replay._load_open_race_registry(open_races_path)
                open_entry = open_reg.get(doc_peek.header.race)
                if open_entry is not None:
                    ab = str(open_entry.get("alg_block", ""))
                    if ab == "poly_dag_approx":
                        return verify_poly_dag_approx_semantics(
                            sbean_or_submission,  # type: ignore[arg-type]
                            replay_lean=replay_lean,
                            isolation_policy=isolation_policy,
                            contracts_path=contracts_path,
                            open_races_path=open_races_path,
                        )
                    if ab == "hier_schedule":
                        return verify_hier_schedule_semantics(
                            sbean_or_submission,  # type: ignore[arg-type]
                            replay_lean=replay_lean,
                            isolation_policy=isolation_policy,
                            contracts_path=contracts_path,
                            open_races_path=open_races_path,
                        )
                    if ab == "comm_comp_schedule":
                        return verify_comm_comp_schedule_semantics(
                            sbean_or_submission,  # type: ignore[arg-type]
                            replay_lean=replay_lean,
                            isolation_policy=isolation_policy,
                            contracts_path=contracts_path,
                            open_races_path=open_races_path,
                        )
                    if ab == "graph_elim":
                        return verify_graph_elim_semantics(
                            sbean_or_submission,  # type: ignore[arg-type]
                            replay_lean=replay_lean,
                            isolation_policy=isolation_policy,
                            contracts_path=contracts_path,
                            open_races_path=open_races_path,
                        )
        except sbean.SBeanError:
            pass

    if norm == "n03-competitive-v2":
        if isinstance(sbean_or_submission, list):
            return SemanticResult(
                race_id=norm,
                spec_version=2,
                status="failed",
                math_ok=False,
                cost_metric="block_transfers_including_reordering",
                derived_cost=None,
                theorem="RaceToZero.N03Competitive.checkCase_sound",
                lean_version=None,
                rejection_category="invalid_syntax",
                detail="n03-competitive-v2 requires a native Safe Bean (.sbean v2 #@kind alg) submission.",
            )
        return verify_n03_competitive_semantics(
            sbean_or_submission,
            replay_lean=replay_lean,
            isolation_policy=isolation_policy,
            allow_legacy_json=allow_legacy_json,
            contracts_path=contracts_path,
        )

    if norm in ("O02", "o02-topk-v1"):
        if isinstance(sbean_or_submission, list):
            return SemanticResult(
                race_id=norm,
                spec_version=1,
                status="failed",
                math_ok=False,
                cost_metric="compare_exchanges",
                derived_cost=None,
                theorem="RaceToZero.O02TopK.checkO02Case_sound",
                lean_version=None,
                rejection_category="invalid_syntax",
                detail="o02-topk-v1 requires a native Safe Bean (.sbean v2 #@kind alg) submission.",
            )
        return verify_o02_topk_semantics(
            sbean_or_submission,
            replay_lean=replay_lean,
            isolation_policy=isolation_policy,
            allow_legacy_json=allow_legacy_json,
            contracts_path=contracts_path,
        )

    if norm in ("M03", "demo-ternary"):
        if not isinstance(sbean_or_submission, (str, bytes)):
            return SemanticResult(
                race_id=norm,
                spec_version=1,
                status="failed",
                math_ok=False,
                cost_metric="binary_add_sub_ops",
                derived_cost=None,
                theorem="RaceToZero.M03.checkM03_sound",
                lean_version=None,
                detail="verify_m03_sbean_semantics expects .sbean text or bytes.",
            )
        return verify_m03_sbean_semantics(
            sbean_or_submission, replay_lean=replay_lean, isolation_policy=isolation_policy
        )

    if norm in ("N03", "demo-spmv"):
        return verify_n03_semantics(
            sbean_or_submission, replay_lean=replay_lean, isolation_policy=isolation_policy
        )

    if norm in ("A01", "demo-causal", "a01-training-tile"):
        if not isinstance(sbean_or_submission, (str, bytes)):
            return SemanticResult(
                race_id=norm,
                spec_version=1,
                status="unimplemented",
                math_ok=False,
                cost_metric="fwd_bwd_scalar_macs",
                derived_cost=None,
                theorem=None,
                lean_version=None,
                unproved_obligations=A01_UNPROVED_OBLIGATIONS,
                detail="A01 semantic verifier expects .sbean text/bytes.",
            )
        return verify_a01_semantics(
            sbean_or_submission,
            replay_lean=replay_lean,
            tile_plan=tile_plan,
            isolation_policy=isolation_policy,
        )

    return SemanticResult(
        race_id=norm,
        spec_version=1,
        status="unimplemented",
        math_ok=False,
        cost_metric=None,
        derived_cost=None,
        theorem=None,
        lean_version=None,
        gradient_status="unimplemented",
        numerical_status="unimplemented",
        detail=(
            f"No semantic verifier implemented for race '{norm}'. "
            "Fail-closed default prevents silently passing unverified families."
        ),
    )
