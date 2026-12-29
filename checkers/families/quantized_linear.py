# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 13: Sparse Shift-Add Quantized Linear DAGs (`QuantizedLinearChecker`).

Verifies exact shift-add linear circuits (`add`, `sub`, `neg`, `shl`) over ternary,
binary, and INT4 weight matrices up to 64x64 with bounded circuit depth and bounded
L1 intermediate register width (overflow freedom), matching
`RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

MAX_QUANT_IO = 128
MAX_QUANT_OPS = 1024
MAX_QUANT_SHIFT = 12
ALLOWED_QUANT_OPS: frozenset[str] = frozenset({"add", "sub", "neg", "shl"})


@dataclass(frozen=True)
class QuantizedLinearCase:
    race_id: str
    case_id: str
    n_in: int
    n_out: int
    target_rows: tuple[tuple[tuple[int, int], ...], ...]
    max_ops: int
    max_depth: int
    max_l1_norm: int
    max_shift: int = MAX_QUANT_SHIFT
    cost_unit: str = "Shift-add operations"
    lean_module: str = "RaceToZero.Families.QuantizedLinear"
    lean_theorem: str = "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound"


def sparse_neg(v: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    return tuple((i, -c) for i, c in v)


def sparse_scale(k: int, v: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    if k == 0:
        return ()
    return tuple((i, k * c) for i, c in v if k * c != 0)


def sparse_add(
    u: tuple[tuple[int, int], ...], v: tuple[tuple[int, int], ...]
) -> tuple[tuple[int, int], ...]:
    out: list[tuple[int, int]] = []
    i = j = 0
    nu, nv = len(u), len(v)
    while i < nu and j < nv:
        iu, cu = u[i]
        iv, cv = v[j]
        if iu < iv:
            out.append((iu, cu))
            i += 1
        elif iv < iu:
            out.append((iv, cv))
            j += 1
        else:
            s = cu + cv
            if s != 0:
                out.append((iu, s))
            i += 1
            j += 1
    if i < nu:
        out.extend(u[i:])
    if j < nv:
        out.extend(v[j:])
    return tuple(out)


def sparse_sub(
    u: tuple[tuple[int, int], ...], v: tuple[tuple[int, int], ...]
) -> tuple[tuple[int, int], ...]:
    return sparse_add(u, sparse_neg(v))


def l1_norm(v: tuple[tuple[int, int], ...]) -> int:
    return sum(abs(c) for _, c in v)


def _normalize_quant_op(raw_op: Any, idx: int, max_shift: int) -> tuple[str, int, int | None]:
    if not isinstance(raw_op, (list, tuple)) or len(raw_op) not in (2, 3):
        raise CheckerValidationError(f"ops[{idx}] must be [op, a] or [op, a, b/shift].")
    kind = raw_op[0]
    if type(kind) is not str or kind not in ALLOWED_QUANT_OPS:
        raise CheckerValidationError(f"ops[{idx}] unsupported op {kind!r}.")
    if kind == "neg":
        if len(raw_op) != 2:
            raise CheckerValidationError(f"ops[{idx}] neg requires 1 operand.")
        a = require_strict_int(raw_op[1], f"ops[{idx}][1]", min_value=0)
        return ("neg", a, None)
    if len(raw_op) != 3:
        raise CheckerValidationError(f"ops[{idx}] {kind} requires 2 arguments.")
    a = require_strict_int(raw_op[1], f"ops[{idx}][1]", min_value=0)
    if kind == "shl":
        s = require_strict_int(raw_op[2], f"ops[{idx}][2]", min_value=0, max_value=max_shift)
        return ("shl", a, s)
    b = require_strict_int(raw_op[2], f"ops[{idx}][2]", min_value=0)
    return (kind, a, b)


def simulate_quant_linear_dag(
    case: QuantizedLinearCase,
    ops: list[tuple[str, int, int | None]],
    out_refs: list[int],
) -> tuple[
    bool,
    int | None,
    int,
    str | None,
    list[tuple[tuple[tuple[int, int], ...], int]],
    dict[str, Any],
]:
    """Symbolically evaluate the shift-add DAG, returning witness nodes `(sparse_vec, depth)`."""
    if not (1 <= case.n_in <= MAX_QUANT_IO and 1 <= case.n_out <= MAX_QUANT_IO):
        raise CheckerValidationError("QuantizedLinear n_in/n_out out of bounds [1, 128].")
    if len(case.target_rows) != case.n_out:
        raise CheckerValidationError("target_rows length must equal n_out.")
    if len(out_refs) != case.n_out:
        return False, len(ops), 0, f"out length {len(out_refs)} != n_out {case.n_out}.", [], {}
    if len(ops) > case.max_ops:
        return False, len(ops), 0, f"op count {len(ops)} exceeds max_ops={case.max_ops}.", [], {}

    nodes: list[tuple[tuple[tuple[int, int], ...], int]] = [
        (((i, 1),), 0) for i in range(case.n_in)
    ]
    peak_l1 = 1
    peak_depth = 0

    for k, (kind, a, b) in enumerate(ops):
        cur_idx = case.n_in + k
        if a >= cur_idx:
            return False, len(ops), peak_depth, f"op {k} ({kind}) operand a={a} >= {cur_idx}.", nodes, {}
        va, da = nodes[a]
        if kind == "add":
            assert b is not None
            if b >= cur_idx:
                return False, len(ops), peak_depth, f"op {k} (add) operand b={b} >= {cur_idx}.", nodes, {}
            vb, db = nodes[b]
            vc = sparse_add(va, vb)
            dc = 1 + max(da, db)
        elif kind == "sub":
            assert b is not None
            if b >= cur_idx:
                return False, len(ops), peak_depth, f"op {k} (sub) operand b={b} >= {cur_idx}.", nodes, {}
            vb, db = nodes[b]
            vc = sparse_sub(va, vb)
            dc = 1 + max(da, db)
        elif kind == "neg":
            vc = sparse_neg(va)
            dc = 1 + da
        elif kind == "shl":
            assert b is not None
            if b > case.max_shift:
                return False, len(ops), peak_depth, f"op {k} (shl) shift={b} > max_shift={case.max_shift}.", nodes, {}
            vc = sparse_scale(1 << b, va)
            dc = 1 + da
        else:
            raise CheckerValidationError(f"Unsupported op {kind!r}.")

        nl1 = l1_norm(vc)
        if nl1 > peak_l1:
            peak_l1 = nl1
        if dc > peak_depth:
            peak_depth = dc
        if nl1 > case.max_l1_norm:
            return (
                False,
                len(ops),
                peak_depth,
                f"op {k} L1 norm {nl1} exceeds max_l1_norm={case.max_l1_norm}.",
                nodes,
                {"peak_l1_norm": nl1, "peak_depth": peak_depth},
            )
        if dc > case.max_depth:
            return (
                False,
                len(ops),
                peak_depth,
                f"op {k} depth {dc} exceeds max_depth={case.max_depth}.",
                nodes,
                {"peak_l1_norm": peak_l1, "peak_depth": dc},
            )
        nodes.append((vc, dc))

    total_nodes = case.n_in + len(ops)
    out_depth = 0
    for j, ref in enumerate(out_refs):
        if ref < 0 or ref >= total_nodes:
            return (
                False,
                len(ops),
                out_depth,
                f"out[{j}] ref={ref} out of range [0, {total_nodes - 1}].",
                nodes,
                {"peak_l1_norm": peak_l1, "peak_depth": peak_depth},
            )
        v_got, d_got = nodes[ref]
        if d_got > out_depth:
            out_depth = d_got
        if v_got != case.target_rows[j]:
            return (
                False,
                len(ops),
                out_depth,
                f"Output {j} mismatch: got {list(v_got)}, expected {list(case.target_rows[j])}.",
                nodes,
                {"peak_l1_norm": peak_l1, "circuit_depth": out_depth},
            )

    if out_depth > case.max_depth:
        return (
            False,
            len(ops),
            out_depth,
            f"Circuit depth {out_depth} exceeds max_depth={case.max_depth}.",
            nodes,
            {"peak_l1_norm": peak_l1, "circuit_depth": out_depth},
        )

    return (
        True,
        len(ops),
        out_depth,
        None,
        nodes,
        {
            "op_count": len(ops),
            "circuit_depth": out_depth,
            "peak_l1_norm": peak_l1,
        },
    )


class QuantizedLinearChecker:
    """Sparse shift-add linear DAG checker matching Lean `checkQuantLinearDAG_sound`."""

    FAMILY_NAME = "QuantizedLinearChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: QuantizedLinearCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("QuantizedLinear plan must be a dict.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)
            if "inputs" in plan:
                gi = require_strict_int(plan["inputs"], "plan.inputs", min_value=1, max_value=MAX_QUANT_IO)
                if gi != case.n_in:
                    raise CheckerValidationError(f"plan.inputs={gi} != spec n_in={case.n_in}.")
            if "outputs" in plan:
                go = require_strict_int(plan["outputs"], "plan.outputs", min_value=1, max_value=MAX_QUANT_IO)
                if go != case.n_out:
                    raise CheckerValidationError(f"plan.outputs={go} != spec n_out={case.n_out}.")
            raw_ops = plan.get("ops")
            raw_out = plan.get("out")
            if not isinstance(raw_ops, list):
                raise CheckerValidationError("QuantizedLinear plan requires list 'ops'.")
            if not isinstance(raw_out, list):
                raise CheckerValidationError("QuantizedLinear plan requires list 'out'.")
            if len(raw_ops) > MAX_QUANT_OPS:
                raise CheckerValidationError(
                    f"QuantizedLinear op count {len(raw_ops)} exceeds ceiling {MAX_QUANT_OPS}."
                )
            ops = [_normalize_quant_op(x, i, case.max_shift) for i, x in enumerate(raw_ops)]
            out_refs = [
                require_strict_int(r, f"out[{j}]", min_value=0)
                for j, r in enumerate(raw_out)
            ]

            ok, cost, _depth, err, _nodes, details = simulate_quant_linear_dag(case, ops, out_refs)
            if not ok:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=err,
                    details=details,
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )
            if claimed_cost is not None and claimed_cost != cost:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=f"Claimed cost {claimed_cost} != exact op count {cost}.",
                    details={**details, "claimed_cost": claimed_cost, "derived_cost": cost},
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=True,
                cost=cost,
                cost_unit=case.cost_unit,
                details=details,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
            )
        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                error=str(exc),
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
            )
