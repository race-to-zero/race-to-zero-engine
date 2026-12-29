# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 8: Tropical Circuits (`TropicalCircuitChecker`).

Exact symbolic impulse-matrix checker for `(min, +)` and `(max, +)` tropical
semiring DAGs (`tropdag`) matching
`RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound` and
`RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

ALLOWED_SEMIRINGS: frozenset[str] = frozenset({"min_plus", "max_plus"})
DEFAULT_MAX_CONST_ABS = 10_000


@dataclass(frozen=True)
class TropicalCircuitCase:
    race_id: str
    case_id: str
    num_inputs: int
    max_ops: int
    semiring: str  # "min_plus" | "max_plus"
    target_matrix: tuple[tuple[int | None, ...], ...]  # M x N matrix of int | None (+inf / -inf)
    max_const_abs: int = DEFAULT_MAX_CONST_ABS
    cost_unit: str = "Tropical semiring operations"
    lean_module: str = "RaceToZero.Families.TropicalCircuit"

    @property
    def lean_theorem(self) -> str:
        if self.semiring == "min_plus":
            return "RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound"
        return "RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound"


def _trop_combine(semiring: str, a: int | None, b: int | None) -> int | None:
    if a is None:
        return b
    if b is None:
        return a
    return min(a, b) if semiring == "min_plus" else max(a, b)


def _trop_add(a: int | None, c: int) -> int | None:
    return None if a is None else (a + c)


def _normalize_trop_op(op: Any, idx: int, semiring: str, max_const_abs: int) -> tuple[str, int, int]:
    """Accept list IR (`['add', src, c]`, `['min'|'max', lhs, rhs]`) or dict IR."""
    if isinstance(op, (list, tuple)):
        if len(op) != 3:
            raise CheckerValidationError(f"ops[{idx}] must have 3 elements.")
        kind = op[0]
        if kind == "add":
            src = require_strict_int(op[1], f"ops[{idx}][1]", min_value=0)
            c = require_strict_int(op[2], f"ops[{idx}][2]", min_value=-max_const_abs, max_value=max_const_abs)
            return "add", src, c
        if kind == "min":
            if semiring != "min_plus":
                raise CheckerValidationError(f"ops[{idx}] 'min' forbidden in semiring {semiring!r}.")
            return "min", require_strict_int(op[1], f"ops[{idx}][1]", min_value=0), require_strict_int(op[2], f"ops[{idx}][2]", min_value=0)
        if kind == "max":
            if semiring != "max_plus":
                raise CheckerValidationError(f"ops[{idx}] 'max' forbidden in semiring {semiring!r}.")
            return "max", require_strict_int(op[1], f"ops[{idx}][1]", min_value=0), require_strict_int(op[2], f"ops[{idx}][2]", min_value=0)
        raise CheckerValidationError(f"ops[{idx}] unknown tropical op {kind!r}.")

    if isinstance(op, dict):
        kind = op.get("op")
        if kind == "add":
            src = require_strict_int(op.get("src"), f"ops[{idx}].src", min_value=0)
            c = require_strict_int(op.get("const"), f"ops[{idx}].const", min_value=-max_const_abs, max_value=max_const_abs)
            return "add", src, c
        if kind == "min":
            if semiring != "min_plus":
                raise CheckerValidationError(f"ops[{idx}] 'min' forbidden in semiring {semiring!r}.")
            return "min", require_strict_int(op.get("lhs"), f"ops[{idx}].lhs", min_value=0), require_strict_int(op.get("rhs"), f"ops[{idx}].rhs", min_value=0)
        if kind == "max":
            if semiring != "max_plus":
                raise CheckerValidationError(f"ops[{idx}] 'max' forbidden in semiring {semiring!r}.")
            return "max", require_strict_int(op.get("lhs"), f"ops[{idx}].lhs", min_value=0), require_strict_int(op.get("rhs"), f"ops[{idx}].rhs", min_value=0)
        raise CheckerValidationError(f"ops[{idx}] unknown tropical op {kind!r}.")

    raise CheckerValidationError(f"ops[{idx}] must be a list or object.")


def evaluate_tropical_dag_symbolic(
    num_inputs: int,
    semiring: str,
    ops: list[tuple[str, int, int]],
    out: list[int],
    *,
    max_ops: int = 256,
    max_const_abs: int = DEFAULT_MAX_CONST_ABS,
) -> tuple[list[list[int | None]], int]:
    """Compute exact tropical impulse-response matrix (universal over Z^N)."""
    if not (1 <= num_inputs <= 16):
        raise CheckerValidationError(f"num_inputs must be in [1, 16], got {num_inputs}.")
    if semiring not in ALLOWED_SEMIRINGS:
        raise CheckerValidationError(f"Invalid semiring {semiring!r}.")
    if len(ops) > max_ops:
        raise CheckerValidationError(f"Op count {len(ops)} exceeds max_ops {max_ops}.")

    rows: list[list[int | None]] = [
        [0 if i == j else None for i in range(num_inputs)]
        for j in range(num_inputs)
    ]

    for idx, (kind, a, b) in enumerate(ops):
        next_reg = num_inputs + idx
        if kind == "add":
            if a >= next_reg:
                raise CheckerValidationError(
                    f"ops[{idx}] (add) references non-earlier register ({a} >= {next_reg})."
                )
            if abs(b) > max_const_abs:
                raise CheckerValidationError(
                    f"ops[{idx}] constant {b} exceeds bound |c| <= {max_const_abs}."
                )
            rows.append([_trop_add(w, b) for w in rows[a]])
        elif kind == "min":
            if semiring != "min_plus":
                raise CheckerValidationError(f"ops[{idx}] 'min' forbidden in {semiring!r}.")
            if a >= next_reg or b >= next_reg:
                raise CheckerValidationError(
                    f"ops[{idx}] (min) references non-earlier register ({a}, {b} >= {next_reg})."
                )
            rows.append([_trop_combine("min_plus", wa, wb) for wa, wb in zip(rows[a], rows[b])])
        elif kind == "max":
            if semiring != "max_plus":
                raise CheckerValidationError(f"ops[{idx}] 'max' forbidden in {semiring!r}.")
            if a >= next_reg or b >= next_reg:
                raise CheckerValidationError(
                    f"ops[{idx}] (max) references non-earlier register ({a}, {b} >= {next_reg})."
                )
            rows.append([_trop_combine("max_plus", wa, wb) for wa, wb in zip(rows[a], rows[b])])
        else:
            raise CheckerValidationError(f"Unsupported tropical op {kind!r}.")

    outputs: list[list[int | None]] = []
    for oi, reg_idx in enumerate(out):
        if reg_idx < 0 or reg_idx >= len(rows):
            raise CheckerValidationError(
                f"out[{oi}] references out-of-range register {reg_idx} (available 0..{len(rows)-1})."
            )
        outputs.append(rows[reg_idx])

    return outputs, len(ops)


class TropicalCircuitChecker:
    """Universal tropical semiring DAG checker matching Lean `checkMinPlusDAG_sound`/`checkMaxPlusDAG_sound`."""

    FAMILY_NAME = "TropicalCircuitChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: TropicalCircuitCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not (1 <= case.num_inputs <= 16):
                raise CheckerValidationError(f"case.num_inputs {case.num_inputs} out of bounds [1, 16].")
            if not (1 <= len(case.target_matrix) <= 16):
                raise CheckerValidationError("target_matrix row count must be in [1, 16].")
            if case.semiring not in ALLOWED_SEMIRINGS:
                raise CheckerValidationError(f"Invalid semiring {case.semiring!r}.")
            for ri, row in enumerate(case.target_matrix):
                if len(row) != case.num_inputs:
                    raise CheckerValidationError(f"target_matrix[{ri}] length != {case.num_inputs}.")

            if not isinstance(plan, dict):
                raise CheckerValidationError("TropicalCircuit plan must be a dict.")
            raw_ops = plan.get("ops")
            raw_out = plan.get("out")
            if not isinstance(raw_ops, list) or not isinstance(raw_out, list):
                raise CheckerValidationError("TropicalCircuit plan requires list fields 'ops' and 'out'.")
            if len(raw_out) != len(case.target_matrix):
                raise CheckerValidationError(
                    f"Output length {len(raw_out)} != expected {len(case.target_matrix)}."
                )
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            ops = [
                _normalize_trop_op(op, i, case.semiring, case.max_const_abs)
                for i, op in enumerate(raw_ops)
            ]
            out = [require_strict_int(v, f"out[{i}]", min_value=0) for i, v in enumerate(raw_out)]
            outputs, cost = evaluate_tropical_dag_symbolic(
                case.num_inputs,
                case.semiring,
                ops,
                out,
                max_ops=case.max_ops,
                max_const_abs=case.max_const_abs,
            )
            for oi, (got, exp) in enumerate(zip(outputs, case.target_matrix)):
                if tuple(got) != tuple(exp):
                    return CheckerResult(
                        family=self.FAMILY_NAME,
                        race_id=case.race_id,
                        case_id=case.case_id,
                        valid=False,
                        cost=cost,
                        cost_unit=case.cost_unit,
                        error=f"Output {oi} impulse row {got} != target row {list(exp)}.",
                        details={"output_index": oi, "got": got, "expected": list(exp)},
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
                    error=f"Claimed cost {claimed_cost} != exact derived cost {cost}.",
                    details={"claimed_cost": claimed_cost, "derived_cost": cost},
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
                details={
                    "num_inputs": case.num_inputs,
                    "num_outputs": len(out),
                    "semiring": case.semiring,
                    "total_ops": cost,
                },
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
