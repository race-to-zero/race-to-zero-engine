# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 7: Bitwise Boolean Circuits (`BitwiseCircuitChecker`).

Exact bit-sliced Boolean DAG checker matching
`RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound` across all `2^N` Boolean
input vectors (`1 <= N <= 8`, `1 <= M <= 16`, `0 <= ops <= 256`,
`cost_mode in {"total", "nonlinear"}`).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

ALLOWED_BIT_OPS: frozenset[str] = frozenset({"and", "or", "xor", "not", "const"})
ALLOWED_BIT_COST_MODES: frozenset[str] = frozenset({"total", "nonlinear"})


@dataclass(frozen=True)
class BitwiseCircuitCase:
    race_id: str
    case_id: str
    num_inputs: int
    max_ops: int
    cost_mode: str  # "total" | "nonlinear"
    target_truth_tables: tuple[tuple[int, ...], ...]  # M tables each of length 2^num_inputs (0/1)
    cost_unit: str = "Bitwise gate count"
    lean_module: str = "RaceToZero.Families.BitwiseCircuit"
    lean_theorem: str = "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound"


def compute_input_truth_tables(num_inputs: int) -> list[list[int]]:
    tt_len = 1 << num_inputs
    return [[(mask >> j) & 1 for mask in range(tt_len)] for j in range(num_inputs)]


def _normalize_op(op: Any, idx: int) -> tuple[str, int, int]:
    """Accept either list IR (`['and', l, r]`, `['not', s]`, `['const', 0|1]`) or dict IR."""
    if isinstance(op, (list, tuple)):
        if len(op) < 2:
            raise CheckerValidationError(f"ops[{idx}] list too short.")
        kind = op[0]
        if type(kind) is not str or kind not in ALLOWED_BIT_OPS:
            raise CheckerValidationError(f"ops[{idx}][0] invalid bitop: {kind!r}.")
        if kind in ("and", "or", "xor"):
            if len(op) != 3:
                raise CheckerValidationError(f"ops[{idx}] binary op {kind!r} requires 2 operands.")
            return kind, require_strict_int(op[1], f"ops[{idx}][1]", min_value=0), require_strict_int(op[2], f"ops[{idx}][2]", min_value=0)
        if kind == "not":
            if len(op) != 2:
                raise CheckerValidationError(f"ops[{idx}] unary 'not' requires 1 operand.")
            return kind, require_strict_int(op[1], f"ops[{idx}][1]", min_value=0), 0
        # const
        if len(op) != 2:
            raise CheckerValidationError(f"ops[{idx}] 'const' requires 1 operand (0 or 1).")
        v = op[1]
        if type(v) is bool:
            v = 1 if v else 0
        else:
            v = require_strict_int(v, f"ops[{idx}][1]", min_value=0, max_value=1)
        return kind, v, 0

    if isinstance(op, dict):
        kind = op.get("op")
        if type(kind) is not str or kind not in ALLOWED_BIT_OPS:
            raise CheckerValidationError(f"ops[{idx}].op invalid bitop: {kind!r}.")
        if kind in ("and", "or", "xor"):
            return (
                kind,
                require_strict_int(op.get("lhs"), f"ops[{idx}].lhs", min_value=0),
                require_strict_int(op.get("rhs"), f"ops[{idx}].rhs", min_value=0),
            )
        if kind == "not":
            return kind, require_strict_int(op.get("src"), f"ops[{idx}].src", min_value=0), 0
        v = op.get("val")
        if type(v) is bool:
            v = 1 if v else 0
        else:
            v = require_strict_int(v, f"ops[{idx}].val", min_value=0, max_value=1)
        return kind, v, 0

    raise CheckerValidationError(f"ops[{idx}] must be a list or object.")


def evaluate_bit_dag(
    num_inputs: int,
    ops: list[tuple[str, int, int]],
    out: list[int],
    *,
    cost_mode: str = "total",
    max_ops: int = 256,
) -> tuple[list[list[int]], int]:
    """Symbolically evaluate all `2^num_inputs` truth-table rows in one pass."""
    if not (1 <= num_inputs <= 8):
        raise CheckerValidationError(f"num_inputs must be in [1, 8], got {num_inputs}.")
    if cost_mode not in ALLOWED_BIT_COST_MODES:
        raise CheckerValidationError(f"Invalid cost_mode {cost_mode!r}.")
    if len(ops) > max_ops:
        raise CheckerValidationError(f"Op count {len(ops)} exceeds max_ops {max_ops}.")

    tt_len = 1 << num_inputs
    tts = compute_input_truth_tables(num_inputs)
    nonlinear_count = 0

    for idx, (kind, a, b) in enumerate(ops):
        next_reg = num_inputs + idx
        if kind in ("and", "or", "xor"):
            if a >= next_reg or b >= next_reg:
                raise CheckerValidationError(
                    f"ops[{idx}] ({kind}) references non-earlier register ({a}, {b} >= {next_reg})."
                )
            ta, tb = tts[a], tts[b]
            if kind == "and":
                nonlinear_count += 1
                tts.append([x & y for x, y in zip(ta, tb)])
            elif kind == "or":
                nonlinear_count += 1
                tts.append([x | y for x, y in zip(ta, tb)])
            else:
                tts.append([x ^ y for x, y in zip(ta, tb)])
        elif kind == "not":
            if a >= next_reg:
                raise CheckerValidationError(
                    f"ops[{idx}] (not) references non-earlier register ({a} >= {next_reg})."
                )
            tts.append([1 ^ x for x in tts[a]])
        else:
            tts.append([a] * tt_len)

    outputs: list[list[int]] = []
    for oi, reg_idx in enumerate(out):
        if reg_idx < 0 or reg_idx >= len(tts):
            raise CheckerValidationError(
                f"out[{oi}] references out-of-range register {reg_idx} (available 0..{len(tts)-1})."
            )
        outputs.append(tts[reg_idx])

    cost = len(ops) if cost_mode == "total" else nonlinear_count
    return outputs, cost


class BitwiseCircuitChecker:
    """Exact bit-sliced Boolean circuit checker matching Lean `checkBitDAG_sound`."""

    FAMILY_NAME = "BitwiseCircuitChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: BitwiseCircuitCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not (1 <= case.num_inputs <= 8):
                raise CheckerValidationError(f"case.num_inputs {case.num_inputs} out of bounds [1, 8].")
            if not (1 <= len(case.target_truth_tables) <= 16):
                raise CheckerValidationError("target_truth_tables length must be in [1, 16].")
            tt_len = 1 << case.num_inputs
            for oi, tt in enumerate(case.target_truth_tables):
                if len(tt) != tt_len or any(v not in (0, 1) for v in tt):
                    raise CheckerValidationError(f"target_truth_tables[{oi}] must have {tt_len} 0/1 entries.")

            if not isinstance(plan, dict):
                raise CheckerValidationError("BitwiseCircuit plan must be a dict.")
            raw_ops = plan.get("ops")
            raw_out = plan.get("out")
            if not isinstance(raw_ops, list) or not isinstance(raw_out, list):
                raise CheckerValidationError("BitwiseCircuit plan requires list fields 'ops' and 'out'.")
            if len(raw_out) != len(case.target_truth_tables):
                raise CheckerValidationError(
                    f"Output length {len(raw_out)} != expected {len(case.target_truth_tables)}."
                )
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            ops = [_normalize_op(op, i) for i, op in enumerate(raw_ops)]
            out = [require_strict_int(v, f"out[{i}]", min_value=0) for i, v in enumerate(raw_out)]
            outputs, cost = evaluate_bit_dag(
                case.num_inputs,
                ops,
                out,
                cost_mode=case.cost_mode,
                max_ops=case.max_ops,
            )
            for oi, (got, exp) in enumerate(zip(outputs, case.target_truth_tables)):
                if tuple(got) != tuple(exp):
                    return CheckerResult(
                        family=self.FAMILY_NAME,
                        race_id=case.race_id,
                        case_id=case.case_id,
                        valid=False,
                        cost=cost,
                        cost_unit=case.cost_unit,
                        error=f"Output {oi} truth table does not match target specification.",
                        details={"output_index": oi},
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
                    "total_ops": len(ops),
                    "cost_mode": case.cost_mode,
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
