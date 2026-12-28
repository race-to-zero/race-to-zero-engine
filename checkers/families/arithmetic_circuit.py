# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 3: Arithmetic Circuits (`ArithmeticCircuitChecker`).

Covers exact straight-line integer linear / polynomial / add-sub-mul DAGs
(`M03`, `M04`, `M05`, `M06`, `H01`–`H04`, `N02`).
Matches `RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound` with
exact symbolic coefficient verification AND bounded-width L1 interval bounds.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int


@dataclass(frozen=True)
class LinearDAGCase:
    race_id: str
    case_id: str
    num_inputs: int
    max_ops: int
    max_l1: int
    weights: tuple[tuple[int, ...], ...]
    cost_unit: str = "Binary additions and subtractions"
    lean_module: str = "RaceToZero.Families.ArithmeticCircuit"
    lean_theorem: str = "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound"


@dataclass(frozen=True)
class PolyEvalCase:
    """Exact univariate batched polynomial evaluation DAG (`N02`)."""

    race_id: str
    case_id: str
    degree: int
    max_muls: int
    max_adds: int
    polynomials: tuple[tuple[int, ...], ...]  # coefficients [c0, c1, ..., c_d]
    cost_unit: str = "Multiplications with an addition cap"
    lean_module: str = "RaceToZero.Families.ArithmeticCircuit"
    lean_theorem: str = "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound"


def _poly_add(a: list[int], b: list[int], sign: int) -> list[int]:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        res[i] = va + sign * vb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def _poly_mul(a: list[int], b: list[int], max_deg: int) -> list[int]:
    if len(a) - 1 + len(b) - 1 > max_deg * 2:
        raise CheckerValidationError("Intermediate polynomial degree exceeds bound.")
    res = [0] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va == 0:
            continue
        for j, vb in enumerate(b):
            if vb != 0:
                res[i + j] += va * vb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


class ArithmeticCircuitChecker:
    """Reusable exact symbolic arithmetic-circuit checker."""

    FAMILY_NAME = "ArithmeticCircuitChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset({"M03", "M04", "M05", "M06", "H01", "H02", "H03", "H04", "N02"})

    def verify_linear_dag(
        self,
        case: LinearDAGCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("Linear DAG plan must be a JSON object.")
            raw_ops = plan.get("ops")
            raw_out = plan.get("out")
            if not isinstance(raw_ops, list) or not isinstance(raw_out, list):
                raise CheckerValidationError("Linear DAG plan must provide list fields 'ops' and 'out'.")
            if len(raw_ops) > case.max_ops:
                raise CheckerValidationError(f"Op count {len(raw_ops)} exceeds max_ops {case.max_ops}.")
            if len(raw_out) != len(case.weights):
                raise CheckerValidationError(
                    f"Output length {len(raw_out)} != expected {len(case.weights)}."
                )
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            rows: list[list[int]] = [
                [1 if i == j else 0 for i in range(case.num_inputs)]
                for j in range(case.num_inputs)
            ]
            max_l1_seen = 1
            for step, op in enumerate(raw_ops):
                if not isinstance(op, dict):
                    raise CheckerValidationError(f"ops[{step}] must be an object.")
                kind = op.get("op")
                if kind not in ("add", "sub"):
                    raise CheckerValidationError(f"ops[{step}].op must be 'add' or 'sub'.")
                cur_regs = len(rows)
                lhs = require_strict_int(op.get("lhs"), f"ops[{step}].lhs", min_value=0, max_value=cur_regs - 1)
                rhs = require_strict_int(op.get("rhs"), f"ops[{step}].rhs", min_value=0, max_value=cur_regs - 1)
                sign = 1 if kind == "add" else -1
                new_row = [rows[lhs][i] + sign * rows[rhs][i] for i in range(case.num_inputs)]
                l1 = sum(abs(v) for v in new_row)
                if l1 > case.max_l1:
                    raise CheckerValidationError(
                        f"Register {cur_regs} L1 norm {l1} exceeds max_l1 {case.max_l1}."
                    )
                max_l1_seen = max(max_l1_seen, l1)
                rows.append(new_row)

            for out_idx, reg_raw in enumerate(raw_out):
                reg = require_strict_int(reg_raw, f"out[{out_idx}]", min_value=0, max_value=len(rows) - 1)
                if tuple(rows[reg]) != case.weights[out_idx]:
                    raise CheckerValidationError(
                        f"Output row {out_idx} symbolic coefficients do not match target matrix W."
                    )
        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=str(exc),
            )

        cost = len(raw_ops)
        if claimed_cost is not None and claimed_cost != cost:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=cost,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=f"Claimed cost {claimed_cost} != exact op count {cost}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=cost,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            details={"ops": cost, "max_register_l1": max_l1_seen},
        )

    def verify_poly_dag(
        self,
        case: PolyEvalCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        """Exact symbolic polynomial-ring evaluation checker for `N02`.
        Initial registers: reg 0 = constant `1`, reg 1 = indeterminate `x`.
        Allowed ops: `const` (0 cost), `add`/`sub` (+1 add), `mul` (+1 mul),
        `scale` (integer constant multiply: +1 mul if |c| > 1 else 0).
        """
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("Polynomial DAG plan must be a JSON object.")
            raw_ops = plan.get("ops")
            raw_out = plan.get("out")
            if not isinstance(raw_ops, list) or not isinstance(raw_out, list):
                raise CheckerValidationError("Polynomial DAG requires 'ops' and 'out' lists.")
            if len(raw_out) != len(case.polynomials):
                raise CheckerValidationError(
                    f"Output count {len(raw_out)} != expected {len(case.polynomials)}."
                )
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            regs: list[list[int]] = [[1], [0, 1]]  # reg 0 = 1, reg 1 = x
            muls = 0
            adds = 0
            for step, op in enumerate(raw_ops):
                if not isinstance(op, dict):
                    raise CheckerValidationError(f"ops[{step}] must be an object.")
                kind = op.get("op")
                cur_n = len(regs)
                if kind == "const":
                    val = require_strict_int(op.get("value"), f"ops[{step}].value", min_value=-1_000_000, max_value=1_000_000)
                    regs.append([val])
                elif kind in ("add", "sub"):
                    lhs = require_strict_int(op.get("lhs"), f"ops[{step}].lhs", min_value=0, max_value=cur_n - 1)
                    rhs = require_strict_int(op.get("rhs"), f"ops[{step}].rhs", min_value=0, max_value=cur_n - 1)
                    regs.append(_poly_add(regs[lhs], regs[rhs], 1 if kind == "add" else -1))
                    adds += 1
                elif kind == "mul":
                    lhs = require_strict_int(op.get("lhs"), f"ops[{step}].lhs", min_value=0, max_value=cur_n - 1)
                    rhs = require_strict_int(op.get("rhs"), f"ops[{step}].rhs", min_value=0, max_value=cur_n - 1)
                    regs.append(_poly_mul(regs[lhs], regs[rhs], case.degree))
                    muls += 1
                elif kind == "scale":
                    src = require_strict_int(op.get("src"), f"ops[{step}].src", min_value=0, max_value=cur_n - 1)
                    factor = require_strict_int(op.get("factor"), f"ops[{step}].factor", min_value=-1_000_000, max_value=1_000_000)
                    regs.append(_poly_mul(regs[src], [factor], case.degree))
                    if abs(factor) > 1:
                        muls += 1
                else:
                    raise CheckerValidationError(f"Unsupported poly op {kind!r}.")

            if muls > case.max_muls:
                raise CheckerValidationError(f"Multiplications {muls} exceed cap {case.max_muls}.")
            if adds > case.max_adds:
                raise CheckerValidationError(f"Additions {adds} exceed cap {case.max_adds}.")

            for out_idx, reg_raw in enumerate(raw_out):
                reg = require_strict_int(reg_raw, f"out[{out_idx}]", min_value=0, max_value=len(regs) - 1)
                expected = list(case.polynomials[out_idx])
                while len(expected) > 1 and expected[-1] == 0:
                    expected.pop()
                if regs[reg] != expected:
                    raise CheckerValidationError(
                        f"Polynomial output {out_idx} mismatch: got {regs[reg]}, expected {expected}."
                    )
        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=str(exc),
            )

        if claimed_cost is not None and claimed_cost != muls:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=muls,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=f"Claimed cost {claimed_cost} != exact multiplications {muls}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=muls,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            details={"multiplications": muls, "additions": adds, "max_adds": case.max_adds},
        )
