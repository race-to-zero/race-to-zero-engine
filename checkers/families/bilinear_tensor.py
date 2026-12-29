# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 11: Exact Bilinear Tensor Decompositions (`BilinearTensorChecker`).

Verifies exact rank-R bilinear tensor decompositions over Int with positive integer
scale denominator D >= 1, matching `RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

MAX_BILIN_DIM = 64
MAX_BILIN_RANK = 128
MAX_BILIN_DENOM = 1_000_000
MAX_BILIN_COEFF_ABS = 1_000_000


@dataclass(frozen=True)
class BilinTensorEntry:
    a: int
    b: int
    c: int
    coeff: int


@dataclass(frozen=True)
class BilinTerm:
    u: tuple[tuple[int, int], ...]
    v: tuple[tuple[int, int], ...]
    w: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class BilinearTensorCase:
    race_id: str
    case_id: str
    n_a: int
    n_b: int
    n_c: int
    entries: tuple[BilinTensorEntry, ...]
    max_rank: int
    max_add_ops: int
    max_coeff_abs: int
    max_denom: int = 1000
    cost_unit: str = "Bilinear multiplications (tensor rank R)"
    lean_module: str = "RaceToZero.Families.BilinearTensor"
    lean_theorem: str = "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound"


def _normalize_sparse_vec(
    raw: Any, dim: int, max_abs: int, label: str
) -> tuple[tuple[int, int], ...]:
    if not isinstance(raw, (list, tuple)) or not raw:
        raise CheckerValidationError(f"{label} must be a non-empty list of [index, coeff] pairs.")
    out: list[tuple[int, int]] = []
    prev_idx = -1
    for pi, pair in enumerate(raw):
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise CheckerValidationError(f"{label}[{pi}] must be [index, coeff].")
        idx = require_strict_int(pair[0], f"{label}[{pi}][0]", min_value=0, max_value=dim - 1)
        coeff = require_strict_int(
            pair[1],
            f"{label}[{pi}][1]",
            min_value=-max_abs,
            max_value=max_abs,
        )
        if coeff == 0:
            raise CheckerValidationError(f"{label}[{pi}] coefficient must be nonzero.")
        if idx <= prev_idx:
            raise CheckerValidationError(
                f"{label} indices must be strictly increasing (got {idx} after {prev_idx})."
            )
        prev_idx = idx
        out.append((idx, coeff))
    return tuple(out)


def compute_bilinear_add_ops(n_c: int, terms: list[BilinTerm]) -> int:
    """Exact secondary linear-addition accounting matching Lean `totalAddOps`."""
    uv_adds = sum(
        (max(0, len(t.u) - 1) + max(0, len(t.v) - 1))
        for t in terms
    )
    out_fanin = [0] * n_c
    for t in terms:
        for c_idx, coeff in t.w:
            if coeff != 0 and 0 <= c_idx < n_c:
                out_fanin[c_idx] += 1
    out_adds = sum(max(0, fan - 1) for fan in out_fanin)
    return uv_adds + out_adds


def check_bilinear_tensor(
    case: BilinearTensorCase,
    denom: int,
    terms: list[BilinTerm],
) -> tuple[bool, int | None, int | None, str | None, dict[str, Any]]:
    """Verify exact bilinear decomposition `sum_r u[r,a]*v[r,b]*w[r,c] == denom * T[a,b,c]`."""
    if not (1 <= case.n_a <= MAX_BILIN_DIM and 1 <= case.n_b <= MAX_BILIN_DIM and 1 <= case.n_c <= MAX_BILIN_DIM):
        raise CheckerValidationError("BilinearTensor case dimensions out of bounds [1, 64].")
    if denom < 1 or denom > case.max_denom:
        return False, len(terms), None, f"denom={denom} out of allowed bounds [1, {case.max_denom}].", {}
    rank = len(terms)
    if rank < 1 or rank > case.max_rank:
        return False, rank, None, f"rank={rank} out of allowed bounds [1, {case.max_rank}].", {}

    add_ops = compute_bilinear_add_ops(case.n_c, terms)
    if add_ops > case.max_add_ops:
        return (
            False,
            rank,
            add_ops,
            f"add_ops={add_ops} exceeds max_add_ops={case.max_add_ops}.",
            {"rank": rank, "add_ops": add_ops, "denom": denom},
        )

    # Check every output slice c in 0..n_c-1
    target_by_c: list[dict[tuple[int, int], int]] = [{} for _ in range(case.n_c)]
    for e in case.entries:
        if not (0 <= e.a < case.n_a and 0 <= e.b < case.n_b and 0 <= e.c < case.n_c):
            raise CheckerValidationError("Spec tensor entry index out of bounds.")
        key = (e.a, e.b)
        target_by_c[e.c][key] = target_by_c[e.c].get(key, 0) + e.coeff

    for c in range(case.n_c):
        acc: dict[tuple[int, int], int] = {}
        for t in terms:
            wc = 0
            for ci, cv in t.w:
                if ci == c:
                    wc += cv
            if wc == 0:
                continue
            for a, ua in t.u:
                wua = wc * ua
                for b, vb in t.v:
                    k = (a, b)
                    nv = acc.get(k, 0) + wua * vb
                    if nv == 0:
                        acc.pop(k, None)
                    else:
                        acc[k] = nv
        for (a, b), tc in target_by_c[c].items():
            k = (a, b)
            nv = acc.get(k, 0) - denom * tc
            if nv == 0:
                acc.pop(k, None)
            else:
                acc[k] = nv
        if acc:
            (ba, bb), diff = sorted(acc.items())[0]
            return (
                False,
                rank,
                add_ops,
                f"Tensor mismatch at (a={ba}, b={bb}, c={c}): residual={diff} != 0.",
                {"rank": rank, "add_ops": add_ops, "denom": denom, "mismatch": [ba, bb, c, diff]},
            )

    return (
        True,
        rank,
        add_ops,
        None,
        {"rank": rank, "add_ops": add_ops, "denom": denom},
    )


class BilinearTensorChecker:
    """Exact bilinear tensor decomposition checker matching Lean `checkBilinearTensor_sound`."""

    FAMILY_NAME = "BilinearTensorChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: BilinearTensorCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("BilinearTensor plan must be a dict.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)
            for key, exp in (("n_a", case.n_a), ("n_b", case.n_b), ("n_c", case.n_c)):
                if key in plan:
                    got = require_strict_int(plan[key], f"plan.{key}", min_value=1, max_value=MAX_BILIN_DIM)
                    if got != exp:
                        raise CheckerValidationError(f"plan.{key}={got} != spec {key}={exp}.")
            denom = require_strict_int(
                plan.get("denom", 1), "plan.denom", min_value=1, max_value=MAX_BILIN_DENOM
            )
            raw_terms = plan.get("terms")
            if not isinstance(raw_terms, list) or not raw_terms:
                raise CheckerValidationError("BilinearTensor plan requires non-empty list 'terms'.")
            if len(raw_terms) > MAX_BILIN_RANK:
                raise CheckerValidationError(
                    f"BilinearTensor term count {len(raw_terms)} exceeds ceiling {MAX_BILIN_RANK}."
                )
            terms: list[BilinTerm] = []
            max_abs = min(case.max_coeff_abs, MAX_BILIN_COEFF_ABS)
            for ti, raw_t in enumerate(raw_terms):
                if not isinstance(raw_t, dict):
                    raise CheckerValidationError(f"terms[{ti}] must be an object with u, v, w.")
                u = _normalize_sparse_vec(raw_t.get("u"), case.n_a, max_abs, f"terms[{ti}].u")
                v = _normalize_sparse_vec(raw_t.get("v"), case.n_b, max_abs, f"terms[{ti}].v")
                w = _normalize_sparse_vec(raw_t.get("w"), case.n_c, max_abs, f"terms[{ti}].w")
                terms.append(BilinTerm(u=u, v=v, w=w))

            ok, rank, add_ops, err, details = check_bilinear_tensor(case, denom, terms)
            if not ok:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=rank,
                    cost_unit=case.cost_unit,
                    error=err,
                    details=details,
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )
            if claimed_cost is not None and claimed_cost != rank:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=rank,
                    cost_unit=case.cost_unit,
                    error=f"Claimed cost {claimed_cost} != exact rank {rank}.",
                    details={**details, "claimed_cost": claimed_cost, "derived_cost": rank},
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=True,
                cost=rank,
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
