# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 12: Certified Continuous-Domain Polynomial Approximation.

Exact step-by-step Taylor-centered Lipschitz + rounding-error verifier mirroring
`RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound`.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

MAX_POLY_SCALE = 1_000_000_000
MAX_POLY_STEPS = 20
MAX_POLY_DEGREE = 9
MAX_POLY_COEFF_ABS = 10**12
MAX_POLY_INTERVALS = 512
DEFAULT_WORK_SCALE = 100_000_000
DEFAULT_MAX_INTERVALS = 256


@dataclass(frozen=True)
class PolyApproxCase:
    race_id: str
    case_id: str
    domain_scale: int
    domain_lo: int
    domain_hi: int
    target_scale: int
    target_coeffs: tuple[int, ...]
    eps_num: int
    eps_den: int
    odd_only: bool
    max_steps: int
    max_degree: int
    max_matmuls: int
    max_coeff_abs: int
    work_scale: int = DEFAULT_WORK_SCALE
    max_intervals: int = DEFAULT_MAX_INTERVALS
    cost_unit: str = "Matrix multiplications (exact polynomial schedule cost)"
    lean_module: str = "RaceToZero.Families.CertifiedPolyApprox"
    lean_theorem: str = "RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound"


def _lean_tdiv(a: int, b: int) -> int:
    """Exact match for Lean 4 `Int.tdiv` (`/` on `Int`) with `b > 0`."""
    if a >= 0:
        return a // b
    return -((-a) // b)


def _ceil_div_nat(a: int, b: int) -> int:
    if b <= 0:
        return 0
    return (a + b - 1) // b


def step_matmuls(odd_only: bool, coeffs: tuple[int, ...] | list[int]) -> int:
    """Exact matmul cost of a single polynomial step, mirroring Lean `stepMatmuls`."""
    if not coeffs:
        return 0
    d = len(coeffs) - 1
    if odd_only:
        return 0 if d <= 1 else (d + 1) // 2
    return 0 if d <= 1 else d - 1


def total_matmuls(odd_only: bool, steps: list[tuple[int, ...]] | list[list[int]]) -> int:
    return sum(step_matmuls(odd_only, p) for p in steps)


def taylor_coeff_int(work_scale: int, coeffs: tuple[int, ...] | list[int], m: int, j: int) -> int:
    """Exact integer Taylor numerator matching Lean `taylorCoeffInt`."""
    d_max = len(coeffs) - 1
    acc = 0
    for k in range(j, len(coeffs)):
        acc += (
            math.comb(k, j)
            * coeffs[k]
            * (m ** (k - j))
            * (work_scale ** (d_max - k))
        )
    return acc


def step_enclosure(
    poly_scale: int, work_scale: int, coeffs: tuple[int, ...] | list[int], m: int, r: int
) -> tuple[int, int]:
    """Exact integer enclosure step matching Lean `stepEnclosure` bit-for-bit."""
    d_max = len(coeffs) - 1
    denom_step = poly_scale * (work_scale ** d_max)
    n0 = taylor_coeff_int(work_scale, coeffs, m, 0)
    num_s = n0 * work_scale
    half = denom_step // 2
    if num_s >= 0:
        m_next = (num_s + half) // denom_step
    else:
        m_next = -(((-num_s) + half) // denom_step)
    rem0 = abs(num_s - m_next * denom_step)
    tail_sum = 0
    for j in range(1, len(coeffs)):
        tail_sum += abs(taylor_coeff_int(work_scale, coeffs, m, j)) * (r ** j)
    total_num = rem0 + work_scale * tail_sum
    r_next = _ceil_div_nat(total_num, denom_step)
    return m_next, r_next


def compose_enclosures(
    poly_scale: int, work_scale: int, steps: list[tuple[int, ...]], m: int, r: int
) -> tuple[int, int]:
    cur_m, cur_r = m, r
    for p in steps:
        cur_m, cur_r = step_enclosure(poly_scale, work_scale, p, cur_m, cur_r)
    return cur_m, cur_r


def check_subinterval(
    case: PolyApproxCase,
    poly_scale: int,
    steps: list[tuple[int, ...]],
    lo: int,
    hi: int,
) -> tuple[bool, int]:
    """Mirror Lean `checkSubinterval`, returning `(ok, total_err_num)`."""
    if hi < lo:
        return False, -1
    s = case.work_scale
    m0 = _lean_tdiv(lo + hi, 2)
    r0 = (abs(hi - lo) + 1) // 2
    if not (m0 - r0 <= lo and hi <= m0 + r0):
        return False, -1
    m_f, r_f = compose_enclosures(poly_scale, s, steps, m0, r0)
    m_t, r_t = step_enclosure(case.target_scale, s, case.target_coeffs, m0, r0)
    total_err_num = r_f + abs(m_f - m_t) + r_t
    return (total_err_num * case.eps_den <= case.eps_num * s), total_err_num


def build_covering_intervals(
    case: PolyApproxCase,
    poly_scale: int,
    steps: list[tuple[int, ...]],
) -> tuple[bool, list[tuple[int, int]], float | None, str | None]:
    """Deterministically build an adaptive covering partition `[lo_i, hi_i]` at `work_scale`.

    Returns `(covered, intervals, max_certified_err, err_msg)`.
    """
    s = case.work_scale
    # Exact outer integer endpoints covering [domain_lo/domain_scale, domain_hi/domain_scale]:
    # lo_init = floor(domain_lo * S / domain_scale)
    # hi_init = ceil(domain_hi * S / domain_scale)
    lo_num = case.domain_lo * s
    lo_init = lo_num // case.domain_scale
    hi_num = case.domain_hi * s
    hi_init = -((-hi_num) // case.domain_scale)

    # Sanity check Lean boundary inequalities
    assert lo_init * case.domain_scale <= case.domain_lo * s
    assert case.domain_hi * s <= hi_init * case.domain_scale

    # Fast greedy left-to-right maximal-step covering (produces ~2-3x fewer intervals than dyadic split):
    certified: list[tuple[int, int]] = []
    worst_err_num = 0
    cur = lo_init
    # Initial probe width: full span first (1 interval for easy cases like cubic NS!)
    step_guess = max(1, hi_init - lo_init)
    while cur < hi_init:
        if len(certified) >= case.max_intervals:
            return (
                False,
                certified,
                None,
                f"Could not certify supremum error <= {case.eps_num}/{case.eps_den} "
                f"within max_intervals={case.max_intervals} (stuck at {cur}/{s}).",
            )
        # First check if a single point [cur, cur] already fails
        ok_pt, err_pt = check_subinterval(case, poly_scale, steps, cur, min(hi_init, cur + 1))
        if not ok_pt:
            return (
                False,
                certified,
                None,
                f"Supremum error bound exceeded near {cur}/{s} "
                f"(certified err_num={err_pt} > {case.eps_num * s / case.eps_den:.2f}).",
            )
        # Try full remaining interval first, else bracket & binary-search maximal passing step
        rem = hi_init - cur
        ok_full, err_full = check_subinterval(case, poly_scale, steps, cur, hi_init)
        if ok_full:
            certified.append((cur, hi_init))
            if err_full > worst_err_num:
                worst_err_num = err_full
            cur = hi_init
            break

        # Find a passing lower bound lo_step and failing upper bound hi_step
        lo_step = 1
        lo_err = err_pt
        hi_step = rem
        probe = min(rem, max(2, step_guess))
        ok_pr, err_pr = check_subinterval(case, poly_scale, steps, cur, cur + probe)
        if ok_pr:
            lo_step = probe
            lo_err = err_pr
            while lo_step * 2 < hi_step:
                cand = lo_step * 2
                ok_c, err_c = check_subinterval(case, poly_scale, steps, cur, cur + cand)
                if ok_c:
                    lo_step = cand
                    lo_err = err_c
                else:
                    hi_step = cand
                    break
        else:
            hi_step = probe
            while hi_step > 2:
                cand = hi_step // 2
                ok_c, err_c = check_subinterval(case, poly_scale, steps, cur, cur + cand)
                if ok_c:
                    lo_step = cand
                    lo_err = err_c
                    break
                hi_step = cand

        # 12 iterations of binary refinement packs intervals tightly (~25-35% fewer Lean checks)
        for _ in range(12):
            if hi_step - lo_step <= 1:
                break
            mid_step = (lo_step + hi_step) // 2
            ok_m, err_m = check_subinterval(case, poly_scale, steps, cur, cur + mid_step)
            if ok_m:
                lo_step = mid_step
                lo_err = err_m
            else:
                hi_step = mid_step

        nxt = cur + lo_step
        certified.append((cur, nxt))
        if lo_err > worst_err_num:
            worst_err_num = lo_err
        cur = nxt
        step_guess = min(rem, lo_step * 2)

    if not certified:
        # Degenerate point domain lo_init == hi_init
        ok0, err0 = check_subinterval(case, poly_scale, steps, lo_init, hi_init)
        if not ok0:
            return False, [], None, f"Supremum error bound exceeded at point {lo_init}/{s}."
        certified.append((lo_init, hi_init))
        worst_err_num = err0

    return True, certified, worst_err_num / s, None


def validate_poly_steps(
    case: PolyApproxCase,
    poly_scale: int,
    steps: list[tuple[int, ...]],
) -> tuple[bool, int, str | None]:
    if poly_scale < 1 or poly_scale > MAX_POLY_SCALE:
        return False, 0, f"scale={poly_scale} out of bounds [1, {MAX_POLY_SCALE}]."
    if not steps or len(steps) > case.max_steps:
        return False, 0, f"Step count {len(steps)} out of bounds [1, {case.max_steps}]."
    for si, coeffs in enumerate(steps):
        if not coeffs:
            return False, 0, f"steps[{si}] must be non-empty."
        deg = len(coeffs) - 1
        if deg > case.max_degree:
            return False, 0, f"steps[{si}] degree {deg} exceeds max_degree={case.max_degree}."
        if coeffs[-1] == 0:
            return False, 0, f"steps[{si}] leading coefficient c[{deg}] must be nonzero."
        for ci, cv in enumerate(coeffs):
            if abs(cv) > case.max_coeff_abs:
                return (
                    False,
                    0,
                    f"steps[{si}][{ci}]={cv} exceeds max_coeff_abs={case.max_coeff_abs}.",
                )
        if case.odd_only:
            if deg % 2 != 1:
                return False, 0, f"steps[{si}] must have odd degree when odd_only=true (got {deg})."
            for ci in range(0, len(coeffs), 2):
                if coeffs[ci] != 0:
                    return (
                        False,
                        0,
                        f"steps[{si}][{ci}]={coeffs[ci]} must be 0 when odd_only=true.",
                    )
    cost = total_matmuls(case.odd_only, steps)
    if cost > case.max_matmuls:
        return False, cost, f"Total matmuls {cost} exceeds max_matmuls={case.max_matmuls}."
    return True, cost, None


class CertifiedPolyApproxChecker:
    """Certified continuous-domain polynomial schedule checker matching Lean soundness theorem."""

    FAMILY_NAME = "CertifiedPolyApproxChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: PolyApproxCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("CertifiedPolyApprox plan must be a dict.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)
            poly_scale = require_strict_int(
                plan.get("scale"), "plan.scale", min_value=1, max_value=MAX_POLY_SCALE
            )
            raw_steps = plan.get("steps")
            if not isinstance(raw_steps, list) or not raw_steps:
                raise CheckerValidationError("CertifiedPolyApprox plan requires non-empty 'steps'.")
            if len(raw_steps) > MAX_POLY_STEPS:
                raise CheckerValidationError(
                    f"Step count {len(raw_steps)} exceeds ceiling {MAX_POLY_STEPS}."
                )
            steps: list[tuple[int, ...]] = []
            for si, raw_p in enumerate(raw_steps):
                if not isinstance(raw_p, list) or not raw_p or len(raw_p) > MAX_POLY_DEGREE + 1:
                    raise CheckerValidationError(
                        f"steps[{si}] must have 1..{MAX_POLY_DEGREE + 1} integer coefficients."
                    )
                coeffs = tuple(
                    require_strict_int(
                        c,
                        f"steps[{si}][{ci}]",
                        min_value=-MAX_POLY_COEFF_ABS,
                        max_value=MAX_POLY_COEFF_ABS,
                    )
                    for ci, c in enumerate(raw_p)
                )
                steps.append(coeffs)

            ok_meta, cost, err_meta = validate_poly_steps(case, poly_scale, steps)
            if not ok_meta:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=err_meta,
                    details={"num_steps": len(steps), "scale": poly_scale},
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )

            ok_cov, intervals, max_cert_err, err_cov = build_covering_intervals(case, poly_scale, steps)
            details = {
                "num_steps": len(steps),
                "scale": poly_scale,
                "matmuls": cost,
                "num_intervals": len(intervals),
                "max_certified_error": max_cert_err,
                "intervals": [[lo, hi] for lo, hi in intervals],
            }
            if not ok_cov:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=err_cov,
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
                    error=f"Claimed cost {claimed_cost} != exact matmul cost {cost}.",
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
