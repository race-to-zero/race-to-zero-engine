# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib exact rational verifier for finite unbiased gradient estimators.

Uses `fractions.Fraction` exclusively (ZERO floats, ZERO Monte Carlo sampling).
Mirrors the Lean 4.14.0 contract in `RaceToZero.Families.UnbiasedEstimator`.

Scope disclaimer:
    Checks finite discrete exact rational normalisation, exact coordinate-wise
    unbiasedness, exact second-moment / trace variance bounds, and charged
    expected work bounds. Local unbiasedness does NOT establish floating-point
    rounding accuracy or end-to-end training convergence.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import itertools
from typing import Any, Mapping, Sequence


class EstimatorError(ValueError):
    """Raised when an estimator specification or candidate fails validation."""


@dataclass(frozen=True)
class SampleOutcome:
    """Single discrete outcome in a finite-support sampling estimator."""

    prob: Fraction
    active_mask: tuple[bool, ...]
    weights: tuple[Fraction, ...]
    sel_cost: Fraction
    read_cost: Fraction
    label: str = ""


@dataclass(frozen=True)
class EstimatorSpec:
    """Immutable specification of a finite exact rational unbiased estimator."""

    num_coords: int
    target_grad: tuple[Fraction, ...]
    prob_overhead: Fraction
    eps_sq: Fraction
    max_expected_work: Fraction
    min_read_per_active: Fraction = Fraction(1)
    min_sel_cost: Fraction = Fraction(0)
    min_control_per_coord: Fraction = Fraction(0)
    require_strictly_positive_probs: bool = True


@dataclass(frozen=True)
class EstimatorCheckResult:
    """Structured result emitted by the exact rational estimator verifier."""

    valid: bool
    rejection_code: str | None
    error: str | None
    prob_sum: Fraction
    expected_grad: tuple[Fraction, ...]
    inclusion_probs: tuple[Fraction, ...]
    total_variance: Fraction
    expected_work: Fraction
    control_overhead_required: Fraction
    details: dict[str, Any] = field(default_factory=dict)


def parse_exact_fraction(value: Any, label: str = "value") -> Fraction:
    """Parse an exact rational strictly (rejecting float, bool, NaN, Infinity)."""
    if isinstance(value, Fraction):
        return value
    if type(value) is int:
        return Fraction(value, 1)
    if type(value) is bool:
        raise EstimatorError(f"{label}: bool is not a valid exact rational.")
    if type(value) is float:
        raise EstimatorError(f"{label}: float {value!r} rejected; use exact int/str/Fraction.")
    if isinstance(value, str):
        text = value.strip()
        if not text:
            raise EstimatorError(f"{label}: empty rational string.")
        if any(tok in text.lower() for tok in ("nan", "inf", "e")):
            raise EstimatorError(f"{label}: non-exact string {value!r} rejected.")
        try:
            if "/" in text:
                parts = text.split("/")
                if len(parts) != 2:
                    raise EstimatorError(f"{label}: malformed fraction {value!r}.")
                num = int(parts[0].strip())
                den = int(parts[1].strip())
                if den <= 0:
                    raise EstimatorError(f"{label}: denominator must be > 0 (got {den}).")
                return Fraction(num, den)
            return Fraction(int(text), 1)
        except EstimatorError:
            raise
        except ValueError as exc:
            raise EstimatorError(f"{label}: invalid rational string {value!r}.") from exc
    if isinstance(value, Mapping) and set(value.keys()) == {"num", "den"}:
        num = value["num"]
        den = value["den"]
        if type(num) is not int or type(den) is not int:
            raise EstimatorError(f"{label}: num/den must be exact ints.")
        if den <= 0:
            raise EstimatorError(f"{label}: den must be > 0 (got {den}).")
        return Fraction(num, den)
    raise EstimatorError(f"{label}: unsupported exact rational type {type(value).__name__}.")


def _frac_to_json(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def _nonzero_count(vec: Sequence[Fraction]) -> int:
    return sum(1 for x in vec if x != 0)


def _active_count(mask: Sequence[bool]) -> int:
    return sum(1 for b in mask if b)


def compute_prob_sum(outcomes: Sequence[SampleOutcome]) -> Fraction:
    return sum((o.prob for o in outcomes), Fraction(0))


def compute_inclusion_probs(num_coords: int, outcomes: Sequence[SampleOutcome]) -> tuple[Fraction, ...]:
    out: list[Fraction] = []
    for i in range(num_coords):
        out.append(sum((o.prob for o in outcomes if o.active_mask[i]), Fraction(0)))
    return tuple(out)


def compute_expected_grad(num_coords: int, outcomes: Sequence[SampleOutcome]) -> tuple[Fraction, ...]:
    out: list[Fraction] = []
    for i in range(num_coords):
        out.append(sum((o.prob * o.weights[i] for o in outcomes), Fraction(0)))
    return tuple(out)


def compute_total_variance(
    num_coords: int,
    target_grad: Sequence[Fraction],
    outcomes: Sequence[SampleOutcome],
) -> Fraction:
    total = Fraction(0)
    for o in outcomes:
        sq_err = Fraction(0)
        for i in range(num_coords):
            d = o.weights[i] - target_grad[i]
            sq_err += d * d
        total += o.prob * sq_err
    return total


def compute_expected_work(
    prob_overhead: Fraction,
    outcomes: Sequence[SampleOutcome],
) -> Fraction:
    return sum(
        (o.prob * (o.sel_cost + prob_overhead + o.read_cost) for o in outcomes),
        Fraction(0),
    )


def verify_unbiased_estimator(
    spec: EstimatorSpec,
    outcomes: Sequence[SampleOutcome],
    control: Sequence[Fraction] | None = None,
    *,
    enforce_horvitz_thompson: bool = False,
) -> EstimatorCheckResult:
    """Verify exact normalisation, unbiasedness, variance, HT weights, and charged work."""
    n = spec.num_coords
    if n <= 0:
        raise EstimatorError("num_coords must be positive.")
    if len(spec.target_grad) != n:
        raise EstimatorError(f"target_grad length {len(spec.target_grad)} != num_coords {n}.")

    ctrl = tuple(Fraction(0) for _ in range(n)) if control is None else tuple(control)
    if len(ctrl) != n:
        raise EstimatorError(f"control length {len(ctrl)} != num_coords {n}.")

    if enforce_horvitz_thompson and any(c != 0 for c in ctrl):
        return _fail("invalid_control_for_ht", "Horvitz-Thompson mode requires zero control anchor.")

    if not outcomes:
        return _fail("unnormalized_probabilities", "Outcome support must be non-empty.")

    if (
        spec.prob_overhead < 0
        or spec.eps_sq < 0
        or spec.max_expected_work < 0
        or spec.min_read_per_active < 0
        or spec.min_sel_cost < 0
        or spec.min_control_per_coord < 0
    ):
        return _fail("uncharged_oracle", "Negative cost or bound parameter rejected.")

    for idx, o in enumerate(outcomes):
        if len(o.active_mask) != n:
            raise EstimatorError(f"outcome[{idx}].active_mask length {len(o.active_mask)} != {n}.")
        if len(o.weights) != n:
            raise EstimatorError(f"outcome[{idx}].weights length {len(o.weights)} != {n}.")

    # 1. Probability positivity & exact normalisation
    for idx, o in enumerate(outcomes):
        if o.prob < 0 or (spec.require_strictly_positive_probs and o.prob == 0):
            return _fail(
                "unnormalized_probabilities",
                f"outcome[{idx}] probability {o.prob} must be > 0.",
                prob_sum=compute_prob_sum(outcomes),
            )

    p_sum = compute_prob_sum(outcomes)
    if p_sum != Fraction(1):
        return _fail(
            "unnormalized_probabilities",
            f"Probabilities sum to {p_sum}, expected 1.",
            prob_sum=p_sum,
        )

    inc = compute_inclusion_probs(n, outcomes)
    exp_g = compute_expected_grad(n, outcomes)
    tot_var = compute_total_variance(n, spec.target_grad, outcomes)
    exp_work = compute_expected_work(spec.prob_overhead, outcomes)
    ctrl_req = spec.min_control_per_coord * _nonzero_count(ctrl)

    def _result(valid: bool, code: str | None = None, msg: str | None = None) -> EstimatorCheckResult:
        return EstimatorCheckResult(
            valid=valid,
            rejection_code=code,
            error=msg,
            prob_sum=p_sum,
            expected_grad=exp_g,
            inclusion_probs=inc,
            total_variance=tot_var,
            expected_work=exp_work,
            control_overhead_required=ctrl_req,
            details={
                "num_outcomes": len(outcomes),
                "num_coords": n,
                "eps_sq": _frac_to_json(spec.eps_sq),
                "total_variance": _frac_to_json(tot_var),
                "max_expected_work": _frac_to_json(spec.max_expected_work),
                "expected_work": _frac_to_json(exp_work),
                "prob_overhead": _frac_to_json(spec.prob_overhead),
            },
        )

    # 2. Control-variate & oracle charge checks (reject hidden full-gradient reads!)
    if spec.prob_overhead < ctrl_req:
        return _result(
            False,
            "uncharged_oracle",
            f"prob_overhead={spec.prob_overhead} < required control charge {ctrl_req}.",
        )

    for idx, o in enumerate(outcomes):
        if o.sel_cost < spec.min_sel_cost:
            return _result(
                False,
                "uncharged_oracle",
                f"outcome[{idx}].sel_cost={o.sel_cost} < min_sel_cost={spec.min_sel_cost}.",
            )
        req_read = spec.min_read_per_active * _active_count(o.active_mask)
        if o.read_cost < req_read:
            return _result(
                False,
                "uncharged_oracle",
                f"outcome[{idx}].read_cost={o.read_cost} < required read cost {req_read}.",
            )
        for i in range(n):
            if not o.active_mask[i] and o.weights[i] != ctrl[i]:
                return _result(
                    False,
                    "uncharged_oracle",
                    f"outcome[{idx}] emits non-control value {o.weights[i]} at inactive coord {i} "
                    f"(control={ctrl[i]}).",
                )

    # 3. Zero-probability nonzero coordinate check
    for i in range(n):
        residual = spec.target_grad[i] - ctrl[i]
        if residual != 0 and inc[i] == 0:
            return _result(
                False,
                "zero_probability_nonzero_coordinate",
                f"Coordinate {i} has nonzero residual {residual} (target={spec.target_grad[i]}) "
                f"with inclusion probability 0.",
            )

    # 4. Exact Horvitz-Thompson weight check (when requested)
    if enforce_horvitz_thompson:
        for i in range(n):
            gi = spec.target_grad[i]
            pi = inc[i]
            for idx, o in enumerate(outcomes):
                if o.active_mask[i]:
                    if pi * o.weights[i] != gi:
                        return _result(
                            False,
                            "biased_estimator",
                            f"outcome[{idx}] coord {i} violates HT identity: "
                            f"pi*w={pi * o.weights[i]} != g={gi}.",
                        )
                elif o.weights[i] != 0:
                    return _result(
                        False,
                        "uncharged_oracle",
                        f"outcome[{idx}] inactive coord {i} has nonzero HT weight {o.weights[i]}.",
                    )

    # 5. Exact coordinate-wise unbiasedness
    for i in range(n):
        if exp_g[i] != spec.target_grad[i]:
            return _result(
                False,
                "biased_estimator",
                f"Coordinate {i} is biased: E[W_{i}]={exp_g[i]} != g_{i}={spec.target_grad[i]}.",
            )

    # 6. Exact second-moment / trace variance bound
    if tot_var > spec.eps_sq:
        return _result(
            False,
            "variance_bound_violation",
            f"Exact total variance {tot_var} exceeds eps_sq={spec.eps_sq}.",
        )

    # 7. Exact charged expected work bound
    if exp_work > spec.max_expected_work:
        return _result(
            False,
            "uncharged_oracle",
            f"Charged expected work {exp_work} exceeds max_expected_work={spec.max_expected_work}.",
        )

    return _result(True)


def _fail(
    code: str,
    msg: str,
    *,
    prob_sum: Fraction = Fraction(0),
) -> EstimatorCheckResult:
    return EstimatorCheckResult(
        valid=False,
        rejection_code=code,
        error=msg,
        prob_sum=prob_sum,
        expected_grad=(),
        inclusion_probs=(),
        total_variance=Fraction(0),
        expected_work=Fraction(0),
        control_overhead_required=Fraction(0),
    )


# ============================================================================
# Exact rational constructors for the 3 required estimator families
# ============================================================================


def linear_layer_exact_dw(
    x: Sequence[Sequence[Fraction]],
    dy: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, ...]:
    """Compute exact flattened dW = X^T @ dY in row-major (D_in, D_out) order."""
    b_len = len(x)
    if b_len == 0 or len(dy) != b_len:
        raise EstimatorError("X and dY must have equal non-zero batch dimension B.")
    d_in = len(x[0])
    d_out = len(dy[0])
    if any(len(row) != d_in for row in x) or any(len(row) != d_out for row in dy):
        raise EstimatorError("Ragged matrix input.")
    out: list[Fraction] = []
    for u in range(d_in):
        for v in range(d_out):
            out.append(sum((x[b][u] * dy[b][v] for b in range(b_len)), Fraction(0)))
    return tuple(out)


def linear_layer_exact_dx(
    dy: Sequence[Sequence[Fraction]],
    w: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, ...]:
    """Compute exact flattened dX = dY @ W^T in row-major (B, D_in) order."""
    b_len = len(dy)
    if b_len == 0 or len(w) == 0:
        raise EstimatorError("dY and W must be non-empty.")
    d_out = len(dy[0])
    d_in = len(w)
    if any(len(row) != d_out for row in dy) or any(len(row) != d_out for row in w):
        raise EstimatorError("Shape mismatch in dY @ W^T.")
    out: list[Fraction] = []
    for b in range(b_len):
        for u in range(d_in):
            out.append(sum((dy[b][v] * w[u][v] for v in range(d_out)), Fraction(0)))
    return tuple(out)


def build_ht_linear_dw_outcomes(
    x: Sequence[Sequence[Fraction]],
    dy: Sequence[Sequence[Fraction]],
    subset_probs: Sequence[tuple[tuple[int, ...], Fraction]],
    *,
    sel_cost_per_sample: Fraction = Fraction(1),
    read_cost_per_batch_row: Fraction = Fraction(1),
) -> tuple[tuple[Fraction, ...], tuple[SampleOutcome, ...]]:
    """Build exact Horvitz-Thompson outcomes for linear-layer dW = X^T @ dY.

    Each outcome samples a subset `S` of batch rows `b ∈ {0..B-1}` with probability `p(S)`.
    Inclusion probability is `π_b = ∑_{S ∋ b} p(S)`, and:
        dW_hat(S) = ∑_{b ∈ S} (1 / π_b) * (X[b]^T ⊗ dY[b]).

    To map cleanly onto the per-coordinate `SampleOutcome` verifier, we treat each
    `(b, u, v)` outer-product term as a distinct gradient contribution coordinate OR
    return aggregated `(D_in * D_out)` weight-gradient outcomes directly. Here we
    return the aggregated `(D_in * D_out)` exact `dW` estimator outcomes!
    """
    b_len = len(x)
    d_in = len(x[0])
    d_out = len(dy[0])
    n_coords = d_in * d_out
    target = linear_layer_exact_dw(x, dy)

    inc_b = [Fraction(0) for _ in range(b_len)]
    for rows, p in subset_probs:
        for b in set(rows):
            inc_b[b] += p

    row_contribs: list[list[Fraction]] = []
    for b in range(b_len):
        c: list[Fraction] = []
        for u in range(d_in):
            for v in range(d_out):
                c.append(x[b][u] * dy[b][v])
        row_contribs.append(c)

    outcomes: list[SampleOutcome] = []
    for rows, p in subset_probs:
        uniq = sorted(set(rows))
        w = [Fraction(0) for _ in range(n_coords)]
        for b in uniq:
            if inc_b[b] == 0:
                continue
            scale = Fraction(1, 1) / inc_b[b]
            for k in range(n_coords):
                w[k] += scale * row_contribs[b][k]
        # Any batch row sample touches all D_in * D_out output gradient entries
        mask = tuple(bool(uniq) for _ in range(n_coords))
        outcomes.append(
            SampleOutcome(
                prob=p,
                active_mask=mask,
                weights=tuple(w),
                sel_cost=sel_cost_per_sample * len(uniq),
                read_cost=read_cost_per_batch_row * len(uniq),
                label=f"rows={uniq}",
            )
        )
    return target, tuple(outcomes)


def build_ht_linear_dx_outcomes(
    dy: Sequence[Sequence[Fraction]],
    w: Sequence[Sequence[Fraction]],
    subset_probs: Sequence[tuple[tuple[int, ...], Fraction]],
    *,
    sel_cost_per_sample: Fraction = Fraction(1),
    read_cost_per_channel: Fraction = Fraction(1),
) -> tuple[tuple[Fraction, ...], tuple[SampleOutcome, ...]]:
    """Build exact Horvitz-Thompson outcomes for linear-layer dX = dY @ W^T.

    Samples subsets `S` of output channels `v ∈ {0..D_out-1}`.
    """
    b_len = len(dy)
    d_out = len(dy[0])
    d_in = len(w)
    n_coords = b_len * d_in
    target = linear_layer_exact_dx(dy, w)

    inc_v = [Fraction(0) for _ in range(d_out)]
    for chs, p in subset_probs:
        for v in set(chs):
            inc_v[v] += p

    ch_contribs: list[list[Fraction]] = []
    for v in range(d_out):
        c: list[Fraction] = []
        for b in range(b_len):
            for u in range(d_in):
                c.append(dy[b][v] * w[u][v])
        ch_contribs.append(c)

    outcomes: list[SampleOutcome] = []
    for chs, p in subset_probs:
        uniq = sorted(set(chs))
        wts = [Fraction(0) for _ in range(n_coords)]
        for v in uniq:
            if inc_v[v] == 0:
                continue
            scale = Fraction(1, 1) / inc_v[v]
            for k in range(n_coords):
                wts[k] += scale * ch_contribs[v][k]
        mask = tuple(bool(uniq) for _ in range(n_coords))
        outcomes.append(
            SampleOutcome(
                prob=p,
                active_mask=mask,
                weights=tuple(wts),
                sel_cost=sel_cost_per_sample * len(uniq),
                read_cost=read_cost_per_channel * len(uniq),
                label=f"channels={uniq}",
            )
        )
    return target, tuple(outcomes)


def build_uniform_wor_scalar_sum_outcomes(
    values: Sequence[Fraction],
    k: int,
    *,
    sel_cost: Fraction = Fraction(0),
    read_cost_per_unit: Fraction = Fraction(10),
) -> tuple[Fraction, tuple[SampleOutcome, ...]]:
    """Naive uniform sampling WITHOUT replacement of `k` items to estimate `sum(values)`.

    Single-coordinate estimator (`num_coords = 1`) for apples-to-apples comparison
    against stratified sampling without replacement.
    """
    n = len(values)
    if k <= 0 or k > n:
        raise EstimatorError(f"Sample size k={k} must satisfy 1 <= k <= n={n}.")
    total = sum(values, Fraction(0))
    subsets = list(itertools.combinations(range(n), k))
    p = Fraction(1, len(subsets))
    scale = Fraction(n, k)  # 1 / pi_i since pi_i = k / n
    outcomes = tuple(
        SampleOutcome(
            prob=p,
            active_mask=(True,),
            weights=(scale * sum((values[i] for i in s), Fraction(0)),),
            sel_cost=sel_cost,
            read_cost=read_cost_per_unit * k,
            label=f"uniform={list(s)}",
        )
        for s in subsets
    )
    return total, outcomes


def build_stratified_wor_scalar_sum_outcomes(
    values: Sequence[Fraction],
    strata: Sequence[Sequence[int]],
    per_stratum_k: Sequence[int],
    *,
    sel_cost: Fraction = Fraction(0),
    read_cost_per_unit: Fraction = Fraction(10),
) -> tuple[Fraction, tuple[SampleOutcome, ...]]:
    """Stratified sampling WITHOUT replacement across disjoint strata to estimate `sum(values)`.

    Draws `k_h` units uniformly without replacement from each stratum `H_h`.
    Inclusion probability inside stratum `h` is `pi_i = k_h / |H_h|`.
    """
    n = len(values)
    seen: list[int] = []
    if len(strata) != len(per_stratum_k):
        raise EstimatorError("strata and per_stratum_k must have equal length.")
    per_stratum_choices: list[list[tuple[int, ...]]] = []
    per_stratum_scales: list[Fraction] = []
    for h, (st, kh) in enumerate(zip(strata, per_stratum_k)):
        if kh <= 0 or kh > len(st):
            raise EstimatorError(f"Stratum {h} has invalid sample size k={kh} for size {len(st)}.")
        seen.extend(st)
        per_stratum_choices.append(list(itertools.combinations(st, kh)))
        per_stratum_scales.append(Fraction(len(st), kh))
    if sorted(seen) != list(range(n)):
        raise EstimatorError("Strata must form a disjoint partition of 0..n-1.")

    total = sum(values, Fraction(0))
    cart = list(itertools.product(*per_stratum_choices))
    p = Fraction(1, len(cart))
    total_k = sum(per_stratum_k)
    outcomes: list[SampleOutcome] = []
    for choice in cart:
        est = Fraction(0)
        flat: list[int] = []
        for s, sc in zip(choice, per_stratum_scales):
            est += sc * sum((values[i] for i in s), Fraction(0))
            flat.extend(s)
        outcomes.append(
            SampleOutcome(
                prob=p,
                active_mask=(True,),
                weights=(est,),
                sel_cost=sel_cost,
                read_cost=read_cost_per_unit * total_k,
                label=f"stratified={sorted(flat)}",
            )
        )
    return total, tuple(outcomes)


def build_control_variate_outcomes(
    target_grad: Sequence[Fraction],
    control: Sequence[Fraction],
    active_subset_probs: Sequence[tuple[tuple[int, ...], Fraction]],
    *,
    sel_cost_per_outcome: Fraction = Fraction(1),
    read_cost_per_active: Fraction = Fraction(10),
) -> tuple[SampleOutcome, ...]:
    """Build exact unbiased control-variate Horvitz-Thompson outcomes over residuals `r = g - c`.

    For outcome `S_j` with probability `p_j` and inclusion probability `π_i = ∑_{j: i ∈ S_j} p_j`:
        w_{j,i} = c_i + (g_i - c_i) / π_i   if i ∈ S_j
                = c_i                        if i ∉ S_j
    """
    n = len(target_grad)
    if len(control) != n:
        raise EstimatorError("target_grad and control must have equal length.")
    inc = [Fraction(0) for _ in range(n)]
    for idxs, p in active_subset_probs:
        for i in set(idxs):
            if i < 0 or i >= n:
                raise EstimatorError(f"Coordinate index {i} out of bounds [0, {n}).")
            inc[i] += p

    outcomes: list[SampleOutcome] = []
    for idxs, p in active_subset_probs:
        active_set = set(idxs)
        mask = tuple(i in active_set for i in range(n))
        wts: list[Fraction] = []
        for i in range(n):
            if mask[i]:
                res = target_grad[i] - control[i]
                wts.append(control[i] + res / inc[i])
            else:
                wts.append(control[i])
        outcomes.append(
            SampleOutcome(
                prob=p,
                active_mask=mask,
                weights=tuple(wts),
                sel_cost=sel_cost_per_outcome,
                read_cost=read_cost_per_active * len(active_set),
                label=f"cv_active={sorted(active_set)}",
            )
        )
    return tuple(outcomes)


# ============================================================================
# Exact Lean 4.14.0 witness serialization
# ============================================================================


def _lean_q(q: Fraction) -> str:
    return f"{{ num := {q.numerator}, den := {q.denominator}, den_pos := by decide }}"


def render_lean_estimator_defs(
    prefix: str,
    spec: EstimatorSpec,
    outcomes: Sequence[SampleOutcome],
    control: Sequence[Fraction] | None = None,
) -> str:
    """Render Lean 4.14.0 definitions targeting `RaceToZero.Families.UnbiasedEstimator`."""
    ctrl = tuple(Fraction(0) for _ in range(spec.num_coords)) if control is None else tuple(control)
    tg = ", ".join(_lean_q(q) for q in spec.target_grad)
    ct = ", ".join(_lean_q(q) for q in ctrl)
    lines = [
        f"def {prefix}Spec : EstimatorSpec :=",
        f"  {{ numCoords := {spec.num_coords}",
        f"    targetGrad := [{tg}]",
        f"    probOverhead := {_lean_q(spec.prob_overhead)}",
        f"    epsSq := {_lean_q(spec.eps_sq)}",
        f"    maxExpectedWork := {_lean_q(spec.max_expected_work)}",
        f"    minReadPerActive := {_lean_q(spec.min_read_per_active)}",
        f"    minSelCost := {_lean_q(spec.min_sel_cost)}",
        f"    minControlPerCoord := {_lean_q(spec.min_control_per_coord)} }}",
        "",
        f"def {prefix}Control : List Q := [{ct}]",
        "",
        f"def {prefix}Outcomes : List SampleOutcome := [",
    ]
    for o in outcomes:
        ms = ", ".join("true" if b else "false" for b in o.active_mask)
        ws = ", ".join(_lean_q(q) for q in o.weights)
        lines.append(
            f"  {{ prob := {_lean_q(o.prob)}, activeMask := [{ms}], "
            f"weights := [{ws}], selCost := {_lean_q(o.sel_cost)}, readCost := {_lean_q(o.read_cost)} }},"
        )
    if outcomes:
        lines[-1] = lines[-1].rstrip(",")
    lines.append("]")
    return "\n".join(lines)
