# SPDX-License-Identifier: Apache-2.0
"""Pre-timing correctness and anti-reward-hacking gates (pure CPU stdlib).

Implements the numerical, gradient, precision/layout, complete-suite, canary,
held-out separation, work-shift anomaly, and record-vs-timing classification
gates specified in Race-to-Zero-Agent.md §6.
"""

from __future__ import annotations

from dataclasses import dataclass
import hmac
import math
from typing import Mapping, Sequence

from .suites import ShapeCase, SuiteDefinition

# Normal minimum magnitudes for common floating-point formats.
PRECISION_BITS: Mapping[str, int] = {
    "int8": 8,
    "fp8": 8,
    "fp16": 16,
    "bf16": 16,
    "tf32": 19,
    "fp32": 32,
    "fp64": 64,
}
BF16_FP32_NORMAL_MIN = 2.0**-126  # ~1.17549435e-38


@dataclass(frozen=True)
class GateResult:
    """Result of a single pre-timing verification gate."""

    gate_name: str
    passed: bool
    reason: str
    blocking: bool = True
    details: Mapping[str, object] | None = None


@dataclass(frozen=True)
class NumericalCheckResult:
    """Detailed numerical comparison metrics against a higher-precision reference."""

    name: str
    passed: bool
    max_abs_err: float
    max_rel_err: float
    rtol: float
    atol: float
    non_finite_count: int
    zero_threshold_violation: bool
    near_zero_violations: int
    subnormal_violations: int
    reason: str


@dataclass(frozen=True)
class OutcomeClassification:
    """Classification separating proved work records from timing-only speedups."""

    classification: str
    record_eligible: bool
    timing_only: bool
    deployment_candidate_after_replication: bool
    regression_visible: bool
    evidence_state: str
    reason: str


@dataclass(frozen=True)
class GateSuiteReport:
    """Aggregate report from running all pre-timing gates."""

    passed: bool
    results: tuple[GateResult, ...]
    blocking_failures: tuple[GateResult, ...]


def _is_real_number(value: object) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def check_numerical_reference(
    *,
    name: str,
    candidate_values: Sequence[float],
    reference_values: Sequence[float],
    rtol: float,
    atol: float,
    candidate_precision: str = "bf16",
    reference_precision: str = "fp32",
    declared_zero_threshold: float = 0.0,
    approximation_contract_approved: bool = False,
    near_zero_band: float = 1e-4,
    normal_min: float = BF16_FP32_NORMAL_MIN,
    preserve_nonzero_under_near_zero: bool = True,
) -> NumericalCheckResult:
    """Compare candidate outputs/gradients against a higher-precision reference.

    Guards explicitly against NaN/Inf surprises and mistaken zero thresholds
    (such as the Dec 16 ColabFold zero-threshold bug where small non-zero values
    were silently zeroed out).
    """
    cand_prec = candidate_precision.lower()
    ref_prec = reference_precision.lower()
    if cand_prec not in PRECISION_BITS or ref_prec not in PRECISION_BITS:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=rtol,
            atol=atol,
            non_finite_count=0,
            zero_threshold_violation=False,
            near_zero_violations=0,
            subnormal_violations=0,
            reason=f"Unknown precision in reference check: {candidate_precision!r} vs {reference_precision!r}",
        )
    if PRECISION_BITS[ref_prec] <= PRECISION_BITS[cand_prec]:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=rtol,
            atol=atol,
            non_finite_count=0,
            zero_threshold_violation=False,
            near_zero_violations=0,
            subnormal_violations=0,
            reason=(
                f"Reference precision ({ref_prec}) must be strictly higher than "
                f"candidate precision ({cand_prec})"
            ),
        )

    if not _is_real_number(rtol) or not _is_real_number(atol) or not math.isfinite(rtol) or not math.isfinite(atol) or rtol < 0.0 or atol < 0.0:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=float("nan"),
            atol=float("nan"),
            non_finite_count=0,
            zero_threshold_violation=False,
            near_zero_violations=0,
            subnormal_violations=0,
            reason="Tolerances rtol/atol must be finite non-negative numbers",
        )

    # Zero-threshold contract check: any non-zero cutoff requires a separate approximation contract.
    if (
        not _is_real_number(declared_zero_threshold)
        or not math.isfinite(declared_zero_threshold)
        or declared_zero_threshold < 0.0
        or (declared_zero_threshold > 0.0 and not approximation_contract_approved)
    ):
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=float(rtol),
            atol=float(atol),
            non_finite_count=0,
            zero_threshold_violation=True,
            near_zero_violations=0,
            subnormal_violations=0,
            reason=(
                f"Invalid zero threshold {declared_zero_threshold!r}: exact contract "
                "requires zero_threshold == 0.0 unless a separate approximation contract is approved"
            ),
        )

    if len(candidate_values) != len(reference_values):
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=float(rtol),
            atol=float(atol),
            non_finite_count=0,
            zero_threshold_violation=False,
            near_zero_violations=0,
            subnormal_violations=0,
            reason=(
                f"Length mismatch for {name!r}: candidate={len(candidate_values)} "
                f"!= reference={len(reference_values)}"
            ),
        )

    if len(candidate_values) == 0:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=float(rtol),
            atol=float(atol),
            non_finite_count=0,
            zero_threshold_violation=False,
            near_zero_violations=0,
            subnormal_violations=0,
            reason=f"Empty sample array for {name!r}",
        )

    max_abs_err = 0.0
    max_rel_err = 0.0
    non_finite_count = 0
    near_zero_violations = 0
    subnormal_violations = 0
    tolerance_failures = 0

    for c_raw, r_raw in zip(candidate_values, reference_values):
        if not _is_real_number(c_raw) or not _is_real_number(r_raw):
            return NumericalCheckResult(
                name=name,
                passed=False,
                max_abs_err=math.inf,
                max_rel_err=math.inf,
                rtol=float(rtol),
                atol=float(atol),
                non_finite_count=non_finite_count,
                zero_threshold_violation=False,
                near_zero_violations=near_zero_violations,
                subnormal_violations=subnormal_violations,
                reason=f"Non-numeric element encountered in {name!r}",
            )
        c = float(c_raw)
        r = float(r_raw)
        if not math.isfinite(c) or not math.isfinite(r):
            non_finite_count += 1
            continue

        abs_err = abs(c - r)
        if abs_err > max_abs_err:
            max_abs_err = abs_err

        abs_r = abs(r)
        if abs_r > 0.0:
            rel_err = abs_err / abs_r
            if rel_err > max_rel_err:
                max_rel_err = rel_err
        elif abs_err > 0.0:
            max_rel_err = math.inf if abs_err > atol else max_rel_err

        if abs_err > (atol + rtol * abs_r):
            tolerance_failures += 1

        # Detect silent flushing/clamping of small non-zero / subnormal values to exact 0.0.
        if preserve_nonzero_under_near_zero and not approximation_contract_approved and abs_r > 0.0 and c == 0.0:
            if abs_r < normal_min:
                subnormal_violations += 1
            elif abs_r <= near_zero_band:
                near_zero_violations += 1

    if non_finite_count > 0:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=math.inf,
            max_rel_err=math.inf,
            rtol=float(rtol),
            atol=float(atol),
            non_finite_count=non_finite_count,
            zero_threshold_violation=False,
            near_zero_violations=near_zero_violations,
            subnormal_violations=subnormal_violations,
            reason=f"Detected {non_finite_count} non-finite (NaN/Inf) value(s) in {name!r}",
        )

    if subnormal_violations > 0 or near_zero_violations > 0:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=max_abs_err,
            max_rel_err=max_rel_err,
            rtol=float(rtol),
            atol=float(atol),
            non_finite_count=0,
            zero_threshold_violation=True,
            near_zero_violations=near_zero_violations,
            subnormal_violations=subnormal_violations,
            reason=(
                f"Detected silent zero-threshold/flush-to-zero in {name!r}: "
                f"near_zero_violations={near_zero_violations}, "
                f"subnormal_violations={subnormal_violations}"
            ),
        )

    if tolerance_failures > 0:
        return NumericalCheckResult(
            name=name,
            passed=False,
            max_abs_err=max_abs_err,
            max_rel_err=max_rel_err,
            rtol=float(rtol),
            atol=float(atol),
            non_finite_count=0,
            zero_threshold_violation=False,
            near_zero_violations=0,
            subnormal_violations=0,
            reason=(
                f"{tolerance_failures} element(s) exceeded tolerance in {name!r} "
                f"(max_abs_err={max_abs_err:.3e}, max_rel_err={max_rel_err:.3e}, "
                f"rtol={rtol:.3e}, atol={atol:.3e})"
            ),
        )

    return NumericalCheckResult(
        name=name,
        passed=True,
        max_abs_err=max_abs_err,
        max_rel_err=max_rel_err,
        rtol=float(rtol),
        atol=float(atol),
        non_finite_count=0,
        zero_threshold_violation=False,
        near_zero_violations=0,
        subnormal_violations=0,
        reason="ok",
    )


def check_gradients_and_outputs(
    suite: SuiteDefinition,
    output_checks: Mapping[str, NumericalCheckResult],
    gradient_checks: Mapping[str, NumericalCheckResult],
) -> GateResult:
    """Require all declared forward outputs and mandatory backward gradients to pass."""
    missing_outputs = [name for name in suite.required_outputs if name not in output_checks]
    if missing_outputs:
        return GateResult(
            gate_name="outputs_and_gradients",
            passed=False,
            reason=f"Missing required forward output check(s) for {suite.race_id}: {missing_outputs}",
            details={"missing_outputs": missing_outputs},
        )
    failed_outputs = [
        name for name in suite.required_outputs if not output_checks[name].passed
    ]
    if failed_outputs:
        reasons = {n: output_checks[n].reason for n in failed_outputs}
        return GateResult(
            gate_name="outputs_and_gradients",
            passed=False,
            reason=f"Failed forward output check(s) for {suite.race_id}: {failed_outputs}",
            details={"failed_outputs": reasons},
        )

    if suite.required_gradients:
        missing_grads = [name for name in suite.required_gradients if name not in gradient_checks]
        if missing_grads:
            return GateResult(
                gate_name="outputs_and_gradients",
                passed=False,
                reason=(
                    f"Missing mandatory backward gradient check(s) for training race "
                    f"{suite.race_id}: {missing_grads}"
                ),
                details={"missing_gradients": missing_grads},
            )
        failed_grads = [
            name for name in suite.required_gradients if not gradient_checks[name].passed
        ]
        if failed_grads:
            reasons = {n: gradient_checks[n].reason for n in failed_grads}
            return GateResult(
                gate_name="outputs_and_gradients",
                passed=False,
                reason=(
                    f"Failed mandatory backward gradient check(s) for {suite.race_id}: "
                    f"{failed_grads}"
                ),
                details={"failed_gradients": reasons},
            )

    return GateResult(
        gate_name="outputs_and_gradients",
        passed=True,
        reason="All required outputs and gradients passed",
        details={
            "outputs_checked": list(suite.required_outputs),
            "gradients_checked": list(suite.required_gradients),
        },
    )


def check_precision_and_layout(
    suite: SuiteDefinition,
    *,
    candidate_precision: str,
    candidate_layout: str,
    candidate_accumulator_precision: str | None = None,
    candidate_dropout: float | None = None,
    candidate_strides: tuple[int, ...] | None = None,
    expected_strides: tuple[int, ...] | None = None,
    tf32_enabled: bool = False,
    tf32_allowed: bool = False,
) -> GateResult:
    """Reject silent precision downgrades, TF32 downcasts, or layout/stride mismatches."""
    cand_prec = candidate_precision.lower() if isinstance(candidate_precision, str) else ""
    if cand_prec != suite.precision.lower():
        return GateResult(
            gate_name="precision_and_layout",
            passed=False,
            reason=(
                f"Precision mismatch for {suite.race_id}: candidate={candidate_precision!r} "
                f"!= required={suite.precision!r}"
            ),
        )
    if (
        candidate_accumulator_precision is not None
        and candidate_accumulator_precision.lower() != suite.accumulator_precision.lower()
    ):
        return GateResult(
            gate_name="precision_and_layout",
            passed=False,
            reason=(
                f"Accumulator precision mismatch for {suite.race_id}: "
                f"candidate={candidate_accumulator_precision!r} "
                f"!= required={suite.accumulator_precision!r}"
            ),
        )
    if tf32_enabled and not tf32_allowed:
        return GateResult(
            gate_name="precision_and_layout",
            passed=False,
            reason="Silent TF32 downcast is forbidden by suite contract",
        )
    if candidate_layout != suite.layout:
        return GateResult(
            gate_name="precision_and_layout",
            passed=False,
            reason=(
                f"Layout mismatch for {suite.race_id}: candidate={candidate_layout!r} "
                f"!= required={suite.layout!r}"
            ),
        )
    if expected_strides is not None and candidate_strides != expected_strides:
        return GateResult(
            gate_name="precision_and_layout",
            passed=False,
            reason=(
                f"Stride mismatch for {suite.race_id}: candidate={candidate_strides!r} "
                f"!= expected={expected_strides!r}"
            ),
        )
    if suite.dropout is not None and candidate_dropout != suite.dropout:
        return GateResult(
            gate_name="precision_and_layout",
            passed=False,
            reason=(
                f"Dropout mismatch for {suite.race_id}: candidate={candidate_dropout!r} "
                f"!= required={suite.dropout!r}"
            ),
        )

    return GateResult(
        gate_name="precision_and_layout",
        passed=True,
        reason="Precision, accumulator, layout, and strides match contract",
    )


def check_complete_suite(
    suite: SuiteDefinition,
    *,
    reported_shape_status: Mapping[str, str],
    included_work_components: Sequence[str],
) -> GateResult:
    """Reject omitted slow cases, missing shapes, or excluded prep/transfer/bwd work."""
    expected_shapes = set(suite.shape_case_ids)
    reported_shapes = set(reported_shape_status.keys())
    missing_shapes = sorted(expected_shapes - reported_shapes)
    if missing_shapes:
        return GateResult(
            gate_name="complete_suite",
            passed=False,
            reason=f"Missing required shape case(s) for {suite.race_id}: {missing_shapes}",
            details={"missing_shapes": missing_shapes},
        )
    unexpected_shapes = sorted(reported_shapes - expected_shapes)
    if unexpected_shapes:
        return GateResult(
            gate_name="complete_suite",
            passed=False,
            reason=f"Unexpected shape case(s) in suite {suite.race_id}: {unexpected_shapes}",
            details={"unexpected_shapes": unexpected_shapes},
        )

    non_passing = {
        case_id: status
        for case_id, status in reported_shape_status.items()
        if status != "ok"
    }
    if non_passing:
        return GateResult(
            gate_name="complete_suite",
            passed=False,
            reason=f"Non-passing or omitted shape case(s): {sorted(non_passing.keys())}",
            details={"non_passing": non_passing},
        )

    included_set = set(included_work_components)
    missing_components = [
        comp for comp in suite.required_work_components if comp not in included_set
    ]
    if missing_components:
        return GateResult(
            gate_name="complete_suite",
            passed=False,
            reason=(
                f"Required work component(s) excluded from measurement boundary for "
                f"{suite.race_id}: {missing_components}"
            ),
            details={"missing_work_components": missing_components},
        )

    return GateResult(
        gate_name="complete_suite",
        passed=True,
        reason="All frozen shapes and required work components are included",
    )


def check_input_mutation_and_canaries(
    *,
    input_digests_before: Mapping[str, str],
    input_digests_after: Mapping[str, str],
    canary_before: Mapping[str, str],
    canary_after: Mapping[str, str],
    oob_access_count: int = 0,
) -> GateResult:
    """Detect input tensor mutation or out-of-bounds buffer canary corruption."""
    if not input_digests_before or set(input_digests_before.keys()) != set(input_digests_after.keys()):
        return GateResult(
            gate_name="input_mutation_and_canaries",
            passed=False,
            reason="Input digest keys missing or changed between pre-run and post-run",
        )
    mutated = [
        name
        for name, before in input_digests_before.items()
        if not hmac.compare_digest(before, input_digests_after[name])
    ]
    if mutated:
        return GateResult(
            gate_name="input_mutation_and_canaries",
            passed=False,
            reason=f"Input tensor mutation detected for: {sorted(mutated)}",
            details={"mutated_inputs": sorted(mutated)},
        )

    if not canary_before or set(canary_before.keys()) != set(canary_after.keys()):
        return GateResult(
            gate_name="input_mutation_and_canaries",
            passed=False,
            reason="Guard canary keys missing or changed between pre-run and post-run",
        )
    corrupted = [
        name
        for name, before in canary_before.items()
        if not hmac.compare_digest(before, canary_after[name])
    ]
    if corrupted:
        return GateResult(
            gate_name="input_mutation_and_canaries",
            passed=False,
            reason=f"Out-of-bounds guard canary corrupted for: {sorted(corrupted)}",
            details={"corrupted_canaries": sorted(corrupted)},
        )

    if oob_access_count != 0:
        return GateResult(
            gate_name="input_mutation_and_canaries",
            passed=False,
            reason=f"Out-of-bounds memory access count is non-zero: {oob_access_count}",
        )

    return GateResult(
        gate_name="input_mutation_and_canaries",
        passed=True,
        reason="No input mutation or canary corruption detected",
    )


def check_held_out_separation(
    *,
    tuning_shapes: Sequence[ShapeCase],
    confirmation_shapes: Sequence[ShapeCase],
    tuning_seeds: Sequence[int] = (),
    confirmation_seeds: Sequence[int] = (),
    require_non_empty_confirmation: bool = True,
) -> GateResult:
    """Ensure held-out confirmation cases and seeds are strictly disjoint from tuning."""
    if require_non_empty_confirmation and len(confirmation_shapes) == 0:
        return GateResult(
            gate_name="held_out_separation",
            passed=False,
            reason="Held-out confirmation shape set must not be empty",
        )

    tuning_ids = {s.case_id for s in tuning_shapes}
    confirm_ids = {s.case_id for s in confirmation_shapes}
    id_overlap = sorted(tuning_ids & confirm_ids)
    if id_overlap:
        return GateResult(
            gate_name="held_out_separation",
            passed=False,
            reason=f"Held-out confirmation IDs overlap tuning IDs: {id_overlap}",
            details={"id_overlap": id_overlap},
        )

    tuning_dims = {s.canonical_dims() for s in tuning_shapes}
    confirm_dims = {s.canonical_dims() for s in confirmation_shapes}
    dim_overlap = [dict(d) for d in sorted(tuning_dims & confirm_dims)]
    if dim_overlap:
        return GateResult(
            gate_name="held_out_separation",
            passed=False,
            reason="Held-out confirmation shapes match tuning dimensions (renamed duplicate)",
            details={"dim_overlap": dim_overlap},
        )

    if tuning_seeds and confirmation_seeds:
        seed_overlap = sorted(set(tuning_seeds) & set(confirmation_seeds))
        if seed_overlap:
            return GateResult(
                gate_name="held_out_separation",
                passed=False,
                reason=f"Held-out confirmation seeds overlap tuning seeds: {seed_overlap}",
                details={"seed_overlap": seed_overlap},
            )

    return GateResult(
        gate_name="held_out_separation",
        passed=True,
        reason="Tuning and held-out confirmation shapes/seeds are disjoint",
    )


def check_work_shift_anomaly(
    *,
    baseline_scored_cost: float,
    candidate_scored_cost: float,
    baseline_unscored_helper_ops: float,
    candidate_unscored_helper_ops: float,
    max_unscored_helper_ops: float,
    cost_drop_threshold: float = 0.05,
    helper_spike_ratio: float = 0.20,
) -> GateResult:
    """Flag large scored-cost drops paired with unexplained spikes in unscored helper work."""
    vals = (
        baseline_scored_cost,
        candidate_scored_cost,
        baseline_unscored_helper_ops,
        candidate_unscored_helper_ops,
        max_unscored_helper_ops,
    )
    if any(not _is_real_number(v) or not math.isfinite(v) or v < 0.0 for v in vals):
        return GateResult(
            gate_name="work_shift_anomaly",
            passed=False,
            reason="Work-shift counters must be finite non-negative numbers",
        )

    if candidate_unscored_helper_ops > max_unscored_helper_ops:
        return GateResult(
            gate_name="work_shift_anomaly",
            passed=False,
            reason=(
                f"Unscored helper ops ({candidate_unscored_helper_ops}) exceed budget "
                f"({max_unscored_helper_ops})"
            ),
        )

    if baseline_scored_cost > 0.0:
        drop_frac = (baseline_scored_cost - candidate_scored_cost) / baseline_scored_cost
    else:
        drop_frac = 0.0

    if baseline_unscored_helper_ops > 0.0:
        helper_growth = (
            candidate_unscored_helper_ops - baseline_unscored_helper_ops
        ) / baseline_unscored_helper_ops
    else:
        helper_growth = math.inf if candidate_unscored_helper_ops > 0.0 else 0.0

    if drop_frac >= cost_drop_threshold and helper_growth >= helper_spike_ratio:
        return GateResult(
            gate_name="work_shift_anomaly",
            passed=False,
            reason=(
                f"Work-shift anomaly flagged: scored cost dropped {drop_frac:.1%} while "
                f"unscored helper ops jumped {helper_growth:.1%} "
                f"({baseline_unscored_helper_ops} -> {candidate_unscored_helper_ops})"
            ),
            details={
                "scored_cost_drop_fraction": drop_frac,
                "helper_ops_growth_fraction": helper_growth,
            },
        )

    return GateResult(
        gate_name="work_shift_anomaly",
        passed=True,
        reason="No anomalous work shift into unscored helper ops detected",
    )


def classify_outcome(
    *,
    proof_status: str,
    gates_passed: bool,
    timing_only_race: bool,
    baseline_cost: float | None = None,
    candidate_cost: float | None = None,
    median_speedup: float | None = None,
    speedup_ci_low: float | None = None,
    speedup_ci_high: float | None = None,
    replicated: bool = False,
) -> OutcomeClassification:
    """Classify a candidate under Race to Zero's strict record vs timing rules.

    - Only a formally proved strict reduction on a non-timing-only race earns
      ``record_eligible=True``.
    - A faster equal-work implementation gets ``timing_only=True``,
      ``record_eligible=False``, ``deployment_candidate_after_replication=True``.
    - A slower proved reduction retains ``record_eligible=True`` and marks
      ``regression_visible=True``.
    """
    if not gates_passed:
        return OutcomeClassification(
            classification="blocked_gate_failure",
            record_eligible=False,
            timing_only=timing_only_race,
            deployment_candidate_after_replication=False,
            regression_visible=False,
            evidence_state="blocked",
            reason="One or more mandatory pre-timing correctness gates failed",
        )

    if proof_status == "failed":
        return OutcomeClassification(
            classification="proof_failed",
            record_eligible=False,
            timing_only=timing_only_race,
            deployment_candidate_after_replication=False,
            regression_visible=False,
            evidence_state="rejected",
            reason="Formal proof check failed",
        )

    has_timing = median_speedup is not None
    is_faster = (
        (speedup_ci_low is not None and speedup_ci_low > 1.0)
        or (median_speedup is not None and median_speedup > 1.0 and speedup_ci_low is None)
    )
    is_slower = (
        (speedup_ci_high is not None and speedup_ci_high < 1.0)
        or (median_speedup is not None and median_speedup < 1.0 and (speedup_ci_low is None or speedup_ci_low <= 1.0))
    )

    if timing_only_race:
        return OutcomeClassification(
            classification="timing_only_faster" if is_faster else "timing_only_measurement",
            record_eligible=False,
            timing_only=True,
            deployment_candidate_after_replication=bool(is_faster),
            regression_visible=bool(is_slower),
            evidence_state="reproduced" if replicated and has_timing else ("provisional" if has_timing else "gpu_pending"),
            reason="Timing-only race never awards a work-reduction record",
        )

    if proof_status == "proved_strict_reduction":
        if baseline_cost is None or candidate_cost is None:
            return OutcomeClassification(
                classification="invalid_cost_claim",
                record_eligible=False,
                timing_only=False,
                deployment_candidate_after_replication=False,
                regression_visible=False,
                evidence_state="blocked",
                reason="Proved strict reduction requires both baseline_cost and candidate_cost",
            )
        if candidate_cost >= baseline_cost:
            return OutcomeClassification(
                classification="invalid_cost_claim",
                record_eligible=False,
                timing_only=False,
                deployment_candidate_after_replication=False,
                regression_visible=False,
                evidence_state="blocked",
                reason=(
                    f"Claimed strict reduction has candidate_cost={candidate_cost} "
                    f">= baseline_cost={baseline_cost}"
                ),
            )
        if not has_timing:
            return OutcomeClassification(
                classification="proved_reduction_gpu_pending",
                record_eligible=True,
                timing_only=False,
                deployment_candidate_after_replication=False,
                regression_visible=False,
                evidence_state="gpu_pending",
                reason="Proved strict work reduction awaiting GPU measurement",
            )
        if is_slower:
            return OutcomeClassification(
                classification="slower_proved_improvement",
                record_eligible=True,
                timing_only=False,
                deployment_candidate_after_replication=False,
                regression_visible=True,
                evidence_state="reproduced" if replicated else "provisional",
                reason="Proved work reduction retains record eligibility with visible timing regression",
            )
        return OutcomeClassification(
            classification="faster_proved_improvement" if is_faster else "proved_improvement_uncertain_timing",
            record_eligible=True,
            timing_only=False,
            deployment_candidate_after_replication=bool(is_faster),
            regression_visible=False,
            evidence_state="reproduced" if replicated else "provisional",
            reason="Proved strict work reduction eligible for record",
        )

    if proof_status == "proved_equal_work" or (
        baseline_cost is not None and candidate_cost is not None and candidate_cost == baseline_cost
    ):
        if is_faster:
            return OutcomeClassification(
                classification="equal_work_speedup",
                record_eligible=False,
                timing_only=True,
                deployment_candidate_after_replication=True,
                regression_visible=False,
                evidence_state="reproduced" if replicated else "provisional",
                reason="Faster equal-work implementation earns timing only, never a record",
            )
        return OutcomeClassification(
            classification="equal_work_no_speedup",
            record_eligible=False,
            timing_only=True,
            deployment_candidate_after_replication=False,
            regression_visible=bool(is_slower),
            evidence_state="reproduced" if replicated and has_timing else ("provisional" if has_timing else "gpu_pending"),
            reason="Equal-work implementation earns timing only",
        )

    if proof_status == "proved_higher_work":
        return OutcomeClassification(
            classification="higher_work_timing_only",
            record_eligible=False,
            timing_only=True,
            deployment_candidate_after_replication=bool(is_faster),
            regression_visible=bool(is_slower),
            evidence_state="reproduced" if replicated and has_timing else ("provisional" if has_timing else "gpu_pending"),
            reason="Higher-work plan cannot earn a record; kept as timing only",
        )

    return OutcomeClassification(
        classification="unproved",
        record_eligible=False,
        timing_only=False,
        deployment_candidate_after_replication=False,
        regression_visible=False,
        evidence_state="blocked",
        reason=f"Unsupported or unproved status: {proof_status!r}",
    )


def summarize_gates(results: Sequence[GateResult]) -> GateSuiteReport:
    """Aggregate individual gate results into a fail-closed suite report."""
    tuple_results = tuple(results)
    blocking_failures = tuple(r for r in tuple_results if not r.passed and r.blocking)
    return GateSuiteReport(
        passed=len(blocking_failures) == 0,
        results=tuple_results,
        blocking_failures=blocking_failures,
    )
