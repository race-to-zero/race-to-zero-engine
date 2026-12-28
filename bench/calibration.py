# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Race to Zero contributors
"""Independent reference calibration workloads & anomaly detection (CPU stdlib).

IMPORTANT DISCLAIMER:
Calibration is supplementary consistency evidence ONLY — NEVER cryptographic
proof of honest execution. Detected anomalies route to
``needs_independent_reproduction_and_review`` rather than auto-rejecting
genuine breakthroughs.

All bundled reference profiles in ``SYNTHETIC_CALIBRATION_PROFILES`` are
explicitly marked illustrative/synthetic CPU test fixtures — NEVER fabricated
real hardware measurements.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import statistics
from types import MappingProxyType
from typing import Mapping, Sequence

CALIBRATION_WORKLOADS: tuple[str, ...] = (
    "dense_gemm",
    "gemv",
    "memory_bandwidth",
    "memory_latency",
    "reduction",
    "attention",
    "kernel_launch_overhead",
    "compute_bound_proxy",
    "memory_bound_proxy",
)

CALIBRATION_DISCLAIMER = (
    "Calibration is supplementary consistency evidence ONLY — never cryptographic "
    "proof of honest execution. Anomalies route to independent reproduction and "
    "review rather than auto-rejecting genuine breakthroughs."
)

ANOMALY_FLAGS: frozenset[str] = frozenset(
    {
        "implausible_performance_profile",
        "unexpected_baseline_degradation",
        "cross_workload_inconsistency",
        "abnormal_variance",
        "thermal_throttling",
        "unexpected_clock_or_power_change",
        "measurement_discrepancy",
        "incomplete_benchmark_suite",
        "suspected_workload_substitution",
    }
)


@dataclass(frozen=True)
class HardwareCalibrationProfile:
    """Illustrative expected hardware profile distribution for one device class."""

    device_class: str
    expected_metrics: Mapping[str, tuple[float, float]]  # workload -> (expected_val, rel_tol)
    expected_baseline_ms: Mapping[str, tuple[float, float]]  # workload -> (expected_ms, rel_tol)
    cross_workload_ratios: Mapping[tuple[str, str], tuple[float, float]]  # (num, den) -> (min, max)
    max_cv: float
    expected_clock_mhz: float
    expected_power_watts: float
    max_temp_c: float
    is_synthetic_reference: bool = True
    note: str = "SYNTHETIC ILLUSTRATIVE PROFILE — NOT REAL HARDWARE DATA"


@dataclass(frozen=True)
class CalibrationObservation:
    """One observed calibration workload run from a benchmark operator session."""

    workload_id: str
    observed_value: float
    observed_baseline_ms: float
    samples: tuple[float, ...]
    observed_clock_mhz: float
    observed_power_watts: float
    peak_temp_c: float
    input_digest_sha256: str
    reported_median_override: float | None = None


@dataclass(frozen=True)
class CalibrationSessionResult:
    """Supplementary calibration audit verdict (never auto-rejects breakthroughs)."""

    device_class: str
    passed: bool
    review_disposition: str  # "calibration_passed" | "needs_independent_reproduction_and_review"
    anomaly_flags: tuple[str, ...]
    details: Mapping[str, tuple[str, ...]]
    is_synthetic_profile: bool
    disclaimer: str = CALIBRATION_DISCLAIMER


def _make_synthetic_profile(
    device_class: str,
    *,
    scale: float,
    mem_scale: float,
    clock_mhz: float,
    power_watts: float,
    max_temp_c: float,
) -> HardwareCalibrationProfile:
    # Synthetic illustrative reference numbers strictly for CPU harness testing.
    metrics = {
        "dense_gemm": (100.0 * scale, 0.20),
        "gemv": (10.0 * mem_scale, 0.20),
        "memory_bandwidth": (1000.0 * mem_scale, 0.20),
        "memory_latency": (100.0 / mem_scale, 0.25),
        "reduction": (800.0 * mem_scale, 0.20),
        "attention": (80.0 * scale, 0.20),
        "kernel_launch_overhead": (5.0, 0.30),
        "compute_bound_proxy": (100.0 * scale, 0.20),
        "memory_bound_proxy": (1000.0 * mem_scale, 0.20),
    }
    baselines = {w: (10.0 / max(0.1, scale if w in ("dense_gemm", "attention", "compute_bound_proxy") else mem_scale), 0.15) for w in CALIBRATION_WORKLOADS}
    ratios = {
        ("dense_gemm", "attention"): (0.9, 1.6),
        ("compute_bound_proxy", "dense_gemm"): (0.75, 1.35),
        ("memory_bound_proxy", "memory_bandwidth"): (0.75, 1.35),
    }
    return HardwareCalibrationProfile(
        device_class=device_class,
        expected_metrics=MappingProxyType(metrics),
        expected_baseline_ms=MappingProxyType(baselines),
        cross_workload_ratios=MappingProxyType(ratios),
        max_cv=0.08,
        expected_clock_mhz=clock_mhz,
        expected_power_watts=power_watts,
        max_temp_c=max_temp_c,
        is_synthetic_reference=True,
    )


SYNTHETIC_CALIBRATION_PROFILES: Mapping[str, HardwareCalibrationProfile] = MappingProxyType(
    {
        "H100-SXM5-80GB": _make_synthetic_profile(
            "H100-SXM5-80GB", scale=4.0, mem_scale=3.0, clock_mhz=1830.0, power_watts=700.0, max_temp_c=85.0
        ),
        "A100-SXM4-80GB": _make_synthetic_profile(
            "A100-SXM4-80GB", scale=2.0, mem_scale=2.0, clock_mhz=1410.0, power_watts=400.0, max_temp_c=85.0
        ),
        "RTX-3090-24GB": _make_synthetic_profile(
            "RTX-3090-24GB", scale=1.0, mem_scale=1.0, clock_mhz=1695.0, power_watts=350.0, max_temp_c=85.0
        ),
    }
)


def generate_confirmation_calibration_cases(
    spec_sha256: str,
    seed: int,
    *,
    salt: str = "confirmation-cal-v1",
) -> dict[str, dict[str, object]]:
    """Deterministically generate fresh confirmation calibration inputs for all 9 workloads."""
    cases: dict[str, dict[str, object]] = {}
    for workload in CALIBRATION_WORKLOADS:
        digest = hashlib.sha256(f"{salt}:{spec_sha256}:{seed}:{workload}".encode("utf-8")).hexdigest()
        sub_seed = int(digest[:12], 16)
        cases[workload] = {
            "workload_id": workload,
            "fresh_seed": sub_seed,
            "input_digest_sha256": digest,
            "withheld_during_tuning": True,
        }
    return cases


def _is_finite_pos(value: object) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(value)
        and value > 0.0
    )


def evaluate_calibration_session(
    observations: Sequence[CalibrationObservation],
    profile: HardwareCalibrationProfile,
    *,
    expected_input_digests: Mapping[str, str] | None = None,
    clock_tol: float = 0.10,
    power_tol: float = 0.15,
    baseline_degradation_tol: float = 0.12,
    implausible_multiplier: float = 1.45,
) -> CalibrationSessionResult:
    """Evaluate 9-workload calibration observations and surface all anomaly flags."""
    flags: set[str] = set()
    details: dict[str, list[str]] = {}

    def _add(flag: str, msg: str) -> None:
        flags.add(flag)
        details.setdefault(flag, []).append(msg)

    by_id: dict[str, CalibrationObservation] = {}
    for obs in observations:
        if obs.workload_id in by_id:
            _add("incomplete_benchmark_suite", f"Duplicate workload observation: {obs.workload_id}")
        by_id[obs.workload_id] = obs

    missing = sorted(set(CALIBRATION_WORKLOADS) - set(by_id.keys()))
    unknown = sorted(set(by_id.keys()) - set(CALIBRATION_WORKLOADS))
    if missing:
        _add("incomplete_benchmark_suite", f"Missing calibration workload(s): {missing}")
    if unknown:
        _add("incomplete_benchmark_suite", f"Unexpected calibration workload(s): {unknown}")

    for workload, obs in by_id.items():
        if workload not in profile.expected_metrics:
            continue

        if not _is_finite_pos(obs.observed_value) or not _is_finite_pos(obs.observed_baseline_ms):
            _add("implausible_performance_profile", f"{workload}: non-positive or non-finite metric")
            continue

        # Raw sample consistency / variance checks.
        if not obs.samples or any(not _is_finite_pos(s) for s in obs.samples):
            _add("measurement_discrepancy", f"{workload}: empty or invalid raw sample list")
        else:
            recomputed_med = float(statistics.median(obs.samples))
            if abs(obs.observed_value - recomputed_med) / max(recomputed_med, 1e-12) > 1e-3:
                _add(
                    "measurement_discrepancy",
                    f"{workload}: observed_value={obs.observed_value:.4f} != sample_median={recomputed_med:.4f}",
                )
            if obs.reported_median_override is not None:
                if (
                    not _is_finite_pos(obs.reported_median_override)
                    or abs(obs.reported_median_override - recomputed_med) / max(recomputed_med, 1e-12) > 1e-3
                ):
                    _add(
                        "measurement_discrepancy",
                        f"{workload}: reported_median_override diverges from raw samples",
                    )
            if len(obs.samples) >= 2:
                mean_val = float(statistics.fmean(obs.samples))
                cv = float(statistics.pstdev(obs.samples)) / max(mean_val, 1e-12)
                if cv > profile.max_cv:
                    _add(
                        "abnormal_variance",
                        f"{workload}: CV={cv:.4f} exceeds max_cv={profile.max_cv:.4f}",
                    )

        # Implausible performance profile (above physical profile envelope or collapsed near zero).
        exp_val, rel_tol = profile.expected_metrics[workload]
        upper = exp_val * max(1.0 + rel_tol, implausible_multiplier)
        lower = exp_val * max(0.05, 1.0 - max(rel_tol, 0.35))
        if obs.observed_value > upper:
            _add(
                "implausible_performance_profile",
                f"{workload}: observed={obs.observed_value:.3f} > upper_bound={upper:.3f}",
            )
        elif obs.observed_value < lower:
            _add(
                "suspected_workload_substitution",
                f"{workload}: observed={obs.observed_value:.3f} << expected={exp_val:.3f}",
            )

        # Unexpected baseline degradation (e.g., artificially slowed baseline inflating speedup).
        exp_base_ms, base_tol = profile.expected_baseline_ms[workload]
        allowed_base_ms = exp_base_ms * (1.0 + max(base_tol, baseline_degradation_tol))
        if obs.observed_baseline_ms > allowed_base_ms:
            _add(
                "unexpected_baseline_degradation",
                f"{workload}: baseline_ms={obs.observed_baseline_ms:.3f} > allowed={allowed_base_ms:.3f}",
            )

        # Expected input digest verification (workload substitution guard).
        if expected_input_digests is not None and workload in expected_input_digests:
            if obs.input_digest_sha256 != expected_input_digests[workload]:
                _add(
                    "suspected_workload_substitution",
                    f"{workload}: input_digest_sha256 mismatch against fresh confirmation case",
                )

        # Thermal throttling check.
        if not math.isfinite(obs.peak_temp_c) or obs.peak_temp_c > profile.max_temp_c:
            _add(
                "thermal_throttling",
                f"{workload}: peak_temp_c={obs.peak_temp_c:.1f} > max_temp_c={profile.max_temp_c:.1f}",
            )

        # Clock / power deviation check.
        if not _is_finite_pos(obs.observed_clock_mhz) or (
            abs(obs.observed_clock_mhz - profile.expected_clock_mhz) / profile.expected_clock_mhz > clock_tol
        ):
            _add(
                "unexpected_clock_or_power_change",
                f"{workload}: clock_mhz={obs.observed_clock_mhz:.1f} vs expected={profile.expected_clock_mhz:.1f}",
            )
        if not _is_finite_pos(obs.observed_power_watts) or (
            abs(obs.observed_power_watts - profile.expected_power_watts) / profile.expected_power_watts > power_tol
        ):
            _add(
                "unexpected_clock_or_power_change",
                f"{workload}: power_w={obs.observed_power_watts:.1f} vs expected={profile.expected_power_watts:.1f}",
            )

    # Cross-workload ratio consistency checks.
    for (num_w, den_w), (min_r, max_r) in profile.cross_workload_ratios.items():
        if num_w in by_id and den_w in by_id:
            num = by_id[num_w].observed_value
            den = by_id[den_w].observed_value
            if _is_finite_pos(num) and _is_finite_pos(den):
                ratio = num / den
                if ratio < min_r or ratio > max_r:
                    _add(
                        "cross_workload_inconsistency",
                        f"{num_w}/{den_w} ratio={ratio:.3f} outside [{min_r:.3f}, {max_r:.3f}]",
                    )

    passed = len(flags) == 0
    return CalibrationSessionResult(
        device_class=profile.device_class,
        passed=passed,
        review_disposition=(
            "calibration_passed" if passed else "needs_independent_reproduction_and_review"
        ),
        anomaly_flags=tuple(sorted(flags)),
        details=MappingProxyType({k: tuple(v) for k, v in sorted(details.items())}),
        is_synthetic_profile=profile.is_synthetic_reference,
    )


def make_nominal_synthetic_observations(
    profile: HardwareCalibrationProfile,
    *,
    expected_input_digests: Mapping[str, str] | None = None,
) -> list[CalibrationObservation]:
    """Build synthetic nominal observations for CPU testing (NOT real GPU data)."""
    obs_list: list[CalibrationObservation] = []
    for workload in CALIBRATION_WORKLOADS:
        val = profile.expected_metrics[workload][0]
        base_ms = profile.expected_baseline_ms[workload][0]
        digest = (
            expected_input_digests[workload]
            if (expected_input_digests is not None and workload in expected_input_digests)
            else hashlib.sha256(f"synthetic:{profile.device_class}:{workload}".encode("utf-8")).hexdigest()
        )
        obs_list.append(
            CalibrationObservation(
                workload_id=workload,
                observed_value=val,
                observed_baseline_ms=base_ms,
                samples=(val * 0.99, val, val * 1.01),
                observed_clock_mhz=profile.expected_clock_mhz,
                observed_power_watts=profile.expected_power_watts,
                peak_temp_c=min(profile.max_temp_c - 10.0, 68.0),
                input_digest_sha256=digest,
            )
        )
    return obs_list
