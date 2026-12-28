# SPDX-License-Identifier: Apache-2.0
"""Paired GPU benchmarking statistical engine (pure CPU stdlib).

Implements Race-to-Zero-Agent.md §6:
- 10 warm-up runs and 30 randomized alternating paired blocks per shape
- Separate reporting for cold compilation vs warm latency
- Separate reporting for CUDA event device latency vs host end-to-end latency
- Mandatory L2 weight rotation for M01 streaming GEMV
- Mandatory forward + backward timing for A01 and M02 training races
- Per-shape median paired baseline/candidate ratios with IQR dispersion
- Geometric mean across the complete frozen suite
- Deterministic paired 95% bootstrap confidence intervals (seeded RNG)
- Operator evidence tiers: gpu_pending (0), provisional (1), reproduced (>=2
  distinct independent operators on matching hardware/driver/precision/version)
- Never pools different devices, drivers, precisions, cache policies, timers,
  software stacks, or task versions.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Mapping, Sequence

from .suites import SuiteDefinition

WARMUP_RUNS = 10
PAIRED_BLOCKS = 30
DEFAULT_BOOTSTRAP_RESAMPLES = 2000
DEFAULT_BOOTSTRAP_SEED = 20261228
CONFIDENCE_LEVEL = 0.95
VALID_TIMER_KINDS: frozenset[str] = frozenset({"cuda_event_device", "host_end_to_end"})
VALID_BLOCK_ORDERS: frozenset[tuple[str, str]] = frozenset(
    {("baseline", "candidate"), ("candidate", "baseline")}
)


class ProtocolError(ValueError):
    """Raised whenever benchmarking metadata, pairing, or replication checks fail."""


@dataclass(frozen=True)
class DeviceMetadata:
    """Hardware, driver, clock, software, and protocol metadata for a benchmark run."""

    card_name: str
    driver_version: str
    graphics_clock_mhz: float
    memory_clock_mhz: float
    clock_locked: bool
    software_versions: tuple[tuple[str, str], ...]
    cache_policy: str
    precision: str
    l2_weight_rotation: bool
    include_fwd_and_bwd: bool
    warmup_runs: int
    paired_blocks: int
    timer_kind: str
    actual_backend: str
    cold_compile_baseline_ms: float | None = None
    cold_compile_candidate_ms: float | None = None
    peak_memory_bytes: int | None = None
    flash_attention_logged_separately: bool = True

    def canonical_software_versions(self) -> tuple[tuple[str, str], ...]:
        return tuple(sorted((k, v) for k, v in self.software_versions))

    def matching_signature(self) -> tuple[object, ...]:
        """Return fields that must match exactly across replicated operator runs."""
        return (
            self.card_name,
            self.driver_version,
            self.precision.lower(),
            self.cache_policy,
            self.timer_kind,
            self.canonical_software_versions(),
        )


@dataclass(frozen=True)
class PairedBlock:
    """One paired baseline/candidate timing block for a single shape case."""

    block_index: int
    order: tuple[str, str]
    baseline_ms: float
    candidate_ms: float
    timer_kind: str = "cuda_event_device"
    baseline_host_ms: float | None = None
    candidate_host_ms: float | None = None

    @property
    def speedup_ratio(self) -> float:
        return self.baseline_ms / self.candidate_ms


@dataclass(frozen=True)
class ShapeTimingSummary:
    """Per-shape paired speedup statistics (cold compilation excluded)."""

    case_id: str
    timer_kind: str
    block_count: int
    median_baseline_ms: float
    median_candidate_ms: float
    median_speedup: float
    q1_speedup: float
    q3_speedup: float
    iqr_speedup: float
    min_speedup: float
    max_speedup: float
    ci_low: float
    ci_high: float
    baseline_first_blocks: int
    candidate_first_blocks: int
    raw_ratios: tuple[float, ...]
    host_median_speedup: float | None = None
    host_ci_low: float | None = None
    host_ci_high: float | None = None


@dataclass(frozen=True)
class OperatorBenchmarkRun:
    """Complete frozen-suite paired benchmark result from one operator."""

    operator_id: str
    owner_id: str
    race_id: str
    spec_version: int
    suite_id: str
    canonical_plan_sha256: str
    artifact_sha256: str
    metadata: DeviceMetadata
    gates_passed: bool
    shape_summaries: tuple[ShapeTimingSummary, ...]
    suite_geomean_speedup: float
    suite_ci_low: float
    suite_ci_high: float
    bootstrap_seed: int
    bootstrap_resamples: int
    cold_compile_baseline_ms: float | None
    cold_compile_candidate_ms: float | None
    host_suite_geomean_speedup: float | None = None
    notes: str = ""

    def compatibility_key(self) -> tuple[object, ...]:
        """Strict grouping key ensuring runs are never pooled across incompatible setups."""
        return (
            self.race_id,
            self.spec_version,
            self.suite_id,
            self.canonical_plan_sha256,
            self.artifact_sha256,
            self.metadata.matching_signature(),
        )


@dataclass(frozen=True)
class EvidenceTierResult:
    """Replication tier verdict across independent operator runs."""

    tier: str  # "gpu_pending" | "provisional" | "reproduced"
    outcome_label: str
    distinct_passing_operators: int
    passing_owner_ids: tuple[str, ...]
    excluded_runs: tuple[str, ...]
    duplicate_owner_runs: tuple[str, ...]
    speedup_claimed: bool
    regression_confirmed: bool
    conflict_detected: bool
    record_awarded: bool  # Always False: GPU timing never awards a record.
    operator_intervals: tuple[tuple[str, str, float, float, float], ...]
    reason: str


def _is_finite_positive(value: object) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(value)
        and value > 0.0
    )


def _is_finite_nonneg(value: object) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(value)
        and value >= 0.0
    )


def _percentile(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        raise ProtocolError("Cannot compute percentile of empty sequence")
    if n == 1:
        return float(sorted_vals[0])
    pos = q * (n - 1)
    lo = math.floor(pos)
    hi = math.ceil(pos)
    if lo == hi:
        return float(sorted_vals[lo])
    w = pos - lo
    return float(sorted_vals[lo] * (1.0 - w) + sorted_vals[hi] * w)


def _median(values: Sequence[float]) -> float:
    return _percentile(sorted(values), 0.5)


def _geometric_mean(values: Sequence[float]) -> float:
    if not values:
        raise ProtocolError("Cannot compute geometric mean of empty sequence")
    for v in values:
        if not _is_finite_positive(v):
            raise ProtocolError(f"Geometric mean requires finite positive values, got {v!r}")
    return math.exp(sum(math.log(v) for v in values) / len(values))


def generate_paired_block_schedule(
    case_id: str,
    seed: int,
    blocks: int = PAIRED_BLOCKS,
) -> tuple[tuple[int, tuple[str, str]], ...]:
    """Generate a deterministic, balanced, randomized alternating paired run order."""
    if not isinstance(case_id, str) or not case_id:
        raise ProtocolError("case_id must be a non-empty string")
    if isinstance(blocks, bool) or not isinstance(blocks, int) or blocks < PAIRED_BLOCKS:
        raise ProtocolError(f"blocks must be an integer >= {PAIRED_BLOCKS}")
    if blocks % 2 != 0:
        raise ProtocolError("blocks must be even to balance baseline-first and candidate-first runs")
    half = blocks // 2
    orders: list[tuple[str, str]] = [("baseline", "candidate")] * half + [
        ("candidate", "baseline")
    ] * half
    rng = random.Random(f"{seed}:{case_id}:{blocks}")
    rng.shuffle(orders)
    return tuple((idx, order) for idx, order in enumerate(orders))


def validate_run_metadata(meta: DeviceMetadata, suite: SuiteDefinition) -> None:
    """Validate hardware, software, cache, precision, and protocol requirements."""
    if not meta.card_name.strip():
        raise ProtocolError("card_name must be non-empty")
    if not meta.driver_version.strip():
        raise ProtocolError("driver_version must be non-empty")
    if not _is_finite_positive(meta.graphics_clock_mhz):
        raise ProtocolError("graphics_clock_mhz must be finite and > 0")
    if not _is_finite_positive(meta.memory_clock_mhz):
        raise ProtocolError("memory_clock_mhz must be finite and > 0")
    if not meta.cache_policy.strip():
        raise ProtocolError("cache_policy must be non-empty")
    if not meta.actual_backend.strip():
        raise ProtocolError("actual_backend must be non-empty")
    if meta.timer_kind not in VALID_TIMER_KINDS:
        raise ProtocolError(
            f"timer_kind {meta.timer_kind!r} must be one of {sorted(VALID_TIMER_KINDS)}"
        )
    if meta.precision.lower() != suite.precision.lower():
        raise ProtocolError(
            f"Metadata precision {meta.precision!r} != suite precision {suite.precision!r}"
        )
    if isinstance(meta.warmup_runs, bool) or meta.warmup_runs < WARMUP_RUNS:
        raise ProtocolError(
            f"Protocol requires warmup_runs >= {WARMUP_RUNS}, got {meta.warmup_runs!r}"
        )
    if isinstance(meta.paired_blocks, bool) or meta.paired_blocks < PAIRED_BLOCKS:
        raise ProtocolError(
            f"Protocol requires paired_blocks >= {PAIRED_BLOCKS}, got {meta.paired_blocks!r}"
        )
    if suite.l2_weight_rotation_required and not meta.l2_weight_rotation:
        raise ProtocolError(
            f"Suite {suite.race_id} requires l2_weight_rotation=True for streaming GEMV"
        )
    if suite.include_fwd_and_bwd and not meta.include_fwd_and_bwd:
        raise ProtocolError(
            f"Suite {suite.race_id} requires include_fwd_and_bwd=True (forward + backward)"
        )
    if meta.cold_compile_baseline_ms is not None and not _is_finite_nonneg(
        meta.cold_compile_baseline_ms
    ):
        raise ProtocolError("cold_compile_baseline_ms must be finite and >= 0")
    if meta.cold_compile_candidate_ms is not None and not _is_finite_nonneg(
        meta.cold_compile_candidate_ms
    ):
        raise ProtocolError("cold_compile_candidate_ms must be finite and >= 0")
    if meta.peak_memory_bytes is not None and (
        isinstance(meta.peak_memory_bytes, bool)
        or not isinstance(meta.peak_memory_bytes, int)
        or meta.peak_memory_bytes <= 0
    ):
        raise ProtocolError("peak_memory_bytes must be a positive integer")
    if not meta.software_versions:
        raise ProtocolError("software_versions must record pinned software stack versions")
    seen_pkgs: set[str] = set()
    for pkg, ver in meta.software_versions:
        if not pkg.strip() or not ver.strip():
            raise ProtocolError("software_versions entries must have non-empty name and version")
        if pkg in seen_pkgs:
            raise ProtocolError(f"Duplicate software_versions key: {pkg!r}")
        seen_pkgs.add(pkg)


def _validate_blocks(
    case_id: str,
    blocks: Sequence[PairedBlock],
    expected_timer_kind: str,
) -> None:
    if len(blocks) < PAIRED_BLOCKS:
        raise ProtocolError(
            f"Shape {case_id!r} has {len(blocks)} paired blocks; protocol requires >= {PAIRED_BLOCKS}"
        )
    seen_indices: set[int] = set()
    base_first = 0
    cand_first = 0
    host_present_count = 0
    for block in blocks:
        if isinstance(block.block_index, bool) or not isinstance(block.block_index, int) or block.block_index < 0:
            raise ProtocolError(f"Invalid block_index in {case_id!r}: {block.block_index!r}")
        if block.block_index in seen_indices:
            raise ProtocolError(f"Duplicate block_index {block.block_index} in {case_id!r}")
        seen_indices.add(block.block_index)
        if block.order not in VALID_BLOCK_ORDERS:
            raise ProtocolError(f"Invalid block order in {case_id!r}: {block.order!r}")
        if block.order[0] == "baseline":
            base_first += 1
        else:
            cand_first += 1
        if block.timer_kind != expected_timer_kind:
            raise ProtocolError(
                f"Mixed timer kinds rejected in {case_id!r}: "
                f"{block.timer_kind!r} != {expected_timer_kind!r}"
            )
        if not _is_finite_positive(block.baseline_ms) or not _is_finite_positive(block.candidate_ms):
            raise ProtocolError(
                f"Paired latencies must be finite and > 0 in {case_id!r} block {block.block_index}"
            )
        has_bh = block.baseline_host_ms is not None
        has_ch = block.candidate_host_ms is not None
        if has_bh != has_ch:
            raise ProtocolError(
                f"Host end-to-end timing must supply both baseline_host_ms and candidate_host_ms "
                f"in {case_id!r} block {block.block_index}"
            )
        if has_bh and has_ch:
            if not _is_finite_positive(block.baseline_host_ms) or not _is_finite_positive(
                block.candidate_host_ms
            ):
                raise ProtocolError(
                    f"Host end-to-end latencies must be finite and > 0 in {case_id!r}"
                )
            host_present_count += 1

    if base_first == 0 or cand_first == 0:
        raise ProtocolError(
            f"Shape {case_id!r} must alternate baseline-first and candidate-first paired blocks"
        )
    if host_present_count not in (0, len(blocks)):
        raise ProtocolError(
            f"Shape {case_id!r} has partial host end-to-end timings ({host_present_count}/{len(blocks)})"
        )


def _bootstrap_median_ci(
    ratios: Sequence[float],
    *,
    seed: int,
    resamples: int,
    confidence_level: float = CONFIDENCE_LEVEL,
) -> tuple[float, float]:
    n = len(ratios)
    rng = random.Random(seed)
    boot_medians: list[float] = []
    for _ in range(resamples):
        sample = [ratios[rng.randrange(n)] for _ in range(n)]
        boot_medians.append(_median(sample))
    boot_medians.sort()
    alpha = (1.0 - confidence_level) / 2.0
    return _percentile(boot_medians, alpha), _percentile(boot_medians, 1.0 - alpha)


def _bootstrap_suite_geomean_ci(
    shape_ratios: Mapping[str, Sequence[float]],
    *,
    seed: int,
    resamples: int,
    confidence_level: float = CONFIDENCE_LEVEL,
) -> tuple[float, float]:
    rng = random.Random(seed)
    ordered_keys = sorted(shape_ratios.keys())
    boot_geomeans: list[float] = []
    for _ in range(resamples):
        per_shape_meds: list[float] = []
        for key in ordered_keys:
            ratios = shape_ratios[key]
            n = len(ratios)
            sample = [ratios[rng.randrange(n)] for _ in range(n)]
            per_shape_meds.append(_median(sample))
        boot_geomeans.append(_geometric_mean(per_shape_meds))
    boot_geomeans.sort()
    alpha = (1.0 - confidence_level) / 2.0
    return _percentile(boot_geomeans, alpha), _percentile(boot_geomeans, 1.0 - alpha)


def evaluate_shape_pairing(
    case_id: str,
    blocks: Sequence[PairedBlock],
    *,
    expected_timer_kind: str = "cuda_event_device",
    bootstrap_seed: int = DEFAULT_BOOTSTRAP_SEED,
    bootstrap_resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
) -> ShapeTimingSummary:
    """Compute paired median speedup, IQR dispersion, and 95% bootstrap CI for one shape."""
    if expected_timer_kind not in VALID_TIMER_KINDS:
        raise ProtocolError(f"Unsupported timer_kind: {expected_timer_kind!r}")
    if isinstance(bootstrap_resamples, bool) or bootstrap_resamples < 200:
        raise ProtocolError("bootstrap_resamples must be an integer >= 200")
    _validate_blocks(case_id, blocks, expected_timer_kind)

    ratios = [b.speedup_ratio for b in blocks]
    sorted_ratios = sorted(ratios)
    q1 = _percentile(sorted_ratios, 0.25)
    med = _percentile(sorted_ratios, 0.50)
    q3 = _percentile(sorted_ratios, 0.75)
    ci_low, ci_high = _bootstrap_median_ci(
        ratios,
        seed=bootstrap_seed,
        resamples=bootstrap_resamples,
    )

    host_med: float | None = None
    host_ci_low: float | None = None
    host_ci_high: float | None = None
    if blocks[0].baseline_host_ms is not None and blocks[0].candidate_host_ms is not None:
        host_ratios = [
            float(b.baseline_host_ms) / float(b.candidate_host_ms)  # type: ignore[arg-type]
            for b in blocks
        ]
        host_med = _median(host_ratios)
        host_ci_low, host_ci_high = _bootstrap_median_ci(
            host_ratios,
            seed=bootstrap_seed + 1,
            resamples=bootstrap_resamples,
        )

    return ShapeTimingSummary(
        case_id=case_id,
        timer_kind=expected_timer_kind,
        block_count=len(blocks),
        median_baseline_ms=_median([b.baseline_ms for b in blocks]),
        median_candidate_ms=_median([b.candidate_ms for b in blocks]),
        median_speedup=med,
        q1_speedup=q1,
        q3_speedup=q3,
        iqr_speedup=q3 - q1,
        min_speedup=sorted_ratios[0],
        max_speedup=sorted_ratios[-1],
        ci_low=ci_low,
        ci_high=ci_high,
        baseline_first_blocks=sum(1 for b in blocks if b.order[0] == "baseline"),
        candidate_first_blocks=sum(1 for b in blocks if b.order[0] == "candidate"),
        raw_ratios=tuple(ratios),
        host_median_speedup=host_med,
        host_ci_low=host_ci_low,
        host_ci_high=host_ci_high,
    )


def evaluate_operator_run(
    *,
    operator_id: str,
    owner_id: str,
    suite: SuiteDefinition,
    canonical_plan_sha256: str,
    artifact_sha256: str,
    metadata: DeviceMetadata,
    gates_passed: bool,
    blocks_by_shape: Mapping[str, Sequence[PairedBlock]],
    bootstrap_seed: int = DEFAULT_BOOTSTRAP_SEED,
    bootstrap_resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    notes: str = "",
) -> OperatorBenchmarkRun:
    """Evaluate a complete frozen-suite paired benchmark run for one operator."""
    if not operator_id.strip():
        raise ProtocolError("operator_id must be non-empty")
    if not owner_id.strip():
        raise ProtocolError("owner_id must be non-empty")
    validate_run_metadata(metadata, suite)

    expected_ids = set(suite.shape_case_ids)
    provided_ids = set(blocks_by_shape.keys())
    if provided_ids != expected_ids:
        missing = sorted(expected_ids - provided_ids)
        extra = sorted(provided_ids - expected_ids)
        raise ProtocolError(
            f"Incomplete or mismatched shapes for {suite.race_id}: "
            f"missing={missing}, extra={extra}"
        )

    summaries: list[ShapeTimingSummary] = []
    ratios_by_shape: dict[str, tuple[float, ...]] = {}
    host_meds: list[float] = []
    has_all_host = True

    for idx, case_id in enumerate(suite.shape_case_ids):
        summary = evaluate_shape_pairing(
            case_id,
            blocks_by_shape[case_id],
            expected_timer_kind=metadata.timer_kind,
            bootstrap_seed=bootstrap_seed + idx * 17,
            bootstrap_resamples=bootstrap_resamples,
        )
        summaries.append(summary)
        ratios_by_shape[case_id] = summary.raw_ratios
        if summary.host_median_speedup is None:
            has_all_host = False
        else:
            host_meds.append(summary.host_median_speedup)

    geomean = _geometric_mean([s.median_speedup for s in summaries])
    suite_ci_low, suite_ci_high = _bootstrap_suite_geomean_ci(
        ratios_by_shape,
        seed=bootstrap_seed + 997,
        resamples=bootstrap_resamples,
    )
    host_geomean = _geometric_mean(host_meds) if (has_all_host and host_meds) else None

    return OperatorBenchmarkRun(
        operator_id=operator_id,
        owner_id=owner_id,
        race_id=suite.race_id,
        spec_version=suite.spec_version,
        suite_id=suite.suite_id,
        canonical_plan_sha256=canonical_plan_sha256,
        artifact_sha256=artifact_sha256,
        metadata=metadata,
        gates_passed=gates_passed,
        shape_summaries=tuple(summaries),
        suite_geomean_speedup=geomean,
        suite_ci_low=suite_ci_low,
        suite_ci_high=suite_ci_high,
        bootstrap_seed=bootstrap_seed,
        bootstrap_resamples=bootstrap_resamples,
        cold_compile_baseline_ms=metadata.cold_compile_baseline_ms,
        cold_compile_candidate_ms=metadata.cold_compile_candidate_ms,
        host_suite_geomean_speedup=host_geomean,
        notes=notes,
    )


def evaluate_evidence_tier(runs: Sequence[OperatorBenchmarkRun]) -> EvidenceTierResult:
    """Assign gpu_pending / provisional / reproduced across matching independent operators.

    Strictly rejects pooling runs across mismatched hardware, driver, precision,
    cache policy, timer kind, software stack, plan/artifact digest, or race version.
    Deduplicates by authenticated owner_id AND operator_id so one owner running
    two operator slots can never self-replicate.
    """
    if not runs:
        return EvidenceTierResult(
            tier="gpu_pending",
            outcome_label="gpu_pending",
            distinct_passing_operators=0,
            passing_owner_ids=(),
            excluded_runs=(),
            duplicate_owner_runs=(),
            speedup_claimed=False,
            regression_confirmed=False,
            conflict_detected=False,
            record_awarded=False,
            operator_intervals=(),
            reason="No operator benchmark runs supplied yet",
        )

    ref_key = runs[0].compatibility_key()
    for run in runs[1:]:
        if run.compatibility_key() != ref_key:
            raise ProtocolError(
                "Refusing to pool benchmark runs across mismatched hardware, driver, "
                "precision, cache policy, timer kind, software versions, artifact, or task version"
            )

    seen_owners: set[str] = set()
    seen_operators: set[str] = set()
    passing: list[OperatorBenchmarkRun] = []
    excluded: list[str] = []
    duplicates: list[str] = []

    for run in runs:
        if not run.gates_passed:
            excluded.append(run.operator_id)
            continue
        owner_norm = run.owner_id.strip().lower()
        op_norm = run.operator_id.strip().lower()
        if owner_norm in seen_owners or op_norm in seen_operators:
            duplicates.append(run.operator_id)
            continue
        seen_owners.add(owner_norm)
        seen_operators.add(op_norm)
        passing.append(run)

    intervals = tuple(
        (r.operator_id, r.owner_id, r.suite_geomean_speedup, r.suite_ci_low, r.suite_ci_high)
        for r in passing
    )
    count = len(passing)
    owners = tuple(r.owner_id for r in passing)

    if count == 0:
        return EvidenceTierResult(
            tier="gpu_pending",
            outcome_label="gpu_pending",
            distinct_passing_operators=0,
            passing_owner_ids=(),
            excluded_runs=tuple(excluded),
            duplicate_owner_runs=tuple(duplicates),
            speedup_claimed=False,
            regression_confirmed=False,
            conflict_detected=False,
            record_awarded=False,
            operator_intervals=(),
            reason="Zero passing independent operators",
        )

    if count == 1:
        only = passing[0]
        if only.suite_ci_low > 1.0:
            label = "provisional_faster"
        elif only.suite_ci_high < 1.0:
            label = "provisional_regression"
        else:
            label = "provisional_uncertain"
        return EvidenceTierResult(
            tier="provisional",
            outcome_label=label,
            distinct_passing_operators=1,
            passing_owner_ids=owners,
            excluded_runs=tuple(excluded),
            duplicate_owner_runs=tuple(duplicates),
            speedup_claimed=False,
            regression_confirmed=False,
            conflict_detected=False,
            record_awarded=False,
            operator_intervals=intervals,
            reason=(
                "Single passing operator provides provisional evidence only; "
                "a second independent operator on matching hardware is required"
            ),
        )

    # count >= 2 independent passing operators
    all_gain = all(r.suite_ci_low > 1.0 for r in passing)
    all_regress = all(r.suite_ci_high < 1.0 for r in passing)
    any_gain = any(r.suite_ci_low > 1.0 for r in passing)
    any_regress = any(r.suite_ci_high < 1.0 for r in passing)

    if all_gain:
        return EvidenceTierResult(
            tier="reproduced",
            outcome_label="reproduced_gain",
            distinct_passing_operators=count,
            passing_owner_ids=owners,
            excluded_runs=tuple(excluded),
            duplicate_owner_runs=tuple(duplicates),
            speedup_claimed=True,
            regression_confirmed=False,
            conflict_detected=False,
            record_awarded=False,
            operator_intervals=intervals,
            reason="All independent operators show paired 95% CI strictly above 1.0x",
        )
    if all_regress:
        return EvidenceTierResult(
            tier="reproduced",
            outcome_label="reproduced_regression",
            distinct_passing_operators=count,
            passing_owner_ids=owners,
            excluded_runs=tuple(excluded),
            duplicate_owner_runs=tuple(duplicates),
            speedup_claimed=False,
            regression_confirmed=True,
            conflict_detected=False,
            record_awarded=False,
            operator_intervals=intervals,
            reason="All independent operators show paired 95% CI strictly below 1.0x",
        )
    if any_gain or any_regress:
        return EvidenceTierResult(
            tier="reproduced",
            outcome_label="conflicting_results",
            distinct_passing_operators=count,
            passing_owner_ids=owners,
            excluded_runs=tuple(excluded),
            duplicate_owner_runs=tuple(duplicates),
            speedup_claimed=False,
            regression_confirmed=False,
            conflict_detected=True,
            record_awarded=False,
            operator_intervals=intervals,
            reason=(
                "Independent operators disagree or at least one 95% CI does not stay "
                "strictly above 1.0x; speedup claim withheld"
            ),
        )
    return EvidenceTierResult(
        tier="reproduced",
        outcome_label="reproduced_uncertain",
        distinct_passing_operators=count,
        passing_owner_ids=owners,
        excluded_runs=tuple(excluded),
        duplicate_owner_runs=tuple(duplicates),
        speedup_claimed=False,
        regression_confirmed=False,
        conflict_detected=False,
        record_awarded=False,
        operator_intervals=intervals,
        reason="Paired 95% confidence intervals span 1.0x; no speedup claimed",
    )
