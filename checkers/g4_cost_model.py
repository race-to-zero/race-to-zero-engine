# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Generation IV shared multi-dimensional cost accounting & anti-reward-hacking validator.

Every Generation IV competitive plan must declare charges across all canonical
cost dimensions (keeping orthogonal units separate — never silently folding
memory traffic, arithmetic, preprocessing, or numerical error into one opaque
score).

Rejects:
- negative costs in any dimension,
- missing required charge dimensions,
- NaN / Inf / boolean / non-numeric values,
- uncharged preprocessing / reconstruction / metadata / representation size,
- declared-vs-derived mismatches,
- physically impossible bounds (e.g. ``expected_work > worst_case_work``).

Pure Python standard library only.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

CANONICAL_COST_DIMENSIONS: tuple[str, ...] = (
    "scalar_arithmetic",
    "restricted_matrix_products",
    "additions_subtractions",
    "bitwise_ops",
    "lookup_ops",
    "conversion_overhead",
    "memory_traffic",
    "peak_memory",
    "metadata_storage",
    "synchronisation",
    "communication_volume",
    "critical_path",
    "expected_work",
    "worst_case_work",
    "numerical_error",
    "variance",
    "preprocessing",
    "representation_size",
)

FLOAT_COST_DIMENSIONS: frozenset[str] = frozenset({
    "expected_work",
    "numerical_error",
    "variance",
})

INTEGER_COST_DIMENSIONS: frozenset[str] = frozenset(
    d for d in CANONICAL_COST_DIMENSIONS if d not in FLOAT_COST_DIMENSIONS
)


@dataclass(frozen=True)
class CostValidationResult:
    """Structured result of multi-dimensional cost validation."""

    ok: bool
    errors: tuple[str, ...] = ()
    cost_vector: dict[str, int | float] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "errors": list(self.errors),
            "cost_vector": dict(self.cost_vector),
        }


def zero_cost_vector() -> dict[str, int | float]:
    """Return a canonical cost vector initialized to zero in every dimension."""
    return {
        dim: (0.0 if dim in FLOAT_COST_DIMENSIONS else 0)
        for dim in CANONICAL_COST_DIMENSIONS
    }


def make_cost_vector(**overrides: int | float) -> dict[str, int | float]:
    """Build a complete canonical cost vector from explicit dimension overrides."""
    unknown = sorted(set(overrides) - set(CANONICAL_COST_DIMENSIONS))
    if unknown:
        raise ValueError(f"Unknown cost dimensions: {unknown}")
    vec = zero_cost_vector()
    for key, val in overrides.items():
        if key in FLOAT_COST_DIMENSIONS:
            vec[key] = _require_finite_nonneg_number(key, val)
        else:
            vec[key] = _require_nonneg_int(key, val)
    return vec


def _is_real_number(value: Any) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def _require_finite_nonneg_number(name: str, value: Any) -> float:
    if not _is_real_number(value):
        raise ValueError(f"{name}: expected finite non-negative number, got {type(value).__name__}")
    fval = float(value)
    if not math.isfinite(fval):
        raise ValueError(f"{name}: non-finite value {value!r} rejected")
    if fval < 0.0:
        raise ValueError(f"{name}: negative cost {value!r} rejected")
    return fval


def _require_nonneg_int(name: str, value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name}: expected non-negative int, got {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{name}: negative cost {value} rejected")
    return value


def validate_cost_vector(
    declared: Mapping[str, Any],
    *,
    derived: Mapping[str, int | float] | None = None,
    required_dimensions: Sequence[str] = CANONICAL_COST_DIMENSIONS,
    preprocessing_floors: Mapping[str, int | float] | None = None,
    strict_keys: bool = True,
    float_abs_tol: float = 1e-9,
    float_rel_tol: float = 1e-9,
) -> CostValidationResult:
    """Validate a declared Generation IV cost vector against anti-reward-hacking invariants.

    Checks performed:
    1. ``declared`` is a mapping with no unknown keys (when ``strict_keys=True``).
    2. Every dimension in ``required_dimensions`` is present.
    3. Every value is finite, non-boolean, numeric, and non-negative (integer
       for discrete dimensions, finite float/int for float dimensions).
    4. Physical consistency: ``expected_work <= worst_case_work`` (when both present).
    5. ``preprocessing_floors``: rejects uncharged preprocessing, reconstruction,
       metadata, or representation size below the checker-computed floor.
    6. Exact match (discrete) or tolerance match (float) against ``derived`` if given.
    """
    errors: list[str] = []
    if not isinstance(declared, Mapping):
        return CostValidationResult(ok=False, errors=("declared cost must be a mapping",))

    declared_keys = set(declared.keys())
    required_set = set(required_dimensions)
    canonical_set = set(CANONICAL_COST_DIMENSIONS)

    missing = sorted(required_set - declared_keys)
    if missing:
        errors.append(f"missing required cost dimensions: {missing}")

    if strict_keys:
        allowed_keys = canonical_set | required_set
        unknown = sorted(declared_keys - allowed_keys)
        if unknown:
            errors.append(f"unknown cost dimensions: {unknown}")

    normalized: dict[str, int | float] = {}
    for key, val in declared.items():
        if key not in canonical_set and key not in required_set:
            continue
        if not _is_real_number(val):
            errors.append(f"{key}: invalid type {type(val).__name__} (must be finite number, not bool)")
            continue
        fval = float(val)
        if not math.isfinite(fval):
            errors.append(f"{key}: non-finite cost {val!r} rejected")
            continue
        if fval < 0.0:
            errors.append(f"{key}: negative cost {val!r} rejected")
            continue
        if key in INTEGER_COST_DIMENSIONS:
            if not isinstance(val, int) or isinstance(val, bool):
                errors.append(f"{key}: expected non-negative integer, got {val!r}")
                continue
            normalized[key] = val
        else:
            normalized[key] = fval

    # Anti-reward-hacking bound: expected work cannot exceed worst-case work.
    if "expected_work" in normalized and "worst_case_work" in normalized:
        exp_w = float(normalized["expected_work"])
        worst_w = float(normalized["worst_case_work"])
        if exp_w > worst_w + float_abs_tol:
            errors.append(
                f"expected_work ({exp_w}) exceeds worst_case_work ({worst_w})"
            )

    # Anti-reward-hacking floor checks (uncharged preprocessing / reconstruction / metadata).
    if preprocessing_floors is not None:
        for dim, floor_val in preprocessing_floors.items():
            try:
                f_floor = _require_finite_nonneg_number(f"floor[{dim}]", floor_val)
            except ValueError as exc:
                errors.append(str(exc))
                continue
            if dim not in normalized:
                errors.append(f"{dim}: required by preprocessing floor ({f_floor}) but missing or invalid")
                continue
            actual = float(normalized[dim])
            if actual + float_abs_tol < f_floor:
                errors.append(
                    f"uncharged {dim}: declared {normalized[dim]} < required floor {floor_val}"
                )

    # Declared-vs-derived reconciliation.
    if derived is not None:
        for dim, dval in derived.items():
            if not _is_real_number(dval):
                errors.append(f"derived[{dim}]: invalid non-numeric value {dval!r}")
                continue
            df = float(dval)
            if not math.isfinite(df) or df < 0.0:
                errors.append(f"derived[{dim}]: non-finite or negative value {dval!r}")
                continue
            if dim not in normalized:
                if dim in required_set:
                    # Already reported in missing/invalid; don't duplicate noise.
                    continue
                errors.append(f"{dim}: present in derived ({dval}) but missing from declared")
                continue
            aval = normalized[dim]
            if dim in INTEGER_COST_DIMENSIONS:
                if not isinstance(dval, int) or isinstance(dval, bool):
                    errors.append(f"derived[{dim}]: expected integer, got {dval!r}")
                elif aval != dval:
                    errors.append(f"{dim}: declared {aval} != derived {dval}")
            else:
                if not math.isclose(float(aval), df, rel_tol=float_rel_tol, abs_tol=float_abs_tol):
                    errors.append(f"{dim}: declared {aval} != derived {dval}")

    return CostValidationResult(
        ok=(len(errors) == 0),
        errors=tuple(errors),
        cost_vector=normalized,
    )


def strictly_dominates(
    candidate: Mapping[str, int | float],
    baseline: Mapping[str, int | float],
    *,
    dimensions: Sequence[str] = CANONICAL_COST_DIMENSIONS,
    tol: float = 1e-12,
) -> bool:
    """Return True iff ``candidate <= baseline`` on every dimension and ``<`` on at least one."""
    strictly_better = False
    for dim in dimensions:
        if dim not in candidate or dim not in baseline:
            raise KeyError(f"Dimension {dim!r} missing from candidate or baseline")
        c_val = float(candidate[dim])
        b_val = float(baseline[dim])
        if c_val > b_val + tol:
            return False
        if c_val + tol < b_val:
            strictly_better = True
    return strictly_better


def diff_cost_vectors(
    candidate: Mapping[str, int | float],
    baseline: Mapping[str, int | float],
    *,
    dimensions: Sequence[str] = CANONICAL_COST_DIMENSIONS,
) -> dict[str, int | float]:
    """Return per-dimension deltas ``candidate[d] - baseline[d]`` (negative = saving)."""
    deltas: dict[str, int | float] = {}
    for dim in dimensions:
        c_val = candidate[dim]
        b_val = baseline[dim]
        if dim in INTEGER_COST_DIMENSIONS:
            deltas[dim] = int(c_val) - int(b_val)
        else:
            deltas[dim] = float(c_val) - float(b_val)
    return deltas
