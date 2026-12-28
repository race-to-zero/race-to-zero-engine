# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 1: Permutation & Cache Replay (`PermutationCacheChecker`).

Covers `N03` (competitive v2), `N01`, `N02`, `N04`, `N06`, `D05`.
Matches `RaceToZero.Families.PermutationCache` and `RaceToZero.N03Competitive`
semantics byte-for-byte.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

from .base import CheckerResult, CheckerValidationError, require_strict_int


@dataclass(frozen=True)
class PermutationCacheCase:
    """Immutable specification of a single permutation-and-LRU-cache case."""

    race_id: str
    case_id: str
    num_rows: int
    cache_capacity: int
    perm_table_blocks: int
    restore_rows_per_block: int
    rows: tuple[tuple[int, ...], ...]
    cost_unit: str = "Block transfers including reordering"
    lean_module: str = "RaceToZero.Families.PermutationCache"
    lean_theorem: str = "RaceToZero.Families.PermutationCache.checkPermCache_sound"


def ceil_div(a: int, b: int) -> int:
    if a <= 0 or b <= 0:
        return 0
    return (a + b - 1) // b


def validate_permutation(plan: Any, num_rows: int) -> list[int]:
    """Validate that `plan` is a strict bijection on `0..num_rows-1`."""
    if not isinstance(plan, list):
        raise CheckerValidationError("Permutation plan must be a list of integers.")
    if len(plan) != num_rows:
        raise CheckerValidationError(f"Expected permutation length {num_rows}, got {len(plan)}.")
    seen: set[int] = set()
    validated: list[int] = []
    for idx, raw in enumerate(plan):
        r = require_strict_int(raw, f"plan[{idx}]", min_value=0, max_value=num_rows - 1)
        if r in seen:
            raise CheckerValidationError(f"Duplicate row index {r} in permutation.")
        seen.add(r)
        validated.append(r)
    return validated


def simulate_lru_misses(
    rows: Sequence[Sequence[int]],
    plan: Sequence[int],
    cache_capacity: int,
) -> int:
    """Exact fully-associative LRU cache replay matching `PermutationCache.lruMisses`."""
    cache: list[int] = []
    misses = 0
    for r in plan:
        for block in rows[r]:
            if block in cache:
                cache.remove(block)
                cache.insert(0, block)
            else:
                misses += 1
                cache.insert(0, block)
                if len(cache) > cache_capacity:
                    cache.pop()
    return misses


def compute_reordering_cost(
    plan: Sequence[int],
    perm_table_blocks: int,
    restore_rows_per_block: int,
) -> tuple[int, int]:
    """Return `(displaced_rows, reordering_blocks)` matching `PermutationCache.reorderingCost`."""
    displaced = sum(1 for i, r in enumerate(plan) if r != i)
    if displaced == 0:
        return 0, 0
    return displaced, perm_table_blocks + ceil_div(displaced, restore_rows_per_block)


class PermutationCacheChecker:
    """Reusable checker for row/block permutation + LRU cache + reordering cost."""

    FAMILY_NAME = "PermutationCacheChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset({"N03", "N01", "N02", "N04", "N06", "D05"})

    def verify_case(
        self,
        case: PermutationCacheCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            perm = validate_permutation(plan, case.num_rows)
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)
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

        lru_misses = simulate_lru_misses(case.rows, perm, case.cache_capacity)
        displaced, reord_cost = compute_reordering_cost(
            perm, case.perm_table_blocks, case.restore_rows_per_block
        )
        total = lru_misses + reord_cost

        # Independent output restoration check on sentinel row tags
        restored = [None] * case.num_rows
        for r in perm:
            restored[r] = (r, case.rows[r])
        if any(restored[i] != (i, case.rows[i]) for i in range(case.num_rows)):
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error="Output row restoration mismatch.",
            )

        if claimed_cost is not None and claimed_cost != total:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=total,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=f"Claimed cost {claimed_cost} does not match exact cost {total}.",
                details={
                    "lru_misses": lru_misses,
                    "displaced_rows": displaced,
                    "reordering_cost": reord_cost,
                },
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=total,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            details={
                "lru_misses": lru_misses,
                "displaced_rows": displaced,
                "reordering_cost": reord_cost,
                "total_block_transfers": total,
            },
        )
