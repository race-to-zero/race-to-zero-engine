# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 5: Exact Tiling & Schedule Plans (`ExactTilingScheduleChecker`).

Covers `A01`, `A02`, `M02`, `M04`, `K03`, `R01`.
Matches `RaceToZero.Families.ExactTilingSchedule`.

STRICT HONESTY CONTRACT:
Every result emitted by `ExactTilingScheduleChecker` explicitly sets
`scope="tile_plan_only"`, `proves_fp_kernel_correctness=False`, and enumerates
the unproved floating-point / gradient / hardware lowering obligations.
A tile-plan proof is NEVER advertised as full floating-point kernel correctness.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable

from .base import CheckerResult, CheckerValidationError, require_strict_int

TILE_PLAN_UNPROVED_OBLIGATIONS: tuple[str, ...] = (
    "BF16/FP16/FP32 floating-point rounding and error bounds remain unproved.",
    "Transcendental arithmetic (softmax/exp/log-sum-exp) and numerical stability remain unproved.",
    "Full tensor-level numerical equivalence of forward and backward gradients remains unproved.",
    "Compiler/CUDA/PTX lowering and wall-clock GPU latency remain outside this discrete tile-plan proof.",
)


@dataclass(frozen=True)
class GroupedPackingCase:
    """Grouped expert / GQA head-group tile-packing schedule (`M04`, `A02`)."""

    race_id: str
    case_id: str
    allowed_tile_heights: tuple[int, ...]
    expected_group_counts: tuple[int, ...]  # e.g. tokens per expert or query heads per KV group
    cost_per_padded_row: int  # e.g. 2 * D * D for padded MACs, or intermediate bytes per row
    cost_unit: str
    extra_unproved_obligations: tuple[str, ...] = ()
    lean_module: str = "RaceToZero.Families.ExactTilingSchedule"
    lean_theorem: str = "RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound"


@dataclass(frozen=True)
class MaskTileCase:
    """2D exact mask coverage tile-plan schedule (`A01`, `M02`, `R01`, `K03`)."""

    race_id: str
    case_id: str
    rows: int
    cols: int
    max_tiles: int
    mask_fn: Callable[[int, int], bool]
    cost_unit: str
    cost_multiplier: int = 1
    lean_module: str = "RaceToZero.Families.ExactTilingSchedule"
    lean_theorem: str = "RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound"


class ExactTilingScheduleChecker:
    """Reusable discrete tile-plan & work-slot checker (explicitly `tile_plan_only`)."""

    FAMILY_NAME = "ExactTilingScheduleChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset({"A01", "A02", "M02", "M04", "K03", "R01"})

    def verify_grouped_packing(
        self,
        case: GroupedPackingCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        unproved = TILE_PLAN_UNPROVED_OBLIGATIONS + case.extra_unproved_obligations
        try:
            if not isinstance(plan, dict) or not isinstance(plan.get("groups"), list):
                raise CheckerValidationError("Grouped packing plan must provide a 'groups' list.")
            groups = plan["groups"]
            if len(groups) != len(case.expected_group_counts):
                raise CheckerValidationError(
                    f"Group count {len(groups)} != expected {len(case.expected_group_counts)}."
                )
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            allowed = set(case.allowed_tile_heights)
            total_padded_rows = 0
            for gid, (entry, req_rows) in enumerate(zip(groups, case.expected_group_counts)):
                if not isinstance(entry, dict):
                    raise CheckerValidationError(f"groups[{gid}] must be an object.")
                egid = require_strict_int(entry.get("group_id"), f"groups[{gid}].group_id")
                if egid != gid:
                    raise CheckerValidationError(f"groups[{gid}].group_id={egid} must preserve order {gid}.")
                actual = require_strict_int(entry.get("actual_rows"), f"groups[{gid}].actual_rows", min_value=0)
                if actual != req_rows:
                    raise CheckerValidationError(
                        f"groups[{gid}].actual_rows={actual} != frozen count {req_rows}."
                    )
                th = require_strict_int(entry.get("tile_height"), f"groups[{gid}].tile_height", min_value=1)
                if th not in allowed:
                    raise CheckerValidationError(
                        f"groups[{gid}].tile_height={th} not in allowed {sorted(allowed)}."
                    )
                tc = require_strict_int(entry.get("tile_count"), f"groups[{gid}].tile_count", min_value=0, max_value=100_000)
                padded = th * tc
                if padded < req_rows:
                    raise CheckerValidationError(
                        f"groups[{gid}] padded rows {padded} < required rows {req_rows}."
                    )
                total_padded_rows += padded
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
                scope="tile_plan_only",
                proves_fp_kernel_correctness=False,
                unproved_obligations=unproved,
                error=str(exc),
            )

        total_cost = total_padded_rows * case.cost_per_padded_row
        if claimed_cost is not None and claimed_cost != total_cost:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=total_cost,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                scope="tile_plan_only",
                proves_fp_kernel_correctness=False,
                unproved_obligations=unproved,
                error=f"Claimed cost {claimed_cost} != exact padded cost {total_cost}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=total_cost,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            scope="tile_plan_only",
            proves_fp_kernel_correctness=False,
            unproved_obligations=unproved,
            details={"total_padded_rows": total_padded_rows, "cost_per_padded_row": case.cost_per_padded_row},
        )

    def verify_mask_cover(
        self,
        case: MaskTileCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict) or not isinstance(plan.get("tiles"), list):
                raise CheckerValidationError("Tile-cover plan must provide a 'tiles' list.")
            tiles = plan["tiles"]
            if len(tiles) > case.max_tiles:
                raise CheckerValidationError(f"Tile count {len(tiles)} exceeds max_tiles {case.max_tiles}.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            parsed: list[tuple[int, int, int, int]] = []
            slots = 0
            for idx, t in enumerate(tiles):
                if not isinstance(t, dict):
                    raise CheckerValidationError(f"tiles[{idx}] must be an object.")
                rs = require_strict_int(t.get("row_start"), f"tiles[{idx}].row_start", min_value=0, max_value=case.rows - 1)
                re_ = require_strict_int(t.get("row_end"), f"tiles[{idx}].row_end", min_value=rs + 1, max_value=case.rows)
                cs = require_strict_int(t.get("col_start"), f"tiles[{idx}].col_start", min_value=0, max_value=case.cols - 1)
                ce = require_strict_int(t.get("col_end"), f"tiles[{idx}].col_end", min_value=cs + 1, max_value=case.cols)
                parsed.append((rs, re_, cs, ce))
                slots += (re_ - rs) * (ce - cs)

            counts = [[0] * case.cols for _ in range(case.rows)]
            for rs, re_, cs, ce in parsed:
                for r in range(rs, re_):
                    for c in range(cs, ce):
                        counts[r][c] += 1

            for r in range(case.rows):
                for c in range(case.cols):
                    if case.mask_fn(r, c) and counts[r][c] != 1:
                        raise CheckerValidationError(
                            f"Required mask slot ({r}, {c}) covered {counts[r][c]} times (must be 1)."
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
                scope="tile_plan_only",
                proves_fp_kernel_correctness=False,
                unproved_obligations=TILE_PLAN_UNPROVED_OBLIGATIONS,
                error=str(exc),
            )

        total_cost = slots * case.cost_multiplier
        if claimed_cost is not None and claimed_cost != total_cost:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=total_cost,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                scope="tile_plan_only",
                proves_fp_kernel_correctness=False,
                unproved_obligations=TILE_PLAN_UNPROVED_OBLIGATIONS,
                error=f"Claimed cost {claimed_cost} != exact tile cost {total_cost}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=total_cost,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            scope="tile_plan_only",
            proves_fp_kernel_correctness=False,
            unproved_obligations=TILE_PLAN_UNPROVED_OBLIGATIONS,
            details={"tile_count": len(parsed), "work_slots": slots, "total_cost": total_cost},
        )
