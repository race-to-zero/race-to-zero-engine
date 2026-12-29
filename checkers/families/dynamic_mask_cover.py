# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 12: Dynamic Attention-Mask Tile Compiler (`DynamicMaskCoverChecker`).

Pilot #1 (`XLR8-AT04`, internal research backlog pilot — NOT in `open_races.json`).
Matches `RaceToZero.Families.DynamicMaskCover` in pure core Lean 4.14.0.

The specification carries ONLY compact metadata (never a pre-expanded dense mask):
packed-document IDs for queries and keys, causal flag, local window radius, and global
key token indices. The checker recomputes the exact dense predicate from metadata:

    maskPred(q, k) := 0 <= q < num_q and 0 <= k < num_k
                      and doc_ids_q[q] == doc_ids_k[k]
                      and (not causal or k <= q)
                      and (|q - k| <= window_radius or k in global_k)

And verifies:
  1. Zero leakage: every cell in every `full` tile and every residual cell in every
     `partial` tile satisfies `maskPred(q, k) == True`.
  2. Complete & disjoint exact coverage: every tile lies in-bounds with an allowed
     `(h, w)` shape, rectangles are pairwise disjoint, and every active `(q, k)` is
     covered with exact multiplicity 1 (zero dropped boundary/global tokens, zero
     double-counting).
  3. Honest cost accounting:
     `total_cost = sum(h * w) + (build_cost_per_tile + meta_read_cost) * num_tiles
                   + partial_pred_overhead * num_partial_tiles <= max_cost`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

from .base import CheckerResult, CheckerValidationError, require_strict_int
from .exact_tiling_schedule import TILE_PLAN_UNPROVED_OBLIGATIONS

MAX_DYN_MASK_DIM = 64
MAX_DYN_MASK_TILES = 512


@dataclass(frozen=True)
class DynamicMaskCoverCase:
    """Compact metadata specification for a dynamic attention-mask tile-compiler case."""

    race_id: str
    case_id: str
    num_q: int
    num_k: int
    doc_ids_q: tuple[int, ...]
    doc_ids_k: tuple[int, ...]
    causal: bool
    window_radius: int
    global_k: tuple[int, ...]
    allowed_tiles: tuple[tuple[int, int], ...]
    build_cost_per_tile: int
    meta_read_cost: int
    partial_pred_overhead: int
    max_tiles: int
    max_cost: int
    cost_unit: str = "compiled_mask_cost_units"
    lean_module: str = "RaceToZero.Families.DynamicMaskCover"
    lean_theorem: str = "RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound"


@dataclass(frozen=True)
class MaskTileSpec:
    """One rectangular tile `[r0, r0+h) x [c0, c0+w)` (`full` or `partial` with residual cells)."""

    r0: int
    c0: int
    h: int
    w: int
    is_partial: bool
    residual: tuple[tuple[int, int], ...] = ()


def mask_pred(case: DynamicMaskCoverCase, q: int, k: int) -> bool:
    """Exact dense attention-mask predicate computed from compact metadata only."""
    if not (0 <= q < case.num_q and 0 <= k < case.num_k):
        return False
    if case.doc_ids_q[q] != case.doc_ids_k[k]:
        return False
    if case.causal and k > q:
        return False
    if abs(q - k) <= case.window_radius:
        return True
    return k in case.global_k


def active_cells(case: DynamicMaskCoverCase) -> set[tuple[int, int]]:
    """Return the exact set of active `(q, k)` cells determined by compact metadata."""
    gset = set(case.global_k)
    out: set[tuple[int, int]] = set()
    for q in range(case.num_q):
        dq = case.doc_ids_q[q]
        for k in range(case.num_k):
            if case.doc_ids_k[k] != dq:
                continue
            if case.causal and k > q:
                continue
            if abs(q - k) <= case.window_radius or k in gset:
                out.add((q, k))
    return out


def compute_tile_cost(case: DynamicMaskCoverCase, tiles: Sequence[MaskTileSpec]) -> int:
    """Exact Lean-mirrored cost model including tile area, build/meta, and partial overhead."""
    area = sum(t.h * t.w for t in tiles)
    num_tiles = len(tiles)
    num_partial = sum(1 for t in tiles if t.is_partial)
    return (
        area
        + (case.build_cost_per_tile + case.meta_read_cost) * num_tiles
        + case.partial_pred_overhead * num_partial
    )


def rects_disjoint(a: MaskTileSpec, b: MaskTileSpec) -> bool:
    """Return True iff two tile rectangles are strictly disjoint."""
    return (
        a.r0 + a.h <= b.r0
        or b.r0 + b.h <= a.r0
        or a.c0 + a.w <= b.c0
        or b.c0 + b.w <= a.c0
    )


def check_dynamic_mask_cover(
    case: DynamicMaskCoverCase,
    tiles: Sequence[MaskTileSpec],
    *,
    claimed_cost: int | None = None,
) -> tuple[bool, int | None, str | None, dict[str, Any]]:
    """Validate a dynamic mask tile cover against compact metadata (exact Lean mirror)."""
    if case.num_q < 1 or case.num_k < 1:
        return False, None, "Specification num_q and num_k must be >= 1.", {}
    if len(case.doc_ids_q) != case.num_q or len(case.doc_ids_k) != case.num_k:
        return False, None, "Specification doc_ids_q/doc_ids_k length mismatch.", {}
    if len(tiles) > case.max_tiles:
        return (
            False,
            None,
            f"Tile count {len(tiles)} exceeds max_tiles={case.max_tiles}.",
            {},
        )

    allowed = set(case.allowed_tiles)
    covered: set[tuple[int, int]] = set()
    total_size = 0
    num_full = 0
    num_partial = 0

    for idx, t in enumerate(tiles):
        if t.h < 1 or t.w < 1:
            return False, None, f"Tile[{idx}] has non-positive shape ({t.h}, {t.w}).", {}
        if (t.h, t.w) not in allowed:
            return (
                False,
                None,
                f"Tile[{idx}] shape ({t.h}, {t.w}) not in allowed_tiles {list(case.allowed_tiles)}.",
                {},
            )
        if t.r0 < 0 or t.c0 < 0 or t.r0 + t.h > case.num_q or t.c0 + t.w > case.num_k:
            return (
                False,
                None,
                f"Tile[{idx}] rect [{t.r0},{t.r0 + t.h})x[{t.c0},{t.c0 + t.w}) out of grid {case.num_q}x{case.num_k}.",
                {},
            )
        if not t.is_partial:
            if t.residual:
                return False, None, f"Full tile[{idx}] must not declare residual cells.", {}
            num_full += 1
            for q in range(t.r0, t.r0 + t.h):
                for k in range(t.c0, t.c0 + t.w):
                    if not mask_pred(case, q, k):
                        reason = (
                            "cross-document boundary leak"
                            if case.doc_ids_q[q] != case.doc_ids_k[k]
                            else "inactive mask cell leak"
                        )
                        return (
                            False,
                            None,
                            f"Full tile[{idx}] leaks inactive cell ({q}, {k}) ({reason}).",
                            {},
                        )
                    covered.add((q, k))
            total_size += t.h * t.w
        else:
            num_partial += 1
            prev_key = -1
            for ci, (q, k) in enumerate(t.residual):
                if not (t.r0 <= q < t.r0 + t.h and t.c0 <= k < t.c0 + t.w):
                    return (
                        False,
                        None,
                        f"Partial tile[{idx}] residual[{ci}]=({q}, {k}) outside tile rectangle.",
                        {},
                    )
                key = q * case.num_k + k
                if key <= prev_key:
                    return (
                        False,
                        None,
                        f"Partial tile[{idx}] residual cells must be strictly increasing row-major (duplicate or out-of-order at ({q}, {k})).",
                        {},
                    )
                prev_key = key
                if not mask_pred(case, q, k):
                    return (
                        False,
                        None,
                        f"Partial tile[{idx}] residual cell ({q}, {k}) does not satisfy maskPred.",
                        {},
                    )
                covered.add((q, k))
            total_size += len(t.residual)

    # Pairwise rectangle disjointness (matches Lean `pairwiseDisjoint`)
    for i in range(len(tiles)):
        ti = tiles[i]
        for j in range(i + 1, len(tiles)):
            tj = tiles[j]
            if not rects_disjoint(ti, tj):
                return (
                    False,
                    None,
                    f"Tiles [{i}] and [{j}] overlap (double-counting / non-disjoint rectangles).",
                    {},
                )

    expected_active = active_cells(case)
    if total_size != len(expected_active) or covered != expected_active:
        missing = sorted(expected_active - covered)
        sample = missing[:4]
        return (
            False,
            None,
            f"Incomplete mask coverage: covered {len(covered)}/{len(expected_active)} active cells (missing e.g. {sample}).",
            {},
        )

    cost = compute_tile_cost(case, tiles)
    if cost > case.max_cost:
        return (
            False,
            None,
            f"Compiled tile cost {cost} exceeds max_cost={case.max_cost}.",
            {},
        )
    if claimed_cost is not None and claimed_cost != cost:
        return (
            False,
            None,
            f"Claimed cost {claimed_cost} != independently derived tile cost {cost} "
            f"(area + build/meta + partial overhead).",
            {},
        )

    return (
        True,
        cost,
        None,
        {
            "num_tiles": len(tiles),
            "num_full_tiles": num_full,
            "num_partial_tiles": num_partial,
            "active_cells": len(expected_active),
            "tile_area_sum": sum(t.h * t.w for t in tiles),
            "build_meta_overhead": (case.build_cost_per_tile + case.meta_read_cost) * len(tiles),
            "partial_pred_overhead_total": case.partial_pred_overhead * num_partial,
            "total_cost": cost,
        },
    )


def _parse_tiles_from_plan(case: DynamicMaskCoverCase, plan: Any) -> tuple[list[MaskTileSpec], int | None]:
    if not isinstance(plan, dict):
        raise CheckerValidationError("dyn_mask_cover plan must be an object.")
    if "num_q" in plan:
        nq = require_strict_int(plan["num_q"], "plan.num_q", min_value=1, max_value=MAX_DYN_MASK_DIM)
        if nq != case.num_q:
            raise CheckerValidationError(f"plan.num_q={nq} != case.num_q={case.num_q}.")
    if "num_k" in plan:
        nk = require_strict_int(plan["num_k"], "plan.num_k", min_value=1, max_value=MAX_DYN_MASK_DIM)
        if nk != case.num_k:
            raise CheckerValidationError(f"plan.num_k={nk} != case.num_k={case.num_k}.")
    plan_claimed: int | None = None
    if "claimed_cost" in plan and plan["claimed_cost"] is not None:
        plan_claimed = require_strict_int(plan["claimed_cost"], "plan.claimed_cost", min_value=0)

    raw_tiles = plan.get("tiles")
    if not isinstance(raw_tiles, list):
        raise CheckerValidationError("dyn_mask_cover plan must provide a 'tiles' list.")
    if len(raw_tiles) > MAX_DYN_MASK_TILES:
        raise CheckerValidationError(
            f"dyn_mask_cover tile count {len(raw_tiles)} exceeds hard ceiling {MAX_DYN_MASK_TILES}."
        )

    parsed: list[MaskTileSpec] = []
    for idx, rt in enumerate(raw_tiles):
        if not isinstance(rt, dict):
            raise CheckerValidationError(f"tiles[{idx}] must be an object.")
        r0 = require_strict_int(rt.get("r0"), f"tiles[{idx}].r0", min_value=0, max_value=MAX_DYN_MASK_DIM)
        c0 = require_strict_int(rt.get("c0"), f"tiles[{idx}].c0", min_value=0, max_value=MAX_DYN_MASK_DIM)
        h = require_strict_int(rt.get("h"), f"tiles[{idx}].h", min_value=1, max_value=MAX_DYN_MASK_DIM)
        w = require_strict_int(rt.get("w"), f"tiles[{idx}].w", min_value=1, max_value=MAX_DYN_MASK_DIM)
        if "kind" in rt:
            kind = rt["kind"]
            if kind not in ("full", "partial"):
                raise CheckerValidationError(f"tiles[{idx}].kind must be 'full' or 'partial', got {kind!r}.")
            is_partial = kind == "partial"
        elif "is_partial" in rt and isinstance(rt["is_partial"], bool):
            is_partial = rt["is_partial"]
        else:
            raise CheckerValidationError(f"tiles[{idx}] must set 'kind' ('full'|'partial') or boolean 'is_partial'.")
        raw_res = rt.get("residual", [])
        if not isinstance(raw_res, list):
            raise CheckerValidationError(f"tiles[{idx}].residual must be a list of [q, k] pairs.")
        residual: list[tuple[int, int]] = []
        for ci, cell in enumerate(raw_res):
            if not isinstance(cell, (list, tuple)) or len(cell) != 2:
                raise CheckerValidationError(f"tiles[{idx}].residual[{ci}] must be [q, k].")
            q = require_strict_int(cell[0], f"tiles[{idx}].residual[{ci}][0]", min_value=0, max_value=MAX_DYN_MASK_DIM)
            k = require_strict_int(cell[1], f"tiles[{idx}].residual[{ci}][1]", min_value=0, max_value=MAX_DYN_MASK_DIM)
            residual.append((q, k))
        parsed.append(MaskTileSpec(r0=r0, c0=c0, h=h, w=w, is_partial=is_partial, residual=tuple(residual)))
    return parsed, plan_claimed


class DynamicMaskCoverChecker:
    """Reusable checker family 12 for dynamic attention-mask tile compilers (`AT04`)."""

    FAMILY_NAME = "DynamicMaskCoverChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset({"XLR8-AT04"})

    def verify_case(
        self,
        case: DynamicMaskCoverCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            tiles, plan_claimed = _parse_tiles_from_plan(case, plan)
            eff_claimed = claimed_cost if claimed_cost is not None else plan_claimed
            if eff_claimed is not None:
                require_strict_int(eff_claimed, "claimed_cost", min_value=0)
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
                scope="tile_plan_only",
                proves_fp_kernel_correctness=False,
                unproved_obligations=TILE_PLAN_UNPROVED_OBLIGATIONS,
            )

        ok, cost, err, details = check_dynamic_mask_cover(case, tiles, claimed_cost=eff_claimed)
        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=ok,
            cost=cost if ok else None,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            error=err,
            details=details,
            scope="tile_plan_only",
            proves_fp_kernel_correctness=False,
            unproved_obligations=TILE_PLAN_UNPROVED_OBLIGATIONS,
        )


__all__ = [
    "MAX_DYN_MASK_DIM",
    "MAX_DYN_MASK_TILES",
    "DynamicMaskCoverCase",
    "MaskTileSpec",
    "DynamicMaskCoverChecker",
    "mask_pred",
    "active_cells",
    "compute_tile_cost",
    "rects_disjoint",
    "check_dynamic_mask_cover",
]
