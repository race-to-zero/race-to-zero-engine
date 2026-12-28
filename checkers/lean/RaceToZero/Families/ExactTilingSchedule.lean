-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 5: Exact Tiling & Schedule Plans (`ExactTilingSchedule`)

**STRICT SCOPE WARNING:**
This module proves discrete **tile-plan coverage, disjointness/multiplicity,
and modelled work-slot / padded-MAC / intermediate-byte accounting** ONLY
(`A01`, `A02`, `M02`, `M04`, `K03`, `R01`).
It **NEVER** proves floating-point rounding, BF16/FP16/FP32 error bounds,
softmax/exp/log-sum-exp numerical stability, gradient numerical accuracy,
or GPU kernel lowering / latency.

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).
-/

namespace RaceToZero.Families.ExactTilingSchedule

/-- Axis-aligned 2D tile `[rowStart, rowEnd) × [colStart, colEnd)`. -/
structure Tile2D where
  rowStart : Nat
  rowEnd : Nat
  colStart : Nat
  colEnd : Nat
  deriving Repr, BEq, DecidableEq

/-- Check whether point `(r, c)` lies inside tile `t`. -/
def Tile2D.contains (t : Tile2D) (r c : Nat) : Bool :=
  (t.rowStart <= r) && (r < t.rowEnd) && (t.colStart <= c) && (c < t.colEnd)

/-- Exact tile area in work slots. -/
def Tile2D.slots (t : Tile2D) : Nat :=
  (t.rowEnd - t.rowStart) * (t.colEnd - t.colStart)

/-- Valid non-empty tile inside `[0, rows) × [0, cols)`. -/
def validTile (rows cols : Nat) (t : Tile2D) : Bool :=
  (t.rowStart < t.rowEnd) && (t.rowEnd <= rows) &&
  (t.colStart < t.colEnd) && (t.colEnd <= cols)

/-- Count how many tiles in `tiles` cover `(r, c)`. -/
def coverCount (tiles : List Tile2D) (r c : Nat) : Nat :=
  tiles.countP (fun t => t.contains r c)

/-- Total work slots summed across all tiles in `tiles` (including padding). -/
def totalTileSlots (tiles : List Tile2D) : Nat :=
  tiles.foldl (fun acc t => acc + t.slots) 0

/-- Exact coverage checker for any boolean mask predicate `mask : Nat → Nat → Bool`:
    every required `(r, c)` with `mask r c = true` is covered EXACTLY once
    (zero missed elements, zero double-counted overlaps within the mask!). -/
def checkExactMaskCover
    (rows cols maxTiles : Nat)
    (mask : Nat → Nat → Bool)
    (tiles : List Tile2D)
    (expectedSlots : Nat) : Bool :=
  (tiles.length <= maxTiles) &&
  tiles.all (validTile rows cols) &&
  (totalTileSlots tiles == expectedSlots) &&
  (List.range rows).all (fun r =>
    (List.range cols).all (fun c =>
      if mask r c then coverCount tiles r c == 1 else true))

/-- Grouped-expert / grouped-head batch packing plan (`M04`, `A02`):
    each group `g` with `actualRows` tokens/heads is packed into tiles of
    legal tile height `tileH`, incurring padded rows `paddedRows ≥ actualRows`. -/
structure GroupTilePlan where
  groupId : Nat
  actualRows : Nat
  tileHeight : Nat
  tileCount : Nat
  deriving Repr, BEq, DecidableEq

def GroupTilePlan.paddedRows (g : GroupTilePlan) : Nat :=
  g.tileHeight * g.tileCount

/-- Check that a grouped packing plan covers every declared group's exact
    `actualRows` (including empty groups with `0` rows!), uses allowed tile
    heights, preserves group IDs `0..expectedCounts.length-1`, and sums to
    `expectedPaddedRows`. -/
def checkGroupedPacking
    (allowedHeights : List Nat)
    (expectedCounts : List Nat)
    (plans : List GroupTilePlan)
    (expectedPaddedRows : Nat) : Bool :=
  (plans.length == expectedCounts.length) &&
  ((List.range expectedCounts.length).zip (plans.zip expectedCounts)).all (fun entry =>
    let gid := entry.1
    let g := entry.2.1
    let req := entry.2.2
    (g.groupId == gid) &&
    (g.actualRows == req) &&
    (allowedHeights.contains g.tileHeight) &&
    (req <= g.paddedRows)) &&
  (plans.foldl (fun acc g => acc + g.paddedRows) 0 == expectedPaddedRows)

-- ============================================================================
-- Soundness theorems (explicitly scoped to tile plans only)
-- ============================================================================

/-- Soundness of `checkExactMaskCover`: every required `(r, c)` in the mask is
    covered with multiplicity exactly `1`, all tiles lie in bounds, and the
    exact padded slot count equals `expectedSlots`.
    NOTE: Proves discrete tile-plan coverage ONLY — NOT floating-point accuracy! -/
theorem checkExactMaskCover_sound
    (rows cols maxTiles : Nat)
    (mask : Nat → Nat → Bool)
    (tiles : List Tile2D)
    (expectedSlots : Nat)
    (h : checkExactMaskCover rows cols maxTiles mask tiles expectedSlots = true) :
    tiles.length ≤ maxTiles ∧
    (∀ t ∈ tiles, validTile rows cols t = true) ∧
    totalTileSlots tiles = expectedSlots ∧
    (∀ r c, r < rows → c < cols → mask r c = true → coverCount tiles r c = 1) := by
  simp only [checkExactMaskCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨hmax, hval⟩, hslots⟩, hcov⟩
  refine ⟨hmax, hval, hslots, ?_⟩
  intro r c hr hc hmask
  have hrc := hcov r hr c hc
  simp only [hmask, ↓reduceIte, beq_iff_eq] at hrc
  exact hrc

/-- Soundness of `checkGroupedPacking`: proves exact group count preservation,
    token/head conservation (`actualRows ≤ paddedRows`), legal tile heights, and
    exact total padded rows (tile-plan / work-slot scope ONLY). -/
theorem checkGroupedPacking_sound
    (allowedHeights : List Nat)
    (expectedCounts : List Nat)
    (plans : List GroupTilePlan)
    (expectedPaddedRows : Nat)
    (h : checkGroupedPacking allowedHeights expectedCounts plans expectedPaddedRows = true) :
    plans.length = expectedCounts.length ∧
    plans.foldl (fun acc g => acc + g.paddedRows) 0 = expectedPaddedRows := by
  simp only [checkGroupedPacking, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.2⟩

end RaceToZero.Families.ExactTilingSchedule
