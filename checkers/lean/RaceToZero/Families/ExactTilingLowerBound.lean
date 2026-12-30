-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.ExactTilingSchedule

/-!
# Formal Lower Bounds for Exact Tiling & Grouped Bucket Packing (`ExactTilingLowerBound`)

Pure core Lean 4.14.0 universal lower-bound theorems matching
`RaceToZero.Families.ExactTilingSchedule`:

1. **Exact mask cover area lower bound (`exactTiling_cost_ge_activeCells`)**:
   For ANY mask predicate `mask : Nat → Nat → Bool` (including `explicitMask`
   and `lowerBandMask`), every valid tile cover accepted by
   `checkExactMaskCover rows cols maxTiles mask tiles expectedSlots` satisfies
   `activeCells rows cols mask ≤ expectedSlots` (for ANY `maxTiles`).
   Corollaries:
   - `exactTiling_explicit_cost_ge_activeCells`
   - `exactTiling_lowerBand_cost_ge_activeCells`

2. **Aligned bucket packing lower bound (`bucketPacking_cost_ge_minHeightAligned`)**:
   Whenever `minH > 0` divides every `h ∈ allowedHeights`, every valid grouped
   packing accepted by `checkGroupedPacking allowedHeights expectedCounts plans expectedPaddedRows`
   satisfies `minHeightAlignedSum minH expectedCounts ≤ expectedPaddedRows`,
   where `minHeightAlignedSum minH cs = ∑_{c ∈ cs} ceil(c / minH) * minH`.

Scope classification: **`full_contract`** (covers ALL valid plans accepted by
`checkExactMaskCover` and `checkGroupedPacking`).

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO
`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace RaceToZero.Families.ExactTilingLowerBound

open RaceToZero.Families.ExactTilingSchedule

/-- Explicit matrix mask predicate matching `replay.py` (`mask_mode = "explicit"`). -/
def explicitMask (mat : List (List Bool)) (r c : Nat) : Bool :=
  (mat.getD r []).getD c false

/-- Lower-band mask predicate matching `replay.py` (`mask_mode = "lower_band"`). -/
def lowerBandMask (bandWidth r c : Nat) : Bool :=
  decide (c ≤ r ∧ r - c < bandWidth)

/-- Sum of a `Nat`-valued function over a list. -/
def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

/-- Count active cells `(r, c) ∈ [0, rows) × [0, cols)` with `mask r c = true`. -/
def activeCells (rows cols : Nat) (mask : Nat → Nat → Bool) : Nat :=
  sumMap (fun r => (List.range cols).countP (fun c => mask r c)) (List.range rows)

/-- Ceiling division for natural numbers (returns `0` when divisor is `0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

/-- Sum of `ceil(c / minH) * minH` over group counts `cs`. -/
def minHeightAlignedSum (minH : Nat) (counts : List Nat) : Nat :=
  sumMap (fun c => ceilDiv c minH * minH) counts

-- ============================================================================
-- Helper Lemmas for Exact Mask Cover Area Lower Bound
-- ============================================================================

private theorem foldl_add_eq {α : Type} (f : α → Nat) (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => a + f x) acc = acc + sumMap f xs := by
  induction xs generalizing acc with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumMap, ih]
    omega

private theorem countP_range_interval_le (n lo hi : Nat) :
    (List.range n).countP (fun i => decide (lo ≤ i) && decide (i < hi)) ≤ hi - lo := by
  have htight : ∀ k : Nat,
      (List.range k).countP (fun i => decide (lo ≤ i) && decide (i < hi)) ≤
        Nat.min k hi - lo := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases h : lo ≤ m ∧ m < hi
      · rw [if_pos h]
        have h1 : Nat.min (m + 1) hi = Nat.min m hi + 1 := by
          simp only [Nat.min_def]; split <;> split <;> omega
        have h2 : lo ≤ Nat.min m hi := by
          simp only [Nat.min_def]; split <;> omega
        omega
      · rw [if_neg h]
        have h1 : Nat.min m hi ≤ Nat.min (m + 1) hi := by
          simp only [Nat.min_def]; split <;> split <;> omega
        omega
  have hle : Nat.min n hi ≤ hi := Nat.min_le_right n hi
  have := htight n
  omega

private theorem countP_eq_sumMap_ite {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = sumMap (fun x => if p x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, sumMap, ih]
    cases p x <;> simp <;> omega

private theorem sumMap_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumMap (fun x => f x + g x) xs = sumMap f xs + sumMap g xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [sumMap, ih]
    omega

private theorem sumMap_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumMap f xs ≤ sumMap g xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [sumMap]
    have hx := h x (List.mem_cons_self _ _)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem sumMap_comm {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    sumMap (fun x => sumMap (fun y => f x y) ys) xs =
    sumMap (fun y => sumMap (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      change 0 = 0 + sumMap (fun y => 0) ys
      simp only [Nat.zero_add]
      exact ihy
  | cons x xs ihx =>
    simp only [sumMap, ihx, sumMap_add]

private theorem tile_grid_count_le_slots (rows cols : Nat) (t : Tile2D) :
    sumMap (fun r => sumMap (fun c => if t.contains r c then 1 else 0) (List.range cols))
      (List.range rows) ≤ t.slots := by
  have hrow : ∀ r : Nat,
      sumMap (fun c => if t.contains r c then 1 else 0) (List.range cols) ≤
        if (decide (t.rowStart ≤ r) && decide (r < t.rowEnd)) then (t.colEnd - t.colStart) else 0 := by
    intro r
    rw [← countP_eq_sumMap_ite]
    by_cases hr : t.rowStart ≤ r ∧ r < t.rowEnd
    · have hrb : (decide (t.rowStart ≤ r) && decide (r < t.rowEnd)) = true := by
        simp [hr]
      simp only [hrb, ↓reduceIte]
      have heq : (List.range cols).countP (fun c => t.contains r c) =
          (List.range cols).countP (fun c => decide (t.colStart ≤ c) && decide (c < t.colEnd)) := by
        congr 1
        funext c
        unfold Tile2D.contains
        simp [hr.1, hr.2]
      rw [heq]
      exact countP_range_interval_le cols t.colStart t.colEnd
    · have hrb : (decide (t.rowStart ≤ r) && decide (r < t.rowEnd)) = false := by
        cases h1 : decide (t.rowStart ≤ r) <;> cases h2 : decide (r < t.rowEnd) <;> simp at h1 h2 ⊢
        exact absurd ⟨h1, h2⟩ hr
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      have heq : (List.range cols).countP (fun c => t.contains r c) = 0 := by
        apply List.countP_eq_zero.mpr
        intro c _
        unfold Tile2D.contains
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro ⟨⟨⟨h1, h2⟩, _⟩, _⟩
        exact hr ⟨h1, h2⟩
      exact Nat.le_of_eq heq
  have h1 := sumMap_le _ _ (List.range rows) (fun r _ => hrow r)
  have h2 : sumMap (fun r => if (decide (t.rowStart ≤ r) && decide (r < t.rowEnd))
      then (t.colEnd - t.colStart) else 0) (List.range rows) =
      (List.range rows).countP (fun r => decide (t.rowStart ≤ r) && decide (r < t.rowEnd)) *
        (t.colEnd - t.colStart) := by
    rw [countP_eq_sumMap_ite]
    generalize List.range rows = rs
    induction rs with
    | nil => simp [sumMap]
    | cons r rs ih =>
      simp only [sumMap, ih]
      split <;> simp [Nat.add_mul]
  have h3 := Nat.mul_le_mul_right (t.colEnd - t.colStart)
    (countP_range_interval_le rows t.rowStart t.rowEnd)
  unfold Tile2D.slots
  omega

/-- **Exact Mask Cover Area Lower Bound (`exactTiling_cost_ge_activeCells`)**:
    Every valid exact mask cover (for ANY mask predicate and ANY `maxTiles`) has
    total tile slots at least the number of active cells in `[0, rows) × [0, cols)`. -/
theorem exactTiling_cost_ge_activeCells
    (rows cols maxTiles : Nat)
    (mask : Nat → Nat → Bool)
    (tiles : List Tile2D)
    (expectedSlots : Nat)
    (h : checkExactMaskCover rows cols maxTiles mask tiles expectedSlots = true) :
    activeCells rows cols mask ≤ expectedSlots := by
  have ⟨_, _, hslots, hcov⟩ :=
    checkExactMaskCover_sound rows cols maxTiles mask tiles expectedSlots h
  have htotal : totalTileSlots tiles = sumMap Tile2D.slots tiles := by
    unfold totalTileSlots
    simpa using foldl_add_eq Tile2D.slots tiles 0
  have hactive_le :
      activeCells rows cols mask ≤
      sumMap (fun r => sumMap (fun c => coverCount tiles r c) (List.range cols))
        (List.range rows) := by
    unfold activeCells
    apply sumMap_le
    intro r hr
    rw [List.mem_range] at hr
    rw [countP_eq_sumMap_ite]
    apply sumMap_le
    intro c hc
    rw [List.mem_range] at hc
    cases hm : mask r c
    · simp
    · simp only [↓reduceIte]
      have h1 := hcov r c hr hc hm
      omega
  have hswap1 :
      sumMap (fun r => sumMap (fun c => coverCount tiles r c) (List.range cols))
        (List.range rows) =
      sumMap (fun r => sumMap (fun c =>
        sumMap (fun t => if t.contains r c then 1 else 0) tiles) (List.range cols))
        (List.range rows) := by
    congr 1; funext r; congr 1; funext c
    unfold coverCount
    exact countP_eq_sumMap_ite (fun t => t.contains r c) tiles
  have hswap2 :
      sumMap (fun r => sumMap (fun c =>
        sumMap (fun t => if t.contains r c then 1 else 0) tiles) (List.range cols))
        (List.range rows) =
      sumMap (fun t => sumMap (fun r => sumMap (fun c =>
        if t.contains r c then 1 else 0) (List.range cols)) (List.range rows)) tiles := by
    have hinner : ∀ r : Nat,
        sumMap (fun c => sumMap (fun t => if t.contains r c then 1 else 0) tiles) (List.range cols) =
        sumMap (fun t => sumMap (fun c => if t.contains r c then 1 else 0) (List.range cols)) tiles :=
      fun r => sumMap_comm (fun c t => if t.contains r c then 1 else 0) (List.range cols) tiles
    conv =>
      lhs
      arg 1
      ext r
      rw [hinner r]
    exact sumMap_comm (fun r t => sumMap (fun c => if t.contains r c then 1 else 0) (List.range cols))
      (List.range rows) tiles
  have hbound :
      sumMap (fun t => sumMap (fun r => sumMap (fun c =>
        if t.contains r c then 1 else 0) (List.range cols)) (List.range rows)) tiles ≤
      sumMap Tile2D.slots tiles :=
    sumMap_le _ _ tiles (fun t _ => tile_grid_count_le_slots rows cols t)
  omega

/-- Corollary specialized to `explicit` mask matrices (`A03`, `A04`). -/
theorem exactTiling_explicit_cost_ge_activeCells
    (rows cols maxTiles : Nat)
    (mat : List (List Bool))
    (tiles : List Tile2D)
    (expectedSlots : Nat)
    (h : checkExactMaskCover rows cols maxTiles (explicitMask mat) tiles expectedSlots = true) :
    activeCells rows cols (explicitMask mat) ≤ expectedSlots :=
  exactTiling_cost_ge_activeCells rows cols maxTiles (explicitMask mat) tiles expectedSlots h

/-- Corollary specialized to `lower_band` masks (`A06`, `S04`, `ML024`). -/
theorem exactTiling_lowerBand_cost_ge_activeCells
    (rows cols maxTiles bandWidth : Nat)
    (tiles : List Tile2D)
    (expectedSlots : Nat)
    (h : checkExactMaskCover rows cols maxTiles (lowerBandMask bandWidth) tiles expectedSlots = true) :
    activeCells rows cols (lowerBandMask bandWidth) ≤ expectedSlots :=
  exactTiling_cost_ge_activeCells rows cols maxTiles (lowerBandMask bandWidth) tiles expectedSlots h

-- ============================================================================
-- Helper Lemmas for Aligned Grouped Bucket Packing Lower Bound
-- ============================================================================

private theorem ceilDiv_mul_le_of_dvd {req minH h cnt : Nat}
    (hpos : 0 < minH) (hdvd : minH ∣ h) (hge : req ≤ h * cnt) :
    ceilDiv req minH * minH ≤ h * cnt := by
  rcases hdvd with ⟨k, rfl⟩
  have hmul : minH * k * cnt = minH * (k * cnt) := by
    rw [Nat.mul_assoc]
  rw [hmul] at hge ⊢
  unfold ceilDiv
  have hne : minH ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hdiv : (req + minH - 1) / minH ≤ k * cnt := by
    have hlt : req + minH - 1 < (k * cnt + 1) * minH := by
      rw [Nat.succ_mul, Nat.mul_comm (k * cnt) minH]
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hlt)
  calc ((req + minH - 1) / minH) * minH
      ≤ (k * cnt) * minH := Nat.mul_le_mul_right minH hdiv
    _ = minH * (k * cnt) := Nat.mul_comm _ _

private theorem contains_iff_mem_nat (xs : List Nat) (a : Nat) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (a == x)
    · have hne : a ≠ x := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [hne, false_or]
      exact ih
    · have heq : a = x := eq_of_beq h
      simp [heq]

private theorem zip_group_aligned_le
    (allowedHeights : List Nat) (minH : Nat)
    (hpos : 0 < minH) (hdiv : ∀ h ∈ allowedHeights, minH ∣ h)
    (ids : List Nat) (plans : List GroupTilePlan) (counts : List Nat)
    (hlen1 : plans.length = counts.length)
    (hlen2 : ids.length = counts.length)
    (hall : (ids.zip (plans.zip counts)).all (fun entry =>
      let gid := entry.1
      let g := entry.2.1
      let req := entry.2.2
      (g.groupId == gid) &&
      (g.actualRows == req) &&
      (allowedHeights.contains g.tileHeight) &&
      (req <= g.paddedRows)) = true) :
    minHeightAlignedSum minH counts ≤ sumMap GroupTilePlan.paddedRows plans := by
  induction ids generalizing plans counts with
  | nil =>
    cases counts with
    | nil =>
      cases plans with
      | nil => simp [minHeightAlignedSum, sumMap]
      | cons _ _ => simp at hlen1
    | cons _ _ => simp at hlen2
  | cons gid gids ih =>
    cases counts with
    | nil => simp at hlen2
    | cons req reqs =>
      cases plans with
      | nil => simp at hlen1
      | cons g gs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        rcases hall with ⟨⟨⟨⟨_, _⟩, hmem_b⟩, hle_pad⟩, htail⟩
        have hmem : g.tileHeight ∈ allowedHeights := (contains_iff_mem_nat _ _).mp hmem_b
        have hhead : ceilDiv req minH * minH ≤ g.paddedRows :=
          ceilDiv_mul_le_of_dvd hpos (hdiv g.tileHeight hmem) hle_pad
        have hrest := ih gs reqs hlen1 hlen2 htail
        simp only [minHeightAlignedSum, sumMap] at hrest ⊢
        omega

/-- **Aligned Bucket Packing Lower Bound (`bucketPacking_cost_ge_minHeightAligned`)**:
    For every valid grouped packing accepted by `checkGroupedPacking`, if `minH > 0`
    divides every height in `allowedHeights`, then total padded rows is at least
    `∑_{c ∈ expectedCounts} ceil(c / minH) * minH` (`P05`, `V07`, `V08`, `ML081`). -/
theorem bucketPacking_cost_ge_minHeightAligned
    (allowedHeights : List Nat)
    (expectedCounts : List Nat)
    (plans : List GroupTilePlan)
    (expectedPaddedRows : Nat)
    (minH : Nat)
    (hpos : 0 < minH)
    (hdiv : ∀ h ∈ allowedHeights, minH ∣ h)
    (h : checkGroupedPacking allowedHeights expectedCounts plans expectedPaddedRows = true) :
    minHeightAlignedSum minH expectedCounts ≤ expectedPaddedRows := by
  simp only [checkGroupedPacking, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlen, hall⟩, hsum⟩
  have hfold : plans.foldl (fun acc g => acc + g.paddedRows) 0 =
      sumMap GroupTilePlan.paddedRows plans := by
    simpa using foldl_add_eq GroupTilePlan.paddedRows plans 0
  have hle := zip_group_aligned_le allowedHeights minH hpos hdiv
    (List.range expectedCounts.length) plans expectedCounts hlen (List.length_range _) hall
  omega

end RaceToZero.Families.ExactTilingLowerBound
