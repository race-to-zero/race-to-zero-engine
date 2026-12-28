-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# A01 Tutorial Checker (`demo-causal`)

Unranked tutorial: partition 512 consecutive query rows into at most 12 bands
with heights drawn from `{16, 32, 64}`. For each band `[s, e)` with exclusive
end `e`, evaluate columns `[0, e)` for every row in `[s, e)`.

Scope and limits:
- Scores forward score slots for one head only.
- Does NOT score backward (`dQ`, `dK`, `dV`), memory traffic, softmax,
  floating-point accuracy, or GPU latency.
- Makes no optimality claim for `[64,64,64,64,32,32,32,32,32,32,32,32]`.
-/

namespace RaceToZero.A01Tutorial

/-- Total number of query rows in the tutorial partition. -/
def seqLen : Nat := 512

/-- Maximum number of bands allowed in the tutorial plan. -/
def maxBands : Nat := 12

/-- Allowed band heights: strictly 16, 32, or 64. -/
def allowedHeight (h : Nat) : Bool :=
  h == 16 || h == 32 || h == 64

/-- Expand heights starting at row offset `start` into half-open segments `[s, e)`. -/
def bandRangesFrom (start : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | h :: hs => (start, start + h) :: bandRangesFrom (start + h) hs

/-- Half-open row segments `[s, e)` produced by `heights`. -/
def bandRanges (heights : List Nat) : List (Nat × Nat) :=
  bandRangesFrom 0 heights

/-- Sum of `height * exclusiveEnd` starting at offset `start`. -/
def bandSlotsFrom (start : Nat) : List Nat → Nat
  | [] => 0
  | h :: hs => h * (start + h) + bandSlotsFrom (start + h) hs

/-- Total dense forward score slots for `heights`. -/
def bandSlots (heights : List Nat) : Nat :=
  bandSlotsFrom 0 heights

/-- Check whether a row index `r` lies in a half-open segment `(s, e)`. -/
def inSeg (seg : Nat × Nat) (r : Nat) : Bool :=
  decide (seg.1 ≤ r ∧ r < seg.2)

/-- Contiguous, strictly non-empty, ordered chain of segments starting at `start`. -/
def isDisjointContiguous (start : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => a = start ∧ a < b ∧ isDisjointContiguous b rest

/-- Sum of a list of natural numbers (tail-free simple recursion). -/
def sumHeights : List Nat → Nat
  | [] => 0
  | h :: hs => h + sumHeights hs

/-- Boolean checker verifying band count `≤ 12`, allowed heights `{16,32,64}`,
    exact total height `512`, and exact slot count `cost`. -/
def checkBands (heights : List Nat) (cost : Nat) : Bool :=
  Nat.ble heights.length maxBands &&
  heights.all allowedHeight &&
  (sumHeights heights == seqLen) &&
  (bandSlots heights == cost)

/-- `allowedHeight` implies strict positivity and membership in `{16, 32, 64}`. -/
theorem allowedHeight_iff (h : Nat) :
    allowedHeight h = true ↔ h = 16 ∨ h = 32 ∨ h = 64 := by
  simp [allowedHeight, or_assoc]

theorem allowedHeight_pos (h : Nat) (ha : allowedHeight h = true) : 0 < h := by
  have := (allowedHeight_iff h).mp ha
  omega

/-- Generated segment list is contiguous, non-empty, and monotonically ordered. -/
theorem bandRangesFrom_contiguous (start : Nat) (heights : List Nat)
    (hall : ∀ h ∈ heights, allowedHeight h = true) :
    isDisjointContiguous start (bandRangesFrom start heights) := by
  induction heights generalizing start with
  | nil => simp [bandRangesFrom, isDisjointContiguous]
  | cons h hs ih =>
    have hh : 0 < h := allowedHeight_pos h (hall h (List.mem_cons_self _ _))
    have hrest : ∀ x ∈ hs, allowedHeight x = true :=
      fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [bandRangesFrom, isDisjointContiguous]
    exact ⟨trivial, by omega, ih (start + h) hrest⟩

/-- Every row inside `[start, start + sumHeights heights)` belongs to exactly one
    segment in `bandRangesFrom start heights`, and every row outside belongs to zero. -/
theorem bandRangesFrom_countP (start : Nat) (heights : List Nat) (r : Nat) :
    (bandRangesFrom start heights).countP (fun seg => inSeg seg r) =
      if start ≤ r ∧ r < start + sumHeights heights then 1 else 0 := by
  induction heights generalizing start with
  | nil =>
    simp only [bandRangesFrom, sumHeights, List.countP_nil]
    rw [if_neg (by omega)]
  | cons h hs ih =>
    rw [bandRangesFrom, sumHeights, List.countP_cons, ih (start + h)]
    unfold inSeg
    by_cases h1 : start ≤ r ∧ r < start + h
    · have h2 : ¬ (start + h ≤ r ∧ r < start + h + sumHeights hs) := by omega
      have h3 : start ≤ r ∧ r < start + (h + sumHeights hs) := by omega
      rw [if_pos h3, if_neg h2, decide_eq_true h1]
      simp
    · by_cases h2 : start + h ≤ r ∧ r < start + h + sumHeights hs
      · have h3 : start ≤ r ∧ r < start + (h + sumHeights hs) := by omega
        rw [if_pos h3, if_pos h2, decide_eq_false h1]
        simp
      · have h3 : ¬ (start ≤ r ∧ r < start + (h + sumHeights hs)) := by omega
        rw [if_neg h3, if_neg h2, decide_eq_false h1]
        simp

/-- `bandSlotsFrom` agrees exactly with summing `(e - s) * e` over `bandRangesFrom`. -/
theorem bandSlotsFrom_eq_ranges (start : Nat) (heights : List Nat) :
    bandSlotsFrom start heights =
      ((bandRangesFrom start heights).map (fun seg => (seg.2 - seg.1) * seg.2)).sum := by
  induction heights generalizing start with
  | nil => simp [bandSlotsFrom, bandRangesFrom]
  | cons h hs ih =>
    simp only [bandSlotsFrom, bandRangesFrom, List.map_cons, List.sum_cons, ih (start + h)]
    have : start + h - start = h := by omega
    rw [this]

/-- Soundness of `checkBands`: acceptance proves the bands have length `≤ 12`,
    every height is in `{16, 32, 64}`, the segments form a contiguous ordered
    disjoint partition of `[0, 512)` (every row `r < 512` covered exactly once
    and every `r ≥ 512` covered zero times), and `bandSlots heights = cost`
    matching the segment sum formula. -/
theorem checkBands_sound (heights : List Nat) (cost : Nat)
    (h : checkBands heights cost = true) :
    heights.length ≤ maxBands ∧
    (∀ x ∈ heights, x = 16 ∨ x = 32 ∨ x = 64) ∧
    sumHeights heights = seqLen ∧
    isDisjointContiguous 0 (bandRanges heights) ∧
    (∀ r, r < seqLen → (bandRanges heights).countP (fun seg => inSeg seg r) = 1) ∧
    (∀ r, seqLen ≤ r → (bandRanges heights).countP (fun seg => inSeg seg r) = 0) ∧
    bandSlots heights = cost ∧
    cost = ((bandRanges heights).map (fun seg => (seg.2 - seg.1) * seg.2)).sum := by
  simp only [checkBands, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hall⟩, hsum⟩, hcost⟩
  have hlen' : heights.length ≤ maxBands := Nat.le_of_ble_eq_true hlen
  have hvals : ∀ x ∈ heights, x = 16 ∨ x = 32 ∨ x = 64 :=
    fun x hx => (allowedHeight_iff x).mp (hall x hx)
  have hcontig : isDisjointContiguous 0 (bandRanges heights) :=
    bandRangesFrom_contiguous 0 heights hall
  have hcov : ∀ r, r < seqLen → (bandRanges heights).countP (fun seg => inSeg seg r) = 1 := by
    intro r hr
    unfold bandRanges
    rw [bandRangesFrom_countP, hsum, if_pos ⟨Nat.zero_le r, by omega⟩]
  have hout : ∀ r, seqLen ≤ r → (bandRanges heights).countP (fun seg => inSeg seg r) = 0 := by
    intro r hr
    unfold bandRanges
    rw [bandRangesFrom_countP, hsum, if_neg (by omega)]
  have hformula : cost = ((bandRanges heights).map (fun seg => (seg.2 - seg.1) * seg.2)).sum := by
    rw [← hcost]
    exact bandSlotsFrom_eq_ranges 0 heights
  exact ⟨hlen', hvals, hsum, hcontig, hcov, hout, hcost, hformula⟩

-- Concrete kernel-checked tutorial theorems (via `decide`, NOT `native_decide`).

theorem a01_baseline :
    checkBands [64, 64, 64, 64, 64, 64, 64, 64] 147456 = true := by decide

theorem a01_example :
    checkBands [64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32] 143360 = true := by decide

theorem a01_reject_missing_rows :
    checkBands [64, 64, 64, 64, 64, 64, 64] 114688 = false := by decide

theorem a01_reject_13_bands :
    checkBands [64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 16, 16] 143104 = false := by decide

theorem a01_reject_height_48 :
    allowedHeight 48 = false := by decide

theorem a01_reject_plan_with_48 :
    checkBands [48, 16, 64, 64, 64, 64, 64, 64, 64] 146688 = false := by decide

end RaceToZero.A01Tutorial
