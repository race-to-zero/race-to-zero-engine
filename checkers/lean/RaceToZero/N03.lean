-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# N03 Practice Checker (`demo-spmv`)

Unranked tutorial: reorder 8 block rows of a 64×64 sparse matrix (8×8 blocks)
to minimize x-block reads in an empty, fully associative, 3-block LRU cache.

Rows are embedded verbatim from `Race-to-Zero-Problems.json` (`demo-spmv`).
The order of block accesses within each row is fixed and preserved.

Scope and limits:
- Counts x-block cache misses only; `W` is static and output tiles write
  directly to their original row indices.
- No GPU latency or general SpMV performance claim follows from this tutorial.
- Exhaustive optimality (minimum 12 misses, 17 tied optimal permutations out of
  all 40,320 orders, first optimum at lexicographic trial 1,235) is established
  by external Python enumeration, NOT proved as an exhaustive theorem inside
  this module. This module kernel-checks the exact cost of each stated plan and
  proves soundness of `checkN03`.
-/

namespace RaceToZero.N03

/-- Fixed block-column access trace for each of the 8 rows (`demo-spmv`). -/
def n03Rows : List (List Nat) :=
  [ [0, 3, 5]
  , [1, 2, 7]
  , [0, 2, 5]
  , [3, 4, 6]
  , [1, 3, 6]
  , [2, 4, 7]
  , [0, 4, 5]
  , [1, 6, 7]
  ]

/-- Fully associative LRU cache capacity (in blocks). -/
def cacheCapacity : Nat := 3

/-- Validate that `plan` is a permutation of `0..7`.
    Checking `length = 8`, every entry `< 8`, and every `i ∈ 0..7` occurs
    with multiplicity exactly `1` guarantees a bijection on `Fin 8`. -/
def isPerm8 (plan : List Nat) : Bool :=
  (plan.length == 8) &&
  plan.all (fun r => r < 8) &&
  (List.range 8).all (fun i => plan.count i == 1)

/-- Single LRU cache step for one block access.
    Cache head is most-recently-used; tail is least-recently-used.
    - Hit: move `block` to the front, `0` misses.
    - Miss: prepend `block`, truncate to `cacheCapacity` (3), `1` miss. -/
def lruStep (cache : List Nat) (block : Nat) : List Nat × Nat :=
  if cache.contains block then
    (block :: cache.erase block, 0)
  else
    ((block :: cache).take cacheCapacity, 1)

/-- Run a sequence of block accesses through the LRU cache, accumulating misses. -/
def evalTrace (cache : List Nat) : List Nat → List Nat × Nat
  | [] => (cache, 0)
  | b :: bs =>
    let (cache', m) := lruStep cache b
    let (cache'', ms) := evalTrace cache' bs
    (cache'', m + ms)

/-- Evaluate a row permutation against `rows`, preserving intra-row block order. -/
def evalN03Rows (cache : List Nat) (rows : List (List Nat)) : List Nat → List Nat × Nat
  | [] => (cache, 0)
  | r :: rs =>
    let (cache', m) := evalTrace cache (rows.getD r [])
    let (cache'', ms) := evalN03Rows cache' rows rs
    (cache'', m + ms)

/-- Total x-block misses on `n03Rows` starting from an empty 3-block LRU cache. -/
def lruMisses (plan : List Nat) : Nat :=
  (evalN03Rows [] n03Rows plan).2

/-- Boolean checker accepting `(plan, cost)` iff `plan` is a permutation of `0..7`
    and yields exact LRU miss count `cost`. -/
def checkN03 (plan : List Nat) (cost : Nat) : Bool :=
  isPerm8 plan && (lruMisses plan == cost)

/-- Soundness of `isPerm8`: length 8, all entries `< 8`, every `i < 8` appears once. -/
theorem isPerm8_sound (plan : List Nat) (h : isPerm8 plan = true) :
    plan.length = 8 ∧
    (∀ r, r ∈ plan → r < 8) ∧
    (∀ i, i < 8 → plan.count i = 1) := by
  simp only [isPerm8, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨hlen, hall⟩, hcnt⟩
  exact ⟨hlen, hall, hcnt⟩

/-- Soundness of `checkN03`: acceptance implies a valid permutation of `0..7`
    whose exact LRU miss count on `n03Rows` equals `cost`. -/
theorem checkN03_sound (plan : List Nat) (cost : Nat) (h : checkN03 plan cost = true) :
    isPerm8 plan = true ∧ lruMisses plan = cost := by
  simp only [checkN03, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- Full expanded soundness combining permutation properties with exact miss count. -/
theorem checkN03_full_sound (plan : List Nat) (cost : Nat) (h : checkN03 plan cost = true) :
    plan.length = 8 ∧
    (∀ r, r ∈ plan → r < 8) ∧
    (∀ i, i < 8 → plan.count i = 1) ∧
    lruMisses plan = cost := by
  have ⟨hp, hc⟩ := checkN03_sound plan cost h
  have ⟨hl, hr, hcnt⟩ := isPerm8_sound plan hp
  exact ⟨hl, hr, hcnt, hc⟩

private theorem contains_iff_mem (xs : List Nat) (b : Nat) :
    xs.contains b = true ↔ b ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : b == x
    · have hne : b ≠ x := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [hne, false_or]
      exact ih
    · have heq : b = x := eq_of_beq h
      simp [heq]

/-- LRU step never exceeds capacity 3 and preserves uniqueness of cached blocks. -/
theorem lruStep_preserves_wf (cache : List Nat) (block : Nat)
    (hnodup : cache.Nodup) (hlen : cache.length ≤ cacheCapacity) :
    (lruStep cache block).1.Nodup ∧ (lruStep cache block).1.length ≤ cacheCapacity := by
  unfold lruStep
  unfold cacheCapacity at hlen ⊢
  split
  · rename_i hmem
    have hmem' : block ∈ cache := (contains_iff_mem cache block).mp hmem
    have hnd_erase : (cache.erase block).Nodup := hnodup.erase block
    have hnot_in : block ∉ cache.erase block := by
      intro hin
      exact (List.Nodup.not_mem_erase hnodup) hin
    constructor
    · exact List.nodup_cons.mpr ⟨hnot_in, hnd_erase⟩
    · simp only [List.length_cons]
      have her : (cache.erase block).length = cache.length - 1 := List.length_erase_of_mem hmem'
      omega
  · rename_i hmem
    have hnot_in : block ∉ cache := by
      intro hin
      exact hmem ((contains_iff_mem cache block).mpr hin)
    constructor
    · have hnd_cons : (block :: cache).Nodup := List.nodup_cons.mpr ⟨hnot_in, hnodup⟩
      exact hnd_cons.sublist (List.take_sublist 3 (block :: cache))
    · simp only [List.length_take]
      omega

-- Concrete kernel-checked tutorial theorems (via `decide`, NOT `native_decide`).

theorem lruMisses_baseline : checkN03 [0, 1, 2, 3, 4, 5, 6, 7] 21 = true := by decide
theorem lruMisses_example : checkN03 [0, 2, 6, 3, 4, 7, 1, 5] 12 = true := by decide
theorem checkN03_rejects_dup : isPerm8 [0, 1, 2, 3, 4, 5, 6, 6] = false := by decide

-- Staircase record claims across lexicographic enumeration of permutations of 0..7.
theorem n03_trial_1 : checkN03 [0, 1, 2, 3, 4, 5, 6, 7] 21 = true := by decide
theorem n03_trial_3 : checkN03 [0, 1, 2, 3, 4, 6, 5, 7] 20 = true := by decide
theorem n03_trial_5 : checkN03 [0, 1, 2, 3, 4, 7, 5, 6] 18 = true := by decide
theorem n03_trial_61 : checkN03 [0, 1, 2, 5, 6, 3, 4, 7] 17 = true := by decide
theorem n03_trial_74 : checkN03 [0, 1, 2, 6, 3, 4, 7, 5] 16 = true := by decide
theorem n03_trial_472 : checkN03 [0, 1, 5, 7, 4, 3, 6, 2] 15 = true := by decide
theorem n03_trial_781 : checkN03 [0, 2, 1, 5, 6, 3, 4, 7] 14 = true := by decide
theorem n03_trial_1235 : checkN03 [0, 2, 6, 3, 4, 7, 1, 5] 12 = true := by decide

end RaceToZero.N03
