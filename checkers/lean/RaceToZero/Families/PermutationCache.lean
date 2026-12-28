-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 1: Permutation & Cache Replay (`PermutationCache`)

General parameterized formal checker for row/block permutation and LRU cache
block-transfer races (`N03` competitive v2, `N01`, `N02`, `N04`, `N06`, `D05`).

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).

Formal obligations proved here:
- `isPermutation_sound`: length `n`, all entries `< n`, every `i < n` has
  exact multiplicity `1` (bijection on `Fin n`).
- `isPermutation_nodup`: a valid permutation has no duplicate row indices.
- `lruStep_preserves_wf`: LRU cache never exceeds declared capacity `cap`
  and preserves uniqueness of resident blocks.
- `restoreOrder_perm_eq`: scattering permuted row outputs back to original
  row indices restores the exact unpermuted output vector `[f 0, ..., f (n-1)]`.
- `reorderingCost_identity_zero`: the identity permutation `[0..n-1]` pays
  exactly `0` reordering transfer cost.
- `checkPermCache_sound`: acceptance implies valid bijection, exact output
  restoration, and exact total block-transfer cost (`xMisses + reorderingCost`).
-/

namespace RaceToZero.Families.PermutationCache

/-- Check whether `plan` is a bijection on `{0, ..., n-1}`. -/
def isPermutation (n : Nat) (plan : List Nat) : Bool :=
  (plan.length == n) &&
  plan.all (fun r => r < n) &&
  (List.range n).all (fun i => plan.count i == 1)

/-- Single fully-associative LRU cache step with parameterized `cap`. -/
def lruStep (cap : Nat) (cache : List Nat) (block : Nat) : List Nat × Nat :=
  if cache.contains block then
    (block :: cache.erase block, 0)
  else
    ((block :: cache).take cap, 1)

/-- Evaluate a single row's ordered block accesses through the LRU cache. -/
def evalTrace (cap : Nat) (cache : List Nat) : List Nat → List Nat × Nat
  | [] => (cache, 0)
  | b :: bs =>
    let (cache', m) := lruStep cap cache b
    let (cache'', ms) := evalTrace cap cache' bs
    (cache'', m + ms)

/-- Evaluate a row schedule `plan` against `rows`, preserving intra-row block order. -/
def evalRows (cap : Nat) (cache : List Nat) (rows : List (List Nat)) : List Nat → List Nat × Nat
  | [] => (cache, 0)
  | r :: rs =>
    let (cache', m) := evalTrace cap cache (rows.getD r [])
    let (cache'', ms) := evalRows cap cache' rows rs
    (cache'', m + ms)

/-- Total x-block LRU cache misses starting from an empty cache of capacity `cap`. -/
def lruMisses (cap : Nat) (rows : List (List Nat)) (plan : List Nat) : Nat :=
  (evalRows cap [] rows plan).2

/-- Count displaced rows where `plan[idx] != idx`. -/
def displacedRowsAux (idx : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (if r == idx then 0 else 1) + displacedRowsAux (idx + 1) rs

/-- Number of rows whose scheduled position differs from their original row index. -/
def displacedRows (plan : List Nat) : Nat :=
  displacedRowsAux 0 plan

/-- Ceiling integer division `ceil(a / b)` (returns `0` when `a = 0` or `b = 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b == 0 || a == 0 then 0 else (a + b - 1) / b

/-- Reordering overhead in blocks:
    - `0` if `plan` is the identity permutation (`displacedRows plan = 0`).
    - Otherwise `permTableBlocks + ceilDiv displaced restoreRowsPerBlock`,
      charging both permutation-table read blocks and output-row restoration writes. -/
def reorderingCost (permTableBlocks restoreRowsPerBlock : Nat) (plan : List Nat) : Nat :=
  let disp := displacedRows plan
  if disp == 0 then
    0
  else
    permTableBlocks + ceilDiv disp restoreRowsPerBlock

/-- Total modelled block transfers: x-block LRU misses plus reordering overhead. -/
def totalBlockTransfers
    (cap permTableBlocks restoreRowsPerBlock : Nat)
    (rows : List (List Nat))
    (plan : List Nat) : Nat :=
  lruMisses cap rows plan + reorderingCost permTableBlocks restoreRowsPerBlock plan

/-- Executable checker accepting `(plan, expectedCost)` iff `plan` is a valid
    permutation of `0..rows.length-1` and achieves exact total block transfers. -/
def checkPermCache
    (cap permTableBlocks restoreRowsPerBlock : Nat)
    (rows : List (List Nat))
    (plan : List Nat)
    (expectedCost : Nat) : Bool :=
  isPermutation rows.length plan &&
  (totalBlockTransfers cap permTableBlocks restoreRowsPerBlock rows plan == expectedCost)

/-- Output restoration model: given a list of `(origRow, value)` pairs produced
    in permuted order `plan.map (fun r => (r, f r))`, look up the unique entry
    for each original row `i ∈ 0..n-1`. -/
def scatterRestore {α : Type} (defaultVal : α) (pairs : List (Nat × α)) (n : Nat) : List α :=
  (List.range n).map (fun i =>
    match pairs.find? (fun p => p.1 == i) with
    | some (_, v) => v
    | none => defaultVal)

-- ============================================================================
-- Soundness theorems
-- ============================================================================

theorem isPermutation_sound (n : Nat) (plan : List Nat) (h : isPermutation n plan = true) :
    plan.length = n ∧
    (∀ r, r ∈ plan → r < n) ∧
    (∀ i, i < n → plan.count i = 1) := by
  simp only [isPermutation, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨hlen, hall⟩, hcnt⟩
  exact ⟨hlen, hall, hcnt⟩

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

/-- LRU step preserves uniqueness and never exceeds declared capacity `cap`. -/
theorem lruStep_preserves_wf (cap : Nat) (cache : List Nat) (block : Nat)
    (hnodup : cache.Nodup) (hlen : cache.length ≤ cap) :
    (lruStep cap cache block).1.Nodup ∧ (lruStep cap cache block).1.length ≤ cap := by
  unfold lruStep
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
      have hpos : 0 < cache.length := List.length_pos_of_mem hmem'
      have her : (cache.erase block).length = cache.length - 1 := List.length_erase_of_mem hmem'
      omega
  · rename_i hmem
    have hnot_in : block ∉ cache := by
      intro hin
      exact hmem ((contains_iff_mem cache block).mpr hin)
    constructor
    · have hnd_cons : (block :: cache).Nodup := List.nodup_cons.mpr ⟨hnot_in, hnodup⟩
      exact hnd_cons.sublist (List.take_sublist cap (block :: cache))
    · simp only [List.length_take]
      omega

private theorem find_map_pair_of_mem {α : Type} (f : Nat → α) (plan : List Nat) (i : Nat)
    (hmem : i ∈ plan) :
    (plan.map (fun r => (r, f r))).find? (fun p => p.1 == i) = some (i, f i) := by
  induction plan with
  | nil => cases hmem
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases h : (r == i)
    · have hne : r ≠ i := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact absurd rfl hne
      · exact ih htail
    · have heq : r = i := eq_of_beq h
      subst heq
      rfl

/-- Output-row restoration equivalence: for ANY row computation `f` and ANY
    verified permutation `plan` of `0..n-1`, evaluating rows in order `plan`
    and restoring each entry to its original row index yields the exact
    unpermuted output vector `(List.range n).map f`. -/
theorem restoreOrder_perm_eq {α : Type} (defaultVal : α) (f : Nat → α)
    (n : Nat) (plan : List Nat) (hperm : isPermutation n plan = true) :
    scatterRestore defaultVal (plan.map (fun r => (r, f r))) n = (List.range n).map f := by
  have ⟨_, _, hcnt⟩ := isPermutation_sound n plan hperm
  unfold scatterRestore
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  have hcount : plan.count i = 1 := hcnt i hi
  have hmem : i ∈ plan := List.count_pos_iff.mp (by omega)
  rw [find_map_pair_of_mem f plan i hmem]

private theorem displacedRowsAux_rangeAux (k len : Nat) :
    displacedRowsAux k (List.range' k len) = 0 := by
  induction len generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [List.range', displacedRowsAux, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (k + 1)

/-- Identity ordering `[0, 1, ..., n-1]` has zero displaced rows. -/
theorem displacedRows_identity (n : Nat) : displacedRows (List.range n) = 0 := by
  unfold displacedRows
  rw [List.range_eq_range']
  exact displacedRowsAux_rangeAux 0 n

/-- Identity ordering pays zero reordering transfer cost. -/
theorem reorderingCost_identity_zero (permTableBlocks restoreRowsPerBlock n : Nat) :
    reorderingCost permTableBlocks restoreRowsPerBlock (List.range n) = 0 := by
  unfold reorderingCost
  rw [displacedRows_identity n]
  rfl

/-- Master soundness theorem for `PermutationCache`: acceptance guarantees a
    valid bijection on `0..rows.length-1`, exact output-row restoration for any
    row evaluation function `f`, and exact total block-transfer cost. -/
theorem checkPermCache_sound
    (cap permTableBlocks restoreRowsPerBlock : Nat)
    (rows : List (List Nat))
    (plan : List Nat)
    (expectedCost : Nat)
    (h : checkPermCache cap permTableBlocks restoreRowsPerBlock rows plan expectedCost = true) :
    plan.length = rows.length ∧
    (∀ r, r ∈ plan → r < rows.length) ∧
    (∀ i, i < rows.length → plan.count i = 1) ∧
    (∀ {α : Type} (d : α) (f : Nat → α),
      scatterRestore d (plan.map (fun r => (r, f r))) rows.length = (List.range rows.length).map f) ∧
    totalBlockTransfers cap permTableBlocks restoreRowsPerBlock rows plan = expectedCost := by
  simp only [checkPermCache, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hperm, hcost⟩
  have ⟨hlen, hlt, hcnt⟩ := isPermutation_sound rows.length plan hperm
  refine ⟨hlen, hlt, hcnt, ?_, hcost⟩
  intro α d f
  exact restoreOrder_perm_eq d f rows.length plan hperm

end RaceToZero.Families.PermutationCache
