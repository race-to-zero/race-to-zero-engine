-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.ComparatorNetwork

/-!
# Reference Optimality Proof Demo (`sort3`)

Pure core Lean 4.14.0 demonstration of the two-frontier optimality principle:
> "Every race has two frontiers. Discover what is possible. Prove what is necessary.
>  When they meet, the race is won."

For 3-wire comparator sorting (`N = 3, k = 3`), the full admissible space of
valid comparator networks consists of finite lists of valid wires
`{(0, 1), (0, 2), (1, 2)}`.
1. **Upper bound (`sort3_optimal_3`)**: `[(0, 1), (1, 2), (0, 1)]` (3 comparators,
   improving on the 4-comparator baseline `[(0, 1), (1, 2), (0, 1), (1, 2)]`)
   satisfies `TopK01Correct 3 3 net` (and therefore full stable sorting via
   Knuth's 0-1 Principle).
2. **Universal lower bound (`sort3_lower_bound_3`)**: Exhaustively proves over
   ALL `1 + 3 + 9 = 13` valid comparator networks of length `<= 2` on `N = 3`
   wires that NONE satisfies `TopK01Correct 3 3 net`.

Since upper bound `3` equals lower bound `3`, global optimality (`3 == 3`) is
formally established with ZERO `sorry`, ZERO `native_decide`, and standard
axioms only.
-/

namespace RaceToZero.OptimalityDemo

open RaceToZero.Families.ComparatorNetwork

def validWires3 : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2)]

def allValidNets3Le2 : List (List (Nat × Nat)) :=
  [[]] ++
  validWires3.map (fun w => [w]) ++
  validWires3.flatMap (fun w1 => validWires3.map (fun w2 => [w1, w2]))

theorem allValidNets3Le2_length : allValidNets3Le2.length = 13 := by decide

private theorem validWire_3_mem (w : Nat × Nat) (hw : validWire 3 w = true) :
    w ∈ validWires3 := by
  rcases w with ⟨a, b⟩
  simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at hw
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl
  · have hb : b = 1 ∨ b = 2 := by omega
    rcases hb with rfl | rfl <;> simp [validWires3]
  · have hb : b = 2 := by omega
    subst hb
    simp [validWires3]

private theorem validNet_le2_mem (net : List (Nat × Nat))
    (hlen : net.length ≤ 2) (hval : net.all (validWire 3) = true) :
    net ∈ allValidNets3Le2 := by
  cases net with
  | nil => simp [allValidNets3Le2]
  | cons w1 rest =>
    cases rest with
    | nil =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hval
      have hw1 := validWire_3_mem w1 hval
      simp only [allValidNets3Le2, List.mem_append, List.mem_map]
      left; right
      exact ⟨w1, hw1, rfl⟩
    | cons w2 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hval
        have hw1 := validWire_3_mem w1 hval.1
        have hw2 := validWire_3_mem w2 hval.2
        simp only [allValidNets3Le2, List.mem_append, List.mem_flatMap, List.mem_map]
        right
        exact ⟨w1, hw1, w2, hw2, rfl⟩
      | cons _ _ =>
        simp at hlen

private theorem allBoolLists_len (n : Nat) (bs : List Bool) (h : bs ∈ allBoolLists n) :
    bs.length = n := by
  induction n generalizing bs with
  | zero =>
    simp only [allBoolLists, List.mem_singleton] at h
    subst h
    rfl
  | succ m ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map] at h
    rcases h with ⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩
    · simp [ih tl htl]
    · simp [ih tl htl]

private theorem checkTopK01Exhaustive_of_correct (n k : Nat) (net : List (Nat × Nat))
    (hcorr : TopK01Correct n k net) :
    checkTopK01Exhaustive n k net = true := by
  simp only [checkTopK01Exhaustive, List.all_eq_true, beq_iff_eq]
  intro bs hmem
  exact hcorr bs (allBoolLists_len n bs hmem)

private theorem allValidNets3Le2_none_correct :
    allValidNets3Le2.all (fun net => !checkTopK01Exhaustive 3 3 net) = true := by
  decide

/-- **Universal Lower Bound (`sort3_lower_bound_3`)**:
    Every valid 3-wire comparator network satisfying `TopK01Correct 3 3 net`
    requires at least 3 comparators (proved over all 13 networks of length ≤ 2). -/
theorem sort3_lower_bound_3 (net : List (Nat × Nat))
    (hval : net.all (validWire 3) = true)
    (hcorr : TopK01Correct 3 3 net) :
    3 ≤ net.length := by
  by_cases hle : net.length ≤ 2
  · exfalso
    have hmem := validNet_le2_mem net hle hval
    have hchk := checkTopK01Exhaustive_of_correct 3 3 net hcorr
    have hnone := allValidNets3Le2_none_correct
    simp only [List.all_eq_true, Bool.not_eq_true'] at hnone
    have hfalse := hnone net hmem
    rw [hchk] at hfalse
    cases hfalse
  · omega

def sort3BaselineNet : List (Nat × Nat) := [(0, 1), (1, 2), (0, 1), (1, 2)]
def sort3OptimalNet : List (Nat × Nat) := [(0, 1), (1, 2), (0, 1)]

theorem sort3_baseline_4 :
    validNetwork 3 4 sort3BaselineNet = true ∧
    sort3BaselineNet.length = 4 ∧
    TopK01Correct 3 3 sort3BaselineNet := by
  refine ⟨by decide, rfl, ?_⟩
  exact checkTopK01Exhaustive_sound 3 3 sort3BaselineNet (by decide)

/-- **Matching Upper Bound (`sort3_optimal_3`)**:
    `[(0, 1), (1, 2), (0, 1)]` (3 comparators vs baseline 4) satisfies
    `TopK01Correct 3 3`, meeting `sort3_lower_bound_3` (`3 == 3`) for global optimality. -/
theorem sort3_optimal_3 :
    validNetwork 3 3 sort3OptimalNet = true ∧
    sort3OptimalNet.length = 3 ∧
    TopK01Correct 3 3 sort3OptimalNet := by
  refine ⟨by decide, rfl, ?_⟩
  exact checkTopK01Exhaustive_sound 3 3 sort3OptimalNet (by decide)

end RaceToZero.OptimalityDemo
