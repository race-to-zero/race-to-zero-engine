-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.ComparatorNetwork
import RaceToZero.OptimalityDemo

/-!
# O02 Restricted `TopKCert` Lower-Bound Formal Lemmas (`O02RestrictedBound`)

Pure core Lean 4.14.0 proofs (ZERO `sorry`, ZERO `native_decide`, ZERO custom
axioms) separating **Lean-proved small leaf/merger lower bounds** and the
**exact Bellman DP soundness theorem** from **computational BFS table bounds**
for larger widths (`w = 5..8`, `k = 4..8`), explicitly preserving the distinction
between *restricted-certificate exhaustion* and *global optimality*.
-/

namespace RaceToZero.O02RestrictedBound

open RaceToZero.Families.ComparatorNetwork

-- ============================================================================
-- 1. Lean-Proved Exact Minimum Leaf Costs (w <= 4)
-- ============================================================================

theorem leaf_lb_1_1 (net : List (Nat × Nat)) : 0 ≤ net.length := Nat.zero_le _

theorem leaf_ub_1_1 :
    validNetwork 1 0 [] = true ∧ TopK01Correct 1 1 [] := by
  exact ⟨by decide, checkTopK01Exhaustive_sound 1 1 [] (by decide)⟩

theorem leaf_lb_2_2 (net : List (Nat × Nat)) (hcorr : TopK01Correct 2 2 net) :
    1 ≤ net.length := by
  cases net with
  | nil =>
    have h := hcorr [false, true] rfl
    have hne : (applyNetBool [] [false, true]).take 2 ≠ expectedTopKBool 2 (countTrue [false, true]) := by decide
    exact absurd h hne
  | cons _ _ => simp

theorem leaf_ub_2_2 :
    validNetwork 2 1 [(0, 1)] = true ∧ TopK01Correct 2 2 [(0, 1)] := by
  exact ⟨by decide, checkTopK01Exhaustive_sound 2 2 [(0, 1)] (by decide)⟩

theorem leaf_lb_3_3 (net : List (Nat × Nat))
    (hval : net.all (validWire 3) = true) (hcorr : TopK01Correct 3 3 net) :
    3 ≤ net.length :=
  RaceToZero.OptimalityDemo.sort3_lower_bound_3 net hval hcorr

theorem leaf_ub_3_3 :
    validNetwork 3 3 [(0, 1), (1, 2), (0, 1)] = true ∧
    TopK01Correct 3 3 [(0, 1), (1, 2), (0, 1)] := by
  exact ⟨by decide, checkTopK01Exhaustive_sound 3 3 [(0, 1), (1, 2), (0, 1)] (by decide)⟩

-- Exact L*(4, 3) = 5 and L*(4, 4) = 5:
-- Every 4-wire top-3 (or full sort) comparator network requires >= 5 comparators.
-- Proved via canonical DFS over valid wires on N=4 without adjacent duplicate wires!
def validWires4 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private theorem validWire_4_mem (w : Nat × Nat) (hw : validWire 4 w = true) :
    w ∈ validWires4 := by
  rcases w with ⟨a, b⟩
  simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at hw
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl | rfl
  · have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hb with rfl | rfl | rfl <;> simp [validWires4]
  · have hb : b = 2 ∨ b = 3 := by omega
    rcases hb with rfl | rfl <;> simp [validWires4]
  · have hb : b = 3 := by omega
    subst hb; simp [validWires4]

-- 4-wire test inputs (all 16 boolean vectors)
private def check4_3 (net : List (Nat × Nat)) : Bool :=
  checkTopK01Exhaustive 4 3 net

private def noNet4_3 (fuel : Nat) (acc : List (Nat × Nat)) : Bool :=
  match fuel with
  | 0 => !check4_3 acc
  | f + 1 =>
    !check4_3 acc &&
    validWires4.all (fun w => noNet4_3 f (acc ++ [w]))

private theorem allBoolLists_len_aux (n : Nat) (bs : List Bool) (h : bs ∈ allBoolLists n) :
    bs.length = n := by
  induction n generalizing bs with
  | zero => simp [allBoolLists] at h; subst h; rfl
  | succ m ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map] at h
    rcases h with ⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩ <;> simp [ih tl htl]

private theorem checkTopK01Exhaustive_of_correct_aux (n k : Nat) (net : List (Nat × Nat))
    (hcorr : TopK01Correct n k net) :
    checkTopK01Exhaustive n k net = true := by
  simp only [checkTopK01Exhaustive, List.all_eq_true, beq_iff_eq]
  intro bs hmem
  exact hcorr bs (allBoolLists_len_aux n bs hmem)

private theorem noNet4_3_sound (fuel : Nat) (acc net : List (Nat × Nat))
    (hchk : noNet4_3 fuel acc = true)
    (hlen : net.length ≤ fuel)
    (hval : net.all (validWire 4) = true) :
    check4_3 (acc ++ net) = false := by
  induction fuel generalizing acc net with
  | zero =>
    cases net with
    | nil =>
      simp only [List.append_nil]
      simpa [noNet4_3] using hchk
    | cons _ _ => simp at hlen
  | succ f ih =>
    simp only [noNet4_3, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
    cases net with
    | nil =>
      simp only [List.append_nil]
      exact hchk.1
    | cons w rest =>
      simp only [List.all_cons, Bool.and_eq_true] at hval
      have hw_mem := validWire_4_mem w hval.1
      have hsub := ih (acc ++ [w]) rest (hchk.2 w hw_mem) (by simp at hlen; omega) hval.2
      simpa [List.append_assoc] using hsub

set_option maxRecDepth 8192 in
private theorem noNet4_3_le4 : noNet4_3 4 [] = true := by decide

/-- Lean-proved exact minimum leaf cost `L*(4, 3) >= 5`. -/
theorem leaf_lb_4_3 (net : List (Nat × Nat))
    (hval : net.all (validWire 4) = true) (hcorr : TopK01Correct 4 3 net) :
    5 ≤ net.length := by
  by_cases hle : net.length ≤ 4
  · exfalso
    have hfalse := noNet4_3_sound 4 [] net noNet4_3_le4 hle hval
    have htrue := checkTopK01Exhaustive_of_correct_aux 4 3 net hcorr
    simp only [List.nil_append, check4_3] at hfalse
    rw [htrue] at hfalse
    cases hfalse
  · omega

/-- Lean-proved exact minimum leaf cost `L*(4, 4) >= 5` (since sorting 4 implies top-3 of 4). -/
theorem leaf_lb_4_4 (net : List (Nat × Nat))
    (hval : net.all (validWire 4) = true) (hcorr : TopK01Correct 4 4 net) :
    5 ≤ net.length := by
  apply leaf_lb_4_3 net hval
  intro bs hlen
  have h4 := hcorr bs hlen
  have htake3 : ((applyNetBool net bs).take 4).take 3 = (applyNetBool net bs).take 3 := by
    rw [List.take_take]; rfl
  rw [← htake3, h4]
  unfold expectedTopKBool
  have hlen_c : countTrue bs ≤ 4 := by
    unfold countTrue
    have := List.count_le_length (a := true) (l := bs)
    omega
  have hcases : countTrue bs = 0 ∨ countTrue bs = 1 ∨ countTrue bs = 2 ∨ countTrue bs = 3 ∨ countTrue bs = 4 := by omega
  rcases hcases with h | h | h | h | h <;> (rw [h]; decide)

theorem leaf_ub_4_4 :
    validNetwork 4 5 [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] = true ∧
    TopK01Correct 4 4 [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] := by
  exact ⟨by decide, checkTopK01Exhaustive_sound 4 4 [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] (by decide)⟩

-- ============================================================================
-- 2. Lean-Proved Small Sorted-Pair Merger Costs (M*(1,1,2)=1, M*(2,2,3)=3)
-- ============================================================================

theorem merge_lb_1_1_2 (net : List (Nat × Nat)) (hcorr : MergeTopK01Correct 1 1 2 net) :
    1 ≤ net.length := by
  cases net with
  | nil =>
    have h := hcorr 0 1 (Nat.zero_le _) (Nat.le_refl _)
    have hne : (applyNetBool [] (List.replicate 0 true ++ List.replicate (1 - 0) false ++ List.replicate 1 true ++ List.replicate (1 - 1) false)).take 2 ≠ expectedTopKBool 2 (0 + 1) := by decide
    exact absurd h hne
  | cons _ _ => simp

theorem merge_ub_1_1_2 :
    checkMergeTopK01 1 1 2 [(0, 1)] = true := by decide

private def noMerge22_3 (fuel : Nat) (acc : List (Nat × Nat)) : Bool :=
  match fuel with
  | 0 => !checkMergeTopK01 2 2 3 acc
  | f + 1 =>
    !checkMergeTopK01 2 2 3 acc &&
    validWires4.all (fun w => noMerge22_3 f (acc ++ [w]))

private theorem checkMergeTopK01_of_correct (k1 k2 k : Nat) (net : List (Nat × Nat))
    (hcorr : MergeTopK01Correct k1 k2 k net) :
    checkMergeTopK01 k1 k2 k net = true := by
  simp only [checkMergeTopK01, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro c1 hc1 c2 hc2
  exact hcorr c1 c2 (by omega) (by omega)

private theorem noMerge22_3_sound (fuel : Nat) (acc net : List (Nat × Nat))
    (hchk : noMerge22_3 fuel acc = true)
    (hlen : net.length ≤ fuel)
    (hval : net.all (validWire 4) = true) :
    checkMergeTopK01 2 2 3 (acc ++ net) = false := by
  induction fuel generalizing acc net with
  | zero =>
    cases net with
    | nil =>
      simp only [List.append_nil]
      simpa [noMerge22_3] using hchk
    | cons _ _ => simp at hlen
  | succ f ih =>
    simp only [noMerge22_3, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
    cases net with
    | nil =>
      simp only [List.append_nil]
      exact hchk.1
    | cons w rest =>
      simp only [List.all_cons, Bool.and_eq_true] at hval
      have hw_mem := validWire_4_mem w hval.1
      have hsub := ih (acc ++ [w]) rest (hchk.2 w hw_mem) (by simp at hlen; omega) hval.2
      simpa [List.append_assoc] using hsub

private theorem noMerge22_3_le2 : noMerge22_3 2 [] = true := by decide

/-- Lean-proved exact minimum sorted-pair merger cost `M*(2, 2, 3) >= 3`. -/
theorem merge_lb_2_2_3 (net : List (Nat × Nat))
    (hval : net.all (validWire 4) = true) (hcorr : MergeTopK01Correct 2 2 3 net) :
    3 ≤ net.length := by
  by_cases hle : net.length ≤ 2
  · exfalso
    have hfalse := noMerge22_3_sound 2 [] net noMerge22_3_le2 hle hval
    have htrue := checkMergeTopK01_of_correct 2 2 3 net hcorr
    simp only [List.nil_append] at hfalse
    rw [htrue] at hfalse
    cases hfalse
  · omega

theorem merge_ub_2_2_3 :
    checkMergeTopK01 2 2 3 [(0, 2), (1, 3), (1, 2)] = true := by decide

theorem merge_ub_3_3_3 :
    checkMergeTopK01 3 3 3 [(0, 3), (2, 5), (2, 3), (1, 4), (1, 2)] = true := by decide

-- ============================================================================
-- 3. Bellman DP Lower-Bound Recurrence Soundness for `TopKCert` (Split-Merge)
-- ============================================================================

/-- Predicate selecting certificates in the classical split-merge / leaf / extractMax family. -/
def IsSplitMergeFamily : TopKCert → Prop
  | .leaf _ _ _ => True
  | .extractMax _ _ => True
  | .splitMerge l r _ _ => IsSplitMergeFamily l ∧ IsSplitMergeFamily r
  | .partitionMerge _ _ _ _ _ _ => False

/-- Bellman DP lower-bound certificate conditions connecting base leaf/merger
    lower bounds (`leafLB`, `mergeLB`) to a table `dp n k`. -/
structure BellmanDPLowerBound
    (leafLB : Nat → Nat → Nat)
    (mergeLB : Nat → Nat → Nat → Nat)
    (dp : Nat → Nat → Nat) : Prop where
  leaf_rule : ∀ w k, w ≤ 8 → k ≤ w → dp w k ≤ leafLB w k
  extract_rule : ∀ w k, k ≤ w → dp w k ≤ (extractMaxNet w k).length
  split_rule : ∀ n1 n2 k, k ≤ n1 + n2 →
    dp (n1 + n2) k ≤ dp n1 (min k n1) + dp n2 (min k n2) + mergeLB (min k n1) (min k n2) k

/-- **Master Bellman DP Soundness Theorem (`topKCert_dp_lower_bound`)**:
    Given ANY valid leaf lower-bound table `leafLB` and merger lower-bound table
    `mergeLB` satisfied by every valid leaf and sorted-pair merger, ANY checked
    `TopKCert` in the split-merge family has flattened comparator count
    `≥ dp c.width c.outK`.

    This formally connects verified base tables (Lean-proved for small widths,
    computational BFS for larger widths) to restricted certificate minima such as
    `35` for `O02-1 (16, 3)` and `102` for `O02-2 (32, 5)` — WITHOUT ever
    conflating restricted-certificate exhaustion with global optimality! -/
theorem topKCert_dp_lower_bound
    (leafLB : Nat → Nat → Nat)
    (mergeLB : Nat → Nat → Nat → Nat)
    (dp : Nat → Nat → Nat)
    (hdp : BellmanDPLowerBound leafLB mergeLB dp)
    (hleaf : ∀ w k wires, w ≤ 8 → k ≤ w → wires.all (validWire w) = true →
      TopK01Correct w k wires → leafLB w k ≤ wires.length)
    (hmerge : ∀ k1 k2 k mw, mw.all (validWire (k1 + k2)) = true →
      MergeTopK01Correct k1 k2 k mw → mergeLB k1 k2 k ≤ mw.length)
    (c : TopKCert)
    (hfam : IsSplitMergeFamily c)
    (hchk : c.check = true) :
    dp c.width c.outK ≤ c.flatten.length := by
  induction c with
  | leaf w k wires =>
    simp only [TopKCert.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hkw, hw8⟩, hvw⟩, hexh⟩
    simp only [TopKCert.width, TopKCert.outK, TopKCert.flatten, Nat.min_eq_left hkw]
    have h1 := hdp.leaf_rule w k hw8 hkw
    have h2 := hleaf w k wires hw8 hkw hvw (checkTopK01Exhaustive_sound w k wires hexh)
    omega
  | extractMax w k =>
    simp only [TopKCert.check, decide_eq_true_eq] at hchk
    simp only [TopKCert.width, TopKCert.outK, TopKCert.flatten, Nat.min_eq_left hchk]
    exact hdp.extract_rule w k hchk
  | splitMerge l r k mw ihl ihr =>
    simp only [IsSplitMergeFamily] at hfam
    simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hk, hk1⟩, hk2⟩, hlc⟩, hrc⟩, hmw⟩, hmchk⟩
    have hl_lb := ihl hfam.1 hlc
    have hr_lb := ihr hfam.2 hrc
    have hm_lb := hmerge l.outK r.outK (min k (l.width + r.width)) mw hmw
      (checkMergeTopK01_sound l.outK r.outK (min k (l.width + r.width)) mw hmchk)
    have hmin : min k (l.width + r.width) = k := Nat.min_eq_left hk
    rw [hmin] at hm_lb
    have hsplit := hdp.split_rule l.width r.width k hk
    rw [← hk1, ← hk2] at hsplit
    have hflat_len : (TopKCert.splitMerge l r k mw).flatten.length =
        l.flatten.length + r.flatten.length + mw.length := by
      simp [TopKCert.flatten, remapNet, List.length_append, List.length_map, Nat.add_assoc]
    simp only [TopKCert.width, TopKCert.outK, hmin, hflat_len]
    omega
  | partitionMerge _ _ _ _ _ _ =>
    cases hfam

end RaceToZero.O02RestrictedBound
