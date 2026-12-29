-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.ComparatorNetwork

/-!
# O02 Competitive v1 Formal Checker (`O02-1`, `O02-2`, `O02-3`)

Clean-room Apache-2.0 competitive top-`k` comparator-network challenge built on
`RaceToZero.Families.ComparatorNetwork` (pure core Lean 4.14.0; ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

Frozen registered cases:
- `O02-1`: `N = 16, k = 3` (bubble-select baseline: `42` compare-exchanges;
  search-discovered pruned split-merge candidate: `35` compare-exchanges, `-16.7%`).
- `O02-2`: `N = 32, k = 5` (bubble-select baseline: `145` compare-exchanges;
  search-discovered pruned split-merge candidate: `102` compare-exchanges, `-29.7%`).
- `O02-3`: `N = 64, k = 8` (bubble-select baseline: `476` compare-exchanges;
  search-discovered pruned split-merge candidate: `292` compare-exchanges, `-38.7%`).

Every wire satisfies `0 ≤ i < j < N`. Duplicate keys break deterministically by
smaller original input index (`TaggedItem` total order `itemGeDesc`). Soundness
for ALL inputs of arbitrary keys is established via Knuth's 0-1 Principle
(`applyNet_map_monotone`) combined with compositional `TopKCert.check_sound`.
-/

namespace RaceToZero.O02TopK

open RaceToZero.Families.ComparatorNetwork

structure O02CaseSpec where
  width : Nat
  topK : Nat
  maxComparators : Nat
  deriving Repr

def case1Spec : O02CaseSpec := ⟨16, 3, 256⟩
def case2Spec : O02CaseSpec := ⟨32, 5, 1024⟩
def case3Spec : O02CaseSpec := ⟨64, 8, 4096⟩

/-- Executable checker for a single O02 v1 case. -/
def checkO02Case (spec : O02CaseSpec) (net : List (Nat × Nat))
    (cert : TopKCert) (expectedCost : Nat) : Bool :=
  checkTopKCert spec.width spec.topK spec.maxComparators net cert expectedCost

/-- Soundness theorem for any O02 v1 case: acceptance proves valid wire bounds,
    exact compare-exchange count, universal 0-1 Top-K correctness, and universal
    monotone threshold correctness over ALL `TaggedItem` inputs (preserving
    duplicate keys and original-index tie-breaking). -/
theorem checkO02Case_sound (spec : O02CaseSpec) (net : List (Nat × Nat))
    (cert : TopKCert) (expectedCost : Nat)
    (h : checkO02Case spec net cert expectedCost = true) :
    validNetwork spec.width spec.maxComparators net = true ∧
    net.length = expectedCost ∧
    TopK01Correct spec.width (min spec.topK spec.width) net ∧
    (∀ (xs : List TaggedItem) (f : TaggedItem → Bool),
      xs.length = spec.width → IsMonotone f →
      ((applyNetDesc net xs).map f).take (min spec.topK spec.width) =
      expectedTopKBool (min spec.topK spec.width) (countTrue (xs.map f))) :=
  checkTopKCert_sound spec.width spec.topK spec.maxComparators net cert expectedCost h

-- ============================================================================
-- Frozen Baselines (Sequential Bubble-Selection Top-K)
-- ============================================================================

def case1BaselineCert : TopKCert := .extractMax 16 3
def case2BaselineCert : TopKCert := .extractMax 32 5
def case3BaselineCert : TopKCert := .extractMax 64 8

def case1BaselineNet : List (Nat × Nat) := case1BaselineCert.flatten
def case2BaselineNet : List (Nat × Nat) := case2BaselineCert.flatten
def case3BaselineNet : List (Nat × Nat) := case3BaselineCert.flatten

-- ============================================================================
-- Search-Discovered Pruned Split-Merge Top-K Candidates
-- ============================================================================

/-- Optimal 5-comparator 4-wire sorting leaf (`leaf 4 3` and `leaf 4 4`). -/
def leaf4Wires : List (Nat × Nat) :=
  [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]

/-- Pruned 5-comparator merger of two sorted top-3 blocks into top-3. -/
def merge33to3 : List (Nat × Nat) :=
  [(0, 3), (2, 5), (2, 3), (1, 4), (1, 2)]

/-- Pruned 8-comparator merger of two sorted 4-blocks into top-5. -/
def merge44to5 : List (Nat × Nat) :=
  [(0, 4), (2, 6), (2, 4), (1, 5), (3, 7), (3, 5), (1, 2), (3, 4)]

/-- Pruned 10-comparator merger of two sorted top-5 blocks into top-5. -/
def merge55to5 : List (Nat × Nat) :=
  [(0, 5), (4, 9), (4, 5), (2, 7), (2, 4), (1, 6), (3, 8), (3, 6), (1, 2), (3, 4)]

/-- Pruned 9-comparator merger of two sorted 4-blocks into sorted 8-block. -/
def merge44to8 : List (Nat × Nat) :=
  [(0, 4), (2, 6), (2, 4), (1, 5), (3, 7), (3, 5), (1, 2), (3, 4), (5, 6)]

/-- Pruned 20-comparator merger of two sorted top-8 blocks into top-8. -/
def merge88to8 : List (Nat × Nat) :=
  [(0, 8), (4, 12), (4, 8), (2, 10), (6, 14), (6, 10), (2, 4), (6, 8),
   (1, 9), (5, 13), (5, 9), (3, 11), (7, 15), (7, 11), (3, 5), (7, 9),
   (1, 2), (3, 4), (5, 6), (7, 8)]

def leaf4_3Cert : TopKCert := .leaf 4 3 leaf4Wires
def leaf4_4Cert : TopKCert := .leaf 4 4 leaf4Wires

def block8_3Cert : TopKCert := .splitMerge leaf4_3Cert leaf4_3Cert 3 merge33to3
def case1ImprovedCert : TopKCert := .splitMerge block8_3Cert block8_3Cert 3 merge33to3

def block8_5Cert : TopKCert := .splitMerge leaf4_4Cert leaf4_4Cert 5 merge44to5
def block16_5Cert : TopKCert := .splitMerge block8_5Cert block8_5Cert 5 merge55to5
def case2ImprovedCert : TopKCert := .splitMerge block16_5Cert block16_5Cert 5 merge55to5

def block8_8Cert : TopKCert := .splitMerge leaf4_4Cert leaf4_4Cert 8 merge44to8
def block16_8Cert : TopKCert := .splitMerge block8_8Cert block8_8Cert 8 merge88to8
def block32_8Cert : TopKCert := .splitMerge block16_8Cert block16_8Cert 8 merge88to8
def case3ImprovedCert : TopKCert := .splitMerge block32_8Cert block32_8Cert 8 merge88to8

def case1ImprovedNet : List (Nat × Nat) := case1ImprovedCert.flatten
def case2ImprovedNet : List (Nat × Nat) := case2ImprovedCert.flatten
def case3ImprovedNet : List (Nat × Nat) := case3ImprovedCert.flatten

-- ============================================================================
-- Compositional Helper Lemmas (avoids redundant kernel re-evaluation!)
-- ============================================================================

private theorem flatten_length_splitMerge (l r : TopKCert) (k : Nat) (mw : List (Nat × Nat)) :
    (TopKCert.splitMerge l r k mw).flatten.length = l.flatten.length + r.flatten.length + mw.length := by
  simp [TopKCert.flatten, remapNet, List.length_append, List.length_map, Nat.add_assoc]

private theorem checkTopKCert_of_parts (n k maxComps : Nat) (cert : TopKCert) (expectedCost : Nat)
    (hw : cert.width = n)
    (hk : cert.outK = min k n)
    (hlen : cert.flatten.length = expectedCost)
    (hmax : expectedCost ≤ maxComps)
    (hchk : cert.check = true) :
    checkTopKCert n k maxComps cert.flatten cert expectedCost = true := by
  simp only [checkTopKCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hw, hk⟩, trivial⟩, hlen⟩, by omega⟩, hchk⟩

private theorem splitMerge_check_of_parts (l r : TopKCert) (k : Nat) (mw : List (Nat × Nat))
    (hk : k ≤ l.width + r.width)
    (hk1 : l.outK = min k l.width)
    (hk2 : r.outK = min k r.width)
    (hl : l.check = true)
    (hr : r.check = true)
    (hmw : mw.all (validWire (l.outK + r.outK)) = true)
    (hm : checkMergeTopK01 l.outK r.outK (min k (l.width + r.width)) mw = true) :
    (TopKCert.splitMerge l r k mw).check = true := by
  simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hk, hk1⟩, hk2⟩, hl⟩, hr⟩, hmw⟩, hm⟩

-- Leaf & merge gadget checks (verified ONCE each via `decide`!).
private theorem leaf4_3_check : leaf4_3Cert.check = true := by decide
private theorem leaf4_4_check : leaf4_4Cert.check = true := by decide
private theorem merge33to3_valid : merge33to3.all (validWire 6) = true := by decide
private theorem merge33to3_check : checkMergeTopK01 3 3 3 merge33to3 = true := by decide
private theorem merge44to5_valid : merge44to5.all (validWire 8) = true := by decide
private theorem merge44to5_check : checkMergeTopK01 4 4 5 merge44to5 = true := by decide
private theorem merge55to5_valid : merge55to5.all (validWire 10) = true := by decide
private theorem merge55to5_check : checkMergeTopK01 5 5 5 merge55to5 = true := by decide
private theorem merge44to8_valid : merge44to8.all (validWire 8) = true := by decide
private theorem merge44to8_check : checkMergeTopK01 4 4 8 merge44to8 = true := by decide
private theorem merge88to8_valid : merge88to8.all (validWire 16) = true := by decide
set_option maxRecDepth 4096 in
private theorem merge88to8_check : checkMergeTopK01 8 8 8 merge88to8 = true := by decide

-- Exact extractMax comparator count formula: sum_{p=0}^{k-1} (n - p - 1).
private theorem extractMaxNet_length (n k : Nat) (hk : k ≤ n) :
    (extractMaxNet n k).length = ((List.range k).map (fun p => n - p - 1)).foldl (· + ·) 0 := by
  unfold extractMaxNet
  rw [Nat.min_eq_left hk]
  have haux : ∀ (xs : List Nat) (acc : Nat),
      acc + (xs.flatMap (fun pos => extractPass pos n)).length =
      (xs.map (fun p => n - p - 1)).foldl (· + ·) acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.foldl_cons]
      have hlen_pass : (extractPass x n).length = n - x - 1 := by
        simp [extractPass]
      rw [hlen_pass, ← Nat.add_assoc]
      exact ih (acc + (n - x - 1))
  simpa using haux (List.range k) 0

-- ============================================================================
-- Exported Concrete Theorems (Baselines, Improved Candidates, Negative Checks)
-- ============================================================================

theorem o02_v1_case1_baseline :
    checkO02Case case1Spec case1BaselineNet case1BaselineCert 42 = true := by
  apply checkTopKCert_of_parts 16 3 256 case1BaselineCert 42 rfl rfl
  · change (extractMaxNet 16 3).length = 42
    rw [extractMaxNet_length 16 3 (by omega)]; decide
  · omega
  · decide

theorem o02_v1_case2_baseline :
    checkO02Case case2Spec case2BaselineNet case2BaselineCert 145 = true := by
  apply checkTopKCert_of_parts 32 5 1024 case2BaselineCert 145 rfl rfl
  · change (extractMaxNet 32 5).length = 145
    rw [extractMaxNet_length 32 5 (by omega)]; decide
  · omega
  · decide

theorem o02_v1_case3_baseline :
    checkO02Case case3Spec case3BaselineNet case3BaselineCert 476 = true := by
  apply checkTopKCert_of_parts 64 8 4096 case3BaselineCert 476 rfl rfl
  · change (extractMaxNet 64 8).length = 476
    rw [extractMaxNet_length 64 8 (by omega)]; decide
  · omega
  · decide

private theorem block8_3_check : block8_3Cert.check = true := by
  simp only [block8_3Cert, TopKCert.check, TopKCert.width, TopKCert.outK, leaf4_3Cert,
    leaf4_3_check, merge33to3_valid, merge33to3_check]
  rfl

private theorem leaf4_3_len : leaf4_3Cert.flatten.length = 5 := rfl
private theorem leaf4_4_len : leaf4_4Cert.flatten.length = 5 := rfl

theorem o02_v1_case1_improved :
    checkO02Case case1Spec case1ImprovedNet case1ImprovedCert 35 = true := by
  apply checkTopKCert_of_parts 16 3 256 case1ImprovedCert 35 rfl rfl
  · simp [case1ImprovedCert, block8_3Cert, flatten_length_splitMerge, leaf4_3_len, merge33to3]
  · omega
  · simp only [case1ImprovedCert, TopKCert.check, TopKCert.width, TopKCert.outK, block8_3Cert,
      leaf4_3Cert, block8_3_check, merge33to3_valid, merge33to3_check]
    rfl

private theorem block8_5_check : block8_5Cert.check = true := by
  simp only [block8_5Cert, TopKCert.check, TopKCert.width, TopKCert.outK, leaf4_4Cert,
    leaf4_4_check, merge44to5_valid, merge44to5_check]
  rfl

private theorem block16_5_check : block16_5Cert.check = true := by
  simp only [block16_5Cert, TopKCert.check, TopKCert.width, TopKCert.outK, block8_5Cert,
    leaf4_4Cert, block8_5_check, merge55to5_valid, merge55to5_check]
  rfl

theorem o02_v1_case2_improved :
    checkO02Case case2Spec case2ImprovedNet case2ImprovedCert 102 = true := by
  apply checkTopKCert_of_parts 32 5 1024 case2ImprovedCert 102 rfl rfl
  · simp [case2ImprovedCert, block16_5Cert, block8_5Cert,
      flatten_length_splitMerge, leaf4_4_len, merge44to5, merge55to5]
  · omega
  · simp only [case2ImprovedCert, TopKCert.check, TopKCert.width, TopKCert.outK,
      block16_5Cert, block8_5Cert, leaf4_4Cert, block16_5_check, merge55to5_valid, merge55to5_check]
    rfl

private theorem block8_8_check : block8_8Cert.check = true :=
  splitMerge_check_of_parts leaf4_4Cert leaf4_4Cert 8 merge44to8
    (by decide) rfl rfl leaf4_4_check leaf4_4_check merge44to8_valid merge44to8_check

private theorem block16_8_check : block16_8Cert.check = true :=
  splitMerge_check_of_parts block8_8Cert block8_8Cert 8 merge88to8
    (by decide) rfl rfl block8_8_check block8_8_check merge88to8_valid merge88to8_check

private theorem block32_8_check : block32_8Cert.check = true :=
  splitMerge_check_of_parts block16_8Cert block16_8Cert 8 merge88to8
    (by decide) rfl rfl block16_8_check block16_8_check merge88to8_valid merge88to8_check

theorem o02_v1_case3_improved :
    checkO02Case case3Spec case3ImprovedNet case3ImprovedCert 292 = true := by
  apply checkTopKCert_of_parts 64 8 4096 case3ImprovedCert 292 rfl rfl
  · simp [case3ImprovedCert, block32_8Cert, block16_8Cert, block8_8Cert,
      flatten_length_splitMerge, leaf4_4_len, merge44to8, merge88to8]
  · omega
  · exact splitMerge_check_of_parts block32_8Cert block32_8Cert 8 merge88to8
      (by decide) rfl rfl block32_8_check block32_8_check merge88to8_valid merge88to8_check

theorem o02_v1_strict_improvement :
    35 < 42 ∧ 102 < 145 ∧ 292 < 476 ∧ (35 + 102 + 292 < 42 + 145 + 476) := by
  omega

-- Duplicate-key original-index tie-breaking concrete verification on `case1ImprovedNet`:
-- All 16 elements have equal key `7`, tagged with `origIdx = 0..15`; top 3 MUST be
-- `(7, 0), (7, 1), (7, 2)` in exact order!
set_option maxRecDepth 4096 in
theorem o02_v1_case1_duplicate_tiebreak :
    let inp := (List.range 16).map (fun i => TaggedItem.mk 7 i)
    (applyNetDesc case1ImprovedNet inp).take 3 =
      [TaggedItem.mk 7 0, TaggedItem.mk 7 1, TaggedItem.mk 7 2] := by
  decide

-- Negative / adversarial rejections kernel-checked via `decide`.

theorem o02_v1_rejects_missing_wire :
    checkMergeTopK01 3 3 3 [(0, 3), (2, 5), (2, 3), (1, 4)] = false := by
  decide

theorem o02_v1_rejects_swapped_wire :
    validWire 16 (3, 0) = false := by
  decide

theorem o02_v1_rejects_oob_wire :
    validWire 16 (0, 16) = false := by
  decide

theorem o02_v1_rejects_unsorted_boundary :
    checkTopK01Exhaustive 4 3 [(0, 1), (2, 3), (0, 2), (1, 3)] = false := by
  decide

-- Non-contiguous strided even/odd partitionMerge example on 8 wires (top-3):
-- Left wires [0, 2, 4, 6] and right wires [1, 3, 5, 7] use `leaf4_3Cert`,
-- yielding interleaved survivors [0, 1, 2, 3, 4, 5] merged in 5 comparators!
def mergeStrided33to3 : List (Nat × Nat) :=
  [(0, 1), (2, 3), (4, 5), (1, 4), (1, 2)]

def strided8_3Cert : TopKCert :=
  .partitionMerge [0, 2, 4, 6] [1, 3, 5, 7] leaf4_3Cert leaf4_3Cert 3 mergeStrided33to3

theorem o02_v1_strided_partition_merge_sound :
    checkTopKCert 8 3 32 strided8_3Cert.flatten strided8_3Cert 15 = true := by
  decide

end RaceToZero.O02TopK
