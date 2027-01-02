-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Exact Sequential BPE Merge-Rule Table Synthesis (`ExhaustiveMergeTable`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for optimal
sequential bottom-up Byte-Pair Encoding (BPE) merge-rule table synthesis
`R = [(a_0, b_0 -> base + 0), ..., (a_{k-1}, b_{k-1} -> base + k - 1)]`
(APX-hard even on unary alphabets).

Verifies:
1. Valid specification (`0 < baseVocabSize`, `0 < corpus.length`, all corpus symbols `< baseVocabSize`).
2. Table length `rules.length ≤ maxMerges`.
3. Acyclic rule legality: rule `i` (`(a_i, b_i) -> baseVocabSize + i`) uses only
   previously defined symbols `a_i < baseVocabSize + i` and `b_i < baseVocabSize + i`.
4. Exact deterministic left-to-right non-overlapping exhaustive rewrite simulation across
   every corpus document `s_j`, yielding exact final token count
   `∑_j (applyRules baseVocabSize rules s_j).length = claimedCost ≤ maxCost`.
-/

namespace RaceToZero.Families.ExhaustiveMergeTable

/-- Specification of an `ExhaustiveMergeTable` instance. -/
structure MergeTableSpec where
  baseVocabSize : Nat
  maxMerges : Nat
  corpus : List (List Nat)
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Deterministic left-to-right non-overlapping exhaustive application of `(a, b) -> c`. -/
def applyOneMerge (a b c : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == a && y == b then
      c :: applyOneMerge a b c rest
    else
      x :: applyOneMerge a b c (y :: rest)

/-- Applying a merge rule never increases sequence length. -/
theorem applyOneMerge_length_le (a b c : Nat) (seq : List Nat) :
    (applyOneMerge a b c seq).length ≤ seq.length := by
  match seq with
  | [] => simp [applyOneMerge]
  | [_] => simp [applyOneMerge]
  | x :: y :: rest =>
    simp only [applyOneMerge]
    split
    · have ih := applyOneMerge_length_le a b c rest
      simp only [List.length_cons] at ih ⊢; omega
    · have ih := applyOneMerge_length_le a b c (y :: rest)
      simp only [List.length_cons] at ih ⊢; omega

/-- Sequentially apply all merge rules starting from new token ID `nextId`. -/
def applyRulesAux (nextId : Nat) : List (Nat × Nat) → List Nat → List Nat
  | [], seq => seq
  | (a, b) :: rest, seq =>
    applyRulesAux (nextId + 1) rest (applyOneMerge a b nextId seq)

/-- Apply full BPE merge table `rules` to `seq` over base alphabet `0..baseVocabSize-1`. -/
def applyRules (baseVocabSize : Nat) (rules : List (Nat × Nat)) (seq : List Nat) : List Nat :=
  applyRulesAux baseVocabSize rules seq

/-- Boolean acyclicity check: rule `i` only uses symbols `< nextId + i`. -/
def checkRulesValidAux (nextId : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    decide (a < nextId) && decide (b < nextId) && checkRulesValidAux (nextId + 1) rest

/-- Propositional acyclicity predicate for a sequential BPE merge table. -/
def RulesValid (nextId : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => a < nextId ∧ b < nextId ∧ RulesValid (nextId + 1) rest

private theorem checkRulesValidAux_sound (nextId : Nat) (rules : List (Nat × Nat))
    (h : checkRulesValidAux nextId rules = true) :
    RulesValid nextId rules := by
  induction rules generalizing nextId with
  | nil => trivial
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    simp only [checkRulesValidAux, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, ih (nextId + 1) h.2⟩

/-- Exact total final token count across all corpus sequences after applying `rules`. -/
def totalAppliedLength (baseVocabSize : Nat) (rules : List (Nat × Nat)) : List (List Nat) → Nat
  | [] => 0
  | s :: ss => (applyRules baseVocabSize rules s).length + totalAppliedLength baseVocabSize rules ss

/-- Executable pure-core verifier for `ExhaustiveMergeTable`. -/
def checkExhaustiveMergeTable
    (spec : MergeTableSpec)
    (rules : List (Nat × Nat))
    (claimedCost : Nat) : Bool :=
  decide (0 < spec.baseVocabSize) &&
  decide (0 < spec.corpus.length) &&
  spec.corpus.all (fun s => s.all (fun ch => decide (ch < spec.baseVocabSize))) &&
  decide (rules.length ≤ spec.maxMerges) &&
  checkRulesValidAux spec.baseVocabSize rules &&
  decide (claimedCost ≤ spec.maxCost) &&
  (totalAppliedLength spec.baseVocabSize rules spec.corpus == claimedCost)

/--
**Master Soundness Theorem (`checkExhaustiveMergeTable_sound`):**
Whenever `checkExhaustiveMergeTable spec rules claimedCost = true`, ALL of the following hold:
1. Valid spec (`0 < baseVocabSize`, `0 < corpus.length`, every corpus symbol `< baseVocabSize`).
2. `rules.length ≤ spec.maxMerges`.
3. `RulesValid spec.baseVocabSize rules` (strict bottom-up acyclicity: every rule `(a_i, b_i)`
   references only base symbols or previously merged IDs `< baseVocabSize + i`).
4. Exact rewrite token count: `totalAppliedLength spec.baseVocabSize rules spec.corpus = claimedCost`
   and `claimedCost ≤ spec.maxCost`.
-/
theorem checkExhaustiveMergeTable_sound
    (spec : MergeTableSpec)
    (rules : List (Nat × Nat))
    (claimedCost : Nat)
    (h : checkExhaustiveMergeTable spec rules claimedCost = true) :
    0 < spec.baseVocabSize ∧
    0 < spec.corpus.length ∧
    (∀ s ∈ spec.corpus, ∀ ch ∈ s, ch < spec.baseVocabSize) ∧
    rules.length ≤ spec.maxMerges ∧
    RulesValid spec.baseVocabSize rules ∧
    totalAppliedLength spec.baseVocabSize rules spec.corpus = claimedCost ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkExhaustiveMergeTable at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hBase, hCorp⟩, hSym⟩, hLen⟩, hValid⟩, hMax⟩, hCost⟩
  exact ⟨hBase, hCorp, hSym, hLen, checkRulesValidAux_sound _ _ hValid, hCost, hMax⟩

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- Classic unary/binary BPE suboptimality example:
    corpus = [[0,0,0,0,0,0,0,0]], baseVocab = 1, maxMerges = 3.
    Empty table -> 8 tokens.
    Chain [(0,0)->1, (1,1)->2, (2,2)->3] -> 1 token! -/
private def exMergeSpec : MergeTableSpec :=
  { baseVocabSize := 1
    maxMerges := 3
    corpus := [[0, 0, 0, 0, 0, 0, 0, 0]]
    maxCost := 10 }

private def exMergeBase : List (Nat × Nat) := [(0, 0)]
private def exMergeOpt : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2)]
private def exMergeForwardRef : List (Nat × Nat) := [(0, 1)]
private def exMergeTooLong : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 3)]

theorem ex_merge_base_verified : checkExhaustiveMergeTable exMergeSpec exMergeBase 4 = true := by decide
theorem ex_merge_opt_verified : checkExhaustiveMergeTable exMergeSpec exMergeOpt 1 = true := by decide
theorem ex_merge_fwdref_rejected : checkExhaustiveMergeTable exMergeSpec exMergeForwardRef 8 = false := by decide
theorem ex_merge_toolong_rejected : checkExhaustiveMergeTable exMergeSpec exMergeTooLong 1 = false := by decide

end RaceToZero.Families.ExhaustiveMergeTable
