-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Exact Tokenization Vocabulary Cover (`DirectVocabCover`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for optimal
vocabulary selection `V` (`|V| ≤ K`, inapproximable to `M^{1-ε}` unless P = NP)
coupled with exact multi-document corpus segmentation (ConvexTok / MinGram).

Base alphabet symbols `0 .. baseVocabSize - 1` are always available as 1-symbol
tokens. Candidate multi-symbol tokens `candidates[0 .. M-1]` are addressed by
token ID `baseVocabSize + c_idx`. A candidate plan chooses a duplicate-free
subset `selected ⊆ {0..M-1}` with `selected.length ≤ maxSelected` and an
explicit token-ID segmentation `segmentations[j]` for every corpus document
`corpus[j]`:
1. Every token ID in `segmentations[j]` is either `< baseVocabSize` or
   `baseVocabSize + c` with `c ∈ selected`.
2. Decoding and concatenating `segmentations[j]` reproduces `corpus[j]` **exact
   symbol-for-symbol**.
3. Exact total integer token count `∑_j segmentations[j].length = claimedCost ≤ maxCost`.
-/

namespace RaceToZero.Families.DirectVocabCover

/-- Specification of a `DirectVocabCover` instance. -/
structure VocabCoverSpec where
  baseVocabSize : Nat
  candidates : List (List Nat)
  maxSelected : Nat
  corpus : List (List Nat)
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate vocabulary selection + explicit per-document token-ID segmentations. -/
structure VocabCoverPlan where
  selected : List Nat
  segmentations : List (List Nat)
  deriving Repr, BEq, DecidableEq

/-- Membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

theorem memNat_eq_true_iff (x : Nat) (xs : List Nat) :
    memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Duplicate-free check on `List Nat`. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && nodupNat xs

theorem nodupNat_sound (xs : List Nat) (h : nodupNat xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro y hy heq
    subst heq
    have hmem : memNat x xs = true := (memNat_eq_true_iff x xs).mpr hy
    rw [h.1] at hmem
    contradiction

/-- Check whether token ID `tid` is authorized by `baseVocabSize` and `selected`. -/
def tokenAllowed (baseVocabSize : Nat) (selected : List Nat) (tid : Nat) : Bool :=
  if tid < baseVocabSize then true
  else memNat (tid - baseVocabSize) selected

/-- Decode a single token ID into its underlying base-symbol sequence. -/
def decodeToken (baseVocabSize : Nat) (candArr : Array (List Nat)) (tid : Nat) : List Nat :=
  if tid < baseVocabSize then [tid]
  else candArr.getD (tid - baseVocabSize) []

/-- Decode an entire token-ID segmentation by exact concatenation. -/
def decodeSeg (baseVocabSize : Nat) (candArr : Array (List Nat)) : List Nat → List Nat
  | [] => []
  | t :: ts => decodeToken baseVocabSize candArr t ++ decodeSeg baseVocabSize candArr ts

/-- Check all document segmentations pairwise against the corpus. -/
def checkDocsAux (baseVocabSize : Nat) (candArr : Array (List Nat)) (selected : List Nat) :
    List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | doc :: docs, seg :: segs =>
    seg.all (fun tid => tokenAllowed baseVocabSize selected tid) &&
    (decodeSeg baseVocabSize candArr seg == doc) &&
    checkDocsAux baseVocabSize candArr selected docs segs
  | _, _ => false

/-- Exact total token count across all document segmentations. -/
def totalSegTokens : List (List Nat) → Nat
  | [] => 0
  | seg :: segs => seg.length + totalSegTokens segs

/-- Propositional validity of all corpus document segmentations. -/
def DocsCoverValid (baseVocabSize : Nat) (candArr : Array (List Nat)) (selected : List Nat) :
    List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | doc :: docs, seg :: segs =>
    (∀ tid ∈ seg, tid < baseVocabSize ∨ (baseVocabSize ≤ tid ∧ (tid - baseVocabSize) ∈ selected)) ∧
    decodeSeg baseVocabSize candArr seg = doc ∧
    DocsCoverValid baseVocabSize candArr selected docs segs
  | _, _ => False

private theorem checkDocsAux_sound
    (baseVocabSize : Nat) (candArr : Array (List Nat)) (selected : List Nat)
    (docs segs : List (List Nat))
    (h : checkDocsAux baseVocabSize candArr selected docs segs = true) :
    docs.length = segs.length ∧ DocsCoverValid baseVocabSize candArr selected docs segs := by
  induction docs generalizing segs with
  | nil =>
    cases segs with
    | nil => exact ⟨rfl, trivial⟩
    | cons _ _ => simp [checkDocsAux] at h
  | cons doc drest ih =>
    cases segs with
    | nil => simp [checkDocsAux] at h
    | cons seg srest =>
      simp only [checkDocsAux, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hAll, hDec⟩, hRest⟩
      have ⟨hlen, hval⟩ := ih srest hRest
      refine ⟨by simp [hlen], ?_, hDec, hval⟩
      intro tid htid
      have ht := hAll tid htid
      unfold tokenAllowed at ht
      by_cases hlt : tid < baseVocabSize
      · exact Or.inl hlt
      · simp only [hlt, ↓reduceIte] at ht
        exact Or.inr ⟨Nat.le_of_not_lt hlt, (memNat_eq_true_iff _ selected).mp ht⟩

/-- Executable pure-core verifier for `DirectVocabCover`. -/
def checkDirectVocabCover
    (spec : VocabCoverSpec)
    (plan : VocabCoverPlan)
    (claimedCost : Nat) : Bool :=
  let candArr := spec.candidates.toArray
  decide (0 < spec.baseVocabSize) &&
  decide (0 < spec.corpus.length) &&
  spec.candidates.all (fun c => decide (0 < c.length) && c.all (fun ch => decide (ch < spec.baseVocabSize))) &&
  spec.corpus.all (fun doc => doc.all (fun ch => decide (ch < spec.baseVocabSize))) &&
  nodupNat plan.selected &&
  decide (plan.selected.length ≤ spec.maxSelected) &&
  plan.selected.all (fun idx => decide (idx < spec.candidates.length)) &&
  checkDocsAux spec.baseVocabSize candArr plan.selected spec.corpus plan.segmentations &&
  decide (claimedCost ≤ spec.maxCost) &&
  (totalSegTokens plan.segmentations == claimedCost)

/--
**Master Soundness Theorem (`checkDirectVocabCover_sound`):**
Whenever `checkDirectVocabCover spec plan claimedCost = true`, ALL of the following hold:
1. Valid spec (`0 < baseVocabSize`, `0 < corpus.length`).
2. `plan.selected.Nodup`, `plan.selected.length ≤ spec.maxSelected`, and every selected candidate
   index is `< spec.candidates.length`.
3. `plan.segmentations.length = spec.corpus.length` and `DocsCoverValid`: every token ID in every
   document segmentation is authorized by `baseVocab ∪ selected`, and exact token concatenation
   equals the original corpus document symbol-for-symbol.
4. Exact token count: `totalSegTokens plan.segmentations = claimedCost ≤ spec.maxCost`.
-/
theorem checkDirectVocabCover_sound
    (spec : VocabCoverSpec)
    (plan : VocabCoverPlan)
    (claimedCost : Nat)
    (h : checkDirectVocabCover spec plan claimedCost = true) :
    0 < spec.baseVocabSize ∧
    0 < spec.corpus.length ∧
    plan.selected.Nodup ∧
    plan.selected.length ≤ spec.maxSelected ∧
    (∀ idx ∈ plan.selected, idx < spec.candidates.length) ∧
    spec.corpus.length = plan.segmentations.length ∧
    DocsCoverValid spec.baseVocabSize spec.candidates.toArray plan.selected spec.corpus plan.segmentations ∧
    totalSegTokens plan.segmentations = claimedCost ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkDirectVocabCover at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBase, hCorp⟩, _⟩, _⟩, hNd⟩, hK⟩, hIdx⟩, hDocs⟩, hMax⟩, hCost⟩
  have ⟨hLen, hCov⟩ := checkDocsAux_sound spec.baseVocabSize spec.candidates.toArray
    plan.selected spec.corpus plan.segmentations hDocs
  exact ⟨hBase, hCorp, nodupNat_sound _ hNd, hK, hIdx, hLen, hCov, hCost, hMax⟩

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- Alphabet {0,1,2}, 3 candidates: c0=[0,1], c1=[0,1,2], c2=[1,2], K=1.
    Corpus: [[0,1,2,0,1,2], [0,1,2,1,2]]. -/
private def exVocabSpec : VocabCoverSpec :=
  { baseVocabSize := 3
    candidates := [[0, 1], [0, 1, 2], [1, 2]]
    maxSelected := 1
    corpus := [[0, 1, 2, 0, 1, 2], [0, 1, 2, 1, 2]]
    maxCost := 15 }

/-- Baseline: selects c0=[0,1] (tok 3). Segs: [3,2,3,2] (4) + [3,2,1,2] (4) = 8 tokens. -/
private def exVocabBase : VocabCoverPlan :=
  { selected := [0], segmentations := [[3, 2, 3, 2], [3, 2, 1, 2]] }

/-- Optimized: selects c1=[0,1,2] (tok 4). Segs: [4,4] (2) + [4,1,2] (3) = 5 tokens. -/
private def exVocabOpt : VocabCoverPlan :=
  { selected := [1], segmentations := [[4, 4], [4, 1, 2]] }

/-- Invalid: uses unselected token 5 (c2) when only c1 is selected. -/
private def exVocabUnselected : VocabCoverPlan :=
  { selected := [1], segmentations := [[4, 4], [4, 5]] }

/-- Invalid: wrong concatenation on doc 0. -/
private def exVocabBadConcat : VocabCoverPlan :=
  { selected := [1], segmentations := [[4, 0, 1], [4, 1, 2]] }

theorem ex_vocab_base_verified : checkDirectVocabCover exVocabSpec exVocabBase 8 = true := by decide
theorem ex_vocab_opt_verified : checkDirectVocabCover exVocabSpec exVocabOpt 5 = true := by decide
theorem ex_vocab_unselected_rejected : checkDirectVocabCover exVocabSpec exVocabUnselected 4 = false := by decide
theorem ex_vocab_bad_concat_rejected : checkDirectVocabCover exVocabSpec exVocabBadConcat 6 = false := by decide

end RaceToZero.Families.DirectVocabCover
