-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Document-Boundary-Aware Attention FLOP Bin Packing (`AttnFLOPBinPack`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for exact
document-boundary-aware sequence packing + truncation minimizing quadratic
attention FLOPs, padding waste, truncation penalty, and active bin count
(SPFHP / FCP / balance-aware & multimodal packing).

Given `N` documents with lengths `docLens[d] > 0` and truncation limits
`maxTrunc[d] < docLens[d]`, `B` bins of token capacity `binCap`, optional
per-bin quadratic load cap `maxBinQuadLoad` (active when `> 0`), and integer
objective weights `(alpha, beta, gamma, binPenalty)`:

A candidate plan assigns every document `d < N` to a bin `binOf[d] < B` and a
truncation `trunc[d] ≤ maxTrunc[d]`, yielding effective length
`effLen(d) = docLens[d] - trunc[d] ≥ 1`.
For every bin `b < B`:
- `binUsed(b) = ∑_{d : binOf[d] = b} effLen(d) ≤ binCap`
- `binQuadLoad(b) = ∑_{d : binOf[d] = b} effLen(d)^2` (if `maxBinQuadLoad > 0`, `≤ maxBinQuadLoad`)
- `binActive(b) ↔ 0 < binUsed(b)` (equivalently at least one document is assigned to `b`).

Exact total integer cost:
`alpha * ∑_b binQuadLoad(b) + beta * ∑_{b active} (binCap - binUsed(b)) + gamma * ∑_d trunc[d] + binPenalty * activeBins`.
-/

namespace RaceToZero.Families.AttnFLOPBinPack

/-- Specification of an `AttnFLOPBinPack` instance. -/
structure AttnBinPackSpec where
  numDocs : Nat
  numBins : Nat
  binCap : Nat
  docLens : List Nat
  maxTrunc : List Nat
  maxBinQuadLoad : Nat
  alpha : Nat
  beta : Nat
  gamma : Nat
  binPenalty : Nat
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate packing and truncation plan. -/
structure AttnBinPackPlan where
  binOf : List Nat
  trunc : List Nat
  deriving Repr, BEq, DecidableEq

/-- Boolean universal quantifier over `0 .. n - 1`. -/
def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allNat k p && p k

theorem allNat_sound (n : Nat) (p : Nat → Bool) (h : allNat n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < k
    · exact ih h.1 i hlt
    · have heq : i = k := by omega
      subst heq; exact h.2

/-- Effective length of document `d` after truncation. -/
def effLen (docLens truncArr : Array Nat) (d : Nat) : Nat :=
  docLens.getD d 0 - truncArr.getD d 0

/-- Token usage of bin `b` summed over documents `0 .. k - 1`. -/
def binUsedAux (docLens binOf truncArr : Array Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := binUsedAux docLens binOf truncArr b k
    if binOf.getD k 0 == b then rest + effLen docLens truncArr k else rest

/-- Total token usage of bin `b`. -/
def binUsed (spec : AttnBinPackSpec) (plan : AttnBinPackPlan) (b : Nat) : Nat :=
  binUsedAux spec.docLens.toArray plan.binOf.toArray plan.trunc.toArray b spec.numDocs

/-- Quadratic attention FLOP sum of bin `b` over documents `0 .. k - 1`. -/
def binQuadAux (docLens binOf truncArr : Array Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := binQuadAux docLens binOf truncArr b k
    if binOf.getD k 0 == b then
      let l := effLen docLens truncArr k
      rest + l * l
    else rest

/-- Total quadratic attention FLOP load of bin `b`. -/
def binQuadLoad (spec : AttnBinPackSpec) (plan : AttnBinPackPlan) (b : Nat) : Nat :=
  binQuadAux spec.docLens.toArray plan.binOf.toArray plan.trunc.toArray b spec.numDocs

/-- Total truncation across documents `0 .. k - 1`. -/
def sumTruncAux (truncArr : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTruncAux truncArr k + truncArr.getD k 0

/-- Sum of `binQuadLoad`, padding `(binCap - used)` over active bins, and active bin count
    for bins `0 .. k - 1`. Returns `(quadSum, padSum, activeCount)`. -/
def binTotalsAux
    (spec : AttnBinPackSpec) (plan : AttnBinPackPlan) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | k + 1 =>
    let (q, p, a) := binTotalsAux spec plan k
    let used := binUsed spec plan k
    let ql := binQuadLoad spec plan k
    if 0 < used then
      (q + ql, p + (spec.binCap - used), a + 1)
    else
      (q, p, a)

/-- Exact total integer objective cost for a candidate `AttnBinPackPlan`. -/
def totalPackCost (spec : AttnBinPackSpec) (plan : AttnBinPackPlan) : Nat :=
  let (quadSum, padSum, activeBins) := binTotalsAux spec plan spec.numBins
  let truncSum := sumTruncAux plan.trunc.toArray spec.numDocs
  spec.alpha * quadSum + spec.beta * padSum + spec.gamma * truncSum + spec.binPenalty * activeBins

/-- Executable pure-core verifier for `AttnFLOPBinPack`. -/
def checkAttnFLOPBinPack
    (spec : AttnBinPackSpec)
    (plan : AttnBinPackPlan)
    (claimedCost : Nat) : Bool :=
  let docArr := spec.docLens.toArray
  let maxTArr := spec.maxTrunc.toArray
  let binArr := plan.binOf.toArray
  let trArr := plan.trunc.toArray
  let N := spec.numDocs
  let B := spec.numBins
  decide (0 < N) &&
  decide (0 < B) &&
  decide (0 < spec.binCap) &&
  (spec.docLens.length == N) &&
  (spec.maxTrunc.length == N) &&
  (plan.binOf.length == N) &&
  (plan.trunc.length == N) &&
  allNat N (fun d =>
    let len := docArr.getD d 0
    let mt := maxTArr.getD d 0
    let b := binArr.getD d 0
    let t := trArr.getD d 0
    decide (mt < len) && decide (b < B) && decide (t ≤ mt)) &&
  allNat B (fun b =>
    let used := binUsed spec plan b
    let ql := binQuadLoad spec plan b
    decide (used ≤ spec.binCap) &&
    (if 0 < spec.maxBinQuadLoad then decide (ql ≤ spec.maxBinQuadLoad) else true)) &&
  decide (claimedCost ≤ spec.maxCost) &&
  (totalPackCost spec plan == claimedCost)

/--
**Master Soundness Theorem (`checkAttnFLOPBinPack_sound`):**
Whenever `checkAttnFLOPBinPack spec plan claimedCost = true`, ALL of the following hold:
1. Valid spec and plan dimensions (`0 < numDocs`, `0 < numBins`, `0 < binCap`, all arrays length `numDocs`).
2. For EVERY document `d < numDocs`:
   - `maxTrunc[d] < docLens[d]` (so effective length `≥ 1`),
   - `binOf[d] < numBins`,
   - `trunc[d] ≤ maxTrunc[d]`.
3. For EVERY bin `b < numBins`:
   - `binUsed spec plan b ≤ spec.binCap`,
   - if `0 < spec.maxBinQuadLoad`, then `binQuadLoad spec plan b ≤ spec.maxBinQuadLoad`.
4. Exact cost accounting: `totalPackCost spec plan = claimedCost` and `claimedCost ≤ spec.maxCost`.
-/
theorem checkAttnFLOPBinPack_sound
    (spec : AttnBinPackSpec)
    (plan : AttnBinPackPlan)
    (claimedCost : Nat)
    (h : checkAttnFLOPBinPack spec plan claimedCost = true) :
    0 < spec.numDocs ∧
    0 < spec.numBins ∧
    0 < spec.binCap ∧
    spec.docLens.length = spec.numDocs ∧
    spec.maxTrunc.length = spec.numDocs ∧
    plan.binOf.length = spec.numDocs ∧
    plan.trunc.length = spec.numDocs ∧
    (∀ d, d < spec.numDocs →
      spec.maxTrunc.toArray.getD d 0 < spec.docLens.toArray.getD d 0 ∧
      plan.binOf.toArray.getD d 0 < spec.numBins ∧
      plan.trunc.toArray.getD d 0 ≤ spec.maxTrunc.toArray.getD d 0) ∧
    (∀ b, b < spec.numBins →
      binUsed spec plan b ≤ spec.binCap ∧
      (0 < spec.maxBinQuadLoad → binQuadLoad spec plan b ≤ spec.maxBinQuadLoad)) ∧
    totalPackCost spec plan = claimedCost ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkAttnFLOPBinPack at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hB⟩, hC⟩, hDL⟩, hMT⟩, hBO⟩, hTR⟩, hDocs⟩, hBins⟩, hMax⟩, hCost⟩
  refine ⟨hN, hB, hC, hDL, hMT, hBO, hTR, ?_, ?_, hCost, hMax⟩
  · intro d hd
    have h1 := allNat_sound spec.numDocs _ hDocs d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · intro b hb
    have h1 := allNat_sound spec.numBins _ hBins b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, ?_⟩
    intro hqpos
    have h2 := h1.2
    simp only [hqpos, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4 docs of lengths [6, 5, 4, 5], binCap 10, maxTrunc [1, 1, 0, 1], maxBinQuadLoad 70,
    alpha=1, beta=10, gamma=5, binPenalty=50. -/
private def exPackSpec : AttnBinPackSpec :=
  { numDocs := 4
    numBins := 4
    binCap := 10
    docLens := [6, 5, 4, 5]
    maxTrunc := [1, 1, 0, 1]
    maxBinQuadLoad := 70
    alpha := 1
    beta := 10
    gamma := 5
    binPenalty := 50
    maxCost := 500 }

/-- Baseline: 3 bins ([0], [1, 2], [3]), zero truncation.
    quad = 36+25+16+25 = 102, pad = 4+1+5 = 10 -> 100, bins = 3 -> 150. Total = 352. -/
private def exPackBase : AttnBinPackPlan :=
  { binOf := [0, 1, 0, 2], trunc := [0, 0, 0, 0] }

/-- Optimized: 2 bins ([0, 2] -> 6+4=10, quad 52; [1, 3] -> 5+5=10, quad 50).
    quad = 102, pad = 0, trunc = 0, bins = 2 -> 100. Total = 202. -/
private def exPackOpt : AttnBinPackPlan :=
  { binOf := [0, 1, 0, 1], trunc := [0, 0, 0, 0] }

/-- Invalid: puts docs 0 and 1 in bin 0 (6 + 5 = 11 > binCap 10). -/
private def exPackOverCap : AttnBinPackPlan :=
  { binOf := [0, 0, 1, 1], trunc := [0, 0, 0, 0] }

/-- Invalid: truncates doc 2 by 1 > maxTrunc[2] = 0. -/
private def exPackOverTrunc : AttnBinPackPlan :=
  { binOf := [0, 1, 0, 1], trunc := [0, 0, 1, 0] }

theorem ex_pack_base_verified : checkAttnFLOPBinPack exPackSpec exPackBase 352 = true := by decide
theorem ex_pack_opt_verified : checkAttnFLOPBinPack exPackSpec exPackOpt 202 = true := by decide
theorem ex_pack_overcap_rejected : checkAttnFLOPBinPack exPackSpec exPackOverCap 202 = false := by decide
theorem ex_pack_overtrunc_rejected : checkAttnFLOPBinPack exPackSpec exPackOverTrunc 200 = false := by decide

end RaceToZero.Families.AttnFLOPBinPack
