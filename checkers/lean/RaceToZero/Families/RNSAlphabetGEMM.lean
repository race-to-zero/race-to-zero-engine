-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: RNS-CRT Coprime Moduli & Non-Contiguous Alphabet GEMM (`RNSAlphabetGEMM`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for exact
Residue Number System (RNS) / Chinese Remainder Theorem (CRT) high-precision
GEMM emulation over non-contiguous finite hardware alphabets `S ⊂ ℤ`
(e.g., scaled FP4 `E2M1` `{0, ±1, ±2, ±3, ±4, ±6, ±8, ±12}`, FP6 `E2M3`).

Given a specification `RNSAlphabetSpec`:
- `alphabet : List Int` (finite representable hardware integer alphabet `S`)
- `innerK : Nat` (GEMM inner reduction dimension `K ≥ 1`)
- `crtBound : Nat` (required CRT dynamic range lower bound; requires `∏ m_i > crtBound`)
- `accCap : Nat` (exact per-group accumulator cap `Λ`)
- `maxTotalRank : Nat` (total low-precision GEMM count ceiling)

A candidate `RNSAlphabetPlan` supplies a list of modulus entries `entries : List ModEntry`,
where each entry carries `modulus : Nat` (`m ≥ 2`) and `forms : List ModForm`
with `lam : Int`, `alpha : List Int`, `beta : List Int`, `group : Nat`.

`checkRNSAlphabetGEMM` verifies:
1. Nonempty moduli, every `m ≥ 2`, and pairwise coprimality `Nat.gcd m_i m_j = 1` for all `i < j`.
2. CRT dynamic range: `∏_{e ∈ entries} e.modulus > spec.crtBound`.
3. Every form has `alpha.length = m`, `beta.length = m`, and all entries lie in `spec.alphabet`.
4. Exact bilinear congruence: for ALL `t, u < m`,
   `(∑_k lam_k * alpha_k[t] * beta_k[u] - t * u) % m = 0`.
5. Exact per-group accumulator bound: for every group `g` appearing in `e.forms`,
   `spec.innerK * ∑_{f ∈ e.forms, f.group = g} (maxAbs f.alpha * maxAbs f.beta) ≤ spec.accCap`.
6. Exact total low-precision GEMM count `totalRank plan = claimedCost ≤ spec.maxTotalRank`.
-/

namespace RaceToZero.Families.RNSAlphabetGEMM

/-- Specification of an RNS-CRT coprime moduli & non-contiguous alphabet GEMM task. -/
structure RNSAlphabetSpec where
  alphabet : List Int
  innerK : Nat
  crtBound : Nat
  accCap : Nat
  maxTotalRank : Nat
  deriving Repr, BEq, DecidableEq

/-- A single rank-1 modular bilinear form `lam * alpha(t) * beta(u)` assigned to accumulator `group`. -/
structure ModForm where
  lam : Int
  alpha : List Int
  beta : List Int
  group : Nat
  deriving Repr, BEq, DecidableEq

/-- Per-modulus RNS decomposition entry. -/
structure ModEntry where
  modulus : Nat
  forms : List ModForm
  deriving Repr, BEq, DecidableEq

/-- Candidate RNS-CRT decomposition plan. -/
structure RNSAlphabetPlan where
  entries : List ModEntry
  deriving Repr, BEq, DecidableEq

/-- Product of a list of natural numbers. -/
def moduliProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * moduliProd ms

/-- Total low-precision GEMM count across all moduli. -/
def totalRank (plan : RNSAlphabetPlan) : Nat :=
  plan.entries.foldl (fun acc e => acc + e.forms.length) 0

/-- Propositional pairwise coprimality of a list of moduli. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | m :: ms => (∀ n ∈ ms, Nat.gcd m n = 1) ∧ PairwiseCoprime ms

/-- Executable pairwise coprimality check. -/
def checkPairwiseCoprime : List Nat → Bool
  | [] => true
  | m :: ms => ms.all (fun n => Nat.gcd m n == 1) && checkPairwiseCoprime ms

theorem checkPairwiseCoprime_sound (ms : List Nat)
    (h : checkPairwiseCoprime ms = true) : PairwiseCoprime ms := by
  induction ms with
  | nil => trivial
  | cons m rest ih =>
    simp only [checkPairwiseCoprime, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih h.2⟩

/-- Maximum absolute value of a list of integers (`0` for empty list). -/
def maxAbs (xs : List Int) : Nat :=
  xs.foldl (fun acc x => max acc x.natAbs) 0

/-- Sum of `maxAbs alpha * maxAbs beta` over all forms belonging to accumulator group `g`. -/
def groupAccLoad (forms : List ModForm) (g : Nat) : Nat :=
  forms.foldl (fun acc f => if f.group == g then acc + maxAbs f.alpha * maxAbs f.beta else acc) 0

/-- Evaluate the exact integer bilinear sum `∑_k lam_k * alpha_k[t] * beta_k[u]`. -/
def evalModBilinear (forms : List ModForm) (t u : Nat) : Int :=
  forms.foldl (fun acc f => acc + f.lam * f.alpha.getD t 0 * f.beta.getD u 0) 0

/-- Pure-core universal check over `0, 1, ..., n - 1`. -/
def allNatBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allNatBelow k p && p k

theorem allNatBelow_sound (n : Nat) (p : Nat → Bool)
    (h : allNatBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allNatBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < k
    · exact ih h.1 i hlt
    · have heq : i = k := by omega
      subst heq
      exact h.2

/-- Fast congruence check for a single `ModEntry`: pre-computes weighted `alpha` values for each `t`. -/
def checkForm (alphabet : List Int) (m : Nat) (f : ModForm) : Bool :=
  (f.alpha.length == m) &&
  (f.beta.length == m) &&
  f.alpha.all (fun v => alphabet.elem v) &&
  f.beta.all (fun v => alphabet.elem v)

theorem checkForm_sound (alphabet : List Int) (m : Nat) (f : ModForm)
    (h : checkForm alphabet m f = true) :
    f.alpha.length = m ∧
    f.beta.length = m ∧
    (∀ v ∈ f.alpha, v ∈ alphabet) ∧
    (∀ v ∈ f.beta, v ∈ alphabet) := by
  simp only [checkForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hA, hB⟩, hMemA⟩, hMemB⟩
  exact ⟨hA, hB,
    fun v hv => (List.elem_iff).mp (hMemA v hv),
    fun v hv => (List.elem_iff).mp (hMemB v hv)⟩

/-- Check bilinear congruence for all `t, u < e.modulus`. -/
def checkEntryCongruence (e : ModEntry) : Bool :=
  let mInt : Int := Int.ofNat e.modulus
  allNatBelow e.modulus (fun t =>
    allNatBelow e.modulus (fun u =>
      ((evalModBilinear e.forms t u - Int.ofNat (t * u)) % mInt) == 0))

theorem checkEntryCongruence_sound (e : ModEntry)
    (h : checkEntryCongruence e = true) :
    ∀ t u, t < e.modulus → u < e.modulus →
      (evalModBilinear e.forms t u - Int.ofNat (t * u)) % Int.ofNat e.modulus = 0 := by
  unfold checkEntryCongruence at h
  intro t u ht hu
  have htOk := allNatBelow_sound e.modulus _ h t ht
  have huOk := allNatBelow_sound e.modulus _ htOk u hu
  exact beq_iff_eq.mp huOk

/-- Check accumulator cap for every group referenced by any form in `e.forms`. -/
def checkEntryAcc (innerK accCap : Nat) (e : ModEntry) : Bool :=
  e.forms.all (fun f => decide (innerK * groupAccLoad e.forms f.group ≤ accCap))

theorem checkEntryAcc_sound (innerK accCap : Nat) (e : ModEntry)
    (h : checkEntryAcc innerK accCap e = true) :
    ∀ f ∈ e.forms, innerK * groupAccLoad e.forms f.group ≤ accCap := by
  simp only [checkEntryAcc, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- Check a single `ModEntry` completely. -/
def checkModEntry (spec : RNSAlphabetSpec) (e : ModEntry) : Bool :=
  decide (2 ≤ e.modulus) &&
  decide (0 < e.forms.length) &&
  e.forms.all (fun f => checkForm spec.alphabet e.modulus f) &&
  checkEntryCongruence e &&
  checkEntryAcc spec.innerK spec.accCap e

theorem checkModEntry_sound (spec : RNSAlphabetSpec) (e : ModEntry)
    (h : checkModEntry spec e = true) :
    2 ≤ e.modulus ∧
    0 < e.forms.length ∧
    (∀ f ∈ e.forms,
      f.alpha.length = e.modulus ∧
      f.beta.length = e.modulus ∧
      (∀ v ∈ f.alpha, v ∈ spec.alphabet) ∧
      (∀ v ∈ f.beta, v ∈ spec.alphabet)) ∧
    (∀ t u, t < e.modulus → u < e.modulus →
      (evalModBilinear e.forms t u - Int.ofNat (t * u)) % Int.ofNat e.modulus = 0) ∧
    (∀ f ∈ e.forms, spec.innerK * groupAccLoad e.forms f.group ≤ spec.accCap) := by
  simp only [checkModEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hM, hF⟩, hForms⟩, hCong⟩, hAcc⟩
  refine ⟨hM, hF, ?_, checkEntryCongruence_sound e hCong, checkEntryAcc_sound spec.innerK spec.accCap e hAcc⟩
  intro f hf
  exact checkForm_sound spec.alphabet e.modulus f (hForms f hf)

/-- Executable pure-core verifier for `RNSAlphabetGEMM`. -/
def checkRNSAlphabetGEMM
    (spec : RNSAlphabetSpec)
    (plan : RNSAlphabetPlan)
    (claimedCost : Nat) : Bool :=
  let mods := plan.entries.map (·.modulus)
  decide (0 < spec.innerK) &&
  decide (0 < plan.entries.length) &&
  checkPairwiseCoprime mods &&
  decide (spec.crtBound < moduliProd mods) &&
  plan.entries.all (fun e => checkModEntry spec e) &&
  (totalRank plan == claimedCost) &&
  decide (claimedCost ≤ spec.maxTotalRank)

/--
**Master Soundness Theorem (`checkRNSAlphabetGEMM_sound`):**
Whenever `checkRNSAlphabetGEMM spec plan claimedCost = true`, ALL of the following hold:
1. Positive inner dimension `0 < spec.innerK` and non-empty moduli list.
2. Pairwise coprimality of all selected moduli `PairwiseCoprime (plan.entries.map (·.modulus))`.
3. CRT dynamic range strictly exceeds `spec.crtBound`: `spec.crtBound < moduliProd ...`.
4. Every modulus entry `e ∈ plan.entries` has `2 ≤ e.modulus`, at least one form,
   every `alpha`/`beta` table has length `e.modulus` with every entry in `spec.alphabet`,
   exact modular bilinear congruence `(∑_k lam_k * alpha_k[t] * beta_k[u] - t * u) % m = 0`
   holds for ALL `t, u < e.modulus`, and every accumulator group obeys
   `spec.innerK * groupAccLoad e.forms g ≤ spec.accCap`.
5. Exact low-precision GEMM count accounting: `totalRank plan = claimedCost ≤ spec.maxTotalRank`.
-/
theorem checkRNSAlphabetGEMM_sound
    (spec : RNSAlphabetSpec)
    (plan : RNSAlphabetPlan)
    (claimedCost : Nat)
    (h : checkRNSAlphabetGEMM spec plan claimedCost = true) :
    0 < spec.innerK ∧
    0 < plan.entries.length ∧
    PairwiseCoprime (plan.entries.map (·.modulus)) ∧
    spec.crtBound < moduliProd (plan.entries.map (·.modulus)) ∧
    (∀ e ∈ plan.entries,
      2 ≤ e.modulus ∧
      0 < e.forms.length ∧
      (∀ f ∈ e.forms,
        f.alpha.length = e.modulus ∧
        f.beta.length = e.modulus ∧
        (∀ v ∈ f.alpha, v ∈ spec.alphabet) ∧
        (∀ v ∈ f.beta, v ∈ spec.alphabet)) ∧
      (∀ t u, t < e.modulus → u < e.modulus →
        (evalModBilinear e.forms t u - Int.ofNat (t * u)) % Int.ofNat e.modulus = 0) ∧
      (∀ f ∈ e.forms, spec.innerK * groupAccLoad e.forms f.group ≤ spec.accCap)) ∧
    totalRank plan = claimedCost ∧
    claimedCost ≤ spec.maxTotalRank := by
  unfold checkRNSAlphabetGEMM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hK, hLen⟩, hCop⟩, hProd⟩, hEntries⟩, hCost⟩, hMax⟩
  refine ⟨hK, hLen, checkPairwiseCoprime_sound _ hCop, hProd, ?_, hCost, hMax⟩
  intro e he
  exact checkModEntry_sound spec e (hEntries e he)

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

private def fp4Alpha : List Int :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]

private def exSpec : RNSAlphabetSpec :=
  { alphabet := fp4Alpha
    innerK := 64
    crtBound := 30
    accCap := 4096
    maxTotalRank := 6 }

/-- Mod 5 (rank 1 over FP4: `[0, 1, 2, -2, -1]`) and Mod 7 (rank 1 over FP4: `[0, 1, 2, 3, -3, -2, -1]`),
    product 35 > 30, total rank 2. -/
private def exGoodPlan : RNSAlphabetPlan :=
  { entries := [
      { modulus := 5
        forms := [{ lam := 1, alpha := [0, 1, 2, -2, -1], beta := [0, 1, 2, -2, -1], group := 0 }] },
      { modulus := 7
        forms := [{ lam := 1, alpha := [0, 1, 2, 3, -3, -2, -1], beta := [0, 1, 2, 3, -3, -2, -1], group := 0 }] }
    ] }

/-- Non-coprime moduli (6 and 9, gcd = 3). -/
private def exNonCoprime : RNSAlphabetPlan :=
  { entries := [
      { modulus := 6
        forms := [{ lam := 1, alpha := [0, 1, 2, 3, -2, -1], beta := [0, 1, 2, 3, -2, -1], group := 0 }] },
      { modulus := 9
        forms := [{ lam := 1, alpha := [0, 1, 2, 3, 4, -4, -3, -2, -1], beta := [0, 1, 2, 3, 4, -4, -3, -2, -1], group := 0 }] }
    ] }

/-- Uses 5 which is NOT in FP4 E2M1 scaled-by-2 alphabet. -/
private def exBadAlpha : RNSAlphabetPlan :=
  { entries := [
      { modulus := 5
        forms := [{ lam := 1, alpha := [0, 1, 2, -2, -1], beta := [0, 1, 2, -2, -1], group := 0 }] },
      { modulus := 7
        forms := [{ lam := 1, alpha := [0, 1, 2, 3, 4, 5, 6], beta := [0, 1, 2, 3, 4, 5, 6], group := 0 }] }
    ] }

theorem ex_rns_valid : checkRNSAlphabetGEMM exSpec exGoodPlan 2 = true := by decide
theorem ex_rns_noncoprime_rejected : checkRNSAlphabetGEMM exSpec exNonCoprime 2 = false := by decide
theorem ex_rns_badalpha_rejected : checkRNSAlphabetGEMM exSpec exBadAlpha 2 = false := by decide

end RaceToZero.Families.RNSAlphabetGEMM
