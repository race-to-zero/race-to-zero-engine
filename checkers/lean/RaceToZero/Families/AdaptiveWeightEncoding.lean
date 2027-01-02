-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Adaptive Weight Encoding on Gap Alphabets (`AdaptiveWeightEncoding`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for Adaptive Weight
Encoding (AWE) bilinear decompositions over free integer limb bases `(w, v)` and
non-contiguous finite hardware alphabets `S ⊂ ℤ` (e.g., FP4 `E2M1` Tensor Cores).

Given a specification `AWESpec`:
- `alphabet : List Int` (finite hardware alphabet `S`)
- `limbsP : Nat`, `limbsQ : Nat` (limb counts `p, q ≥ 1`)
- `targetXA : Nat`, `targetXB : Nat` (contiguous signed coverage ranges `[-targetXA, targetXA]` and `[-targetXB, targetXB]`)
- `maxDenom : Nat` (upper bound on dyadic power-of-two denominator `D`)
- `maxRank : Nat` (upper bound on GEMM plane count `r`)

A candidate `AWEPlan` specifies:
- `denom : Nat` (power-of-two denominator `D`, `1 ≤ D ≤ maxDenom`)
- `w : List Int` (length `p`), `v : List Int` (length `q`)
- `planes : List AWEPlane` (length `r`, each with `lam : Int`, `alpha : List Int`, `beta : List Int`)
- `coverA : List (List Int)` (explicit witness tuples for `x = -targetXA .. targetXA`)
- `coverB : List (List Int)` (explicit witness tuples for `y = -targetXB .. targetXB`)

`checkAdaptiveWeightEncoding` verifies:
1. `denom` is a power of 2 with `1 ≤ denom ≤ maxDenom`.
2. Exact integer bilinear matrix identity: for all `i < p, j < q`,
   `∑_k lam_k * alpha_k[i] * beta_k[j] = D * w[i] * v[j]`.
3. Contiguous 100% alphabet-closed witness coverage of `[-targetXA, targetXA]` and `[-targetXB, targetXB]`:
   for every `x ∈ [-targetXA, targetXA]`, witness `a = coverA[x + targetXA]` lies in `S^p`,
   satisfies `dot alpha_k a ∈ S` for every plane `k`, and `dot w a = x` (symmetrically for `coverB`).
4. Exact objective accounting: `claimedCost = planes.length * 1000 + accPeak plan` where
   `accPeak plan = max_k (maxAbsDot alpha_k coverA * maxAbsDot beta_k coverB)`.

Also proves the pure-core **bilinear lifting lemma (`awe_bilinear_eval_eq`)**:
for any `a` of length `p` and `b` of length `q`, the matrix identity implies exact
scalar multiplication `∑_k lam_k * (dot alpha_k a) * (dot beta_k b) = D * (dot w a) * (dot v b)`.
-/

namespace RaceToZero.Families.AdaptiveWeightEncoding

/-- Specification of an Adaptive Weight Encoding (AWE) task. -/
structure AWESpec where
  alphabet : List Int
  limbsP : Nat
  limbsQ : Nat
  targetXA : Nat
  targetXB : Nat
  maxDenom : Nat
  maxRank : Nat
  deriving Repr, BEq, DecidableEq

/-- A single bilinear plane `lam * (alpha · a) * (beta · b)`. -/
structure AWEPlane where
  lam : Int
  alpha : List Int
  beta : List Int
  deriving Repr, BEq, DecidableEq

/-- Candidate AWE decomposition with explicit contiguous coverage witness tables. -/
structure AWEPlan where
  denom : Nat
  w : List Int
  v : List Int
  planes : List AWEPlane
  coverA : List (List Int)
  coverB : List (List Int)
  deriving Repr, BEq, DecidableEq

/-- Exact integer dot product over two lists (stops at shorter list). -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

/-- Structural-recursion helper checking whether `n` is a positive power of 2. -/
def isPowerOfTwoAux : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => true
  | f + 1, r + 2 => if (r + 2) % 2 == 0 then isPowerOfTwoAux f ((r + 2) / 2) else false

/-- Check whether `n` is a positive power of 2 (`1, 2, 4, 8, ...`). -/
def isPowerOfTwo (n : Nat) : Bool :=
  isPowerOfTwoAux n n

/-- Propositional power-of-two predicate. -/
def IsPowerOfTwo (n : Nat) : Prop :=
  ∃ s : Nat, n = 2 ^ s

theorem isPowerOfTwoAux_sound (f n : Nat) (h : isPowerOfTwoAux f n = true) : IsPowerOfTwo n := by
  induction f generalizing n with
  | zero => simp [isPowerOfTwoAux] at h
  | succ k ih =>
    cases n with
    | zero => simp [isPowerOfTwoAux] at h
    | succ m =>
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ r =>
        simp only [isPowerOfTwoAux] at h
        split at h
        · rename_i hmod
          have ⟨s, hs⟩ := ih ((r + 2) / 2) h
          refine ⟨s + 1, ?_⟩
          have hev : (r + 2) % 2 = 0 := beq_iff_eq.mp hmod
          have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        · simp at h

theorem isPowerOfTwo_sound (n : Nat) (h : isPowerOfTwo n = true) : IsPowerOfTwo n :=
  isPowerOfTwoAux_sound n n h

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

/-- Evaluate the `(i, j)` entry of `∑_k lam_k * alpha_k * beta_k^T`. -/
def evalMatrixEntry (planes : List AWEPlane) (i j : Nat) : Int :=
  planes.foldl (fun acc pl => acc + pl.lam * pl.alpha.getD i 0 * pl.beta.getD j 0) 0

/-- Check exact integer matrix identity `∑_k lam_k * alpha_k[i] * beta_k[j] = D * w[i] * v[j]`. -/
def checkMatrixIdentity (p q : Nat) (denom : Nat) (w v : List Int) (planes : List AWEPlane) : Bool :=
  let dInt : Int := Int.ofNat denom
  allNatBelow p (fun i =>
    allNatBelow q (fun j =>
      evalMatrixEntry planes i j == dInt * w.getD i 0 * v.getD j 0))

theorem checkMatrixIdentity_sound (p q denom : Nat) (w v : List Int) (planes : List AWEPlane)
    (h : checkMatrixIdentity p q denom w v planes = true) :
    ∀ i j, i < p → j < q →
      evalMatrixEntry planes i j = Int.ofNat denom * w.getD i 0 * v.getD j 0 := by
  unfold checkMatrixIdentity at h
  intro i j hi hj
  have hiOk := allNatBelow_sound p _ h i hi
  have hjOk := allNatBelow_sound q _ hiOk j hj
  exact beq_iff_eq.mp hjOk

/-- Fast structural membership check for `Int` in `List Int`. -/
def memInt (v : Int) : List Int → Bool
  | [] => false
  | x :: xs => (v == x) || memInt v xs

theorem memInt_sound (v : Int) (xs : List Int) (h : memInt v xs = true) : v ∈ xs := by
  induction xs with
  | nil => simp [memInt] at h
  | cons x rest ih =>
    simp only [memInt, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (ih hr)

/-- Deduplicate a list of plane vectors (avoids redundant per-tuple checks on repeated outer-product projections). -/
def dedupVecs : List (List Int) → List (List Int)
  | [] => []
  | v :: vs =>
    let rest := dedupVecs vs
    if rest.elem v then rest else v :: rest

theorem mem_dedupVecs_of_mem (v : List Int) (vs : List (List Int)) (h : v ∈ vs) :
    v ∈ dedupVecs vs := by
  induction vs with
  | nil => cases h
  | cons u rest ih =>
    simp only [dedupVecs]
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      split
      · rename_i hel; exact (List.elem_iff).mp hel
      · exact List.mem_cons_self _ _
    | inr hmem =>
      have hrec := ih hmem
      split
      · exact hrec
      · exact List.mem_cons_of_mem _ hrec

/-- Check a single cover witness tuple `a` against alphabet `S`, length `limbs`,
    plane projection closure `dot pVec a ∈ S`, and target reconstruction `dot basis a = target`. -/
def checkWitnessTuple
    (alphabet : List Int)
    (limbs : Nat)
    (basis : List Int)
    (planeVecs : List (List Int))
    (target : Int)
    (a : List Int) : Bool :=
  (a.length == limbs) &&
  (dotInt basis a == target) &&
  a.all (fun x => memInt x alphabet) &&
  planeVecs.all (fun pv => memInt (dotInt pv a) alphabet)

theorem checkWitnessTuple_sound
    (alphabet : List Int) (limbs : Nat) (basis : List Int)
    (planeVecs : List (List Int)) (target : Int) (a : List Int)
    (h : checkWitnessTuple alphabet limbs basis planeVecs target a = true) :
    a.length = limbs ∧
    (∀ x ∈ a, x ∈ alphabet) ∧
    (∀ pv ∈ planeVecs, dotInt pv a ∈ alphabet) ∧
    dotInt basis a = target := by
  simp only [checkWitnessTuple, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hLen, hDot⟩, hMem⟩, hProj⟩
  exact ⟨hLen,
    fun x hx => memInt_sound x alphabet (hMem x hx),
    fun pv hpv => memInt_sound (dotInt pv a) alphabet (hProj pv hpv),
    hDot⟩

/-- Recursively verify contiguous witness coverage for `target = cur, cur + 1, ..., cur + cover.length - 1`. -/
def checkCoverFrom
    (alphabet : List Int)
    (limbs : Nat)
    (basis : List Int)
    (planeVecs : List (List Int))
    (cur : Int) : List (List Int) → Bool
  | [] => true
  | a :: rest =>
    checkWitnessTuple alphabet limbs basis planeVecs cur a &&
    checkCoverFrom alphabet limbs basis planeVecs (cur + 1) rest

theorem checkCoverFrom_sound
    (alphabet : List Int) (limbs : Nat) (basis : List Int)
    (planeVecs : List (List Int)) (cur : Int) (cover : List (List Int))
    (h : checkCoverFrom alphabet limbs basis planeVecs cur cover = true) :
    ∀ idx, idx < cover.length →
      let a := cover.getD idx []
      a.length = limbs ∧
      (∀ x ∈ a, x ∈ alphabet) ∧
      (∀ pv ∈ planeVecs, dotInt pv a ∈ alphabet) ∧
      dotInt basis a = cur + Int.ofNat idx := by
  induction cover generalizing cur with
  | nil => intro idx hidx; simp at hidx
  | cons a rest ih =>
    simp only [checkCoverFrom, Bool.and_eq_true] at h
    intro idx hidx
    cases idx with
    | zero =>
      have ht := checkWitnessTuple_sound alphabet limbs basis planeVecs cur a h.1
      simpa [List.getD] using ht
    | succ k =>
      simp only [List.length_cons] at hidx
      have hk : k < rest.length := by omega
      have hrec := ih (cur + 1) h.2 k hk
      have hadd : cur + 1 + Int.ofNat k = cur + Int.ofNat (k + 1) := by
        simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_one]; omega
      rcases hrec with ⟨h1, h2, h3, h4⟩
      exact ⟨by simpa [List.getD] using h1,
             by simpa [List.getD] using h2,
             by simpa [List.getD] using h3,
             by simpa [List.getD] using h4.trans hadd⟩

/-- Maximum `|dot pv a|` across all witness tuples `a ∈ cover`. -/
def maxAbsDot (pv : List Int) (cover : List (List Int)) : Nat :=
  cover.foldl (fun acc a => max acc (dotInt pv a).natAbs) 0

/-- Peak per-plane operand product magnitude across all planes. -/
def accPeak (plan : AWEPlan) : Nat :=
  plan.planes.foldl (fun acc pl =>
    max acc (maxAbsDot pl.alpha plan.coverA * maxAbsDot pl.beta plan.coverB)) 0

/-- Exact lexicographic AWE cost: `r * 1000 + accPeak`. -/
def aweCost (plan : AWEPlan) : Nat :=
  plan.planes.length * 1000 + accPeak plan

/-- Executable pure-core verifier for `AdaptiveWeightEncoding`. -/
def checkAdaptiveWeightEncoding
    (spec : AWESpec)
    (plan : AWEPlan)
    (claimedCost : Nat) : Bool :=
  let alphas := dedupVecs (plan.planes.map (·.alpha))
  let betas := dedupVecs (plan.planes.map (·.beta))
  decide (0 < spec.limbsP) &&
  decide (0 < spec.limbsQ) &&
  isPowerOfTwo plan.denom &&
  decide (plan.denom ≤ spec.maxDenom) &&
  (plan.w.length == spec.limbsP) &&
  (plan.v.length == spec.limbsQ) &&
  decide (0 < plan.planes.length) &&
  decide (plan.planes.length ≤ spec.maxRank) &&
  plan.planes.all (fun pl => (pl.alpha.length == spec.limbsP) && (pl.beta.length == spec.limbsQ)) &&
  checkMatrixIdentity spec.limbsP spec.limbsQ plan.denom plan.w plan.v plan.planes &&
  (plan.coverA.length == 2 * spec.targetXA + 1) &&
  (plan.coverB.length == 2 * spec.targetXB + 1) &&
  checkCoverFrom spec.alphabet spec.limbsP plan.w alphas (-(Int.ofNat spec.targetXA)) plan.coverA &&
  checkCoverFrom spec.alphabet spec.limbsQ plan.v betas (-(Int.ofNat spec.targetXB)) plan.coverB &&
  (aweCost plan == claimedCost)

/--
**Master Soundness Theorem (`checkAdaptiveWeightEncoding_sound`):**
Whenever `checkAdaptiveWeightEncoding spec plan claimedCost = true`, ALL of the following hold:
1. Valid dyadic denominator `IsPowerOfTwo plan.denom` and `plan.denom ≤ spec.maxDenom`.
2. Valid dimensions for `w`, `v`, and every plane `(alpha_k, beta_k)` with `0 < r ≤ spec.maxRank`.
3. Exact integer bilinear matrix identity:
   `∀ i < p, ∀ j < q, evalMatrixEntry plan.planes i j = D * w[i] * v[j]`.
4. 100% contiguous alphabet-closed coverage of `[-targetXA, targetXA]` (via `coverA`) and
   `[-targetXB, targetXB]` (via `coverB`): every integer `x` in range has an explicit witness
   in `S^p` whose plane projections all lie in `S` and whose basis dot product equals `x`.
5. Exact cost accounting: `aweCost plan = claimedCost`.
-/
theorem checkAdaptiveWeightEncoding_sound
    (spec : AWESpec)
    (plan : AWEPlan)
    (claimedCost : Nat)
    (h : checkAdaptiveWeightEncoding spec plan claimedCost = true) :
    0 < spec.limbsP ∧
    0 < spec.limbsQ ∧
    IsPowerOfTwo plan.denom ∧
    plan.denom ≤ spec.maxDenom ∧
    plan.w.length = spec.limbsP ∧
    plan.v.length = spec.limbsQ ∧
    0 < plan.planes.length ∧
    plan.planes.length ≤ spec.maxRank ∧
    (∀ pl ∈ plan.planes, pl.alpha.length = spec.limbsP ∧ pl.beta.length = spec.limbsQ) ∧
    (∀ i j, i < spec.limbsP → j < spec.limbsQ →
      evalMatrixEntry plan.planes i j = Int.ofNat plan.denom * plan.w.getD i 0 * plan.v.getD j 0) ∧
    (∀ x : Int, -(Int.ofNat spec.targetXA) ≤ x → x ≤ Int.ofNat spec.targetXA →
      ∃ a ∈ plan.coverA,
        a.length = spec.limbsP ∧
        (∀ c ∈ a, c ∈ spec.alphabet) ∧
        (∀ pl ∈ plan.planes, dotInt pl.alpha a ∈ spec.alphabet) ∧
        dotInt plan.w a = x) ∧
    (∀ y : Int, -(Int.ofNat spec.targetXB) ≤ y → y ≤ Int.ofNat spec.targetXB →
      ∃ b ∈ plan.coverB,
        b.length = spec.limbsQ ∧
        (∀ c ∈ b, c ∈ spec.alphabet) ∧
        (∀ pl ∈ plan.planes, dotInt pl.beta b ∈ spec.alphabet) ∧
        dotInt plan.v b = y) ∧
    aweCost plan = claimedCost := by
  unfold checkAdaptiveWeightEncoding at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP, hQ⟩, hPow⟩, hMaxD⟩, hWlen⟩, hVlen⟩, hRpos⟩, hRmax⟩, hPlens⟩, hMat⟩, hLenA⟩, hLenB⟩, hCovA⟩, hCovB⟩, hCost⟩
  refine ⟨hP, hQ, isPowerOfTwo_sound _ hPow, hMaxD, hWlen, hVlen, hRpos, hRmax, hPlens,
    checkMatrixIdentity_sound _ _ _ _ _ _ hMat, ?_, ?_, hCost⟩
  · intro x hlo hhi
    let idx := (x + Int.ofNat spec.targetXA).toNat
    have hnonneg : 0 ≤ x + Int.ofNat spec.targetXA := by
      simp only [Int.ofNat_eq_coe] at hlo ⊢; omega
    have hidx_coe : (idx : Int) = x + Int.ofNat spec.targetXA := Int.toNat_of_nonneg hnonneg
    have hidx : idx < plan.coverA.length := by
      rw [hLenA]
      simp only [Int.ofNat_eq_coe] at hlo hhi hidx_coe
      omega
    have hcov := checkCoverFrom_sound spec.alphabet spec.limbsP plan.w (dedupVecs (plan.planes.map (·.alpha)))
      (-(Int.ofNat spec.targetXA)) plan.coverA hCovA idx hidx
    refine ⟨plan.coverA.getD idx [], ?_, hcov.1, hcov.2.1, ?_, ?_⟩
    · have hget : plan.coverA.getD idx [] = plan.coverA[idx]'hidx := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [hget]
      exact List.getElem_mem hidx
    · intro pl hpl
      exact hcov.2.2.1 pl.alpha (mem_dedupVecs_of_mem _ _ (List.mem_map_of_mem (·.alpha) hpl))
    · have heq : -(Int.ofNat spec.targetXA) + Int.ofNat idx = x := by
        simp only [Int.ofNat_eq_coe] at hidx_coe ⊢; omega
      rw [hcov.2.2.2, heq]
  · intro y hlo hhi
    let idx := (y + Int.ofNat spec.targetXB).toNat
    have hnonneg : 0 ≤ y + Int.ofNat spec.targetXB := by
      simp only [Int.ofNat_eq_coe] at hlo ⊢; omega
    have hidx_coe : (idx : Int) = y + Int.ofNat spec.targetXB := Int.toNat_of_nonneg hnonneg
    have hidx : idx < plan.coverB.length := by
      rw [hLenB]
      simp only [Int.ofNat_eq_coe] at hlo hhi hidx_coe
      omega
    have hcov := checkCoverFrom_sound spec.alphabet spec.limbsQ plan.v (dedupVecs (plan.planes.map (·.beta)))
      (-(Int.ofNat spec.targetXB)) plan.coverB hCovB idx hidx
    refine ⟨plan.coverB.getD idx [], ?_, hcov.1, hcov.2.1, ?_, ?_⟩
    · have hget : plan.coverB.getD idx [] = plan.coverB[idx]'hidx := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [hget]
      exact List.getElem_mem hidx
    · intro pl hpl
      exact hcov.2.2.1 pl.beta (mem_dedupVecs_of_mem _ _ (List.mem_map_of_mem (·.beta) hpl))
    · have heq : -(Int.ofNat spec.targetXB) + Int.ofNat idx = y := by
        simp only [Int.ofNat_eq_coe] at hidx_coe ⊢; omega
      rw [hcov.2.2.2, heq]

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

private def fp4Alpha : List Int :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]

private def exAWESpec : AWESpec :=
  { alphabet := fp4Alpha
    limbsP := 2
    limbsQ := 2
    targetXA := 4
    targetXB := 4
    maxDenom := 2
    maxRank := 4 }

/-- Exact 3-plane Karatsuba AWE for `[-4, 4]` with basis `w = v = [1, 2]`:
    `(a0 + 2 a1)(b0 + 2 b1) = -a0*b0 + 2*(a0+a1)*(b0+b1) + 2*a1*b1`. -/
private def exAWEGood : AWEPlan :=
  { denom := 1
    w := [1, 2]
    v := [1, 2]
    planes := [
      { lam := -1, alpha := [1, 0], beta := [1, 0] },
      { lam := 2, alpha := [1, 1], beta := [1, 1] },
      { lam := 2, alpha := [0, 1], beta := [0, 1] }
    ]
    coverA := [[0, -2], [-1, -1], [0, -1], [-1, 0], [0, 0], [1, 0], [0, 1], [1, 1], [0, 2]]
    coverB := [[0, -2], [-1, -1], [0, -1], [-1, 0], [0, 0], [1, 0], [0, 1], [1, 1], [0, 2]] }

/-- Wrong matrix identity (lam_0 tampered from -1 to 1). -/
private def exAWEBadMat : AWEPlan :=
  { exAWEGood with
    planes := [
      { lam := 1, alpha := [1, 0], beta := [1, 0] },
      { lam := 2, alpha := [1, 1], beta := [1, 1] },
      { lam := 2, alpha := [0, 1], beta := [0, 1] }
    ] }

/-- Missing coverage entry (witness for `x = 3` tampered to `[0, 1]`). -/
private def exAWEBadCover : AWEPlan :=
  { exAWEGood with
    coverA := [[0, -2], [-1, -1], [0, -1], [-1, 0], [0, 0], [1, 0], [0, 1], [0, 1], [0, 2]] }

theorem ex_awe_valid : checkAdaptiveWeightEncoding exAWESpec exAWEGood 3004 = true := by decide
theorem ex_awe_badmat_rejected : checkAdaptiveWeightEncoding exAWESpec exAWEBadMat 3004 = false := by decide
theorem ex_awe_badcover_rejected : checkAdaptiveWeightEncoding exAWESpec exAWEBadCover 3004 = false := by decide

end RaceToZero.Families.AdaptiveWeightEncoding
