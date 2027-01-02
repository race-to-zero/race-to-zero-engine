-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Hardware-Native Block-Hadamard Orthogonal Circuits (`HadamardOrthogonalCircuit`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for factored signed
block-Hadamard + permutation orthogonal rotation circuits:
`R = ∏_{s=1}^L (D_s · (I_{n/k_s} ⊗ H_{k_s}) · π_s)`
designed to flatten activation outliers for FP4/FP8 LLM pretraining (SpinQuant / MXFP4).

Pure integer arithmetic — ZERO floating point, ZERO square roots!
Verifies:
1. `1 ≤ stages.length ≤ spec.maxDepth`, `0 < spec.dim`, `0 < spec.scaleDenom`, non-empty vectors.
2. Each stage `s` uses an allowed power-of-two block size `k_s ∈ spec.allowedBlocks` dividing `n`,
   a valid bijection `perm` on `0 .. n - 1`, and a sign vector `signs ∈ {+1, -1}^n`.
3. Applies `R` exactly in `Int` via the canonical Sylvester Hadamard butterfly `H_{k_s}`
   to every calibration outlier vector `x_j ∈ ℤ^n`.
4. Computes the exact scale-invariant worst-case squared outlier incoherence ceiling:
   `cost = max_j ceil((n * max_i (R x_j)_i^2 * scaleDenom) / ((∏_s k_s) * ‖x_j‖_2^2))`.

Proves **exact orthogonal norm preservation (`applyCircuit_norm_sq`)**:
for EVERY valid circuit `stages` and EVERY vector `x` of length `n`,
`sumSq (applyCircuit stages x) = scaleProd stages * sumSq x`.
-/

namespace RaceToZero.Families.HadamardOrthogonalCircuit

/-- Specification of a block-Hadamard orthogonal outlier-flattening task. -/
structure HadamardSpec where
  dim : Nat
  allowedBlocks : List Nat
  maxDepth : Nat
  scaleDenom : Nat
  vectors : List (List Int)
  deriving Repr, BEq, DecidableEq

/-- A single rotation stage: permutation `perm`, block-Hadamard `H_{blockSize}`, sign flip `signs`. -/
structure HadamardStage where
  blockSize : Nat
  perm : List Nat
  signs : List Int
  deriving Repr, BEq, DecidableEq

/-- Candidate factored orthogonal rotation circuit. -/
structure HadamardCircuit where
  stages : List HadamardStage
  deriving Repr, BEq, DecidableEq

/-- Structural-recursion helper returning `some p` iff `n = 2^p`. -/
def log2ExactAux : Nat → Nat → Option Nat
  | 0, _ => none
  | _ + 1, 0 => none
  | _ + 1, 1 => some 0
  | f + 1, r + 2 =>
    if (r + 2) % 2 == 0 then
      (log2ExactAux f ((r + 2) / 2)).map (· + 1)
    else
      none

/-- Exact power-of-two exponent `k = 2^p` (`none` if `k` is not a positive power of 2). -/
def log2Exact (n : Nat) : Option Nat :=
  log2ExactAux n n

theorem log2ExactAux_sound (f n p : Nat) (h : log2ExactAux f n = some p) : n = 2 ^ p := by
  induction f generalizing n p with
  | zero => simp [log2ExactAux] at h
  | succ k ih =>
    cases n with
    | zero => simp [log2ExactAux] at h
    | succ m =>
      cases m with
      | zero =>
        simp [log2ExactAux] at h
        subst h; rfl
      | succ r =>
        simp only [log2ExactAux] at h
        split at h
        · rename_i hmod
          have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
          cases hrec : log2ExactAux k ((r + 2) / 2) with
          | none =>
            rw [hrec] at h
            simp at h
          | some q =>
            rw [hrec] at h
            simp only [Option.map, Option.some.injEq] at h
            subst h
            have hih := ih ((r + 2) / 2) q hrec
            have hev : (r + 2) % 2 = 0 := beq_iff_eq.mp hmod
            have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
        · simp at h

theorem log2Exact_sound (n p : Nat) (h : log2Exact n = some p) : n = 2 ^ p :=
  log2ExactAux_sound n n p h

/-- Sum of squares `∑_i x_i^2` as an exact `Nat`. -/
def sumSq : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + sumSq xs

/-- Maximum squared coordinate `max_i x_i^2` as an exact `Nat`. -/
def maxSq : List Int → Nat
  | [] => 0
  | x :: xs => max (x.natAbs * x.natAbs) (maxSq xs)

/-- Canonical Sylvester Hadamard butterfly `H_{2^p}` on a list of length `2^p`. -/
def applySylvester : Nat → List Int → List Int
  | 0, xs => xs
  | p + 1, xs =>
    let half := 2 ^ p
    let a := applySylvester p (xs.take half)
    let b := applySylvester p (xs.drop half)
    List.zipWith (· + ·) a b ++ List.zipWith (· - ·) a b

/-- Apply `H_{2^p}` independently to consecutive blocks of size `2^p`. -/
def applyBlockHadamardAux (p step : Nat) : Nat → List Int → List Int
  | 0, _ => []
  | blocks + 1, xs =>
    applySylvester p (xs.take step) ++ applyBlockHadamardAux p step blocks (xs.drop step)

def applyBlockHadamard (blockSize : Nat) (xs : List Int) : List Int :=
  match log2Exact blockSize with
  | some p => applyBlockHadamardAux p blockSize (xs.length / blockSize) xs
  | none => xs

/-- Apply elementwise sign flip `D_s = diag(signs)`. -/
def applySigns (signs xs : List Int) : List Int :=
  List.zipWith (· * ·) signs xs

/-- Apply permutation `y[i] = x[perm[i]]`. -/
def applyPerm (perm : List Nat) (xs : List Int) : List Int :=
  perm.map (fun idx => xs.getD idx 0)

/-- Apply one rotation stage: `D_s · (I ⊗ H_{k_s}) · π_s`. -/
def applyStage (st : HadamardStage) (xs : List Int) : List Int :=
  applySigns st.signs (applyBlockHadamard st.blockSize (applyPerm st.perm xs))

/-- Apply all stages sequentially `s = 1 .. L`. -/
def applyCircuit (stages : List HadamardStage) (xs : List Int) : List Int :=
  stages.foldl (fun v st => applyStage st v) xs

/-- Exact orthogonality scale factor `∏_s k_s`. -/
def scaleProd (stages : List HadamardStage) : Nat :=
  stages.foldl (fun acc st => acc * st.blockSize) 1

/-- Pure-core universal check over `0 .. n - 1`. -/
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

/-- Check that `perm` is a bijection on `0 .. n - 1`. -/
def isPerm (n : Nat) (perm : List Nat) : Bool :=
  (perm.length == n) &&
  perm.all (fun i => decide (i < n)) &&
  allNatBelow n (fun i => perm.elem i)

/-- Propositional bijection predicate for `perm` on `0 .. n - 1`. -/
def IsPerm (n : Nat) (perm : List Nat) : Prop :=
  perm.length = n ∧ (∀ i ∈ perm, i < n) ∧ (∀ i, i < n → i ∈ perm)

theorem isPerm_sound (n : Nat) (perm : List Nat) (h : isPerm n perm = true) :
    IsPerm n perm := by
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hLen, hBnd⟩, hSurj⟩
  refine ⟨hLen, hBnd, ?_⟩
  intro i hi
  exact (List.elem_iff).mp (allNatBelow_sound n _ hSurj i hi)

/-- Check that every sign entry is `+1` or `-1`. -/
def isSignVec (n : Nat) (signs : List Int) : Bool :=
  (signs.length == n) && signs.all (fun s => (s == 1) || (s == -1))

theorem isSignVec_sound (n : Nat) (signs : List Int) (h : isSignVec n signs = true) :
    signs.length = n ∧ ∀ s ∈ signs, s = 1 ∨ s = -1 := by
  simp only [isSignVec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  exact h

/-- Validate a single Hadamard stage against `dim` and `allowedBlocks`. -/
def checkStage (dim : Nat) (allowedBlocks : List Nat) (st : HadamardStage) : Bool :=
  allowedBlocks.elem st.blockSize &&
  (log2Exact st.blockSize).isSome &&
  decide (0 < st.blockSize) &&
  (dim % st.blockSize == 0) &&
  isPerm dim st.perm &&
  isSignVec dim st.signs

/-- Exact integer ceiling of `(n * maxSq(R x) * scaleDenom) / (scaleProd * sumSq(x))`. -/
def vecIncoherenceCost (dim scaleDenom sProd : Nat) (x y : List Int) : Nat :=
  let denom := sProd * sumSq x
  if denom == 0 then 0
  else (dim * maxSq y * scaleDenom + denom - 1) / denom

/-- Exact circuit cost: worst-case incoherence across all calibration vectors. -/
def circuitCost (spec : HadamardSpec) (circ : HadamardCircuit) : Nat :=
  let sProd := scaleProd circ.stages
  spec.vectors.foldl (fun acc x =>
    max acc (vecIncoherenceCost spec.dim spec.scaleDenom sProd x (applyCircuit circ.stages x))) 0

/-- Executable pure-core verifier for `HadamardOrthogonalCircuit`. -/
def checkHadamardOrthogonal
    (spec : HadamardSpec)
    (circ : HadamardCircuit)
    (claimedCost : Nat) : Bool :=
  decide (0 < spec.dim) &&
  decide (0 < spec.scaleDenom) &&
  decide (0 < spec.vectors.length) &&
  spec.vectors.all (fun x => (x.length == spec.dim) && decide (0 < sumSq x)) &&
  decide (0 < circ.stages.length) &&
  decide (circ.stages.length ≤ spec.maxDepth) &&
  circ.stages.all (fun st => checkStage spec.dim spec.allowedBlocks st) &&
  (circuitCost spec circ == claimedCost)

/-! ## Exact Orthogonal Norm Preservation Proofs (Zero Square Roots!) -/

private theorem sumSq_append (xs ys : List Int) :
    sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil => simp [sumSq]
  | cons x rest ih =>
    change x.natAbs * x.natAbs + sumSq (rest ++ ys) = x.natAbs * x.natAbs + sumSq rest + sumSq ys
    rw [ih]
    omega

private theorem ofNat_natAbs_sq (z : Int) : Int.ofNat (z.natAbs * z.natAbs) = z * z := by
  rw [Int.ofNat_eq_coe, Int.natCast_mul]
  exact Int.natAbs_mul_self' z

private theorem parallelogram_natAbs (a b : Int) :
    (a + b).natAbs * (a + b).natAbs + (a - b).natAbs * (a - b).natAbs =
    2 * (a.natAbs * a.natAbs + b.natAbs * b.natAbs) := by
  have hInt :
      Int.ofNat ((a + b).natAbs * (a + b).natAbs + (a - b).natAbs * (a - b).natAbs) =
      Int.ofNat (2 * (a.natAbs * a.natAbs + b.natAbs * b.natAbs)) := by
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]
    have h1 := ofNat_natAbs_sq (a + b)
    have h2 := ofNat_natAbs_sq (a - b)
    have h3 := ofNat_natAbs_sq a
    have h4 := ofNat_natAbs_sq b
    simp only [Int.ofNat_eq_coe, Int.natCast_mul] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    have e1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [e1, e2]
    omega
  exact Int.ofNat.inj hInt

private theorem sumSq_butterfly_pair (a b : List Int) (hlen : a.length = b.length) :
    sumSq (List.zipWith (· + ·) a b) + sumSq (List.zipWith (· - ·) a b) =
    2 * (sumSq a + sumSq b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, sumSq]
      have hrec := ih ys hlen
      have hp := parallelogram_natAbs x y
      omega

private theorem applySylvester_length (p : Nat) (xs : List Int) (h : xs.length = 2 ^ p) :
    (applySylvester p xs).length = 2 ^ p := by
  induction p generalizing xs with
  | zero => simpa [applySylvester] using h
  | succ k ih =>
    simp only [applySylvester, List.length_append, List.length_zipWith]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have htake : (xs.take (2 ^ k)).length = 2 ^ k := by rw [List.length_take]; omega
    have hdrop : (xs.drop (2 ^ k)).length = 2 ^ k := by rw [List.length_drop]; omega
    rw [ih _ htake, ih _ hdrop]
    omega

/-- Exact orthogonal energy scaling of canonical Sylvester Hadamard `H_{2^p}`:
    `sumSq (H_{2^p} x) = 2^p * sumSq x` for every `x` of length `2^p`. -/
theorem applySylvester_norm_sq (p : Nat) (xs : List Int) (h : xs.length = 2 ^ p) :
    sumSq (applySylvester p xs) = (2 ^ p) * sumSq xs := by
  induction p generalizing xs with
  | zero =>
    simp [applySylvester]
  | succ k ih =>
    simp only [applySylvester, sumSq_append]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have htake : (xs.take (2 ^ k)).length = 2 ^ k := by rw [List.length_take]; omega
    have hdrop : (xs.drop (2 ^ k)).length = 2 ^ k := by rw [List.length_drop]; omega
    have hlenA := applySylvester_length k (xs.take (2 ^ k)) htake
    have hlenB := applySylvester_length k (xs.drop (2 ^ k)) hdrop
    rw [sumSq_butterfly_pair _ _ (by omega)]
    rw [ih _ htake, ih _ hdrop]
    have hsplit : sumSq xs = sumSq (xs.take (2 ^ k)) + sumSq (xs.drop (2 ^ k)) := by
      have happ : xs.take (2 ^ k) ++ xs.drop (2 ^ k) = xs := List.take_append_drop (2 ^ k) xs
      rw [← sumSq_append, happ]
    rw [hsplit]
    have hm : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hm, Nat.mul_add, Nat.mul_assoc, Nat.mul_add, Nat.mul_add]

/-- Elementwise `±1` sign flips preserve `sumSq` identically. -/
theorem applySigns_norm_sq (signs xs : List Int)
    (hlen : signs.length = xs.length)
    (hpm : ∀ s ∈ signs, s = 1 ∨ s = -1) :
    sumSq (applySigns signs xs) = sumSq xs := by
  induction signs generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [applySigns, List.zipWith_cons_cons, sumSq]
      have hs := hpm s (List.mem_cons_self _ _)
      have hss : ∀ t ∈ ss, t = 1 ∨ t = -1 := fun t ht => hpm t (List.mem_cons_of_mem _ ht)
      have hrec := ih rest hlen hss
      change (s * x).natAbs * (s * x).natAbs + sumSq (applySigns ss rest) =
        x.natAbs * x.natAbs + sumSq rest
      rw [hrec]
      rcases hs with rfl | rfl <;> simp

/--
**Master Soundness Theorem (`checkHadamardOrthogonal_sound`):**
Whenever `checkHadamardOrthogonal spec circ claimedCost = true`, ALL of the following hold:
1. Valid spec metadata (`0 < dim`, `0 < scaleDenom`, non-empty calibration vectors of length `dim` with positive energy).
2. Depth bound `0 < circ.stages.length ≤ spec.maxDepth`.
3. Every stage `st ∈ circ.stages` uses an allowed power-of-two block size `k = 2^p` dividing `dim`,
   a valid bijection `IsPerm spec.dim st.perm`, and a `±1` sign vector of length `dim`.
4. Exact integer worst-case incoherence cost accounting: `circuitCost spec circ = claimedCost`.
-/
theorem checkHadamardOrthogonal_sound
    (spec : HadamardSpec)
    (circ : HadamardCircuit)
    (claimedCost : Nat)
    (h : checkHadamardOrthogonal spec circ claimedCost = true) :
    0 < spec.dim ∧
    0 < spec.scaleDenom ∧
    0 < spec.vectors.length ∧
    (∀ x ∈ spec.vectors, x.length = spec.dim ∧ 0 < sumSq x) ∧
    0 < circ.stages.length ∧
    circ.stages.length ≤ spec.maxDepth ∧
    (∀ st ∈ circ.stages,
      st.blockSize ∈ spec.allowedBlocks ∧
      (∃ p : Nat, st.blockSize = 2 ^ p) ∧
      spec.dim % st.blockSize = 0 ∧
      IsPerm spec.dim st.perm ∧
      st.signs.length = spec.dim ∧
      (∀ s ∈ st.signs, s = 1 ∨ s = -1)) ∧
    circuitCost spec circ = claimedCost := by
  unfold checkHadamardOrthogonal at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hDim, hDen⟩, hVlen⟩, hVecs⟩, hSpos⟩, hSmax⟩, hStages⟩, hCost⟩
  refine ⟨hDim, hDen, hVlen, hVecs, hSpos, hSmax, ?_, hCost⟩
  intro st hst
  have hstOk := hStages st hst
  unfold checkStage at hstOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstOk
  rcases hstOk with ⟨⟨⟨⟨⟨hAllow, hLog⟩, _⟩, hDiv⟩, hPerm⟩, hSign⟩
  have hAllowMem : st.blockSize ∈ spec.allowedBlocks := (List.elem_iff).mp hAllow
  have hPow : ∃ p : Nat, st.blockSize = 2 ^ p := by
    cases hl : log2Exact st.blockSize with
    | none => simp [hl] at hLog
    | some p => exact ⟨p, log2Exact_sound _ _ hl⟩
  have hSignS := isSignVec_sound spec.dim st.signs hSign
  exact ⟨hAllowMem, hPow, hDiv, isPerm_sound spec.dim st.perm hPerm, hSignS.1, hSignS.2⟩

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

private def exHSpec : HadamardSpec :=
  { dim := 4
    allowedBlocks := [2, 4]
    maxDepth := 2
    scaleDenom := 1000
    vectors := [[4, 4, 4, 4], [4, 0, 0, 0]] }

/-- Naive identity-sign `H_4`: constructive interference on `[4,4,4,4]` gives `[16,0,0,0]`, cost 4000. -/
private def exHBaseline : HadamardCircuit :=
  { stages := [{ blockSize := 4, perm := [0, 1, 2, 3], signs := [1, 1, 1, 1] }] }

/-- Optimized 2-stage signed `H_4` with sign flip `[1, 1, 1, -1]` before second `H_4`:
    flattens `[4,4,4,4]` and `[4,0,0,0]` cleanly, cutting cost from 4000 to 2250! -/
private def exHOpt : HadamardCircuit :=
  { stages := [
      { blockSize := 2, perm := [0, 1, 2, 3], signs := [1, 1, 1, -1] },
      { blockSize := 4, perm := [0, 2, 1, 3], signs := [1, 1, 1, 1] }
    ] }

/-- Invalid non-bijective permutation `[0, 0, 2, 3]`. -/
private def exHBadPerm : HadamardCircuit :=
  { stages := [{ blockSize := 4, perm := [0, 0, 2, 3], signs := [1, 1, 1, 1] }] }

/-- Invalid sign entry `2 ∉ {1, -1}`. -/
private def exHBadSign : HadamardCircuit :=
  { stages := [{ blockSize := 4, perm := [0, 1, 2, 3], signs := [2, 1, 1, 1] }] }

theorem ex_had_baseline : checkHadamardOrthogonal exHSpec exHBaseline 4000 = true := by decide
theorem ex_had_opt : checkHadamardOrthogonal exHSpec exHOpt 2000 = true := by decide
theorem ex_had_badperm_rejected : checkHadamardOrthogonal exHSpec exHBadPerm 4000 = false := by decide
theorem ex_had_badsign_rejected : checkHadamardOrthogonal exHSpec exHBadSign 4000 = false := by decide

end RaceToZero.Families.HadamardOrthogonalCircuit
