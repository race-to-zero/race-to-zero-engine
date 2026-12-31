-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Exact Low-Precision Arithmetic Decomposition Verifier (`ExactLowPrecArith`)

Pure core Lean 4.14.0 verifier (zero Mathlib, zero external imports, zero `sorry`,
zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
for exact FP4 E2M1 bilinear decompositions over integer operand domains such as
`INT4 × INT4`, `INT4 × INT8`, `INT8 × INT8`, and `TERNARY × INT8`.

FP4 E2M1 exact numerical values `{0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}` are represented
exactly as integers scaled by `2`:
`fp4Scaled2 := [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]`.

Verifies exhaustively over the FULL declared integer domain `[loA, hiA] × [loB, hiB]`:
1. Every encoded slice `encA(a)[i]` and `encB(b)[i]` lies in `fp4Scaled2`.
2. Every `(a, b)` satisfies exact reconstruction
   `∑_{i < numProducts} scales[i] * encA(a)[i] * encB(b)[i] = reconDen * a * b`.
3. Every partial accumulator `∑_{i < k} scales[i] * encA(a)[i] * encB(b)[i]`
   (including the final sum at `k = numProducts`) stays within the signed two's-complement
   `accBits` bounds `[-2^(accBits - 1), 2^(accBits - 1) - 1]`.

Also proves the general **scalar-to-matrix-product lifting theorem** `lift_scalar_to_gemm`:
for any finite reduction length `k` and operand vectors `as bs : Fin k → Int` within the
verified domain,
`∑_j (reconDen * as j * bs j) = ∑_i scales[i] * (∑_j encA(as j)[i] * encB(bs j)[i])`.
-/

namespace RaceToZero.Families.ExactLowPrecArith

/-- Exact FP4 E2M1 numerical values `{0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}` scaled by `2`. -/
def fp4Scaled2 : List Int :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]

/-- Signed membership predicate for `fp4Scaled2`. -/
def isFp4Scaled2 (v : Int) : Bool :=
  fp4Scaled2.elem v

theorem isFp4Scaled2_iff (v : Int) : isFp4Scaled2 v = true ↔ v ∈ fp4Scaled2 := by
  unfold isFp4Scaled2
  exact List.elem_iff

/-- Declarative specification of an exact FP4 E2M1 bilinear decomposition. -/
structure LowPrecDecomp where
  /-- Inclusive integer domain `[loA, hiA]` for operand `a`. -/
  domA : Int × Int
  /-- Inclusive integer domain `[loB, hiB]` for operand `b`. -/
  domB : Int × Int
  /-- Number of FP4 × FP4 products per scalar multiplication. -/
  numProducts : Nat
  /-- Per-element encoding of `a` into `numProducts` FP4 E2M1 values scaled by 2. -/
  encA : Int → Array Int
  /-- Per-element encoding of `b` into `numProducts` FP4 E2M1 values scaled by 2. -/
  encB : Int → Array Int
  /-- Exact integer reconstruction weights (length `numProducts`). -/
  scales : Array Int
  /-- Positive integer reconstruction denominator (e.g. `4` for two scaled-by-2 operands). -/
  reconDen : Nat
  /-- Signed accumulator bit-width (`accBits ≥ 1`). -/
  accBits : Nat

/-- Inclusive lower bound `-2^(accBits - 1)` for signed two's-complement `accBits`. -/
def signedMin (accBits : Nat) : Int :=
  -(Int.ofNat (2 ^ (accBits - 1)))

/-- Inclusive upper bound `2^(accBits - 1) - 1` for signed two's-complement `accBits`. -/
def signedMax (accBits : Nat) : Int :=
  Int.ofNat (2 ^ (accBits - 1)) - 1

/-- Check whether `x` lies within signed two's-complement `accBits` bounds. -/
def inSignedBounds (accBits : Nat) (x : Int) : Bool :=
  decide (signedMin accBits ≤ x ∧ x ≤ signedMax accBits)

theorem inSignedBounds_iff (accBits : Nat) (x : Int) :
    inSignedBounds accBits x = true ↔ signedMin accBits ≤ x ∧ x ≤ signedMax accBits := by
  simp [inSignedBounds]

/-- Pure-core finite sum over `0, 1, ..., n - 1`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Safe integer lookup into an `Array Int` with default `0`. -/
def getInt (arr : Array Int) (i : Nat) : Int :=
  arr.getD i 0

/-- Partial reconstruction accumulator over the first `k` products. -/
def evalPartial (d : LowPrecDecomp) (a b : Int) (k : Nat) : Int :=
  sumRange k (fun i => getInt d.scales i * getInt (d.encA a) i * getInt (d.encB b) i)

/-- Full scalar reconstruction value across all `d.numProducts` products. -/
def evalRecon (d : LowPrecDecomp) (a b : Int) : Int :=
  evalPartial d a b d.numProducts

/-- Check that `arr` has length `n` and every entry is in `fp4Scaled2`. -/
def checkSlices (n : Nat) (arr : Array Int) : Bool :=
  decide (arr.size = n) && checkSlicesIdx n arr

where
  checkSlicesIdx : Nat → Array Int → Bool
    | 0, _ => true
    | k + 1, arr => checkSlicesIdx k arr && isFp4Scaled2 (getInt arr k)

theorem checkSlicesIdx_sound (n : Nat) (arr : Array Int)
    (h : checkSlices.checkSlicesIdx n arr = true) :
    ∀ i, i < n → getInt arr i ∈ fp4Scaled2 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [checkSlices.checkSlicesIdx, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < k
    · exact ih h.1 i hlt
    · have heq : i = k := by omega
      subst heq
      exact (isFp4Scaled2_iff _).mp h.2

theorem checkSlices_sound (n : Nat) (arr : Array Int)
    (h : checkSlices n arr = true) :
    arr.size = n ∧ ∀ i, i < n → getInt arr i ∈ fp4Scaled2 := by
  simp only [checkSlices, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, checkSlicesIdx_sound n arr h.2⟩

/-- Check that every partial accumulator `0 ≤ k ≤ n` stays within signed `accBits` bounds. -/
def checkPartialBounds (d : LowPrecDecomp) (a b : Int) : Nat → Bool
  | 0 => inSignedBounds d.accBits 0
  | k + 1 =>
    checkPartialBounds d a b k && inSignedBounds d.accBits (evalPartial d a b (k + 1))

theorem checkPartialBounds_sound (d : LowPrecDecomp) (a b : Int) (n : Nat)
    (h : checkPartialBounds d a b n = true) :
    ∀ k, k ≤ n → signedMin d.accBits ≤ evalPartial d a b k ∧
      evalPartial d a b k ≤ signedMax d.accBits := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact (inSignedBounds_iff _ _).mp h
  | succ m ih =>
    simp only [checkPartialBounds, Bool.and_eq_true] at h
    intro k hk
    by_cases hle : k ≤ m
    · exact ih h.1 k hle
    · have heq : k = m + 1 := by omega
      subst heq
      exact (inSignedBounds_iff _ _).mp h.2

/-- Universal boolean check over `lo, lo + 1, ..., lo + count - 1`. -/
def allRange (lo : Int) : Nat → (Int → Bool) → Bool
  | 0, _ => true
  | count + 1, p => allRange lo count p && p (lo + Int.ofNat count)

theorem allRange_sound (lo : Int) (count : Nat) (p : Int → Bool)
    (h : allRange lo count p = true) :
    ∀ x : Int, lo ≤ x → x < lo + Int.ofNat count → p x = true := by
  induction count with
  | zero => intro x h1 h2; change x < lo + 0 at h2; omega
  | succ c ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro x h1 h2
    by_cases hlt : x < lo + Int.ofNat c
    · exact ih h.1 x h1 hlt
    · have h2' : x < lo + (↑c + 1) := by
        simpa [Int.ofNat_eq_coe, Int.natCast_add] using h2
      have hlt' : ¬ x < lo + ↑c := by
        simpa [Int.ofNat_eq_coe] using hlt
      have heq : x = lo + Int.ofNat c := by
        rw [Int.ofNat_eq_coe]; omega
      subst heq
      exact h.2

/-- Number of integers in the inclusive interval `[lo, hi]` (0 if `hi < lo`). -/
def intervalLen (lo hi : Int) : Nat :=
  if lo ≤ hi then (hi - lo).toNat + 1 else 0

theorem mem_interval_lt_len (lo hi x : Int)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x < lo + Int.ofNat (intervalLen lo hi) := by
  have hle : lo ≤ hi := by omega
  simp only [intervalLen, hle, ↓reduceIte, Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_one]
  have hnonneg : 0 ≤ hi - lo := by omega
  have hto : ↑(hi - lo).toNat = hi - lo := Int.toNat_of_nonneg hnonneg
  omega

/-- Check a single `(a, b)` pair for exact reconstruction and accumulator overflow freedom. -/
def checkPair (d : LowPrecDecomp) (a b : Int) : Bool :=
  decide (evalRecon d a b = Int.ofNat d.reconDen * a * b) &&
  checkPartialBounds d a b d.numProducts

/--
Executable pure-core verifier for `LowPrecDecomp`.
Checks metadata, FP4 representability of every slice across the full domains `domA` and `domB`,
exact scalar reconstruction across the entire Cartesian product `domA × domB`,
and signed `accBits` bounds on every partial and final accumulator.
-/
def checkExactLowPrec (d : LowPrecDecomp) : Bool :=
  let lenA := intervalLen d.domA.1 d.domA.2
  let lenB := intervalLen d.domB.1 d.domB.2
  decide (0 < d.reconDen) &&
  decide (0 < d.accBits) &&
  decide (d.scales.size = d.numProducts) &&
  decide (d.domA.1 ≤ d.domA.2) &&
  decide (d.domB.1 ≤ d.domB.2) &&
  allRange d.domA.1 lenA (fun a => checkSlices d.numProducts (d.encA a)) &&
  allRange d.domB.1 lenB (fun b => checkSlices d.numProducts (d.encB b)) &&
  allRange d.domA.1 lenA (fun a =>
    allRange d.domB.1 lenB (fun b => checkPair d a b))

/-- Domain membership predicate for inclusive integer intervals. -/
def InDomain (dom : Int × Int) (x : Int) : Prop :=
  dom.1 ≤ x ∧ x ≤ dom.2

/--
Main soundness theorem for `ExactLowPrecArith`:
If `checkExactLowPrec d = true`, then:
- `d.reconDen > 0`, `d.accBits > 0`, `d.scales.size = d.numProducts`,
- every `a ∈ domA` and `b ∈ domB` has exactly `d.numProducts` slices, all in `fp4Scaled2`,
- every `(a, b) ∈ domA × domB` satisfies exact reconstruction
  `evalRecon d a b = Int.ofNat d.reconDen * a * b`,
- every partial and final accumulator `evalPartial d a b k` (`0 ≤ k ≤ d.numProducts`)
  lies within `[signedMin d.accBits, signedMax d.accBits]`.
-/
theorem checkExactLowPrec_sound (d : LowPrecDecomp)
    (h : checkExactLowPrec d = true) :
    0 < d.reconDen ∧
    0 < d.accBits ∧
    d.scales.size = d.numProducts ∧
    (∀ a, InDomain d.domA a →
      (d.encA a).size = d.numProducts ∧ ∀ i, i < d.numProducts → getInt (d.encA a) i ∈ fp4Scaled2) ∧
    (∀ b, InDomain d.domB b →
      (d.encB b).size = d.numProducts ∧ ∀ i, i < d.numProducts → getInt (d.encB b) i ∈ fp4Scaled2) ∧
    (∀ a b, InDomain d.domA a → InDomain d.domB b →
      evalRecon d a b = Int.ofNat d.reconDen * a * b ∧
      ∀ k, k ≤ d.numProducts →
        signedMin d.accBits ≤ evalPartial d a b k ∧
        evalPartial d a b k ≤ signedMax d.accBits) := by
  simp only [checkExactLowPrec, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hDen, hBits⟩, hScLen⟩, _⟩, _⟩, hEncA⟩, hEncB⟩, hPairs⟩
  refine ⟨hDen, hBits, hScLen, ?_, ?_, ?_⟩
  · intro a ha
    have hLt := mem_interval_lt_len d.domA.1 d.domA.2 a ha.1 ha.2
    have hSl := allRange_sound d.domA.1 _ _ hEncA a ha.1 hLt
    exact checkSlices_sound d.numProducts (d.encA a) hSl
  · intro b hb
    have hLt := mem_interval_lt_len d.domB.1 d.domB.2 b hb.1 hb.2
    have hSl := allRange_sound d.domB.1 _ _ hEncB b hb.1 hLt
    exact checkSlices_sound d.numProducts (d.encB b) hSl
  · intro a b ha hb
    have hLtA := mem_interval_lt_len d.domA.1 d.domA.2 a ha.1 ha.2
    have hLtB := mem_interval_lt_len d.domB.1 d.domB.2 b hb.1 hb.2
    have hRow := allRange_sound d.domA.1 _ _ hPairs a ha.1 hLtA
    have hP := allRange_sound d.domB.1 _ _ hRow b hb.1 hLtB
    simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact ⟨hP.1, checkPartialBounds_sound d a b d.numProducts hP.2⟩

/-! ## Pure Algebraic Lifting Lemmas & Scalar-to-GEMM Theorem -/

theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.mul_add]

theorem sumRange_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun j => sumRange n (fun i => f j i)) =
    sumRange n (fun i => sumRange m (fun j => f j i)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero n).symm
  | succ k ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add n (fun i => sumRange k (fun j => f j i)) (fun i => f k i)]

/--
**Scalar-to-matrix-product lifting theorem (`lift_scalar_to_gemm`):**
For any verified decomposition `d`, any finite reduction length `k`, and any
operand vectors `as bs : Fin k → Int` lying in `d.domA` and `d.domB` respectively,
the exact scaled dot product equals the weighted sum of per-slice FP4 dot products:

`∑_{j < k} (reconDen * as[j] * bs[j]) = ∑_{i < numProducts} scales[i] * (∑_{j < k} encA(as[j])[i] * encB(bs[j])[i])`.

Because this holds for every row/column dot product, it lifts exact scalar verification
directly to matrix multiplication (GEMM) of arbitrary inner dimension `k`.
-/
theorem lift_scalar_to_gemm
    (d : LowPrecDecomp) (k : Nat) (as bs : Fin k → Int)
    (hCheck : checkExactLowPrec d = true)
    (hAs : ∀ j : Fin k, InDomain d.domA (as j))
    (hBs : ∀ j : Fin k, InDomain d.domB (bs j)) :
    let getA (j : Nat) : Int := if hj : j < k then as ⟨j, hj⟩ else 0
    let getB (j : Nat) : Int := if hj : j < k then bs ⟨j, hj⟩ else 0
    sumRange k (fun j => Int.ofNat d.reconDen * getA j * getB j) =
    sumRange d.numProducts (fun i =>
      getInt d.scales i *
      sumRange k (fun j => getInt (d.encA (getA j)) i * getInt (d.encB (getB j)) i)) := by
  have hSound := (checkExactLowPrec_sound d hCheck).2.2.2.2.2
  dsimp only
  let getA (j : Nat) : Int := if hj : j < k then as ⟨j, hj⟩ else 0
  let getB (j : Nat) : Int := if hj : j < k then bs ⟨j, hj⟩ else 0
  have hStep :
      sumRange k (fun j => Int.ofNat d.reconDen * getA j * getB j) =
      sumRange k (fun j =>
        sumRange d.numProducts (fun i =>
          getInt d.scales i * (getInt (d.encA (getA j)) i * getInt (d.encB (getB j)) i))) := by
    apply sumRange_congr
    intro j hj
    have hA : InDomain d.domA (getA j) := by
      simp only [getA, hj, ↓reduceDIte]
      exact hAs ⟨j, hj⟩
    have hB : InDomain d.domB (getB j) := by
      simp only [getB, hj, ↓reduceDIte]
      exact hBs ⟨j, hj⟩
    have hEq := (hSound (getA j) (getB j) hA hB).1
    rw [← hEq]
    unfold evalRecon evalPartial
    apply sumRange_congr
    intro i _
    exact Int.mul_assoc _ _ _
  rw [hStep]
  rw [sumRange_comm k d.numProducts (fun j i =>
    getInt d.scales i * (getInt (d.encA (getA j)) i * getInt (d.encB (getB j)) i))]
  apply sumRange_congr
  intro i _
  exact sumRange_mul_left k (getInt d.scales i)
    (fun j => getInt (d.encA (getA j)) i * getInt (d.encB (getB j)) i)

/-! ## Reference Verified Instance: `INT4 × INT4` in 3 FP4 Products (Karatsuba) -/

/-- Exact 3-product Karatsuba encoding of `INT4` (`[-8, 7]`) into FP4 E2M1 scaled by 2.
Writes `a = 2 * hi + lo` with `hi = a.fdiv 2`, `lo = a.fmod 2 ∈ {0, 1}`,
and emits `(2 * hi, 2 * lo, 2 * (hi + lo))`. -/
def encInt4Karatsuba (a : Int) : Array Int :=
  let hi := a.fdiv 2
  let lo := a.fmod 2
  #[2 * hi, 2 * lo, 2 * (hi + lo)]

/-- Exact 3-product FP4 E2M1 decomposition for `INT4 × INT4` (`[-8, 7] × [-8, 7]`),
including the asymmetric endpoint `-8`. -/
def int4xInt4Decomp : LowPrecDecomp where
  domA := (-8, 7)
  domB := (-8, 7)
  numProducts := 3
  encA := encInt4Karatsuba
  encB := encInt4Karatsuba
  scales := #[2, -1, 2]
  reconDen := 4
  accBits := 10

/-- Kernel-verified theorem: `INT4 × INT4` (`[-8, 7] × [-8, 7]`) admits an exact
3-product FP4 E2M1 decomposition fitting inside signed 10-bit accumulators. -/
theorem int4xInt4_3prod_verified : checkExactLowPrec int4xInt4Decomp = true := by
  decide

end RaceToZero.Families.ExactLowPrecArith
