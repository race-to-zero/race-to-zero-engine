-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 12: Certified Continuous-Domain Polynomial Approximation (`CertifiedPolyApprox`)

Pure core Lean 4.14.0 verifier (zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for composed polynomial
schedules `F = p_T ∘ ... ∘ p_1` over a rational interval `[a, b] ⊂ ℚ`.

Proves universal supremum approximation:
```
  ∀ s ∈ [domainLo / domainScale, domainHi / domainScale] (s : RatQ),
    |F(s) - g(s)| ≤ epsNum / epsDen
```
via step-by-step exact Taylor-centered algebraic Lipschitz composition and exact
rounding-error propagation — completely avoiding degree-`d^T` polynomial expansion blowup.

Directly supports Muon / Newton-Schulz matrix orthogonalization schedules (`g(s) = 1`
on `[sigma_min, 1]`, minimizing exact matmul cost `sum_t stepMatmuls(p_t)`).
-/

namespace RaceToZero.Families.CertifiedPolyApprox

/-! ## Minimal Pure-Core Exact Rationals (`RatQ`) -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def qOfInt (k : Int) : RatQ := ⟨k, 1, Nat.zero_lt_one⟩

def qScaled (n : Int) (q : Nat) (hq : 0 < q) : RatQ := ⟨n, q, hq⟩

def qAdd (x y : RatQ) : RatQ :=
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qNeg (x : RatQ) : RatQ :=
  ⟨-x.num, x.den, x.den_pos⟩

def qSub (x y : RatQ) : RatQ :=
  ⟨x.num * Int.ofNat y.den - y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qMul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qAbs (x : RatQ) : RatQ :=
  ⟨Int.ofNat x.num.natAbs, x.den, x.den_pos⟩

def qPow (x : RatQ) : Nat → RatQ
  | 0 => qOfInt 1
  | k + 1 => qMul x (qPow x k)

def qLe (x y : RatQ) : Prop :=
  x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den

def qEq (x y : RatQ) : Prop :=
  x.num * Int.ofNat y.den = y.num * Int.ofNat x.den

private theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n :=
  Int.ofNat_lt.mpr h

private theorem ofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  Int.ofNat_zero_le n

private theorem ofNat_mul_exp (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b :=
  (Int.ofNat_mul a b).symm

private theorem ofNat_add_exp (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b :=
  (Int.ofNat_add a b).symm

private theorem ofNat_one_eq : Int.ofNat 1 = (1 : Int) := rfl

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_mul_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hab | hc0
  · omega
  · omega

private theorem int_le_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hgt : b < a := by omega
  have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hgt hc
  omega

theorem qEq_refl (x : RatQ) : qEq x x := rfl

theorem qEq_symm {x y : RatQ} (h : qEq x y) : qEq y x := h.symm

theorem qEq_trans {x y z : RatQ} (h1 : qEq x y) (h2 : qEq y z) : qEq x z := by
  unfold qEq at *
  apply int_mul_cancel_pos (ofNat_pos y.den_pos)
  calc
    x.num * Int.ofNat z.den * Int.ofNat y.den
        = (x.num * Int.ofNat y.den) * Int.ofNat z.den := by
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    _ = (y.num * Int.ofNat x.den) * Int.ofNat z.den := by rw [h1]
    _ = (y.num * Int.ofNat z.den) * Int.ofNat x.den := by
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    _ = (z.num * Int.ofNat y.den) * Int.ofNat x.den := by rw [h2]
    _ = z.num * Int.ofNat x.den * Int.ofNat y.den := by
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qLe_refl (x : RatQ) : qLe x x := Int.le_refl _

theorem qLe_trans {x y z : RatQ} (h1 : qLe x y) (h2 : qLe y z) : qLe x z := by
  unfold qLe at *
  apply int_le_of_mul_pos (ofNat_pos y.den_pos)
  have m1 : x.num * Int.ofNat y.den * Int.ofNat z.den ≤ y.num * Int.ofNat x.den * Int.ofNat z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (ofNat_nonneg z.den)
  have m2 : y.num * Int.ofNat z.den * Int.ofNat x.den ≤ z.num * Int.ofNat y.den * Int.ofNat x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (ofNat_nonneg x.den)
  have e1 : x.num * Int.ofNat z.den * Int.ofNat y.den = x.num * Int.ofNat y.den * Int.ofNat z.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qLe_of_qEq_left {x x' y : RatQ} (h : qEq x x') (hle : qLe x y) : qLe x' y :=
  qLe_trans (by unfold qLe qEq at *; omega) hle

theorem qLe_of_qEq_right {x y y' : RatQ} (h : qEq y y') (hle : qLe x y) : qLe x y' :=
  qLe_trans hle (by unfold qLe qEq at *; omega)

theorem qAdd_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq qAdd at *
  simp only [ofNat_mul_exp, Int.add_mul]
  have t1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (a.num * Int.ofNat a'.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t1' : a'.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      (a'.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t2 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (b.num * Int.ofNat b'.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t2' : b'.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      (b'.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [t1, t1', t2, t2', ha, hb]

theorem qSub_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by
  unfold qEq qSub at *
  simp only [ofNat_mul_exp, Int.sub_mul]
  have t1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (a.num * Int.ofNat a'.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t1' : a'.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      (a'.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t2 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (b.num * Int.ofNat b'.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t2' : b'.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      (b'.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [t1, t1', t2, t2', ha, hb]

theorem qMul_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq qMul at *
  simp only [ofNat_mul_exp]
  calc
    a.num * b.num * (Int.ofNat a'.den * Int.ofNat b'.den)
        = (a.num * Int.ofNat a'.den) * (b.num * Int.ofNat b'.den) := by
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    _ = (a'.num * Int.ofNat a.den) * (b'.num * Int.ofNat b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (Int.ofNat a.den * Int.ofNat b.den) := by
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qAbs_congr {a a' : RatQ} (ha : qEq a a') : qEq (qAbs a) (qAbs a') := by
  unfold qEq qAbs at *
  dsimp only
  have h1 : (a.num * Int.ofNat a'.den).natAbs = (a'.num * Int.ofNat a.den).natAbs :=
    congrArg Int.natAbs ha
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  change a.num.natAbs * a'.den = a'.num.natAbs * a.den at h1
  rw [← ofNat_mul_exp, ← ofNat_mul_exp, h1]

theorem qAdd_comm (x y : RatQ) : qEq (qAdd x y) (qAdd y x) := by
  unfold qEq qAdd
  simp only [ofNat_mul_exp, Int.add_mul]
  rw [Int.add_comm]
  congr 1 <;> simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qAdd_assoc (x y z : RatQ) : qEq (qAdd (qAdd x y) z) (qAdd x (qAdd y z)) := by
  unfold qEq qAdd
  simp only [ofNat_mul_exp, Int.add_mul, Int.mul_add]
  rw [Int.add_assoc]
  have e1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
      x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
      y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
      z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [e1, e2, e3]

theorem qAdd_zero_left (x : RatQ) : qEq (qAdd (qOfInt 0) x) x := by
  unfold qEq qAdd qOfInt
  simp only [ofNat_one_eq, Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem qAdd_zero_right (x : RatQ) : qEq (qAdd x (qOfInt 0)) x := by
  unfold qEq qAdd qOfInt
  simp only [ofNat_one_eq, Int.zero_mul, Int.add_zero, Int.mul_one, Nat.mul_one]

theorem qMul_comm (x y : RatQ) : qEq (qMul x y) (qMul y x) := by
  unfold qEq qMul
  simp only [ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qMul_assoc (x y z : RatQ) : qEq (qMul (qMul x y) z) (qMul x (qMul y z)) := by
  unfold qEq qMul
  simp only [ofNat_mul_exp, Int.mul_assoc]

theorem qMul_one_left (x : RatQ) : qEq (qMul (qOfInt 1) x) x := by
  unfold qEq qMul qOfInt
  simp only [ofNat_one_eq, Int.one_mul, Nat.one_mul]

theorem qMul_one_right (x : RatQ) : qEq (qMul x (qOfInt 1)) x := by
  unfold qEq qMul qOfInt
  simp only [ofNat_one_eq, Int.mul_one, Nat.mul_one]

theorem qMul_zero_right (x : RatQ) : qEq (qMul x (qOfInt 0)) (qOfInt 0) := by
  unfold qEq qMul qOfInt
  simp only [ofNat_one_eq, Int.mul_zero, Int.zero_mul]

theorem qMul_add (x y z : RatQ) : qEq (qMul x (qAdd y z)) (qAdd (qMul x y) (qMul x z)) := by
  unfold qEq qMul qAdd
  simp only [ofNat_mul_exp, Int.mul_add, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qAdd_mul (x y z : RatQ) : qEq (qMul (qAdd x y) z) (qAdd (qMul x z) (qMul y z)) :=
  qEq_trans (qMul_comm (qAdd x y) z)
    (qEq_trans (qMul_add z x y) (qAdd_congr (qMul_comm z x) (qMul_comm z y)))

theorem qAdd_sub_cancel (x y : RatQ) : qEq (qAdd y (qSub x y)) x := by
  unfold qEq qAdd qSub
  simp only [ofNat_mul_exp, Int.add_mul, Int.sub_mul]
  have e1 : y.num * (Int.ofNat x.den * Int.ofNat y.den) * Int.ofNat x.den =
      y.num * Int.ofNat x.den * Int.ofNat y.den * Int.ofNat x.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : x.num * Int.ofNat y.den * Int.ofNat y.den * Int.ofNat x.den =
      x.num * (Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den)) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qAbs_nonneg (x : RatQ) : qLe (qOfInt 0) (qAbs x) := by
  unfold qLe qOfInt qAbs
  simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
  exact ofNat_nonneg x.num.natAbs

theorem int_natAbs_add_le (a b : Int) : Int.ofNat (a + b).natAbs ≤ Int.ofNat a.natAbs + Int.ofNat b.natAbs := by
  have h := Int.natAbs_add_le a b
  have hI : Int.ofNat (a + b).natAbs ≤ Int.ofNat (a.natAbs + b.natAbs) := Int.ofNat_le.mpr h
  simpa only [ofNat_add_exp] using hI

theorem qAbs_add_le (x y : RatQ) : qLe (qAbs (qAdd x y)) (qAdd (qAbs x) (qAbs y)) := by
  unfold qLe qAbs qAdd
  simp only [ofNat_mul_exp]
  have htri := int_natAbs_add_le (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den)
  have h1 : (x.num * Int.ofNat y.den).natAbs = x.num.natAbs * y.den := by
    rw [Int.natAbs_mul]; rfl
  have h2 : (y.num * Int.ofNat x.den).natAbs = y.num.natAbs * x.den := by
    rw [Int.natAbs_mul]; rfl
  rw [h1, h2, ofNat_mul_exp, ofNat_mul_exp] at htri
  exact Int.mul_le_mul_of_nonneg_right htri (Int.mul_nonneg (ofNat_nonneg x.den) (ofNat_nonneg y.den))

theorem qAbs_mul (x y : RatQ) : qEq (qAbs (qMul x y)) (qMul (qAbs x) (qAbs y)) := by
  unfold qEq qAbs qMul
  rw [Int.natAbs_mul]
  simp only [ofNat_mul_exp]

theorem qAbs_pow (x : RatQ) (k : Nat) : qEq (qAbs (qPow x k)) (qPow (qAbs x) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [qPow]
    exact qEq_trans (qAbs_mul x (qPow x k)) (qMul_congr (qEq_refl _) ih)

theorem qAdd_le_add {a a' b b' : RatQ} (ha : qLe a a') (hb : qLe b b') :
    qLe (qAdd a b) (qAdd a' b') := by
  unfold qLe qAdd at *
  simp only [ofNat_mul_exp, Int.add_mul]
  have ha' : a.num * Int.ofNat a'.den * (Int.ofNat b.den * Int.ofNat b'.den) ≤
      a'.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat b'.den) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (ofNat_nonneg b.den) (ofNat_nonneg b'.den))
  have hb' : b.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat a'.den) ≤
      b'.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat a'.den) :=
    Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg (ofNat_nonneg a.den) (ofNat_nonneg a'.den))
  have t1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      a.num * Int.ofNat a'.den * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t1' : a'.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      a'.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t2 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      b.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have t2' : b'.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      b'.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qMul_le_mul_nonneg {a a' b b' : RatQ}
    (ha0 : qLe (qOfInt 0) a) (hb0 : qLe (qOfInt 0) b)
    (ha : qLe a a') (hb : qLe b b') :
    qLe (qMul a b) (qMul a' b') := by
  unfold qLe qMul qOfInt at *
  simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, ofNat_mul_exp] at *
  have ha'0 : 0 ≤ a'.num := by
    have hmul : 0 ≤ a'.num * Int.ofNat a.den := by
      have h1 : 0 ≤ a.num * Int.ofNat a'.den := Int.mul_nonneg ha0 (ofNat_nonneg a'.den)
      omega
    apply Classical.byContradiction
    intro hlt
    have hneg : a'.num < 0 := by omega
    have : a'.num * Int.ofNat a.den < 0 := Int.mul_neg_of_neg_of_pos hneg (ofNat_pos a.den_pos)
    omega
  have m1 : (a.num * Int.ofNat a'.den) * (b.num * Int.ofNat b'.den) ≤
      (a'.num * Int.ofNat a.den) * (b.num * Int.ofNat b'.den) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg hb0 (ofNat_nonneg b'.den))
  have m2 : (a'.num * Int.ofNat a.den) * (b.num * Int.ofNat b'.den) ≤
      (a'.num * Int.ofNat a.den) * (b'.num * Int.ofNat b.den) :=
    Int.mul_le_mul_of_nonneg_left hb (Int.mul_nonneg ha'0 (ofNat_nonneg a.den))
  have e1 : a.num * b.num * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (a.num * Int.ofNat a'.den) * (b.num * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : a'.num * b'.num * (Int.ofNat a.den * Int.ofNat b.den) =
      (a'.num * Int.ofNat a.den) * (b'.num * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qPow_nonneg {a : RatQ} (h0 : qLe (qOfInt 0) a) (k : Nat) :
    qLe (qOfInt 0) (qPow a k) := by
  induction k with
  | zero =>
    unfold qPow qLe qOfInt; simp only [ofNat_one_eq]; omega
  | succ k ih =>
    simp only [qPow]
    have hmul := qMul_le_mul_nonneg (qLe_refl (qOfInt 0)) (qLe_refl (qOfInt 0)) h0 ih
    exact qLe_of_qEq_left (qMul_zero_right (qOfInt 0)) hmul

theorem qPow_le_pow_nonneg {a b : RatQ} (h0 : qLe (qOfInt 0) a) (hle : qLe a b) (k : Nat) :
    qLe (qPow a k) (qPow b k) := by
  induction k with
  | zero => exact qLe_refl _
  | succ k ih =>
    simp only [qPow]
    exact qMul_le_mul_nonneg h0 (qPow_nonneg h0 k) hle ih

theorem qSub_tri (x y z : RatQ) :
    qLe (qAbs (qSub x z)) (qAdd (qAbs (qSub x y)) (qAbs (qSub y z))) := by
  have heq : qEq (qSub x z) (qAdd (qSub x y) (qSub y z)) := by
    unfold qEq qSub qAdd
    simp only [ofNat_mul_exp, Int.sub_mul, Int.add_mul]
    have p1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den) =
        x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have p2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den) =
        y.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have p3 : z.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) =
        z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hcancel :
        (x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den) -
         y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) +
        (y.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den) -
         z.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den)) =
        x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) -
        z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den) := by
      omega
    have f1 : x.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den)) =
        x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat z.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have f2 : z.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den)) =
        z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat z.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hL : x.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den)) -
        z.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den)) =
        (x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) -
         z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den)) * (Int.ofNat x.den * Int.ofNat z.den) := by
      rw [Int.sub_mul, ← f1, ← f2]
    have hR : ((x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den) -
         y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) +
        (y.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den) -
         z.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den))) * (Int.ofNat x.den * Int.ofNat z.den) =
        (x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) -
         z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den)) * (Int.ofNat x.den * Int.ofNat z.den) := by
      rw [hcancel]
    have hR' : (x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den) -
         y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) * (Int.ofNat x.den * Int.ofNat z.den) +
        (y.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den) -
         z.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den)) * (Int.ofNat x.den * Int.ofNat z.den) =
        (x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) -
         z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den)) * (Int.ofNat x.den * Int.ofNat z.den) := by
      rw [← Int.add_mul, hcancel]
    simp only [Int.sub_mul] at hR'
    omega
  exact qLe_of_qEq_left (qEq_symm (qAbs_congr heq)) (qAbs_add_le (qSub x y) (qSub y z))

/-! ## Finite Sums over `RatQ` and Binomial Theorem -/

def finSumQ : Nat → (Nat → RatQ) → RatQ
  | 0, _ => qOfInt 0
  | k + 1, f => qAdd (finSumQ k f) (f k)

theorem finSumQ_congr {n : Nat} {f g : Nat → RatQ} (h : ∀ i, i < n → qEq (f i) (g i)) :
    qEq (finSumQ n f) (finSumQ n g) := by
  induction n with
  | zero => exact qEq_refl _
  | succ k ih =>
    simp only [finSumQ]
    exact qAdd_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem finSumQ_add (n : Nat) (f g : Nat → RatQ) :
    qEq (finSumQ n (fun i => qAdd (f i) (g i))) (qAdd (finSumQ n f) (finSumQ n g)) := by
  induction n with
  | zero => exact qEq_symm (qAdd_zero_left _)
  | succ k ih =>
    simp only [finSumQ]
    have h1 := qAdd_congr ih (qEq_refl (qAdd (f k) (g k)))
    have h2 := qAdd_assoc (finSumQ k f) (finSumQ k g) (qAdd (f k) (g k))
    have h3 : qEq (qAdd (finSumQ k g) (qAdd (f k) (g k))) (qAdd (f k) (qAdd (finSumQ k g) (g k))) :=
      qEq_trans (qEq_symm (qAdd_assoc _ _ _))
        (qEq_trans (qAdd_congr (qAdd_comm _ _) (qEq_refl _)) (qAdd_assoc _ _ _))
    have h4 := qAdd_congr (qEq_refl (finSumQ k f)) h3
    have h5 := qEq_symm (qAdd_assoc (finSumQ k f) (f k) (qAdd (finSumQ k g) (g k)))
    exact qEq_trans h1 (qEq_trans h2 (qEq_trans h4 h5))

theorem finSumQ_mul_left (n : Nat) (c : RatQ) (f : Nat → RatQ) :
    qEq (finSumQ n (fun i => qMul c (f i))) (qMul c (finSumQ n f)) := by
  induction n with
  | zero => exact qEq_symm (qMul_zero_right c)
  | succ k ih =>
    simp only [finSumQ]
    exact qEq_trans (qAdd_congr ih (qEq_refl _)) (qEq_symm (qMul_add c (finSumQ k f) (f k)))

theorem finSumQ_swap (n m : Nat) (f : Nat → Nat → RatQ) :
    qEq (finSumQ n (fun i => finSumQ m (fun j => f i j)))
        (finSumQ m (fun j => finSumQ n (fun i => f i j))) := by
  induction n with
  | zero =>
    simp only [finSumQ]
    clear f
    induction m with
    | zero => exact qEq_refl _
    | succ k ih =>
      simp only [finSumQ]
      exact qEq_trans ih (qEq_symm (qAdd_zero_right _))
  | succ k ih =>
    simp only [finSumQ]
    exact qEq_trans (qAdd_congr ih (qEq_refl _)) (qEq_symm (finSumQ_add m _ _))

theorem finSumQ_extend (n m : Nat) (hle : n ≤ m) (f : Nat → RatQ)
    (hz : ∀ i, n ≤ i → i < m → qEq (f i) (qOfInt 0)) :
    qEq (finSumQ n f) (finSumQ m f) := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; exact qEq_refl _
  | succ k ih =>
    by_cases hEq : n = k + 1
    · subst hEq; exact qEq_refl _
    · have hlk : n ≤ k := by omega
      simp only [finSumQ]
      have h1 := ih hlk (fun i hni hik => hz i hni (Nat.lt_succ_of_lt hik))
      have h2 := hz k hlk (Nat.lt_succ_self k)
      exact qEq_trans (qEq_symm (qAdd_zero_right _)) (qAdd_congr h1 (qEq_symm h2))

/-- Binomial coefficients `C(n, k)`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_gt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [natChoose]
      rw [ih (by omega), ih (by omega)]

theorem qPow_add_eq_binom (m d : RatQ) (k : Nat) :
    qEq (qPow (qAdd m d) k)
      (finSumQ (k + 1) (fun j =>
        qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))) := by
  induction k with
  | zero =>
    simp only [qPow, finSumQ, natChoose, Nat.sub_zero]
    exact qEq_symm (qEq_trans (qAdd_zero_left _) (qEq_trans (qMul_one_left _) (qMul_one_left _)))
  | succ k ih =>
    simp only [qPow]
    have hsplit : qEq (qMul (qAdd m d) (qPow (qAdd m d) k))
        (qAdd (qMul m (finSumQ (k + 1) (fun j =>
                qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))))
              (qMul d (finSumQ (k + 1) (fun j =>
                qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))))) :=
      qEq_trans (qAdd_mul m d (qPow (qAdd m d) k))
        (qAdd_congr (qMul_congr (qEq_refl m) ih) (qMul_congr (qEq_refl d) ih))
    let g1 : Nat → RatQ := fun j =>
      qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k + 1 - j)) (qPow d j))
    let g2 : Nat → RatQ := fun j =>
      match j with
      | 0 => qOfInt 0
      | j' + 1 => qMul (qOfInt (Int.ofNat (natChoose k j'))) (qMul (qPow m (k - j')) (qPow d (j' + 1)))
    have hm_sum : qEq (qMul m (finSumQ (k + 1) (fun j =>
          qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))))
        (finSumQ (k + 2) g1) := by
      have h1 := qEq_symm (finSumQ_mul_left (k + 1) m (fun j =>
        qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j))))
      have h2 : qEq (finSumQ (k + 1) (fun j =>
            qMul m (qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))))
          (finSumQ (k + 1) g1) := by
        apply finSumQ_congr
        intro j hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        dsimp only [g1]
        rw [hsub, qPow]
        have s1 := qEq_symm (qMul_assoc m (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))
        have s2 := qMul_congr (qMul_comm m (qOfInt (Int.ofNat (natChoose k j))))
          (qEq_refl (qMul (qPow m (k - j)) (qPow d j)))
        have s3 := qMul_assoc (qOfInt (Int.ofNat (natChoose k j))) m (qMul (qPow m (k - j)) (qPow d j))
        have s4 := qMul_congr (qEq_refl (qOfInt (Int.ofNat (natChoose k j))))
          (qEq_symm (qMul_assoc m (qPow m (k - j)) (qPow d j)))
        exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))
      have h3 : qEq (finSumQ (k + 1) g1) (finSumQ (k + 2) g1) := by
        apply finSumQ_extend (k + 1) (k + 2) (Nat.le_succ _) g1
        intro i hi1 hi2
        have hi : i = k + 1 := by omega
        subst hi
        dsimp only [g1]
        rw [natChoose_gt (Nat.lt_succ_self k)]
        exact qEq_trans (qMul_comm (qOfInt 0) _) (qMul_zero_right _)
      exact qEq_trans h1 (qEq_trans h2 h3)
    have hd_sum : qEq (qMul d (finSumQ (k + 1) (fun j =>
          qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))))
        (finSumQ (k + 2) g2) := by
      have h1 := qEq_symm (finSumQ_mul_left (k + 1) d (fun j =>
        qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j))))
      have hshift : ∀ n, qEq (finSumQ n (fun j =>
            qMul d (qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow m (k - j)) (qPow d j)))))
          (finSumQ (n + 1) g2) := by
        intro n
        induction n with
        | zero =>
          simp only [finSumQ, g2]
          exact qEq_symm (qAdd_zero_left _)
        | succ r ihr =>
          simp only [finSumQ]
          apply qAdd_congr ihr
          dsimp only [g2]
          simp only [qPow]
          have s1 := qEq_symm (qMul_assoc d (qOfInt (Int.ofNat (natChoose k r))) (qMul (qPow m (k - r)) (qPow d r)))
          have s2 := qMul_congr (qMul_comm d (qOfInt (Int.ofNat (natChoose k r))))
            (qEq_refl (qMul (qPow m (k - r)) (qPow d r)))
          have s3 := qMul_assoc (qOfInt (Int.ofNat (natChoose k r))) d (qMul (qPow m (k - r)) (qPow d r))
          have s4 : qEq (qMul d (qMul (qPow m (k - r)) (qPow d r))) (qMul (qPow m (k - r)) (qMul d (qPow d r))) :=
            qEq_trans (qEq_symm (qMul_assoc d _ _))
              (qEq_trans (qMul_congr (qMul_comm d _) (qEq_refl _)) (qMul_assoc _ d _))
          exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qMul_congr (qEq_refl _) s4)))
      exact qEq_trans h1 (hshift (k + 1))
    have hcomb := qEq_trans hsplit (qEq_trans (qAdd_congr hm_sum hd_sum) (qEq_symm (finSumQ_add (k + 2) g1 g2)))
    apply qEq_trans hcomb
    apply finSumQ_congr
    intro j _
    cases j with
    | zero =>
      dsimp only [g1, g2]
      simp only [natChoose, Nat.sub_zero]
      exact qAdd_zero_right _
    | succ j' =>
      dsimp only [g1, g2]
      simp only [natChoose, Nat.succ_sub_succ]
      have hcommAdd : qEq
          (qAdd (qMul (qOfInt (Int.ofNat (natChoose k (j' + 1)))) (qMul (qPow m (k - j')) (qPow d (j' + 1))))
                (qMul (qOfInt (Int.ofNat (natChoose k j'))) (qMul (qPow m (k - j')) (qPow d (j' + 1)))))
          (qMul (qAdd (qOfInt (Int.ofNat (natChoose k (j' + 1)))) (qOfInt (Int.ofNat (natChoose k j'))))
                (qMul (qPow m (k - j')) (qPow d (j' + 1)))) :=
        qEq_symm (qAdd_mul _ _ _)
      have hc : qEq
          (qAdd (qOfInt (Int.ofNat (natChoose k (j' + 1)))) (qOfInt (Int.ofNat (natChoose k j'))))
          (qOfInt (Int.ofNat (natChoose k j' + natChoose k (j' + 1)))) := by
        unfold qEq qAdd qOfInt
        simp only [ofNat_one_eq, Nat.mul_one, Int.mul_one, ofNat_add_exp]
        rw [Int.add_comm]
      exact qEq_trans hcommAdd (qMul_congr hc (qEq_refl _))

/-! ## Polynomial Evaluation and Exact Integer Taylor Expansion -/

def evalPolyQ (scale : Nat) (hQ : 0 < scale) (coeffs : List Int) (x : RatQ) : RatQ :=
  finSumQ coeffs.length (fun k => qMul (qScaled (coeffs.getD k 0) scale hQ) (qPow x k))

def evalComposedPolyQ (scale : Nat) (hQ : 0 < scale) (steps : List (List Int)) (x : RatQ) : RatQ :=
  match steps with
  | [] => x
  | p :: rest => evalComposedPolyQ scale hQ rest (evalPolyQ scale hQ p x)

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * intPow a k

def natPow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => a * natPow a k

theorem natPow_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < natPow a k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ha ih

theorem intPow_ofNat (a : Nat) (k : Nat) : intPow (Int.ofNat a) k = Int.ofNat (natPow a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [intPow, natPow, ih, ofNat_mul_exp]

theorem qPow_qScaled (n : Int) (s : Nat) (hs : 0 < s) (k : Nat) :
    qEq (qPow (qScaled n s hs) k) (qScaled (intPow n k) (natPow s k) (natPow_pos hs k)) := by
  induction k with
  | zero =>
    unfold qPow qScaled intPow natPow qOfInt qEq
    simp only [ofNat_one_eq, Int.mul_one]
  | succ k ih =>
    simp only [qPow, intPow, natPow]
    have h1 := qMul_congr (qEq_refl (qScaled n s hs)) ih
    exact qEq_trans h1 (by unfold qEq qMul qScaled; rfl)

def finSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSumInt k f + f k

theorem qScaled_finSumInt (n : Nat) (f : Nat → Int) (D : Nat) (hD : 0 < D) :
    qEq (finSumQ n (fun i => qScaled (f i) D hD)) (qScaled (finSumInt n f) D hD) := by
  induction n with
  | zero =>
    unfold finSumQ finSumInt qOfInt qScaled qEq
    simp only [Int.zero_mul]
  | succ k ih =>
    simp only [finSumQ, finSumInt]
    have h1 := qAdd_congr ih (qEq_refl (qScaled (f k) D hD))
    have h2 : qEq (qAdd (qScaled (finSumInt k f) D hD) (qScaled (f k) D hD))
        (qScaled (finSumInt k f + f k) D hD) := by
      unfold qEq qAdd qScaled
      simp only [ofNat_mul_exp, Int.add_mul, Int.mul_assoc]
    exact qEq_trans h1 h2

/-- Integer Taylor coefficient numerator `A_j = sum_{k=j}^{dMax} C(k, j) * c_k * m^(k-j) * S^(dMax - k)`. -/
def taylorCoeffInt (S : Nat) (coeffs : List Int) (m : Int) (j : Nat) : Int :=
  let dMax := coeffs.length - 1
  finSumInt coeffs.length (fun k =>
    if j ≤ k then
      let ck := coeffs.getD k 0
      if ck == 0 then 0
      else Int.ofNat (natChoose k j) * ck * intPow m (k - j) * Int.ofNat (natPow S (dMax - k))
    else 0)

private theorem taylorCoeffInt_eq_unfiltered (S : Nat) (coeffs : List Int) (m : Int) (j : Nat) :
    taylorCoeffInt S coeffs m j =
      finSumInt coeffs.length (fun k =>
        if j ≤ k then
          Int.ofNat (natChoose k j) * coeffs.getD k 0 * intPow m (k - j) * Int.ofNat (natPow S (coeffs.length - 1 - k))
        else 0) := by
  unfold taylorCoeffInt
  dsimp only
  have hcongr : ∀ n (f g : Nat → Int), (∀ k, f k = g k) → finSumInt n f = finSumInt n g := by
    intro n f g hfg
    induction n with
    | zero => rfl
    | succ r ihr => simp only [finSumInt, ihr, hfg r]
  apply hcongr
  intro k
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]
    cases hck : (coeffs.getD k 0 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · have hz0 : coeffs.getD k 0 = 0 := eq_of_beq hck
      simp only [↓reduceIte, hz0, Int.mul_zero, Int.zero_mul]
  · simp only [hjk, ↓reduceIte]

private theorem natPow_add (a x y : Nat) : natPow a (x + y) = natPow a x * natPow a y := by
  induction x with
  | zero => simp [natPow]
  | succ x ih => simp [natPow, Nat.succ_add, ih, Nat.mul_assoc]

theorem evalPolyQ_add_taylor (Q S : Nat) (hQ : 0 < Q) (hS : 0 < S)
    (coeffs : List Int) (m : Int) (δ : RatQ) :
    let dMax := coeffs.length - 1
    let D := Q * natPow S dMax
    have hD : 0 < D := Nat.mul_pos hQ (natPow_pos hS dMax)
    qEq (evalPolyQ Q hQ coeffs (qAdd (qScaled m S hS) δ))
        (finSumQ coeffs.length (fun j =>
          qMul (qScaled (taylorCoeffInt S coeffs m j) D hD)
               (qPow (qMul (qOfInt (Int.ofNat S)) δ) j))) := by
  intro dMax D hD
  unfold evalPolyQ
  let termKJ : Nat → Nat → RatQ := fun k j =>
    qMul (qScaled
      (if j ≤ k then
        Int.ofNat (natChoose k j) * coeffs.getD k 0 * intPow m (k - j) * Int.ofNat (natPow S (dMax - k))
       else 0) D hD)
      (qPow (qMul (qOfInt (Int.ofNat S)) δ) j)
  have hstep1 : qEq
      (finSumQ coeffs.length (fun k => qMul (qScaled (coeffs.getD k 0) Q hQ) (qPow (qAdd (qScaled m S hS) δ) k)))
      (finSumQ coeffs.length (fun k => finSumQ coeffs.length (fun j => termKJ k j))) := by
    apply finSumQ_congr
    intro k hk
    have hbinom := qPow_add_eq_binom (qScaled m S hS) δ k
    have hm1 := qMul_congr (qEq_refl (qScaled (coeffs.getD k 0) Q hQ)) hbinom
    have hm2 := qEq_symm (finSumQ_mul_left (k + 1) (qScaled (coeffs.getD k 0) Q hQ)
      (fun j => qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow (qScaled m S hS) (k - j)) (qPow δ j))))
    have hm3 : qEq
        (finSumQ (k + 1) (fun j =>
          qMul (qScaled (coeffs.getD k 0) Q hQ)
               (qMul (qOfInt (Int.ofNat (natChoose k j))) (qMul (qPow (qScaled m S hS) (k - j)) (qPow δ j)))))
        (finSumQ (k + 1) (fun j => termKJ k j)) := by
      apply finSumQ_congr
      intro j hj
      have hjk : j ≤ k := by omega
      dsimp only [termKJ]
      simp only [hjk, ↓reduceIte]
      have hp1 := qPow_qScaled m S hS (k - j)
      have hp2 : qEq (qPow (qMul (qOfInt (Int.ofNat S)) δ) j)
          (qMul (qOfInt (Int.ofNat (natPow S j))) (qPow δ j)) := by
        clear hp1 hjk hj
        induction j with
        | zero =>
          simp only [qPow, natPow]
          exact qEq_symm (qMul_one_left _)
        | succ r ihr =>
          simp only [qPow, natPow]
          have a1 := qMul_congr (qEq_refl (qMul (qOfInt (Int.ofNat S)) δ)) ihr
          have a2 : qEq (qMul (qMul (qOfInt (Int.ofNat S)) δ) (qMul (qOfInt (Int.ofNat (natPow S r))) (qPow δ r)))
              (qMul (qMul (qOfInt (Int.ofNat S)) (qOfInt (Int.ofNat (natPow S r)))) (qMul δ (qPow δ r))) := by
            have x1 := qMul_assoc (qOfInt (Int.ofNat S)) δ (qMul (qOfInt (Int.ofNat (natPow S r))) (qPow δ r))
            have x2 : qEq (qMul δ (qMul (qOfInt (Int.ofNat (natPow S r))) (qPow δ r)))
                (qMul (qOfInt (Int.ofNat (natPow S r))) (qMul δ (qPow δ r))) :=
              qEq_trans (qEq_symm (qMul_assoc _ _ _))
                (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
            have x3 := qEq_symm (qMul_assoc (qOfInt (Int.ofNat S)) (qOfInt (Int.ofNat (natPow S r))) (qMul δ (qPow δ r)))
            exact qEq_trans x1 (qEq_trans (qMul_congr (qEq_refl _) x2) x3)
          have a3 : qEq (qMul (qOfInt (Int.ofNat S)) (qOfInt (Int.ofNat (natPow S r))))
              (qOfInt (Int.ofNat (S * natPow S r))) := by
            unfold qEq qMul qOfInt; simp only [ofNat_one_eq, Nat.mul_one, Int.mul_one, ofNat_mul_exp]
          exact qEq_trans a1 (qEq_trans a2 (qMul_congr a3 (qEq_refl _)))
      have hLHS := qMul_congr (qEq_refl (qScaled (coeffs.getD k 0) Q hQ))
        (qMul_congr (qEq_refl (qOfInt (Int.ofNat (natChoose k j))))
          (qMul_congr hp1 (qEq_refl (qPow δ j))))
      have hRHS := qMul_congr
        (qEq_refl (qScaled (Int.ofNat (natChoose k j) * coeffs.getD k 0 * intPow m (k - j) * Int.ofNat (natPow S (dMax - k))) D hD))
        hp2
      apply qEq_trans hLHS
      apply qEq_trans _ (qEq_symm hRHS)
      have hpullL : qEq
          (qMul (qScaled (coeffs.getD k 0) Q hQ)
            (qMul (qOfInt (Int.ofNat (natChoose k j)))
              (qMul (qScaled (intPow m (k - j)) (natPow S (k - j)) (natPow_pos hS (k - j))) (qPow δ j))))
          (qMul (qMul (qScaled (coeffs.getD k 0) Q hQ)
            (qMul (qOfInt (Int.ofNat (natChoose k j)))
              (qScaled (intPow m (k - j)) (natPow S (k - j)) (natPow_pos hS (k - j))))) (qPow δ j)) := by
        let sPow := qScaled (intPow m (k - j)) (natPow S (k - j)) (natPow_pos hS (k - j))
        have p1 := qEq_symm (qMul_assoc (qOfInt (Int.ofNat (natChoose k j))) sPow (qPow δ j))
        have p2 := qEq_symm (qMul_assoc (qScaled (coeffs.getD k 0) Q hQ) (qMul (qOfInt (Int.ofNat (natChoose k j))) sPow) (qPow δ j))
        exact qEq_trans (qMul_congr (qEq_refl (qScaled (coeffs.getD k 0) Q hQ)) p1) p2
      have hpullR : qEq
          (qMul (qScaled (Int.ofNat (natChoose k j) * coeffs.getD k 0 * intPow m (k - j) * Int.ofNat (natPow S (dMax - k))) D hD)
            (qMul (qOfInt (Int.ofNat (natPow S j))) (qPow δ j)))
          (qMul (qMul (qScaled (Int.ofNat (natChoose k j) * coeffs.getD k 0 * intPow m (k - j) * Int.ofNat (natPow S (dMax - k))) D hD)
            (qOfInt (Int.ofNat (natPow S j)))) (qPow δ j)) :=
        qEq_symm (qMul_assoc _ _ _)
      apply qEq_trans hpullL
      apply qEq_trans _ (qEq_symm hpullR)
      apply qMul_congr _ (qEq_refl (qPow δ j))
      unfold qEq qMul qScaled qOfInt
      simp only [Nat.one_mul, Nat.mul_one, ofNat_mul_exp]
      have hpow_eq : natPow S dMax = natPow S (dMax - k) * natPow S j * natPow S (k - j) := by
        rw [← natPow_add, ← natPow_add]
        have hsum : dMax - k + j + (k - j) = dMax := by omega
        rw [hsum]
      have hpow_int : Int.ofNat (natPow S dMax) =
          Int.ofNat (natPow S (dMax - k)) * Int.ofNat (natPow S j) * Int.ofNat (natPow S (k - j)) := by
        rw [hpow_eq]; simp only [ofNat_mul_exp]
      dsimp only [D]
      simp only [ofNat_mul_exp]
      rw [hpow_int]
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hm4 : qEq (finSumQ (k + 1) (fun j => termKJ k j)) (finSumQ coeffs.length (fun j => termKJ k j)) := by
      apply finSumQ_extend (k + 1) coeffs.length (by omega) (fun j => termKJ k j)
      intro j hj1 _
      dsimp only [termKJ]
      have hnot : ¬ j ≤ k := by omega
      simp only [hnot, ↓reduceIte]
      unfold qEq qMul qScaled qOfInt; simp only [Int.zero_mul]
    exact qEq_trans hm1 (qEq_trans hm2 (qEq_trans hm3 hm4))
  apply qEq_trans hstep1
  apply qEq_trans (finSumQ_swap coeffs.length coeffs.length termKJ)
  apply finSumQ_congr
  intro j _
  dsimp only [termKJ]
  let fScalar : Nat → RatQ := fun k =>
    qScaled
      (if j ≤ k then
        Int.ofNat (natChoose k j) * coeffs.getD k 0 * intPow m (k - j) * Int.ofNat (natPow S (dMax - k))
       else 0) D hD
  let powTerm : RatQ := qPow (qMul (qOfInt (Int.ofNat S)) δ) j
  have hcomm : qEq (finSumQ coeffs.length (fun k => qMul (fScalar k) powTerm))
      (finSumQ coeffs.length (fun k => qMul powTerm (fScalar k))) :=
    finSumQ_congr (fun k _ => qMul_comm (fScalar k) powTerm)
  have hpull : qEq (finSumQ coeffs.length (fun k => qMul powTerm (fScalar k)))
      (qMul powTerm (finSumQ coeffs.length fScalar)) :=
    finSumQ_mul_left coeffs.length powTerm fScalar
  have hfac : qEq (finSumQ coeffs.length (fun k => qMul (fScalar k) powTerm))
      (qMul (finSumQ coeffs.length fScalar) powTerm) :=
    qEq_trans hcomm (qEq_trans hpull (qMul_comm powTerm (finSumQ coeffs.length fScalar)))
  apply qEq_trans hfac
  apply qMul_congr _ (qEq_refl powTerm)
  rw [taylorCoeffInt_eq_unfiltered]
  exact qScaled_finSumInt coeffs.length _ D hD

/-! ## Step-by-Step Enclosure Propagation with Exact Rounding Error -/

def ceilDivNat (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

theorem le_ceilDivNat_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDivNat a b * b := by
  unfold ceilDivNat
  have hne : (b == 0) = false := by
    cases h : (b == 0)
    · rfl
    · have := eq_of_beq h; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at hdiv
  omega

/-- Round `N_0 / (Q * S^dMax)` to nearest integer at scale `S`, returning `(m', r')`. -/
def stepEnclosure (Q S : Nat) (coeffs : List Int) (m : Int) (r : Nat) : Int × Nat :=
  let dMax := coeffs.length - 1
  let denomStep := Q * natPow S dMax
  let n0 := taylorCoeffInt S coeffs m 0
  let numS := n0 * Int.ofNat S
  let half := Int.ofNat (denomStep / 2)
  let m' :=
    if numS ≥ 0 then (numS + half) / Int.ofNat denomStep
    else -(((-numS) + half) / Int.ofNat denomStep)
  let rem0 := (numS - m' * Int.ofNat denomStep).natAbs
  let tailSum := finSumTail S coeffs m r coeffs.length
  let totalNum := rem0 + S * tailSum
  let r' := ceilDivNat totalNum denomStep
  (m', r')
where
  finSumTail (S : Nat) (coeffs : List Int) (m : Int) (r : Nat) : Nat → Nat
    | 0 => 0
    | 1 => 0
    | j + 1 => finSumTail S coeffs m r j + (taylorCoeffInt S coeffs m j).natAbs * natPow r j

private theorem finSumQ_tail_bound (Q S : Nat) (hQ : 0 < Q) (hS : 0 < S)
    (coeffs : List Int) (m : Int) (r : Nat) (δ : RatQ)
    (hδ : qLe (qAbs δ) (qScaled (Int.ofNat r) S hS)) :
    let dMax := coeffs.length - 1
    let D := Q * natPow S dMax
    have hD : 0 < D := Nat.mul_pos hQ (natPow_pos hS dMax)
    ∀ n, qLe
      (qAbs (finSumQ n (fun j =>
        if j == 0 then qOfInt 0
        else qMul (qScaled (taylorCoeffInt S coeffs m j) D hD)
                  (qPow (qMul (qOfInt (Int.ofNat S)) δ) j))))
      (qScaled (Int.ofNat (stepEnclosure.finSumTail S coeffs m r n)) D hD) := by
  intro dMax D hD n
  have hSδ : qLe (qAbs (qMul (qOfInt (Int.ofNat S)) δ)) (qOfInt (Int.ofNat r)) := by
    have h1 := qAbs_mul (qOfInt (Int.ofNat S)) δ
    have h2 : qLe (qMul (qAbs (qOfInt (Int.ofNat S))) (qAbs δ))
        (qMul (qOfInt (Int.ofNat S)) (qScaled (Int.ofNat r) S hS)) := by
      have hSabs : qEq (qAbs (qOfInt (Int.ofNat S))) (qOfInt (Int.ofNat S)) := by
        unfold qEq qAbs qOfInt; rfl
      have hSnn : qLe (qOfInt 0) (qOfInt (Int.ofNat S)) := by
        unfold qLe qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg S
      exact qLe_of_qEq_left (qMul_congr (qEq_symm hSabs) (qEq_refl _))
        (qMul_le_mul_nonneg hSnn (qAbs_nonneg δ) (qLe_refl _) hδ)
    have h3 : qEq (qMul (qOfInt (Int.ofNat S)) (qScaled (Int.ofNat r) S hS)) (qOfInt (Int.ofNat r)) := by
      unfold qEq qMul qOfInt qScaled
      simp only [ofNat_one_eq, Nat.one_mul, Int.mul_one]
      rw [Int.mul_comm]
    exact qLe_of_qEq_left (qEq_symm h1) (qLe_of_qEq_right h3 h2)
  induction n with
  | zero =>
    unfold finSumQ stepEnclosure.finSumTail qAbs qOfInt qScaled qLe
    change (0 : Int) * Int.ofNat D ≤ (0 : Int) * Int.ofNat 1
    simp only [Int.zero_mul, Int.le_refl]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [finSumQ, stepEnclosure.finSumTail, beq_self_eq_true, ↓reduceIte]
      unfold qAbs qAdd qOfInt qScaled qLe
      change (0 : Int) * Int.ofNat D ≤ (0 : Int) * Int.ofNat (1 * 1)
      simp only [Int.zero_mul, Int.le_refl]
    | succ k' =>
      simp only [finSumQ, stepEnclosure.finSumTail]
      have hne : (k' + 1 == 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have htri := qAbs_add_le
        (finSumQ (k' + 1) (fun j =>
          if j == 0 then qOfInt 0
          else qMul (qScaled (taylorCoeffInt S coeffs m j) D hD)
                    (qPow (qMul (qOfInt (Int.ofNat S)) δ) j)))
        (qMul (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD)
              (qPow (qMul (qOfInt (Int.ofNat S)) δ) (k' + 1)))
      have hterm : qLe
          (qAbs (qMul (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD)
                      (qPow (qMul (qOfInt (Int.ofNat S)) δ) (k' + 1))))
          (qScaled (Int.ofNat ((taylorCoeffInt S coeffs m (k' + 1)).natAbs * natPow r (k' + 1))) D hD) := by
        have m1 := qAbs_mul (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD)
          (qPow (qMul (qOfInt (Int.ofNat S)) δ) (k' + 1))
        have m2 := qMul_congr
          (qEq_refl (qAbs (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD)))
          (qAbs_pow (qMul (qOfInt (Int.ofNat S)) δ) (k' + 1))
        have hpow_le : qLe (qPow (qAbs (qMul (qOfInt (Int.ofNat S)) δ)) (k' + 1))
            (qPow (qOfInt (Int.ofNat r)) (k' + 1)) :=
          qPow_le_pow_nonneg (qAbs_nonneg _) hSδ (k' + 1)
        have hpow_eq : qEq (qPow (qOfInt (Int.ofNat r)) (k' + 1)) (qOfInt (Int.ofNat (natPow r (k' + 1)))) := by
          have hp := qPow_qScaled (Int.ofNat r) 1 Nat.zero_lt_one (k' + 1)
          have h1p : natPow 1 (k' + 1) = 1 := by
            clear hp; induction (k' + 1) with | zero => rfl | succ t iht => simp [natPow, iht]
          have h2 : qEq (qScaled (intPow (Int.ofNat r) (k' + 1)) (natPow 1 (k' + 1)) (natPow_pos Nat.zero_lt_one (k' + 1)))
              (qOfInt (Int.ofNat (natPow r (k' + 1)))) := by
            unfold qEq qScaled qOfInt
            dsimp only
            rw [intPow_ofNat, h1p]
          exact qEq_trans hp h2
        have hpow_le' := qLe_of_qEq_right hpow_eq hpow_le
        have hmul_le := qMul_le_mul_nonneg
          (qAbs_nonneg (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD))
          (qPow_nonneg (qAbs_nonneg (qMul (qOfInt (Int.ofNat S)) δ)) (k' + 1))
          (qLe_refl (qAbs (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD))) hpow_le'
        have hrhs : qEq (qMul (qAbs (qScaled (taylorCoeffInt S coeffs m (k' + 1)) D hD))
              (qOfInt (Int.ofNat (natPow r (k' + 1)))))
            (qScaled (Int.ofNat ((taylorCoeffInt S coeffs m (k' + 1)).natAbs * natPow r (k' + 1))) D hD) := by
          unfold qEq qMul qAbs qScaled qOfInt
          simp only [Nat.mul_one, ofNat_mul_exp]
        exact qLe_of_qEq_left (qEq_symm (qEq_trans m1 m2)) (qLe_of_qEq_right hrhs hmul_le)
      have hsum := qAdd_le_add ih hterm
      have hcomb : qEq
          (qAdd (qScaled (Int.ofNat (stepEnclosure.finSumTail S coeffs m r (k' + 1))) D hD)
                (qScaled (Int.ofNat ((taylorCoeffInt S coeffs m (k' + 1)).natAbs * natPow r (k' + 1))) D hD))
          (qScaled (Int.ofNat (stepEnclosure.finSumTail S coeffs m r (k' + 1) +
            (taylorCoeffInt S coeffs m (k' + 1)).natAbs * natPow r (k' + 1))) D hD) := by
        unfold qEq qAdd qScaled
        simp only [ofNat_add_exp, ofNat_mul_exp, Int.add_mul, Int.mul_assoc]
      exact qLe_trans htri (qLe_of_qEq_right hcomb hsum)

private theorem finSumQ_split_zero (n : Nat) (hn : 0 < n) (f : Nat → RatQ) :
    qEq (finSumQ n f) (qAdd (f 0) (finSumQ n (fun j => if j == 0 then qOfInt 0 else f j))) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [finSumQ, beq_self_eq_true, ↓reduceIte]
      have h1 := qAdd_zero_left (f 0)
      have h2 := qAdd_zero_right (f 0)
      have h3 := qAdd_zero_left (qOfInt 0)
      exact qEq_trans h1 (qEq_trans (qEq_symm h2) (qAdd_congr (qEq_refl _) (qEq_symm h3)))
    | succ k' =>
      simp only [finSumQ]
      have hne : (k' + 1 == 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ih' := ih (Nat.zero_lt_succ k')
      exact qEq_trans (qAdd_congr ih' (qEq_refl _)) (qAdd_assoc _ _ _)

private theorem qSub_add_left (a b c : RatQ) :
    qEq (qSub (qAdd a b) c) (qAdd (qSub a c) b) := by
  unfold qEq qSub qAdd
  simp only [ofNat_mul_exp, Int.add_mul, Int.sub_mul]
  have e1 : a.num * Int.ofNat b.den * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat c.den * Int.ofNat b.den) =
      a.num * Int.ofNat c.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : b.num * Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat c.den * Int.ofNat b.den) =
      b.num * (Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : c.num * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den * Int.ofNat b.den) =
      c.num * Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem stepEnclosure_sound (Q S : Nat) (hQ : 0 < Q) (hS : 0 < S)
    (coeffs : List Int) (hNonEmpty : 0 < coeffs.length)
    (m : Int) (r : Nat) (x : RatQ)
    (hx : qLe (qAbs (qSub x (qScaled m S hS))) (qScaled (Int.ofNat r) S hS)) :
    let res := stepEnclosure Q S coeffs m r
    qLe (qAbs (qSub (evalPolyQ Q hQ coeffs x) (qScaled res.1 S hS)))
        (qScaled (Int.ofNat res.2) S hS) := by
  intro res
  let δ := qSub x (qScaled m S hS)
  have hxEq : qEq x (qAdd (qScaled m S hS) δ) := qEq_symm (qAdd_sub_cancel x (qScaled m S hS))
  have hEvalEq : qEq (evalPolyQ Q hQ coeffs x) (evalPolyQ Q hQ coeffs (qAdd (qScaled m S hS) δ)) := by
    unfold evalPolyQ
    apply finSumQ_congr
    intro k hk
    clear hk
    apply qMul_congr (qEq_refl _)
    induction k with
    | zero => exact qEq_refl _
    | succ t iht => exact qMul_congr hxEq iht
  have hTay := evalPolyQ_add_taylor Q S hQ hS coeffs m δ
  let dMax := coeffs.length - 1
  let D := Q * natPow S dMax
  have hD : 0 < D := Nat.mul_pos hQ (natPow_pos hS dMax)
  have hSplit := finSumQ_split_zero coeffs.length hNonEmpty (fun j =>
    qMul (qScaled (taylorCoeffInt S coeffs m j) D hD)
         (qPow (qMul (qOfInt (Int.ofNat S)) δ) j))
  have h0_simp : qEq
      (qMul (qScaled (taylorCoeffInt S coeffs m 0) D hD) (qPow (qMul (qOfInt (Int.ofNat S)) δ) 0))
      (qScaled (taylorCoeffInt S coeffs m 0) D hD) :=
    qMul_one_right _
  let tailQ := finSumQ coeffs.length (fun j =>
    if j == 0 then qOfInt 0
    else qMul (qScaled (taylorCoeffInt S coeffs m j) D hD)
              (qPow (qMul (qOfInt (Int.ofNat S)) δ) j))
  have hFull : qEq (evalPolyQ Q hQ coeffs x) (qAdd (qScaled (taylorCoeffInt S coeffs m 0) D hD) tailQ) :=
    qEq_trans hEvalEq (qEq_trans hTay (qEq_trans hSplit (qAdd_congr h0_simp (qEq_refl tailQ))))
  have hSubEq : qEq (qSub (evalPolyQ Q hQ coeffs x) (qScaled res.1 S hS))
      (qAdd (qSub (qScaled (taylorCoeffInt S coeffs m 0) D hD) (qScaled res.1 S hS)) tailQ) :=
    qEq_trans (qSub_congr hFull (qEq_refl (qScaled res.1 S hS)))
      (qSub_add_left (qScaled (taylorCoeffInt S coeffs m 0) D hD) tailQ (qScaled res.1 S hS))
  have hAbsLe : qLe (qAbs (qSub (evalPolyQ Q hQ coeffs x) (qScaled res.1 S hS)))
      (qAdd (qAbs (qSub (qScaled (taylorCoeffInt S coeffs m 0) D hD) (qScaled res.1 S hS))) (qAbs tailQ)) :=
    qLe_of_qEq_left (qEq_symm (qAbs_congr hSubEq)) (qAbs_add_le _ _)
  have hTailLe := finSumQ_tail_bound Q S hQ hS coeffs m r δ hx coeffs.length
  have hStep := qLe_trans hAbsLe (qAdd_le_add (qLe_refl _) hTailLe)
  have hFinal : qLe
      (qAdd (qAbs (qSub (qScaled (taylorCoeffInt S coeffs m 0) D hD) (qScaled res.1 S hS)))
            (qScaled (Int.ofNat (stepEnclosure.finSumTail S coeffs m r coeffs.length)) D hD))
      (qScaled (Int.ofNat res.2) S hS) := by
    unfold qLe qAdd qAbs qSub qScaled
    dsimp only [res, stepEnclosure, D, dMax]
    simp only [ofNat_mul_exp]
    let m' : Int :=
      if taylorCoeffInt S coeffs m 0 * Int.ofNat S ≥ 0 then
        (taylorCoeffInt S coeffs m 0 * Int.ofNat S + Int.ofNat (Q * natPow S (coeffs.length - 1) / 2)) /
          Int.ofNat (Q * natPow S (coeffs.length - 1))
      else
        -((- (taylorCoeffInt S coeffs m 0 * Int.ofNat S) + Int.ofNat (Q * natPow S (coeffs.length - 1) / 2)) /
          Int.ofNat (Q * natPow S (coeffs.length - 1)))
    let rem0 : Nat := (taylorCoeffInt S coeffs m 0 * Int.ofNat S - m' * Int.ofNat (Q * natPow S (coeffs.length - 1))).natAbs
    let ts : Nat := stepEnclosure.finSumTail S coeffs m r coeffs.length
    have hceil : rem0 + S * ts ≤ ceilDivNat (rem0 + S * ts) (Q * natPow S (coeffs.length - 1)) *
        (Q * natPow S (coeffs.length - 1)) :=
      le_ceilDivNat_mul hD
    have hceilI : (Int.ofNat rem0 + Int.ofNat S * Int.ofNat ts) ≤
        Int.ofNat (ceilDivNat (rem0 + S * ts) (Q * natPow S (coeffs.length - 1))) *
        Int.ofNat (Q * natPow S (coeffs.length - 1)) := by
      have : Int.ofNat (rem0 + S * ts) ≤ Int.ofNat (ceilDivNat (rem0 + S * ts) (Q * natPow S (coeffs.length - 1)) *
          (Q * natPow S (coeffs.length - 1))) := Int.ofNat_le.mpr hceil
      simpa only [ofNat_add_exp, ofNat_mul_exp] using this
    have hDS : (0 : Int) ≤ Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S :=
      Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg S)
    have hmul := Int.mul_le_mul_of_nonneg_right hceilI hDS
    have hL : (Int.ofNat rem0 * Int.ofNat (Q * natPow S (coeffs.length - 1)) +
          Int.ofNat ts * (Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S)) * Int.ofNat S =
        (Int.ofNat rem0 + Int.ofNat S * Int.ofNat ts) * (Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S) := by
      simp only [Int.add_mul]
      congr 1 <;> simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hR : Int.ofNat (ceilDivNat (rem0 + S * ts) (Q * natPow S (coeffs.length - 1))) *
          (Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S * Int.ofNat (Q * natPow S (coeffs.length - 1))) =
        Int.ofNat (ceilDivNat (rem0 + S * ts) (Q * natPow S (coeffs.length - 1))) *
          Int.ofNat (Q * natPow S (coeffs.length - 1)) * (Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    change (Int.ofNat rem0 * Int.ofNat (Q * natPow S (coeffs.length - 1)) +
          Int.ofNat ts * (Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S)) * Int.ofNat S ≤
        Int.ofNat (ceilDivNat (rem0 + S * ts) (Q * natPow S (coeffs.length - 1))) *
          (Int.ofNat (Q * natPow S (coeffs.length - 1)) * Int.ofNat S * Int.ofNat (Q * natPow S (coeffs.length - 1)))
    rw [hL, hR]
    exact hmul
  exact qLe_trans hStep hFinal

/-! ## Composed Schedule Propagation & Covering Partition Verification -/

def composeEnclosures (Q S : Nat) (steps : List (List Int)) (m : Int) (r : Nat) : Int × Nat :=
  match steps with
  | [] => (m, r)
  | p :: rest =>
    let (m', r') := stepEnclosure Q S p m r
    composeEnclosures Q S rest m' r'

def allStepsNonEmpty : List (List Int) → Bool
  | [] => true
  | p :: rest => (!p.isEmpty) && allStepsNonEmpty rest

theorem composeEnclosures_sound (Q S : Nat) (hQ : 0 < Q) (hS : 0 < S)
    (steps : List (List Int)) (hNE : allStepsNonEmpty steps = true)
    (m : Int) (r : Nat) (x : RatQ)
    (hx : qLe (qAbs (qSub x (qScaled m S hS))) (qScaled (Int.ofNat r) S hS)) :
    let res := composeEnclosures Q S steps m r
    qLe (qAbs (qSub (evalComposedPolyQ Q hQ steps x) (qScaled res.1 S hS)))
        (qScaled (Int.ofNat res.2) S hS) := by
  induction steps generalizing m r x with
  | nil => exact hx
  | cons p rest ih =>
    simp only [allStepsNonEmpty, Bool.and_eq_true] at hNE
    have hpLen : 0 < p.length := by
      cases hp : p with
      | nil => simp [hp] at hNE
      | cons _ _ => exact Nat.zero_lt_succ _
    have h1 := stepEnclosure_sound Q S hQ hS p hpLen m r x hx
    exact ih hNE.2 (stepEnclosure Q S p m r).1 (stepEnclosure Q S p m r).2 (evalPolyQ Q hQ p x) h1

/-- Immutable problem specification for `CertifiedPolyApprox`. -/
structure PolyApproxSpec where
  domainScale : Nat
  domainLo : Int
  domainHi : Int
  targetScale : Nat
  targetCoeffs : List Int
  epsNum : Nat
  epsDen : Nat
  oddOnly : Bool
  maxSteps : Nat
  maxDegree : Nat
  maxMatmuls : Nat
  maxCoeffAbs : Nat
  workScale : Nat
  maxIntervals : Nat
deriving Repr, DecidableEq

/-- Effective polynomial degree (highest index with nonzero coefficient, or 0). -/
def polyDegree : List Int → Nat
  | [] => 0
  | cs => cs.length - 1

def checkStepValid (oddOnly : Bool) (maxDegree maxCoeffAbs : Nat) (cs : List Int) : Bool :=
  match cs with
  | [] => false
  | _ =>
    let d := cs.length - 1
    let lastNz := cs.getD d 0 != 0
    let coeffOk := cs.all (fun c => decide (c.natAbs ≤ maxCoeffAbs))
    let degOk := decide (d ≤ maxDegree)
    let oddOk :=
      if !oddOnly then true
      else
        decide (d % 2 == 1) &&
        (List.range cs.length).all (fun k => if k % 2 == 0 then cs.getD k 0 == 0 else true)
    lastNz && coeffOk && degOk && oddOk

def allStepsValid (oddOnly : Bool) (maxDegree maxCoeffAbs : Nat) : List (List Int) → Bool
  | [] => true
  | p :: rest => checkStepValid oddOnly maxDegree maxCoeffAbs p && allStepsValid oddOnly maxDegree maxCoeffAbs rest

theorem allStepsValid_implies_nonEmpty {oddOnly : Bool} {maxDeg maxAbs : Nat}
    {steps : List (List Int)} (h : allStepsValid oddOnly maxDeg maxAbs steps = true) :
    allStepsNonEmpty steps = true := by
  induction steps with
  | nil => rfl
  | cons p rest ih =>
    simp only [allStepsValid, Bool.and_eq_true] at h
    cases p with
    | nil => simp [checkStepValid] at h
    | cons _ _ =>
      simp only [allStepsNonEmpty, List.isEmpty, Bool.not_false, Bool.true_and]
      exact ih h.2

/-- Exact matmul cost of a single polynomial step. -/
def stepMatmuls (oddOnly : Bool) (cs : List Int) : Nat :=
  let d := polyDegree cs
  if oddOnly then
    if d ≤ 1 then 0 else (d + 1) / 2
  else
    if d ≤ 1 then 0 else d - 1

def totalMatmuls (oddOnly : Bool) : List (List Int) → Nat
  | [] => 0
  | p :: rest => stepMatmuls oddOnly p + totalMatmuls oddOnly rest

/-- Check one subinterval `[lo / S, hi / S]` at scale `S = spec.workScale`. -/
def checkSubinterval (spec : PolyApproxSpec) (polyScale : Nat) (steps : List (List Int))
    (lo hi : Int) : Bool :=
  if decide (hi < lo) then false
  else
    let S := spec.workScale
    let m0 := (lo + hi) / 2
    let r0 := ((hi - lo).natAbs + 1) / 2
    let covOk := decide (m0 - Int.ofNat r0 ≤ lo) && decide (hi ≤ m0 + Int.ofNat r0)
    let (mF, rF) := composeEnclosures polyScale S steps m0 r0
    let (mT, rT) := stepEnclosure spec.targetScale S spec.targetCoeffs m0 r0
    let totalErrNum := rF + (mF - mT).natAbs + rT
    covOk && decide (totalErrNum * spec.epsDen ≤ spec.epsNum * S)

def checkSubintervalsList (spec : PolyApproxSpec) (polyScale : Nat) (steps : List (List Int)) :
    List (Int × Int) → Bool
  | [] => true
  | (lo, hi) :: rest =>
    checkSubinterval spec polyScale steps lo hi &&
    checkSubintervalsList spec polyScale steps rest

theorem checkSubintervalsList_append (spec : PolyApproxSpec) (polyScale : Nat)
    (steps : List (List Int)) (l1 l2 : List (Int × Int))
    (h1 : checkSubintervalsList spec polyScale steps l1 = true)
    (h2 : checkSubintervalsList spec polyScale steps l2 = true) :
    checkSubintervalsList spec polyScale steps (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons iv rest ih =>
    rcases iv with ⟨lo, hi⟩
    simp only [List.cons_append, checkSubintervalsList, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

def checkContiguous : List (Int × Int) → Bool
  | [] => false
  | [(_, _)] => true
  | (_, hi1) :: (lo2, hi2) :: rest =>
    decide (lo2 ≤ hi1) && checkContiguous ((lo2, hi2) :: rest)

def checkPartitionCovers (spec : PolyApproxSpec) (intervals : List (Int × Int)) : Bool :=
  match intervals with
  | [] => false
  | (lo0, hi0) :: rest =>
    let lastHi := rest.foldl (fun _ p => p.2) hi0
    decide (lo0 * Int.ofNat spec.domainScale ≤ spec.domainLo * Int.ofNat spec.workScale) &&
    decide (spec.domainHi * Int.ofNat spec.workScale ≤ lastHi * Int.ofNat spec.domainScale) &&
    checkContiguous intervals

def checkPolyApproxMeta (spec : PolyApproxSpec) (polyScale : Nat) (steps : List (List Int))
    (intervals : List (Int × Int)) (expectedCost : Nat) : Bool :=
  decide (0 < spec.domainScale) &&
  decide (spec.domainLo ≤ spec.domainHi) &&
  decide (0 < spec.targetScale) &&
  (!spec.targetCoeffs.isEmpty) &&
  decide (0 < spec.epsDen) &&
  decide (0 < spec.workScale) &&
  decide (0 < polyScale) &&
  (!steps.isEmpty) &&
  decide (steps.length ≤ spec.maxSteps) &&
  allStepsValid spec.oddOnly spec.maxDegree spec.maxCoeffAbs steps &&
  (totalMatmuls spec.oddOnly steps == expectedCost) &&
  decide (expectedCost ≤ spec.maxMatmuls) &&
  decide (intervals.length ≤ spec.maxIntervals) &&
  checkPartitionCovers spec intervals

/-- Complete executable verifier for `CertifiedPolyApprox`. -/
def checkPolyApproxSchedule (spec : PolyApproxSpec) (polyScale : Nat) (steps : List (List Int))
    (intervals : List (Int × Int)) (expectedCost : Nat) : Bool :=
  checkPolyApproxMeta spec polyScale steps intervals expectedCost &&
  checkSubintervalsList spec polyScale steps intervals

theorem checkPolyApproxSchedule_intro (spec : PolyApproxSpec) (polyScale : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int)) (expectedCost : Nat)
    (hMeta : checkPolyApproxMeta spec polyScale steps intervals expectedCost = true)
    (hIvs : checkSubintervalsList spec polyScale steps intervals = true) :
    checkPolyApproxSchedule spec polyScale steps intervals expectedCost = true := by
  simp [checkPolyApproxSchedule, hMeta, hIvs]

theorem checkPolyApproxSchedule_false_of_meta_false (spec : PolyApproxSpec) (polyScale : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int)) (expectedCost : Nat)
    (hMeta : checkPolyApproxMeta spec polyScale steps intervals expectedCost = false) :
    checkPolyApproxSchedule spec polyScale steps intervals expectedCost = false := by
  simp [checkPolyApproxSchedule, hMeta]

private theorem int_natAbs_le_of_bounds {a b : Int} (hlo : -b ≤ a) (hhi : a ≤ b) :
    Int.ofNat a.natAbs ≤ b := by
  cases a with
  | ofNat n =>
    simpa [Int.natAbs] using hhi
  | negSucc n =>
    have h1 : Int.ofNat (Int.negSucc n).natAbs = -(Int.negSucc n) := rfl
    rw [h1]
    omega

private theorem checkSubinterval_sound (spec : PolyApproxSpec) (polyScale : Nat)
    (steps : List (List Int)) (lo hi : Int)
    (hP : 0 < polyScale) (hT : 0 < spec.targetScale) (hE : 0 < spec.epsDen)
    (hS : 0 < spec.workScale) (hNE : allStepsNonEmpty steps = true)
    (hTne : 0 < spec.targetCoeffs.length)
    (hIv : checkSubinterval spec polyScale steps lo hi = true)
    (s : RatQ)
    (hLo : qLe (qScaled lo spec.workScale hS) s)
    (hHi : qLe s (qScaled hi spec.workScale hS)) :
    qLe (qAbs (qSub (evalComposedPolyQ polyScale hP steps s)
                    (evalPolyQ spec.targetScale hT spec.targetCoeffs s)))
        (qScaled (Int.ofNat spec.epsNum) spec.epsDen hE) := by
  unfold checkSubinterval at hIv
  by_cases hbad : hi < lo
  · have hbt : decide (hi < lo) = true := decide_eq_true hbad
    simp [hbt] at hIv
  · have hbf : decide (hi < lo) = false := decide_eq_false hbad
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hIv
    rcases hIv with ⟨⟨hCovLo, hCovHi⟩, hErr⟩
    let S := spec.workScale
    let m0 := (lo + hi) / 2
    let r0 := ((hi - lo).natAbs + 1) / 2
    have hDist0 : qLe (qAbs (qSub s (qScaled m0 S hS))) (qScaled (Int.ofNat r0) S hS) := by
      unfold qLe qScaled at hLo hHi
      dsimp only at hLo hHi
      unfold qLe qAbs qSub qScaled
      dsimp only
      have h1 : (m0 - Int.ofNat r0) * Int.ofNat s.den ≤ s.num * Int.ofNat S := by
        have hmul := Int.mul_le_mul_of_nonneg_right hCovLo (ofNat_nonneg s.den)
        exact Int.le_trans hmul hLo
      have h2 : s.num * Int.ofNat S ≤ (m0 + Int.ofNat r0) * Int.ofNat s.den := by
        have hmul := Int.mul_le_mul_of_nonneg_right hCovHi (ofNat_nonneg s.den)
        exact Int.le_trans hHi hmul
      rw [Int.sub_mul] at h1
      rw [Int.add_mul] at h2
      have habs : Int.ofNat (s.num * Int.ofNat S - m0 * Int.ofNat s.den).natAbs ≤
          Int.ofNat r0 * Int.ofNat s.den :=
        int_natAbs_le_of_bounds (by omega) (by omega)
      have hm := Int.mul_le_mul_of_nonneg_right habs (ofNat_nonneg S)
      rw [ofNat_mul_exp]
      have hR : Int.ofNat r0 * Int.ofNat s.den * Int.ofNat S =
          Int.ofNat r0 * (Int.ofNat s.den * Int.ofNat S) := Int.mul_assoc _ _ _
      rw [← hR]
      exact hm
    have hF := composeEnclosures_sound polyScale S hP hS steps hNE m0 r0 s hDist0
    have hG := stepEnclosure_sound spec.targetScale S hT hS spec.targetCoeffs hTne m0 r0 s hDist0
    let resF := composeEnclosures polyScale S steps m0 r0
    let resT := stepEnclosure spec.targetScale S spec.targetCoeffs m0 r0
    have hT1 := qSub_tri (evalComposedPolyQ polyScale hP steps s) (qScaled resF.1 S hS)
      (evalPolyQ spec.targetScale hT spec.targetCoeffs s)
    have hT2 := qSub_tri (qScaled resF.1 S hS) (qScaled resT.1 S hS)
      (evalPolyQ spec.targetScale hT spec.targetCoeffs s)
    have hGsym : qLe (qAbs (qSub (qScaled resT.1 S hS) (evalPolyQ spec.targetScale hT spec.targetCoeffs s)))
        (qScaled (Int.ofNat resT.2) S hS) := by
      have hneg : qEq (qAbs (qSub (qScaled resT.1 S hS) (evalPolyQ spec.targetScale hT spec.targetCoeffs s)))
          (qAbs (qSub (evalPolyQ spec.targetScale hT spec.targetCoeffs s) (qScaled resT.1 S hS))) := by
        unfold qEq qAbs qSub qScaled
        dsimp only
        let g := evalPolyQ spec.targetScale hT spec.targetCoeffs s
        have hswap : (resT.1 * Int.ofNat g.den - g.num * Int.ofNat S).natAbs =
            (g.num * Int.ofNat S - resT.1 * Int.ofNat g.den).natAbs := by
          have : resT.1 * Int.ofNat g.den - g.num * Int.ofNat S =
              -(g.num * Int.ofNat S - resT.1 * Int.ofNat g.den) := by omega
          rw [this, Int.natAbs_neg]
        change Int.ofNat (resT.1 * Int.ofNat g.den - g.num * Int.ofNat S).natAbs * Int.ofNat (g.den * S) =
          Int.ofNat (g.num * Int.ofNat S - resT.1 * Int.ofNat g.den).natAbs * Int.ofNat (S * g.den)
        rw [hswap]
        simp only [ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
      exact qLe_of_qEq_left (qEq_symm hneg) hG
    have hMid : qEq (qAbs (qSub (qScaled resF.1 S hS) (qScaled resT.1 S hS)))
        (qScaled (Int.ofNat (resF.1 - resT.1).natAbs) S hS) := by
      unfold qEq qAbs qSub qScaled
      dsimp only
      have hf : (resF.1 * Int.ofNat S - resT.1 * Int.ofNat S).natAbs = (resF.1 - resT.1).natAbs * S := by
        rw [← Int.sub_mul, Int.natAbs_mul]; rfl
      rw [hf]
      simp only [ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hBound := qLe_trans hT1
      (qAdd_le_add hF (qLe_trans hT2 (qAdd_le_add (qLe_of_qEq_left (qEq_symm hMid) (qLe_refl _)) hGsym)))
    have hSumEq : qEq
        (qAdd (qScaled (Int.ofNat resF.2) S hS)
          (qAdd (qScaled (Int.ofNat (resF.1 - resT.1).natAbs) S hS) (qScaled (Int.ofNat resT.2) S hS)))
        (qScaled (Int.ofNat (resF.2 + (resF.1 - resT.1).natAbs + resT.2)) S hS) := by
      unfold qEq qAdd qScaled
      simp only [ofNat_add_exp, ofNat_mul_exp, Int.add_mul, Int.mul_add]
      have a1 : Int.ofNat resF.2 * (Int.ofNat S * Int.ofNat S) * Int.ofNat S =
          Int.ofNat resF.2 * (Int.ofNat S * (Int.ofNat S * Int.ofNat S)) := by
        simp only [Int.mul_assoc]
      have a2 : Int.ofNat (resF.1 - resT.1).natAbs * Int.ofNat S * Int.ofNat S * Int.ofNat S =
          Int.ofNat (resF.1 - resT.1).natAbs * (Int.ofNat S * (Int.ofNat S * Int.ofNat S)) := by
        simp only [Int.mul_assoc]
      have a3 : Int.ofNat resT.2 * Int.ofNat S * Int.ofNat S * Int.ofNat S =
          Int.ofNat resT.2 * (Int.ofNat S * (Int.ofNat S * Int.ofNat S)) := by
        simp only [Int.mul_assoc]
      omega
    have hBound' := qLe_of_qEq_right hSumEq hBound
    have hEps : qLe (qScaled (Int.ofNat (resF.2 + (resF.1 - resT.1).natAbs + resT.2)) S hS)
        (qScaled (Int.ofNat spec.epsNum) spec.epsDen hE) := by
      unfold qLe qScaled
      have : Int.ofNat ((resF.2 + (resF.1 - resT.1).natAbs + resT.2) * spec.epsDen) ≤
          Int.ofNat (spec.epsNum * S) := Int.ofNat_le.mpr hErr
      simpa only [ofNat_mul_exp] using this
    exact qLe_trans hBound' hEps

private theorem contiguous_cover_exists {S : Nat} (hS : 0 < S) :
    ∀ (intervals : List (Int × Int)) (lo0 hi0 : Int) (rest : List (Int × Int)),
      intervals = (lo0, hi0) :: rest →
      checkContiguous intervals = true →
      ∀ (s : RatQ),
        qLe (qScaled lo0 S hS) s →
        qLe s (qScaled (rest.foldl (fun _ p => p.2) hi0) S hS) →
        ∃ iv, iv ∈ intervals ∧ qLe (qScaled iv.1 S hS) s ∧ qLe s (qScaled iv.2 S hS) := by
  intro intervals
  induction intervals with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
    intro lo0 hi0 rest hEq hCont s hLo hHi
    cases hEq
    cases tl with
    | nil =>
      refine ⟨(lo0, hi0), List.Mem.head _, hLo, hHi⟩
    | cons hd2 tl2 =>
      rcases hd2 with ⟨lo2, hi2⟩
      simp only [checkContiguous, Bool.and_eq_true, decide_eq_true_eq] at hCont
      rcases hCont with ⟨hStep, hContRest⟩
      by_cases hIn : s.num * Int.ofNat S ≤ hi0 * Int.ofNat s.den
      · exact ⟨(lo0, hi0), List.Mem.head _, hLo, hIn⟩
      · have hGe2 : qLe (qScaled lo2 S hS) s := by
          unfold qLe qScaled
          dsimp only
          have hmul : lo2 * Int.ofNat s.den ≤ hi0 * Int.ofNat s.den :=
            Int.mul_le_mul_of_nonneg_right hStep (ofNat_nonneg s.den)
          omega
        have hHiRest : qLe s (qScaled (tl2.foldl (fun _ p => p.2) hi2) S hS) := hHi
        rcases ih lo2 hi2 tl2 rfl hContRest s hGe2 hHiRest with ⟨iv, hmem, hl, hr⟩
        exact ⟨iv, List.Mem.tail _ hmem, hl, hr⟩

private theorem checkSubintervalsList_mem {spec : PolyApproxSpec} {polyScale : Nat}
    {steps : List (List Int)} {intervals : List (Int × Int)} {iv : Int × Int}
    (h : checkSubintervalsList spec polyScale steps intervals = true) (hmem : iv ∈ intervals) :
    checkSubinterval spec polyScale steps iv.1 iv.2 = true := by
  induction intervals with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    simp only [checkSubintervalsList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

/--
Main soundness theorem for `CertifiedPolyApprox`:
If `checkPolyApproxSchedule spec polyScale steps intervals expectedCost = true`, then:
- `totalMatmuls spec.oddOnly steps = expectedCost ≤ spec.maxMatmuls`
- `steps.length ≤ spec.maxSteps`
- for EVERY rational `s : RatQ` in `[domainLo / domainScale, domainHi / domainScale]`:
  `|F(s) - g(s)| ≤ epsNum / epsDen`.
-/
theorem checkPolyApproxSchedule_sound
    (spec : PolyApproxSpec) (polyScale : Nat) (steps : List (List Int))
    (intervals : List (Int × Int)) (expectedCost : Nat)
    (h : checkPolyApproxSchedule spec polyScale steps intervals expectedCost = true) :
    ∃ (hDom : 0 < spec.domainScale) (hTgt : 0 < spec.targetScale)
      (hEps : 0 < spec.epsDen) (hPoly : 0 < polyScale),
      totalMatmuls spec.oddOnly steps = expectedCost ∧
      expectedCost ≤ spec.maxMatmuls ∧
      steps.length ≤ spec.maxSteps ∧
      (∀ s : RatQ,
        qLe (qScaled spec.domainLo spec.domainScale hDom) s →
        qLe s (qScaled spec.domainHi spec.domainScale hDom) →
        qLe (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s)
                        (evalPolyQ spec.targetScale hTgt spec.targetCoeffs s)))
            (qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps)) := by
  simp only [checkPolyApproxSchedule, checkPolyApproxMeta, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDom, _⟩, hTgt⟩, hTneB⟩, hEps⟩, hWork⟩, hPoly⟩, _⟩, hStepsLe⟩, hValid⟩, hCost⟩, hCostLe⟩, _⟩, hCov⟩, hIvs⟩
  refine ⟨hDom, hTgt, hEps, hPoly, hCost, hCostLe, hStepsLe, ?_⟩
  have hNE : allStepsNonEmpty steps = true := allStepsValid_implies_nonEmpty hValid
  have hTne : 0 < spec.targetCoeffs.length := by
    cases ht : spec.targetCoeffs with
    | nil => simp [ht] at hTneB
    | cons _ _ => exact Nat.zero_lt_succ _
  cases hIvCase : intervals with
  | nil => simp [hIvCase, checkPartitionCovers] at hCov
  | cons hd rest =>
    rcases hd with ⟨lo0, hi0⟩
    simp only [hIvCase, checkPartitionCovers, Bool.and_eq_true, decide_eq_true_eq] at hCov
    rcases hCov with ⟨⟨hLoCov, hHiCov⟩, hCont⟩
    intro s hsLo hsHi
    have hLoS : qLe (qScaled lo0 spec.workScale hWork) s :=
      qLe_trans (show qLe (qScaled lo0 spec.workScale hWork) (qScaled spec.domainLo spec.domainScale hDom) from hLoCov) hsLo
    have hHiS : qLe s (qScaled (rest.foldl (fun _ p => p.2) hi0) spec.workScale hWork) :=
      qLe_trans hsHi (show qLe (qScaled spec.domainHi spec.domainScale hDom)
        (qScaled (rest.foldl (fun _ p => p.2) hi0) spec.workScale hWork) from hHiCov)
    rcases contiguous_cover_exists hWork ((lo0, hi0) :: rest) lo0 hi0 rest rfl hCont s hLoS hHiS with
      ⟨iv, hmem, hivLo, hivHi⟩
    rw [hIvCase] at hIvs
    have hSubOk := checkSubintervalsList_mem hIvs hmem
    exact checkSubinterval_sound spec polyScale steps iv.1 iv.2 hPoly hTgt hEps hWork hNE hTne hSubOk s hivLo hivHi

end RaceToZero.Families.CertifiedPolyApprox
