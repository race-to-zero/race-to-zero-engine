-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.CertifiedPolyApprox

/-!
# Formal Polynomial Approximation Optimality Lower Bounds (`PolyApproxLowerBound`)

Pure core Lean 4.14.0 declarative certificate checker and soundness proof proving
that NO valid sequential odd-polynomial composition schedule (`oddOnly = true`,
`maxDegree = 9`, target `g(s) = 1`) accepted by `CertifiedPolyApprox` with matmul
cost `≤ cert.cheaperBudget` can satisfy
```
  ∀ s ∈ [domainLo / domainScale, domainHi / domainScale] (s : RatQ),
    |F(s) - 1| ≤ epsNum / epsDen.
```
Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only.

## Mathematical Method

1. **Exact Lagrange annihilation**: Given `k + 1` rational nodes
   `x_i = nodeNums[i] / xScale` in `[r, 1]` and nonzero integer weights `w_i`
   satisfying `∑_i w_i * x_i^(2j+1) = 0` for all `j < k` (odd degrees `1..2k-1`),
   any odd polynomial `q` of degree `≤ 2k - 1` satisfies `∑_i w_i * q(x_i) = 0`.
   If `q(x) > 0` on `[r, 1]`, setting `m' = min_i q(x_i)` and `M' = max_i q(x_i)`
   gives `((m' + M')/2) * |∑ w_i| ≤ ((M' - m')/2) * ∑ |w_i|`, hence
   `m' / M' ≤ (1 - L) / (1 + L)` where `L = |∑ w_i| / ∑ |w_i|`.
   If `q` is strictly negative, apply the same bound to `-q`.
   If `q` takes both signs (or hits `0`), constructive rational bisection over
   `RatQ` shows `|F_t(s)|` approaches `0` arbitrarily closely, and all subsequent
   odd polynomials preserve `0` (hence violate `|F(s) - 1| ≤ eps < 1`).
2. **Interval-ratio DP over budgets `0..B`**: Starting from `r_0 = domainLo / domainHi`,
   degree `1` (`cost 0`) preserves ratio `r`, and degree `2k - 1` (`k ∈ {2, 3, 4, 5}`,
   `cost k`) lifts `rBounds[b - k]` to at most `rBounds[b]`.
3. **Final contradiction**: `rBounds[B] * (epsDen + epsNum) < rScale * (epsDen - epsNum)`
   rules out `1 - eps ≤ F(s) ≤ 1 + eps` for all `s ∈ [domainLo/domainScale, domainHi/domainScale]`,
   yielding an explicit violating rational `s : RatQ`.

Scope restriction: applies strictly to `oddOnly = true`, `maxDegree = 9`, `target = 1`,
and sequential polynomial composition under the exact-rational continuous-domain
`CertifiedPolyApprox` cost model (`deg 1 → 0`, `deg 2k-1 → k` for `k ∈ {2,3,4,5}`).
Holds for arbitrary positive `polyScale`, arbitrary `maxCoeffAbs`, arbitrary `maxSteps`,
arbitrary `maxMatmuls`, arbitrary `workScale`, and arbitrary `maxIntervals`.
-/

namespace RaceToZero.Families.PolyApproxLowerBound

open RaceToZero.Families.CertifiedPolyApprox

/-! ## Pure-Core `RatQ` Order, Division, Sign, and Algebra Helpers -/

def qLt (x y : RatQ) : Prop :=
  x.num * Int.ofNat y.den < y.num * Int.ofNat x.den

def qHalf (x : RatQ) : RatQ :=
  ⟨x.num, x.den * 2, Nat.mul_pos x.den_pos (by decide)⟩

def qDiv (x y : RatQ) (hy : y.num ≠ 0) : RatQ :=
  let denPos : 0 < x.den * y.num.natAbs :=
    Nat.mul_pos x.den_pos (Int.natAbs_pos.mpr hy)
  if y.num ≥ 0 then
    ⟨x.num * Int.ofNat y.den, x.den * y.num.natAbs, denPos⟩
  else
    ⟨-(x.num * Int.ofNat y.den), x.den * y.num.natAbs, denPos⟩

def sgnQ (neg : Bool) (x : RatQ) : RatQ :=
  if neg then qNeg x else x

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

private theorem int_lt_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  apply Classical.byContradiction
  intro hnot
  have hle : b ≤ a := by omega
  have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hc)
  omega

private theorem int_le_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hgt : b < a := by omega
  have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hgt hc
  omega

private theorem int_ofNat_natAbs_eq_of_nonneg {a : Int} (h : 0 ≤ a) :
    Int.ofNat a.natAbs = a := by
  cases a with
  | ofNat n => rfl
  | negSucc n => exact absurd h (Int.not_le.mpr (Int.negSucc_lt_zero n))

private theorem int_ofNat_natAbs_eq_neg_of_neg {a : Int} (h : a < 0) :
    Int.ofNat a.natAbs = -a := by
  cases a with
  | ofNat n => exact absurd h (Int.not_lt.mpr (Int.ofNat_zero_le n))
  | negSucc n => rfl

instance instDecidableQLt (x y : RatQ) : Decidable (qLt x y) :=
  inferInstanceAs (Decidable (x.num * Int.ofNat y.den < y.num * Int.ofNat x.den))

instance instDecidableQLe (x y : RatQ) : Decidable (qLe x y) :=
  inferInstanceAs (Decidable (x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den))

private theorem int_natAbs_le_of_bounds {a b : Int} (hlo : -b ≤ a) (hhi : a ≤ b) :
    Int.ofNat a.natAbs ≤ b := by
  cases a with
  | ofNat n => simpa [Int.natAbs] using hhi
  | negSucc n =>
    have h1 : Int.ofNat (Int.negSucc n).natAbs = -(Int.negSucc n) := rfl
    rw [h1]; omega

private theorem qEq_of_qLe_antisymm {x y : RatQ} (h1 : qLe x y) (h2 : qLe y x) : qEq x y := by
  unfold qLe qEq at *; omega

theorem qLe_of_qLt {x y : RatQ} (h : qLt x y) : qLe x y := by
  unfold qLt qLe at *; omega

theorem qLt_irrefl (x : RatQ) : ¬ qLt x x := by
  unfold qLt; omega

theorem qLt_or_qLe (x y : RatQ) : qLt x y ∨ qLe y x := by
  unfold qLt qLe; omega

theorem qLe_total (x y : RatQ) : qLe x y ∨ qLe y x := by
  unfold qLe; omega

theorem qLt_of_qLt_of_qLe {x y z : RatQ} (h1 : qLt x y) (h2 : qLe y z) : qLt x z := by
  unfold qLt qLe at *
  apply int_lt_of_mul_pos (ofNat_pos y.den_pos)
  have m1 : x.num * Int.ofNat y.den * Int.ofNat z.den < y.num * Int.ofNat x.den * Int.ofNat z.den :=
    Int.mul_lt_mul_of_pos_right h1 (ofNat_pos z.den_pos)
  have m2 : y.num * Int.ofNat z.den * Int.ofNat x.den ≤ z.num * Int.ofNat y.den * Int.ofNat x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (ofNat_nonneg x.den)
  have e1 : x.num * Int.ofNat z.den * Int.ofNat y.den = x.num * Int.ofNat y.den * Int.ofNat z.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qLt_of_qLe_of_qLt {x y z : RatQ} (h1 : qLe x y) (h2 : qLt y z) : qLt x z := by
  unfold qLt qLe at *
  apply int_lt_of_mul_pos (ofNat_pos y.den_pos)
  have m1 : x.num * Int.ofNat y.den * Int.ofNat z.den ≤ y.num * Int.ofNat x.den * Int.ofNat z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (ofNat_nonneg z.den)
  have m2 : y.num * Int.ofNat z.den * Int.ofNat x.den < z.num * Int.ofNat y.den * Int.ofNat x.den :=
    Int.mul_lt_mul_of_pos_right h2 (ofNat_pos x.den_pos)
  have e1 : x.num * Int.ofNat z.den * Int.ofNat y.den = x.num * Int.ofNat y.den * Int.ofNat z.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qLt_of_qEq_left {x x' y : RatQ} (h : qEq x x') (hlt : qLt x y) : qLt x' y :=
  qLt_of_qLe_of_qLt (by unfold qLe qEq at *; omega) hlt

theorem qLt_of_qEq_right {x y y' : RatQ} (h : qEq y y') (hlt : qLt x y) : qLt x y' :=
  qLt_of_qLt_of_qLe hlt (by unfold qLe qEq at *; omega)

theorem qPos_num_pos {x : RatQ} (h : qLt (qOfInt 0) x) : 0 < x.num := by
  unfold qLt qOfInt at h; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at h; exact h

theorem qNonneg_num_nonneg {x : RatQ} (h : qLe (qOfInt 0) x) : 0 ≤ x.num := by
  unfold qLe qOfInt at h; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at h; exact h

theorem qNeg_neg (x : RatQ) : qEq (qNeg (qNeg x)) x := by
  unfold qEq qNeg; dsimp only; rw [Int.neg_neg]

theorem qNeg_congr {x y : RatQ} (h : qEq x y) : qEq (qNeg x) (qNeg y) := by
  unfold qEq qNeg at *; dsimp only; simp only [Int.neg_mul, h]

theorem qNeg_le_qNeg {x y : RatQ} (h : qLe x y) : qLe (qNeg y) (qNeg x) := by
  unfold qLe qNeg at *; dsimp only; simp only [Int.neg_mul]; omega

theorem qNeg_lt_qNeg {x y : RatQ} (h : qLt x y) : qLt (qNeg y) (qNeg x) := by
  unfold qLt qNeg at *; dsimp only; simp only [Int.neg_mul]; omega

theorem qNeg_zero : qEq (qNeg (qOfInt 0)) (qOfInt 0) := by
  unfold qEq qNeg qOfInt; decide

theorem qSub_eq_qAdd_qNeg (x y : RatQ) : qEq (qSub x y) (qAdd x (qNeg y)) := by
  unfold qEq qSub qAdd qNeg; dsimp only; simp only [Int.neg_mul]
  have : x.num * Int.ofNat y.den - y.num * Int.ofNat x.den =
      x.num * Int.ofNat y.den + -(y.num * Int.ofNat x.den) := by omega
  rw [this]

theorem qSub_self (x : RatQ) : qEq (qSub x x) (qOfInt 0) := by
  unfold qEq qSub qOfInt; simp only [ofNat_one_eq, Int.sub_self, Int.zero_mul]

theorem qSub_zero_right (x : RatQ) : qEq (qSub x (qOfInt 0)) x := by
  unfold qEq qSub qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.sub_zero, Int.mul_one, Nat.mul_one]

theorem qSub_neg_eq_add (x y : RatQ) : qEq (qSub x (qNeg y)) (qAdd x y) := by
  unfold qEq qSub qAdd qNeg; dsimp only; simp only [Int.neg_mul]
  have : x.num * Int.ofNat y.den - -(y.num * Int.ofNat x.den) =
      x.num * Int.ofNat y.den + y.num * Int.ofNat x.den := by omega
  rw [this]

theorem qAdd_neg_cancel (x : RatQ) : qEq (qAdd x (qNeg x)) (qOfInt 0) := by
  unfold qEq qAdd qNeg qOfInt; dsimp only; simp only [ofNat_one_eq, Int.neg_mul, Int.zero_mul]
  omega

theorem qMul_neg_left (x y : RatQ) : qEq (qMul (qNeg x) y) (qNeg (qMul x y)) := by
  unfold qEq qMul qNeg; dsimp only; simp only [Int.neg_mul]

theorem qMul_neg_right (x y : RatQ) : qEq (qMul x (qNeg y)) (qNeg (qMul x y)) := by
  unfold qEq qMul qNeg; dsimp only; simp only [Int.mul_neg, Int.neg_mul]

theorem qMul_zero_left (x : RatQ) : qEq (qMul (qOfInt 0) x) (qOfInt 0) :=
  qEq_trans (qMul_comm _ _) (qMul_zero_right _)

theorem qMul_sub (x y z : RatQ) : qEq (qMul x (qSub y z)) (qSub (qMul x y) (qMul x z)) := by
  have h1 := qMul_congr (qEq_refl x) (qSub_eq_qAdd_qNeg y z)
  have h2 := qMul_add x y (qNeg z)
  have h3 := qAdd_congr (qEq_refl (qMul x y)) (qMul_neg_right x z)
  have h4 := qEq_symm (qSub_eq_qAdd_qNeg (qMul x y) (qMul x z))
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))

theorem qSub_mul (x y z : RatQ) : qEq (qMul (qSub x y) z) (qSub (qMul x z) (qMul y z)) :=
  qEq_trans (qMul_comm _ _) (qEq_trans (qMul_sub z x y) (qSub_congr (qMul_comm z x) (qMul_comm z y)))

theorem qAbs_neg (x : RatQ) : qEq (qAbs (qNeg x)) (qAbs x) := by
  unfold qEq qAbs qNeg; dsimp only; rw [Int.natAbs_neg]

theorem qAbs_zero : qEq (qAbs (qOfInt 0)) (qOfInt 0) := rfl

theorem qAbs_sub_symm (x y : RatQ) : qEq (qAbs (qSub x y)) (qAbs (qSub y x)) := by
  have h : qEq (qSub x y) (qNeg (qSub y x)) := by
    unfold qEq qSub qNeg; dsimp only
    rw [show y.num * Int.ofNat x.den - x.num * Int.ofNat y.den =
            -(x.num * Int.ofNat y.den - y.num * Int.ofNat x.den) by omega, Int.neg_neg]
    simp only [ofNat_mul_exp, Int.mul_comm]
  exact qEq_trans (qAbs_congr h) (qAbs_neg _)

theorem qAbs_of_nonneg {x : RatQ} (h : qLe (qOfInt 0) x) : qEq (qAbs x) x := by
  unfold qEq qAbs; dsimp only
  rw [int_ofNat_natAbs_eq_of_nonneg (qNonneg_num_nonneg h)]

theorem qAbs_le_of_bounds {x b : RatQ} (hlo : qLe (qNeg b) x) (hhi : qLe x b) : qLe (qAbs x) b := by
  unfold qLe qNeg at hlo; dsimp only at hlo
  unfold qLe at hhi
  unfold qLe qAbs; dsimp only
  have h1 : -(b.num * Int.ofNat x.den) ≤ x.num * Int.ofNat b.den := by
    simp only [Int.neg_mul] at hlo; omega
  have h2 := int_natAbs_le_of_bounds h1 hhi
  rw [Int.natAbs_mul] at h2
  change Int.ofNat (x.num.natAbs * b.den) ≤ b.num * Int.ofNat x.den at h2
  rw [ofNat_mul_exp] at h2
  exact h2

theorem qLe_of_qAbs_le {x b : RatQ} (h : qLe (qAbs x) b) : qLe (qNeg b) x ∧ qLe x b := by
  unfold qLe qAbs at h; dsimp only at h
  constructor
  · unfold qLe qNeg; dsimp only; simp only [Int.neg_mul]
    have hlow : -Int.ofNat x.num.natAbs ≤ x.num := by
      cases hx : x.num with
      | ofNat n =>
        change -(Int.ofNat n) ≤ Int.ofNat n
        have : (0 : Int) ≤ Int.ofNat n := Int.ofNat_zero_le n
        omega
      | negSucc n =>
        have h1 : Int.ofNat (Int.negSucc n).natAbs = -(Int.negSucc n) := rfl
        rw [h1]; exact Int.le_refl _
    have hm := Int.mul_le_mul_of_nonneg_right hlow (ofNat_nonneg b.den)
    rw [Int.neg_mul] at hm; omega
  · unfold qLe
    have hhigh : x.num ≤ Int.ofNat x.num.natAbs := by
      cases hx : x.num with
      | ofNat n => change Int.ofNat n ≤ Int.ofNat n; exact Int.le_refl _
      | negSucc n =>
        exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.ofNat_zero_le _)
    have hm := Int.mul_le_mul_of_nonneg_right hhigh (ofNat_nonneg b.den)
    omega

theorem qAdd_le_add_left {c x y : RatQ} (h : qLe x y) : qLe (qAdd c x) (qAdd c y) :=
  qAdd_le_add (qLe_refl c) h

theorem qAdd_le_add_right {c x y : RatQ} (h : qLe x y) : qLe (qAdd x c) (qAdd y c) :=
  qAdd_le_add h (qLe_refl c)

theorem qMul_le_mul_nonneg_left {c x y : RatQ} (hc : qLe (qOfInt 0) c) (h : qLe x y) :
    qLe (qMul c x) (qMul c y) := by
  unfold qLe qMul at *
  have hc0 := qNonneg_num_nonneg hc
  have hm := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hc0 (ofNat_nonneg c.den))
  simp only [ofNat_mul_exp]
  have eL : c.num * x.num * (Int.ofNat c.den * Int.ofNat y.den) =
      c.num * Int.ofNat c.den * (x.num * Int.ofNat y.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have eR : c.num * y.num * (Int.ofNat c.den * Int.ofNat x.den) =
      c.num * Int.ofNat c.den * (y.num * Int.ofNat x.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [eL, eR]; exact hm

theorem qMul_le_mul_nonneg_right {c x y : RatQ} (hc : qLe (qOfInt 0) c) (h : qLe x y) :
    qLe (qMul x c) (qMul y c) :=
  qLe_of_qEq_left (qMul_comm c x) (qLe_of_qEq_right (qMul_comm c y) (qMul_le_mul_nonneg_left hc h))

theorem qMul_pos {x y : RatQ} (hx : qLt (qOfInt 0) x) (hy : qLt (qOfInt 0) y) :
    qLt (qOfInt 0) (qMul x y) := by
  unfold qLt qMul qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
  exact Int.mul_pos (qPos_num_pos hx) (qPos_num_pos hy)

theorem qMul_lt_mul_pos_left {c x y : RatQ} (hc : qLt (qOfInt 0) c) (h : qLt x y) :
    qLt (qMul c x) (qMul c y) := by
  unfold qLt qMul at *
  have hc0 := qPos_num_pos hc
  have hm := Int.mul_lt_mul_of_pos_left h (Int.mul_pos hc0 (ofNat_pos c.den_pos))
  simp only [ofNat_mul_exp]
  have eL : c.num * x.num * (Int.ofNat c.den * Int.ofNat y.den) =
      c.num * Int.ofNat c.den * (x.num * Int.ofNat y.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have eR : c.num * y.num * (Int.ofNat c.den * Int.ofNat x.den) =
      c.num * Int.ofNat c.den * (y.num * Int.ofNat x.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [eL, eR]; exact hm

theorem qLe_of_qMul_le_pos {c x y : RatQ} (hc : qLt (qOfInt 0) c) (h : qLe (qMul c x) (qMul c y)) :
    qLe x y := by
  unfold qLe qMul at *
  have hc0 := qPos_num_pos hc
  apply int_le_of_mul_pos (Int.mul_pos hc0 (ofNat_pos c.den_pos))
  simp only [ofNat_mul_exp] at h
  have eL : x.num * Int.ofNat y.den * (c.num * Int.ofNat c.den) =
      c.num * x.num * (Int.ofNat c.den * Int.ofNat y.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have eR : y.num * Int.ofNat x.den * (c.num * Int.ofNat c.den) =
      c.num * y.num * (Int.ofNat c.den * Int.ofNat x.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [eL, eR]; exact h

theorem qMul_div_cancel_right (x y : RatQ) (hy : y.num ≠ 0) :
    qEq (qMul (qDiv x y hy) y) x := by
  unfold qDiv
  by_cases hpos : y.num ≥ 0
  · simp only [hpos, ↓reduceIte]
    unfold qEq qMul; dsimp only
    simp only [ofNat_mul_exp]
    have habs : Int.ofNat y.num.natAbs = y.num := int_ofNat_natAbs_eq_of_nonneg (by omega)
    rw [habs]
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  · simp only [hpos, ↓reduceIte]
    unfold qEq qMul; dsimp only
    simp only [ofNat_mul_exp]
    have habs : Int.ofNat y.num.natAbs = -y.num := int_ofNat_natAbs_eq_neg_of_neg (by omega)
    rw [habs]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qMul_div_cancel_left (x y : RatQ) (hy : y.num ≠ 0) :
    qEq (qMul y (qDiv x y hy)) x :=
  qEq_trans (qMul_comm y _) (qMul_div_cancel_right x y hy)

theorem qDiv_pos {x y : RatQ} (hx : qLt (qOfInt 0) x) (hy : qLt (qOfInt 0) y) :
    qLt (qOfInt 0) (qDiv x y (by have := qPos_num_pos hy; omega)) := by
  have hy0 := qPos_num_pos hy
  have hge : y.num ≥ 0 := by omega
  unfold qDiv; simp only [hge, ↓reduceIte]
  unfold qLt qOfInt; dsimp only; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
  exact Int.mul_pos (qPos_num_pos hx) (ofNat_pos y.den_pos)

theorem qHalf_pos {x : RatQ} (hx : qLt (qOfInt 0) x) : qLt (qOfInt 0) (qHalf x) := by
  unfold qHalf qLt qOfInt at *; dsimp only; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at *
  exact hx

theorem qHalf_add_self (x : RatQ) : qEq (qAdd (qHalf x) (qHalf x)) x := by
  unfold qEq qAdd qHalf; dsimp only
  simp only [ofNat_mul_exp]
  have h2 : Int.ofNat 2 = (2 : Int) := rfl
  rw [h2, ← Int.add_mul]
  rw [show x.num + x.num = x.num * 2 by omega]
  simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qMul_two_qHalf (x : RatQ) : qEq (qMul (qOfInt 2) (qHalf x)) x := by
  unfold qEq qMul qOfInt qHalf; dsimp only
  simp only [ofNat_one_eq, ofNat_mul_exp, Nat.one_mul]
  have h2 : Int.ofNat 2 = (2 : Int) := rfl
  rw [h2]
  simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

theorem qHalf_lt_self {x : RatQ} (hx : qLt (qOfInt 0) x) : qLt (qHalf x) x := by
  unfold qLt qHalf; dsimp only; simp only [ofNat_mul_exp]
  have h2 : Int.ofNat 2 = (2 : Int) := rfl
  rw [h2]
  have hp := Int.mul_pos (qPos_num_pos hx) (ofNat_pos x.den_pos)
  rw [← Int.mul_assoc, Int.mul_comm (x.num * Int.ofNat x.den) 2]
  omega

theorem qAdd_lt_add_left {c x y : RatQ} (h : qLt x y) : qLt (qAdd c x) (qAdd c y) := by
  unfold qLt qAdd at *
  simp only [ofNat_mul_exp, Int.add_mul]
  have hc' : c.num * Int.ofNat x.den * (Int.ofNat c.den * Int.ofNat y.den) =
      c.num * Int.ofNat y.den * (Int.ofNat c.den * Int.ofNat x.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have hxy : x.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat y.den) <
      y.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat x.den) := by
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos (ofNat_pos c.den_pos) (ofNat_pos c.den_pos))
    have eL : x.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat y.den) =
        x.num * Int.ofNat y.den * (Int.ofNat c.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have eR : y.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat x.den) =
        y.num * Int.ofNat x.den * (Int.ofNat c.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    rw [eL, eR]; exact hm
  omega

theorem qAdd_lt_add_right {c x y : RatQ} (h : qLt x y) : qLt (qAdd x c) (qAdd y c) :=
  qLt_of_qEq_left (qAdd_comm c x) (qLt_of_qEq_right (qAdd_comm c y) (qAdd_lt_add_left h))

theorem qLe_of_forall_pos_add {x y : RatQ} (h : ∀ δ : RatQ, qLt (qOfInt 0) δ → qLe x (qAdd y δ)) :
    qLe x y := by
  apply Classical.byContradiction
  intro hnot
  have hyx : qLt y x := by cases qLt_or_qLe y x with | inl hl => exact hl | inr hr => exact absurd hr hnot
  have hd : qLt (qOfInt 0) (qSub x y) := by
    have := qAdd_lt_add_left (c := qNeg y) hyx
    have e1 : qEq (qAdd (qNeg y) y) (qOfInt 0) := qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel y)
    have e2 : qEq (qAdd (qNeg y) x) (qSub x y) := qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg x y))
    exact qLt_of_qEq_left e1 (qLt_of_qEq_right e2 this)
  let δ := qHalf (qSub x y)
  have hδpos : qLt (qOfInt 0) δ := qHalf_pos hd
  have hδlt : qLt δ (qSub x y) := qHalf_lt_self hd
  have h1 : qLe x (qAdd y δ) := h δ hδpos
  have h2 : qLt (qAdd y δ) x :=
    qLt_of_qEq_right (qAdd_sub_cancel x y) (qAdd_lt_add_left hδlt)
  have hbad := qLt_of_qLe_of_qLt h1 h2
  exact qLt_irrefl x hbad

theorem qPow_congr {x y : RatQ} (h : qEq x y) (k : Nat) : qEq (qPow x k) (qPow y k) := by
  induction k with
  | zero => exact qEq_refl _
  | succ k ih => simp only [qPow]; exact qMul_congr h ih

theorem qPow_mul (x y : RatQ) (k : Nat) : qEq (qPow (qMul x y) k) (qMul (qPow x k) (qPow y k)) := by
  induction k with
  | zero => exact qEq_symm (qMul_one_left _)
  | succ k ih =>
    simp only [qPow]
    apply qEq_trans (qMul_congr (qEq_refl _) ih)
    have s1 := qMul_assoc x y (qMul (qPow x k) (qPow y k))
    have s2 : qEq (qMul y (qMul (qPow x k) (qPow y k))) (qMul (qPow x k) (qMul y (qPow y k))) :=
      qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
    exact qEq_trans s1 (qEq_trans (qMul_congr (qEq_refl _) s2) (qEq_symm (qMul_assoc _ _ _)))

theorem qPow_neg_even_odd (x : RatQ) (j : Nat) :
    qEq (qPow (qNeg x) (2 * j)) (qPow x (2 * j)) ∧
    qEq (qPow (qNeg x) (2 * j + 1)) (qNeg (qPow x (2 * j + 1))) := by
  induction j with
  | zero =>
    constructor
    · exact qEq_refl _
    · simp only [qPow]
      exact qEq_trans (qMul_one_right _) (qEq_symm (qNeg_congr (qMul_one_right _)))
  | succ j ih =>
    have he : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    have hEven : qEq (qPow (qNeg x) (2 * (j + 1))) (qPow x (2 * (j + 1))) := by
      rw [he]; simp only [qPow]
      have h1 := qMul_congr (qEq_refl (qNeg x)) ih.2
      have h2 := qMul_neg_left x (qNeg (qPow x (2 * j + 1)))
      have h3 := qNeg_congr (qMul_neg_right x (qPow x (2 * j + 1)))
      exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qNeg_neg _)))
    have hOdd : qEq (qPow (qNeg x) (2 * (j + 1) + 1)) (qNeg (qPow x (2 * (j + 1) + 1))) := by
      simp only [qPow]
      exact qEq_trans (qMul_congr (qEq_refl (qNeg x)) hEven) (qMul_neg_left x _)
    exact ⟨hEven, hOdd⟩

theorem qPow_zero_pos (k : Nat) (hk : 0 < k) : qEq (qPow (qOfInt 0) k) (qOfInt 0) := by
  cases k with
  | zero => omega
  | succ k' => simp only [qPow]; exact qMul_zero_left _

theorem qPow_one (k : Nat) : qEq (qPow (qOfInt 1) k) (qOfInt 1) := by
  induction k with
  | zero => exact qEq_refl _
  | succ k ih => simp only [qPow]; exact qEq_trans (qMul_one_left _) ih

theorem qSub_eq_qAdd_sub {a b : RatQ} : qEq (qAdd (qSub a b) b) a :=
  qEq_trans (qAdd_comm _ _) (qAdd_sub_cancel a b)

theorem sgnQ_abs (neg : Bool) (x : RatQ) : qEq (qAbs (sgnQ neg x)) (qAbs x) := by
  cases neg
  · exact qEq_refl _
  · exact qAbs_neg x

theorem sgnQ_congr (neg : Bool) {x y : RatQ} (h : qEq x y) : qEq (sgnQ neg x) (sgnQ neg y) := by
  cases neg
  · exact h
  · exact qNeg_congr h

theorem sgnQ_invol (neg : Bool) (x : RatQ) : qEq (sgnQ neg (sgnQ neg x)) x := by
  cases neg
  · exact qEq_refl _
  · exact qNeg_neg x

theorem sgnQ_xor (b1 b2 : Bool) (x : RatQ) : qEq (sgnQ b1 (sgnQ b2 x)) (sgnQ (xor b1 b2) x) := by
  cases b1 <;> cases b2 <;> simp only [sgnQ, Bool.xor]
  · exact qEq_refl _
  · exact qEq_refl _
  · exact qEq_refl _
  · exact qNeg_neg x

theorem sgnQ_sub (neg : Bool) (x y : RatQ) : qEq (qSub (sgnQ neg x) (sgnQ neg y)) (sgnQ neg (qSub x y)) := by
  cases neg
  · exact qEq_refl _
  · change qEq (qSub (qNeg x) (qNeg y)) (qNeg (qSub x y))
    unfold qEq qSub qNeg; dsimp only; simp only [Int.neg_mul]
    rw [show -(x.num * Int.ofNat y.den) - -(y.num * Int.ofNat x.den) =
            -(x.num * Int.ofNat y.den - y.num * Int.ofNat x.den) by omega, Int.neg_mul]

theorem finSumQ_zero (n : Nat) (f : Nat → RatQ) (hz : ∀ i, i < n → qEq (f i) (qOfInt 0)) :
    qEq (finSumQ n f) (qOfInt 0) := by
  induction n with
  | zero => exact qEq_refl _
  | succ k ih =>
    simp only [finSumQ]
    exact qEq_trans (qAdd_congr (ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))) (hz k (Nat.lt_succ_self k)))
      (qAdd_zero_left _)

theorem finSumQ_neg (n : Nat) (f : Nat → RatQ) :
    qEq (finSumQ n (fun i => qNeg (f i))) (qNeg (finSumQ n f)) := by
  induction n with
  | zero => exact qEq_symm qNeg_zero
  | succ k ih =>
    simp only [finSumQ]
    apply qEq_trans (qAdd_congr ih (qEq_refl _))
    unfold qEq qAdd qNeg; dsimp only
    simp only [Int.neg_mul]
    rw [show -((finSumQ k f).num * Int.ofNat (f k).den) + -((f k).num * Int.ofNat (finSumQ k f).den) =
            -((finSumQ k f).num * Int.ofNat (f k).den + (f k).num * Int.ofNat (finSumQ k f).den) by omega]
    exact Int.neg_mul _ _

theorem finSumQ_sub (n : Nat) (f g : Nat → RatQ) :
    qEq (finSumQ n (fun i => qSub (f i) (g i))) (qSub (finSumQ n f) (finSumQ n g)) := by
  have h1 := finSumQ_congr (n := n) (fun i _ => qSub_eq_qAdd_qNeg (f i) (g i))
  have h2 := finSumQ_add n f (fun i => qNeg (g i))
  have h3 := qAdd_congr (qEq_refl (finSumQ n f)) (finSumQ_neg n g)
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_symm (qSub_eq_qAdd_qNeg _ _))))

theorem finSumQ_abs_le (n : Nat) (f : Nat → RatQ) :
    qLe (qAbs (finSumQ n f)) (finSumQ n (fun i => qAbs (f i))) := by
  induction n with
  | zero => unfold finSumQ qAbs qOfInt qLe; decide
  | succ k ih =>
    simp only [finSumQ]
    exact qLe_trans (qAbs_add_le _ _) (qAdd_le_add ih (qLe_refl _))

theorem finSumQ_le (n : Nat) (f g : Nat → RatQ) (h : ∀ i, i < n → qLe (f i) (g i)) :
    qLe (finSumQ n f) (finSumQ n g) := by
  induction n with
  | zero => exact qLe_refl _
  | succ k ih =>
    simp only [finSumQ]
    exact qAdd_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem finSumQ_mul_right (n : Nat) (f : Nat → RatQ) (c : RatQ) :
    qEq (finSumQ n (fun i => qMul (f i) c)) (qMul (finSumQ n f) c) :=
  qEq_trans (finSumQ_congr (fun i _ => qMul_comm (f i) c))
    (qEq_trans (finSumQ_mul_left n c f) (qMul_comm c _))

/-! ## Rational Polynomials, Oddness, Scaling, Lipschitz, and Constructive Bisection -/

def evalRatPoly (cs : List RatQ) (x : RatQ) : RatQ :=
  finSumQ cs.length (fun k => qMul (cs.getD k (qOfInt 0)) (qPow x k))

def isOddRatPoly (cs : List RatQ) : Prop :=
  ∀ k, k < cs.length → k % 2 = 0 → qEq (cs.getD k (qOfInt 0)) (qOfInt 0)

def polyToRat (Q : Nat) (hQ : 0 < Q) (cs : List Int) : List RatQ :=
  cs.map (fun c => qScaled c Q hQ)

def scalePolyRatFrom (j : Nat) (M : RatQ) : List RatQ → List RatQ
  | [] => []
  | c :: rest => qMul c (qPow M j) :: scalePolyRatFrom (j + 1) M rest

def scalePolyRat (cs : List RatQ) (M : RatQ) : List RatQ :=
  scalePolyRatFrom 0 M cs

def negPolyRat (cs : List RatQ) : List RatQ :=
  cs.map qNeg

private theorem list_getD_map_eq {α β : Type} (f : α → β) (d1 : α) (d2 : β) :
    ∀ (xs : List α) (k : Nat), k < xs.length → (xs.map f).getD k d2 = f (xs.getD k d1)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => list_getD_map_eq f d1 d2 xs k (Nat.lt_of_succ_lt_succ hk)

theorem evalPolyQ_eq_evalRatPoly (Q : Nat) (hQ : 0 < Q) (cs : List Int) (x : RatQ) :
    qEq (evalPolyQ Q hQ cs x) (evalRatPoly (polyToRat Q hQ cs) x) := by
  unfold evalPolyQ evalRatPoly polyToRat
  rw [List.length_map]
  apply finSumQ_congr
  intro k hk
  rw [list_getD_map_eq (fun c => qScaled c Q hQ) 0 (qOfInt 0) cs k hk]
  exact qEq_refl _

private theorem list_all_getD_true (p : Nat → Bool) :
    ∀ (n k : Nat), k < n → (List.range n).all p = true → p k = true := by
  intro n k hk hall
  rw [List.all_eq_true] at hall
  exact hall k (List.mem_range.mpr hk)

theorem checkStepValid_odd_implies_isOddRatPoly {maxDeg maxAbs : Nat} {cs : List Int}
    (Q : Nat) (hQ : 0 < Q)
    (h : checkStepValid true maxDeg maxAbs cs = true) :
    isOddRatPoly (polyToRat Q hQ cs) ∧ cs.length ≤ maxDeg + 1 ∧ cs.length % 2 = 0 := by
  cases cs with
  | nil => simp [checkStepValid] at h
  | cons c0 rest =>
    simp only [checkStepValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hdeg⟩, ⟨hoddDeg, hEvenZero⟩⟩
    refine ⟨?_, by simp only [List.length_cons] at hdeg ⊢; omega, by
      simp only [List.length_cons, Nat.add_sub_cancel] at hoddDeg
      simp only [List.length_cons]; omega⟩
    intro k hk heven
    unfold polyToRat at hk ⊢
    rw [List.length_map] at hk
    rw [list_getD_map_eq (fun c => qScaled c Q hQ) 0 (qOfInt 0) (c0 :: rest) k hk]
    rw [List.all_eq_true] at hEvenZero
    have hzk := hEvenZero k (List.mem_range.mpr hk)
    simp only [heven, ↓reduceIte, beq_iff_eq] at hzk
    rw [hzk]
    unfold qEq qScaled qOfInt; simp only [Int.zero_mul]

theorem evalRatPoly_congr (cs : List RatQ) {x y : RatQ} (h : qEq x y) :
    qEq (evalRatPoly cs x) (evalRatPoly cs y) := by
  unfold evalRatPoly
  exact finSumQ_congr (fun k _ => qMul_congr (qEq_refl _) (qPow_congr h k))

theorem evalRatPoly_odd {cs : List RatQ} (hodd : isOddRatPoly cs) (x : RatQ) :
    qEq (evalRatPoly cs (qNeg x)) (qNeg (evalRatPoly cs x)) := by
  unfold evalRatPoly
  apply qEq_trans _ (finSumQ_neg cs.length _)
  apply finSumQ_congr
  intro k hk
  by_cases he : k % 2 = 0
  · have hzk := hodd k hk he
    let t := qPow x k
    have hL : qEq (qMul (cs.getD k (qOfInt 0)) (qPow (qNeg x) k)) (qOfInt 0) :=
      qEq_trans (qMul_congr hzk (qEq_refl _)) (qMul_zero_left _)
    have hR0 : qEq (qMul (cs.getD k (qOfInt 0)) t) (qOfInt 0) :=
      qEq_trans (qMul_congr hzk (qEq_refl _)) (qMul_zero_left _)
    have hR : qEq (qNeg (qMul (cs.getD k (qOfInt 0)) t)) (qOfInt 0) :=
      qEq_trans (qNeg_congr hR0) qNeg_zero
    exact qEq_trans hL (qEq_symm hR)
  · have hk_odd : k = 2 * (k / 2) + 1 := by omega
    rw [hk_odd]
    have hp := (qPow_neg_even_odd x (k / 2)).2
    exact qEq_trans (qMul_congr (qEq_refl _) hp) (qMul_neg_right _ _)

theorem evalRatPoly_zero_of_odd {cs : List RatQ} (hodd : isOddRatPoly cs) :
    qEq (evalRatPoly cs (qOfInt 0)) (qOfInt 0) := by
  unfold evalRatPoly
  apply finSumQ_zero
  intro k hk
  cases k with
  | zero =>
    exact qEq_trans (qMul_congr (hodd 0 hk rfl) (qEq_refl _)) (qMul_zero_left _)
  | succ k' =>
    exact qEq_trans (qMul_congr (qEq_refl _) (qPow_zero_pos (k' + 1) (Nat.zero_lt_succ k')))
      (qMul_zero_right _)

private theorem scalePolyRatFrom_length (j : Nat) (M : RatQ) (cs : List RatQ) :
    (scalePolyRatFrom j M cs).length = cs.length := by
  induction cs generalizing j with
  | nil => rfl
  | cons _ rest ih => simp [scalePolyRatFrom, ih (j + 1)]

private theorem scalePolyRatFrom_getD (j : Nat) (M : RatQ) (cs : List RatQ) (k : Nat)
    (hk : k < cs.length) :
    (scalePolyRatFrom j M cs).getD k (qOfInt 0) =
      qMul (cs.getD k (qOfInt 0)) (qPow M (j + k)) := by
  induction cs generalizing j k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons c rest ih =>
    cases k with
    | zero => simp [scalePolyRatFrom]
    | succ k' =>
      simp only [scalePolyRatFrom, List.getD_cons_succ]
      have h := ih (j + 1) k' (Nat.lt_of_succ_lt_succ hk)
      rw [show j + 1 + k' = j + (k' + 1) by omega] at h
      exact h

theorem evalRatPoly_scalePolyRat (cs : List RatQ) (M x : RatQ) :
    qEq (evalRatPoly (scalePolyRat cs M) x) (evalRatPoly cs (qMul M x)) := by
  unfold evalRatPoly scalePolyRat
  rw [scalePolyRatFrom_length]
  apply finSumQ_congr
  intro k hk
  rw [scalePolyRatFrom_getD 0 M cs k hk, Nat.zero_add]
  exact qEq_trans (qMul_assoc _ _ _) (qMul_congr (qEq_refl _) (qEq_symm (qPow_mul M x k)))

theorem isOddRatPoly_scalePolyRat {cs : List RatQ} (hodd : isOddRatPoly cs) (M : RatQ) :
    isOddRatPoly (scalePolyRat cs M) := by
  intro k hk he
  unfold scalePolyRat at hk ⊢
  rw [scalePolyRatFrom_length] at hk
  rw [scalePolyRatFrom_getD 0 M cs k hk, Nat.zero_add]
  exact qEq_trans (qMul_congr (hodd k hk he) (qEq_refl _)) (qMul_zero_left _)

theorem scalePolyRat_length (cs : List RatQ) (M : RatQ) :
    (scalePolyRat cs M).length = cs.length :=
  scalePolyRatFrom_length 0 M cs

theorem evalRatPoly_negPolyRat (cs : List RatQ) (x : RatQ) :
    qEq (evalRatPoly (negPolyRat cs) x) (qNeg (evalRatPoly cs x)) := by
  unfold evalRatPoly negPolyRat
  rw [List.length_map]
  apply qEq_trans _ (finSumQ_neg cs.length _)
  apply finSumQ_congr
  intro k hk
  rw [list_getD_map_eq qNeg (qOfInt 0) (qOfInt 0) cs k hk]
  exact qMul_neg_left _ _

theorem isOddRatPoly_negPolyRat {cs : List RatQ} (hodd : isOddRatPoly cs) :
    isOddRatPoly (negPolyRat cs) := by
  intro k hk he
  unfold negPolyRat at hk ⊢
  rw [List.length_map] at hk
  rw [list_getD_map_eq qNeg (qOfInt 0) (qOfInt 0) cs k hk]
  exact qEq_trans (qNeg_congr (hodd k hk he)) qNeg_zero

theorem negPolyRat_length (cs : List RatQ) : (negPolyRat cs).length = cs.length := by
  unfold negPolyRat; exact List.length_map _ _

/-! ## Lipschitz Bounds and Constructive Rational Bisection -/

def powLipConst (B : RatQ) (k : Nat) : RatQ :=
  match k with
  | 0 => qOfInt 0
  | k' + 1 => qMul (qOfInt (Int.ofNat (k' + 1))) (qPow B k')

def polyLipConst (cs : List RatQ) (B : RatQ) : RatQ :=
  finSumQ cs.length (fun k => qMul (qAbs (cs.getD k (qOfInt 0))) (powLipConst B k))

theorem qSub_add_sub_cancel (a b c : RatQ) :
    qEq (qAdd (qSub a b) (qSub b c)) (qSub a c) := by
  have h1 := qAdd_congr (qSub_eq_qAdd_qNeg a b) (qSub_eq_qAdd_qNeg b c)
  have h2 := qAdd_assoc a (qNeg b) (qAdd b (qNeg c))
  have h3 : qEq (qAdd (qNeg b) (qAdd b (qNeg c))) (qNeg c) :=
    qEq_trans (qEq_symm (qAdd_assoc _ _ _))
      (qEq_trans (qAdd_congr (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel b)) (qEq_refl _))
        (qAdd_zero_left _))
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans (qAdd_congr (qEq_refl a) h3) (qEq_symm (qSub_eq_qAdd_qNeg a c))))

private theorem qPow_sub_lipschitz {B x y : RatQ}
    (hx : qLe (qAbs x) B) (hy : qLe (qAbs y) B) (k : Nat) :
    qLe (qAbs (qSub (qPow x k) (qPow y k))) (qMul (powLipConst B k) (qAbs (qSub x y))) := by
  induction k with
  | zero =>
    have hL : qEq (qAbs (qSub (qPow x 0) (qPow y 0))) (qOfInt 0) :=
      qEq_trans (qAbs_congr (qSub_self (qOfInt 1))) qAbs_zero
    have hR : qEq (qMul (powLipConst B 0) (qAbs (qSub x y))) (qOfInt 0) :=
      qMul_zero_left _
    exact qLe_of_qEq_left (qEq_symm hL) (qLe_of_qEq_right (qEq_symm hR) (qLe_refl _))
  | succ k ih =>
    cases k with
    | zero =>
      simp only [qPow, powLipConst]
      have hL : qEq (qAbs (qSub (qMul x (qOfInt 1)) (qMul y (qOfInt 1)))) (qAbs (qSub x y)) :=
        qAbs_congr (qSub_congr (qMul_one_right x) (qMul_one_right y))
      have hR : qEq (qMul (qMul (qOfInt (Int.ofNat 1)) (qOfInt 1)) (qAbs (qSub x y))) (qAbs (qSub x y)) :=
        qEq_trans (qMul_congr (qMul_one_left _) (qEq_refl _)) (qMul_one_left _)
      exact qLe_of_qEq_left (qEq_symm hL) (qLe_of_qEq_right (qEq_symm hR) (qLe_refl _))
    | succ k' =>
      let m := k' + 1
      have hdecomp : qEq (qSub (qPow x (m + 1)) (qPow y (m + 1)))
          (qAdd (qMul x (qSub (qPow x m) (qPow y m))) (qMul (qSub x y) (qPow y m))) := by
        have h1 : qEq (qMul x (qSub (qPow x m) (qPow y m)))
            (qSub (qMul x (qPow x m)) (qMul x (qPow y m))) := qMul_sub _ _ _
        have h2 : qEq (qMul (qSub x y) (qPow y m))
            (qSub (qMul x (qPow y m)) (qMul y (qPow y m))) := qSub_mul _ _ _
        exact qEq_symm (qEq_trans (qAdd_congr h1 h2)
          (qSub_add_sub_cancel (qMul x (qPow x m)) (qMul x (qPow y m)) (qMul y (qPow y m))))
      have htri := qLe_of_qEq_left (qEq_symm (qAbs_congr hdecomp)) (qAbs_add_le _ _)
      have hT1 : qLe (qAbs (qMul x (qSub (qPow x m) (qPow y m))))
          (qMul B (qMul (powLipConst B m) (qAbs (qSub x y)))) :=
        qLe_of_qEq_left (qEq_symm (qAbs_mul _ _))
          (qMul_le_mul_nonneg (qAbs_nonneg x) (qAbs_nonneg _) hx ih)
      have hypow : qLe (qAbs (qPow y m)) (qPow B m) :=
        qLe_of_qEq_left (qEq_symm (qAbs_pow y m)) (qPow_le_pow_nonneg (qAbs_nonneg y) hy m)
      have hT2 : qLe (qAbs (qMul (qSub x y) (qPow y m)))
          (qMul (qAbs (qSub x y)) (qPow B m)) :=
        qLe_of_qEq_left (qEq_symm (qAbs_mul _ _))
          (qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (qLe_refl _) hypow)
      have hcomb := qLe_trans htri (qAdd_le_add hT1 hT2)
      have hBpow : qEq (qMul B (qMul (powLipConst B m) (qAbs (qSub x y))))
          (qMul (qMul (qOfInt (Int.ofNat m)) (qPow B m)) (qAbs (qSub x y))) := by
        dsimp only [powLipConst, m]
        have s1 := qEq_symm (qMul_assoc B (qMul (qOfInt (Int.ofNat (k' + 1))) (qPow B k')) (qAbs (qSub x y)))
        have s2 : qEq (qMul B (qMul (qOfInt (Int.ofNat (k' + 1))) (qPow B k')))
            (qMul (qOfInt (Int.ofNat (k' + 1))) (qMul B (qPow B k'))) :=
          qEq_trans (qEq_symm (qMul_assoc _ _ _))
            (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
        exact qEq_trans s1 (qMul_congr s2 (qEq_refl _))
      have hRHS : qEq
          (qAdd (qMul (qMul (qOfInt (Int.ofNat m)) (qPow B m)) (qAbs (qSub x y)))
                (qMul (qPow B m) (qAbs (qSub x y))))
          (qMul (powLipConst B (m + 1)) (qAbs (qSub x y))) := by
        have f1 := qEq_symm (qAdd_mul (qMul (qOfInt (Int.ofNat m)) (qPow B m)) (qPow B m) (qAbs (qSub x y)))
        have f2 : qEq (qAdd (qMul (qOfInt (Int.ofNat m)) (qPow B m)) (qPow B m))
            (qMul (qAdd (qOfInt (Int.ofNat m)) (qOfInt 1)) (qPow B m)) :=
          qEq_trans (qAdd_congr (qEq_refl _) (qEq_symm (qMul_one_left (qPow B m)))) (qEq_symm (qAdd_mul _ _ _))
        have f3 : qEq (qAdd (qOfInt (Int.ofNat m)) (qOfInt 1)) (qOfInt (Int.ofNat (m + 1))) := by
          unfold qEq qAdd qOfInt; simp only [ofNat_one_eq, Nat.mul_one, Int.mul_one, ofNat_add_exp]
        exact qEq_trans f1 (qMul_congr (qEq_trans f2 (qMul_congr f3 (qEq_refl _))) (qEq_refl _))
      exact qLe_of_qEq_right hRHS (qLe_of_qEq_right (qAdd_congr hBpow (qMul_comm _ _)) hcomb)

theorem polyLipConst_nonneg (cs : List RatQ) {B : RatQ} (hB : qLe (qOfInt 0) B) :
    qLe (qOfInt 0) (polyLipConst cs B) := by
  unfold polyLipConst
  have h := finSumQ_le cs.length (fun _ => qOfInt 0)
    (fun k => qMul (qAbs (cs.getD k (qOfInt 0))) (powLipConst B k)) (by
      intro k _
      have hp : qLe (qOfInt 0) (powLipConst B k) := by
        cases k with
        | zero => exact qLe_refl _
        | succ k' =>
          unfold powLipConst
          have h1 : qLe (qOfInt 0) (qOfInt (Int.ofNat (k' + 1))) := by
            unfold qLe qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _
          exact qLe_of_qEq_left (qMul_zero_left _)
            (qMul_le_mul_nonneg (qLe_refl _) (qLe_refl _) h1 (qPow_nonneg hB k'))
      exact qLe_of_qEq_left (qMul_zero_left _)
        (qMul_le_mul_nonneg (qLe_refl _) (qLe_refl _) (qAbs_nonneg _) hp))
  exact qLe_of_qEq_left (finSumQ_zero cs.length (fun _ => qOfInt 0) (fun _ _ => qEq_refl _)) h

theorem evalRatPoly_lipschitz (cs : List RatQ) {B x y : RatQ}
    (_hB : qLe (qOfInt 0) B) (hx : qLe (qAbs x) B) (hy : qLe (qAbs y) B) :
    qLe (qAbs (qSub (evalRatPoly cs x) (evalRatPoly cs y)))
        (qMul (polyLipConst cs B) (qAbs (qSub x y))) := by
  unfold evalRatPoly polyLipConst
  have hsub := qEq_symm (finSumQ_sub cs.length
    (fun k => qMul (cs.getD k (qOfInt 0)) (qPow x k))
    (fun k => qMul (cs.getD k (qOfInt 0)) (qPow y k)))
  have h1 := qLe_of_qEq_left (qEq_symm (qAbs_congr hsub)) (finSumQ_abs_le cs.length _)
  have h2 : qLe
      (finSumQ cs.length (fun k => qAbs (qSub (qMul (cs.getD k (qOfInt 0)) (qPow x k))
                                              (qMul (cs.getD k (qOfInt 0)) (qPow y k)))))
      (finSumQ cs.length (fun k =>
        qMul (qMul (qAbs (cs.getD k (qOfInt 0))) (powLipConst B k)) (qAbs (qSub x y)))) := by
    apply finSumQ_le
    intro k _
    let c := cs.getD k (qOfInt 0)
    have hf := qEq_symm (qMul_sub c (qPow x k) (qPow y k))
    have ha := qAbs_mul c (qSub (qPow x k) (qPow y k))
    have hp := qPow_sub_lipschitz hx hy k
    have hm := qMul_le_mul_nonneg_left (qAbs_nonneg c) hp
    exact qLe_of_qEq_left (qEq_symm (qEq_trans (qAbs_congr hf) ha))
      (qLe_of_qEq_right (qEq_symm (qMul_assoc _ _ _)) hm)
  exact qLe_trans h1 (qLe_of_qEq_right (finSumQ_mul_right cs.length _ _) h2)

private theorem natPow_two_ge (n : Nat) : n ≤ natPow 2 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [natPow]
    have hpos : 1 ≤ natPow 2 k := natPow_pos (by decide) k
    omega

private theorem bisect_step_invariant (cs : List RatQ) (lo hi y : RatQ) (n : Nat) :
    ∀ u v : RatQ,
      qLe lo u → qLe u hi → qLe lo v → qLe v hi →
      qLe (evalRatPoly cs u) y → qLe y (evalRatPoly cs v) →
      ∃ u' v' : RatQ,
        qLe lo u' ∧ qLe u' hi ∧ qLe lo v' ∧ qLe v' hi ∧
        qLe (evalRatPoly cs u') y ∧ qLe y (evalRatPoly cs v') ∧
        qEq (qMul (qOfInt (Int.ofNat (natPow 2 n))) (qAbs (qSub u' v'))) (qAbs (qSub u v)) := by
  induction n with
  | zero =>
    intro u v hlu huh hlv hvh hu hv
    exact ⟨u, v, hlu, huh, hlv, hvh, hu, hv, qMul_one_left _⟩
  | succ k ih =>
    intro u v hlu huh hlv hvh hu hv
    let mid := qHalf (qAdd u v)
    have h2_eq_add : ∀ z : RatQ, qEq (qMul (qOfInt 2) z) (qAdd z z) := by
      intro z
      unfold qEq qMul qAdd qOfInt; simp only [ofNat_one_eq, Nat.one_mul, ofNat_mul_exp]
      rw [show (2 : Int) * z.num = z.num + z.num by omega, Int.add_mul, Int.add_mul]
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hlo_mid : qLe lo mid := by
      apply qLe_of_qMul_le_pos (by unfold qLt qOfInt; decide : qLt (qOfInt 0) (qOfInt 2))
      exact qLe_of_qEq_left (qEq_symm (h2_eq_add lo))
        (qLe_of_qEq_right (qEq_symm (qMul_two_qHalf (qAdd u v))) (qAdd_le_add hlu hlv))
    have hmid_hi : qLe mid hi := by
      apply qLe_of_qMul_le_pos (by unfold qLt qOfInt; decide : qLt (qOfInt 0) (qOfInt 2))
      exact qLe_of_qEq_left (qEq_symm (qMul_two_qHalf (qAdd u v)))
        (qLe_of_qEq_right (qEq_symm (h2_eq_add hi)) (qAdd_le_add huh hvh))
    have hneg_add : ∀ p q : RatQ, qEq (qNeg (qAdd p q)) (qAdd (qNeg p) (qNeg q)) := by
      intro p q
      unfold qEq qNeg qAdd; dsimp only
      rw [show -(p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) =
              -p.num * Int.ofNat q.den + -q.num * Int.ofNat p.den by
        rw [Int.neg_mul, Int.neg_mul]; omega]
    have hhalf_dist_l : qEq (qMul (qOfInt 2) (qAbs (qSub mid v))) (qAbs (qSub u v)) := by
      have hsub : qEq (qMul (qOfInt 2) (qSub mid v)) (qSub u v) := by
        have h1 := qMul_sub (qOfInt 2) mid v
        have h2 := qSub_congr (qMul_two_qHalf (qAdd u v)) (h2_eq_add v)
        have h3 : qEq (qSub (qAdd u v) (qAdd v v)) (qSub u v) := by
          have ha := qEq_trans (qSub_eq_qAdd_qNeg (qAdd u v) (qAdd v v))
            (qAdd_congr (qEq_refl _) (hneg_add v v))
          apply qEq_trans ha
          apply qEq_trans (qAdd_assoc u v (qAdd (qNeg v) (qNeg v)))
          have hc : qEq (qAdd v (qAdd (qNeg v) (qNeg v))) (qNeg v) :=
            qEq_trans (qEq_symm (qAdd_assoc _ _ _))
              (qEq_trans (qAdd_congr (qAdd_neg_cancel v) (qEq_refl _)) (qAdd_zero_left _))
          exact qEq_trans (qAdd_congr (qEq_refl u) hc) (qEq_symm (qSub_eq_qAdd_qNeg u v))
        exact qEq_trans h1 (qEq_trans h2 h3)
      have h2abs : qEq (qAbs (qOfInt 2)) (qOfInt 2) := rfl
      exact qEq_trans (qMul_congr (qEq_symm h2abs) (qEq_refl _))
        (qEq_trans (qEq_symm (qAbs_mul _ _)) (qAbs_congr hsub))
    have hhalf_dist_r : qEq (qMul (qOfInt 2) (qAbs (qSub u mid))) (qAbs (qSub u v)) := by
      have hsub : qEq (qMul (qOfInt 2) (qSub u mid)) (qSub u v) := by
        have h1 := qMul_sub (qOfInt 2) u mid
        have h2 := qSub_congr (h2_eq_add u) (qMul_two_qHalf (qAdd u v))
        have h3 : qEq (qSub (qAdd u u) (qAdd u v)) (qSub u v) := by
          have ha := qEq_trans (qSub_eq_qAdd_qNeg (qAdd u u) (qAdd u v))
            (qAdd_congr (qEq_refl _) (hneg_add u v))
          apply qEq_trans ha
          apply qEq_trans (qAdd_assoc u u (qAdd (qNeg u) (qNeg v)))
          have hc : qEq (qAdd u (qAdd (qNeg u) (qNeg v))) (qNeg v) :=
            qEq_trans (qEq_symm (qAdd_assoc _ _ _))
              (qEq_trans (qAdd_congr (qAdd_neg_cancel u) (qEq_refl _)) (qAdd_zero_left _))
          exact qEq_trans (qAdd_congr (qEq_refl u) hc) (qEq_symm (qSub_eq_qAdd_qNeg u v))
        exact qEq_trans h1 (qEq_trans h2 h3)
      have h2abs : qEq (qAbs (qOfInt 2)) (qOfInt 2) := rfl
      exact qEq_trans (qMul_congr (qEq_symm h2abs) (qEq_refl _))
        (qEq_trans (qEq_symm (qAbs_mul _ _)) (qAbs_congr hsub))
    have hpow_split : qEq (qOfInt (Int.ofNat (natPow 2 (k + 1))))
        (qMul (qOfInt (Int.ofNat (natPow 2 k))) (qOfInt 2)) := by
      show Int.ofNat (2 * natPow 2 k) * Int.ofNat (1 * 1) =
        (Int.ofNat (natPow 2 k) * 2) * Int.ofNat 1
      rw [ofNat_mul_exp]
      simp only [ofNat_one_eq, Nat.mul_one, Int.mul_one]
      exact Int.mul_comm _ _
    cases qLe_total (evalRatPoly cs mid) y with
    | inl hmid_le =>
      rcases ih mid v hlo_mid hmid_hi hlv hvh hmid_le hv with ⟨u', v', a1, a2, a3, a4, a5, a6, adist⟩
      refine ⟨u', v', a1, a2, a3, a4, a5, a6, ?_⟩
      have h1 := qMul_congr hpow_split (qEq_refl (qAbs (qSub u' v')))
      have hstep : qEq (qMul (qOfInt 2) (qMul (qOfInt (Int.ofNat (natPow 2 k))) (qAbs (qSub u' v'))))
          (qMul (qOfInt 2) (qAbs (qSub mid v))) :=
        qMul_congr (qEq_refl _) adist
      have hcomm : qEq (qMul (qOfInt (Int.ofNat (natPow 2 (k + 1)))) (qAbs (qSub u' v')))
          (qMul (qOfInt 2) (qMul (qOfInt (Int.ofNat (natPow 2 k))) (qAbs (qSub u' v')))) :=
        qEq_trans h1 (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
      exact qEq_trans hcomm (qEq_trans hstep hhalf_dist_l)
    | inr hy_le_mid =>
      rcases ih u mid hlu huh hlo_mid hmid_hi hu hy_le_mid with ⟨u', v', a1, a2, a3, a4, a5, a6, adist⟩
      refine ⟨u', v', a1, a2, a3, a4, a5, a6, ?_⟩
      have h1 := qMul_congr hpow_split (qEq_refl (qAbs (qSub u' v')))
      have hstep : qEq (qMul (qOfInt 2) (qMul (qOfInt (Int.ofNat (natPow 2 k))) (qAbs (qSub u' v'))))
          (qMul (qOfInt 2) (qAbs (qSub u mid))) :=
        qMul_congr (qEq_refl _) adist
      have hcomm : qEq (qMul (qOfInt (Int.ofNat (natPow 2 (k + 1)))) (qAbs (qSub u' v')))
          (qMul (qOfInt 2) (qMul (qOfInt (Int.ofNat (natPow 2 k))) (qAbs (qSub u' v')))) :=
        qEq_trans h1 (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
      exact qEq_trans hcomm (qEq_trans hstep hhalf_dist_r)

/-- Constructive rational bisection (IVT) for rational polynomials on `[lo, hi] ⊆ [0, 1]`. -/
theorem bisect_poly_on_01 (cs : List RatQ) {lo hi u v y δ : RatQ}
    (hlo0 : qLe (qOfInt 0) lo) (hhi1 : qLe hi (qOfInt 1))
    (hlu : qLe lo u) (huh : qLe u hi) (hlv : qLe lo v) (hvh : qLe v hi)
    (hu : qLe (evalRatPoly cs u) y) (hv : qLe y (evalRatPoly cs v))
    (hδ : qLt (qOfInt 0) δ) :
    ∃ xStar : RatQ,
      qLe lo xStar ∧ qLe xStar hi ∧
      qLe (qAbs (qSub (evalRatPoly cs xStar) y)) δ := by
  let L := polyLipConst cs (qOfInt 1)
  have hL0 : qLe (qOfInt 0) L := polyLipConst_nonneg cs (by unfold qLe qOfInt; decide)
  have hδne : δ.num ≠ 0 := by have := qPos_num_pos hδ; omega
  let ratio := qDiv L δ hδne
  let n : Nat := ratio.num.natAbs + 1
  rcases bisect_step_invariant cs lo hi y n u v hlu huh hlv hvh hu hv with
    ⟨u', v', hu'l, hu'h, hv'l, hv'h, hfu', hfv', hdist⟩
  have habs1 : ∀ z : RatQ, qLe lo z → qLe z hi → qLe (qAbs z) (qOfInt 1) := by
    intro z hzl hzh
    have hz0 : qLe (qOfInt 0) z := qLe_trans hlo0 hzl
    exact qLe_of_qEq_left (qEq_symm (qAbs_of_nonneg hz0)) (qLe_trans hzh hhi1)
  have hLip := evalRatPoly_lipschitz cs (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 1))
    (habs1 u' hu'l hu'h) (habs1 v' hv'l hv'h)
  have huv1 : qLe (qAbs (qSub u v)) (qOfInt 1) := by
    apply qAbs_le_of_bounds
    · have := qAdd_le_add (qLe_trans hlo0 hlu) (qNeg_le_qNeg (qLe_trans hvh hhi1))
      have e1 : qEq (qAdd (qOfInt 0) (qNeg (qOfInt 1))) (qNeg (qOfInt 1)) := qAdd_zero_left _
      have e2 : qEq (qAdd u (qNeg v)) (qSub u v) := qEq_symm (qSub_eq_qAdd_qNeg u v)
      exact qLe_of_qEq_left e1 (qLe_of_qEq_right e2 this)
    · have := qAdd_le_add (qLe_trans huh hhi1) (qNeg_le_qNeg (qLe_trans hlo0 hlv))
      have e1 : qEq (qAdd (qOfInt 1) (qNeg (qOfInt 0))) (qOfInt 1) :=
        qEq_trans (qAdd_congr (qEq_refl _) qNeg_zero) (qAdd_zero_right _)
      have e2 : qEq (qAdd u (qNeg v)) (qSub u v) := qEq_symm (qSub_eq_qAdd_qNeg u v)
      exact qLe_of_qEq_left e2 (qLe_of_qEq_right e1 this)
  have hL_le_2nδ : qLe L (qMul (qOfInt (Int.ofNat (natPow 2 n))) δ) := by
    have hr0 : qLe (qOfInt 0) ratio := by
      have hmul : qLe (qMul δ (qOfInt 0)) (qMul δ ratio) :=
        qLe_of_qEq_left (qEq_symm (qMul_zero_right δ))
          (qLe_of_qEq_right (qEq_symm (qMul_div_cancel_left L δ hδne)) hL0)
      exact qLe_of_qMul_le_pos hδ hmul
    have hr_le_n : qLe ratio (qOfInt (Int.ofNat n)) := by
      unfold qLe qOfInt
      simp only [ofNat_one_eq, Int.mul_one]
      have hnum : ratio.num = Int.ofNat ratio.num.natAbs := (int_ofNat_natAbs_eq_of_nonneg (qNonneg_num_nonneg hr0)).symm
      rw [hnum]
      have h1 : ratio.num.natAbs ≤ n := Nat.le_succ _
      have h2 : 1 ≤ ratio.den := ratio.den_pos
      have h3 : ratio.num.natAbs ≤ n * ratio.den := Nat.le_trans h1 (Nat.le_mul_of_pos_right n ratio.den_pos)
      rw [← ofNat_mul_exp]; exact Int.ofNat_le.mpr h3
    have hn_le_pow : qLe (qOfInt (Int.ofNat n)) (qOfInt (Int.ofNat (natPow 2 n))) := by
      unfold qLe qOfInt; simp only [ofNat_one_eq, Int.mul_one]
      exact Int.ofNat_le.mpr (natPow_two_ge n)
    have hmul := qMul_le_mul_nonneg_right (qLe_of_qLt hδ) (qLe_trans hr_le_n hn_le_pow)
    exact qLe_of_qEq_left (qMul_div_cancel_right L δ hδne) hmul
  have h2n_pos : qLt (qOfInt 0) (qOfInt (Int.ofNat (natPow 2 n))) := by
    unfold qLt qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
    exact ofNat_pos (natPow_pos (by decide) n)
  have h2n_err : qLe (qMul (qOfInt (Int.ofNat (natPow 2 n))) (qAbs (qSub (evalRatPoly cs u') (evalRatPoly cs v'))))
      (qMul (qOfInt (Int.ofNat (natPow 2 n))) δ) := by
    have h1 := qMul_le_mul_nonneg_left (qLe_of_qLt h2n_pos) hLip
    have hswap : qEq (qMul (qOfInt (Int.ofNat (natPow 2 n))) (qMul L (qAbs (qSub u' v'))))
        (qMul L (qMul (qOfInt (Int.ofNat (natPow 2 n))) (qAbs (qSub u' v')))) :=
      qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
    have h2 := qLe_of_qEq_right hswap h1
    have h3 := qLe_of_qEq_right (qMul_congr (qEq_refl L) hdist) h2
    have h4 := qLe_trans h3 (qLe_of_qEq_right (qMul_one_right L) (qMul_le_mul_nonneg_left hL0 huv1))
    exact qLe_trans h4 hL_le_2nδ
  have hfdiff : qLe (qAbs (qSub (evalRatPoly cs u') (evalRatPoly cs v'))) δ :=
    qLe_of_qMul_le_pos h2n_pos h2n_err
  have hfu'_close : qLe (qAbs (qSub (evalRatPoly cs u') y)) δ := by
    have hnonpos : qLe (qSub (evalRatPoly cs u') y) (qOfInt 0) := by
      have := qAdd_le_add_right (c := qNeg y) hfu'
      exact qLe_of_qEq_left (qEq_symm (qSub_eq_qAdd_qNeg _ _)) (qLe_of_qEq_right (qAdd_neg_cancel y) this)
    have hge_diff : qLe (qSub (evalRatPoly cs u') (evalRatPoly cs v')) (qSub (evalRatPoly cs u') y) := by
      have := qAdd_le_add_left (c := evalRatPoly cs u') (qNeg_le_qNeg hfv')
      exact qLe_of_qEq_left (qEq_symm (qSub_eq_qAdd_qNeg _ _)) (qLe_of_qEq_right (qEq_symm (qSub_eq_qAdd_qNeg _ _)) this)
    have habs_le : qLe (qAbs (qSub (evalRatPoly cs u') y)) (qAbs (qSub (evalRatPoly cs u') (evalRatPoly cs v'))) := by
      apply qAbs_le_of_bounds
      · have hlow := (qLe_of_qAbs_le (qLe_refl (qAbs (qSub (evalRatPoly cs u') (evalRatPoly cs v'))))).1
        exact qLe_trans hlow hge_diff
      · exact qLe_trans hnonpos (qAbs_nonneg _)
    exact qLe_trans habs_le hfdiff
  exact ⟨u', hu'l, hu'h, hfu'_close⟩

/-! ## Declarative Certificate Structures & Executable Checker -/

/-- Exact integer Lagrange annihilation witness for step cost `k ∈ {2, 3, 4, 5}`
    (odd degree `d = 2k - 1`), lifting ratio bound `rBounds[budget - k]` to `rBounds[budget]`. -/
structure LagrangeTransition where
  budget : Nat
  stepCost : Nat
  xScale : Nat
  nodeNums : List Int
  weights : List Int
  deriving Repr, BEq, DecidableEq

/-- Declarative optimality certificate binding to a `PolyApproxSpec` under the frozen
    `oddOnly = true`, `maxDegree = 9`, `target = 1`, sequential-composition contract. -/
structure PolyOptLowerBoundCert where
  raceId : String
  caseId : String
  specVersion : Nat
  domainScale : Nat
  domainLo : Int
  domainHi : Int
  targetScale : Nat
  targetCoeffs : List Int
  epsNum : Nat
  epsDen : Nat
  oddOnly : Bool
  maxDegree : Nat
  cheaperBudget : Nat
  rScale : Nat
  rBounds : List Nat
  transitions : List LagrangeTransition
  deriving Repr, BEq, DecidableEq

def finSumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => finSumNat k f + f k

private theorem qOfInt_finSumInt (n : Nat) (f : Nat → Int) :
    qEq (finSumQ n (fun i => qOfInt (f i))) (qOfInt (finSumInt n f)) := by
  have h := qScaled_finSumInt n f 1 Nat.zero_lt_one
  exact h

private theorem qOfInt_finSumNat (n : Nat) (f : Nat → Nat) :
    qEq (finSumQ n (fun i => qOfInt (Int.ofNat (f i)))) (qOfInt (Int.ofNat (finSumNat n f))) := by
  induction n with
  | zero => exact qEq_refl _
  | succ k ih =>
    simp only [finSumQ, finSumNat]
    apply qEq_trans (qAdd_congr ih (qEq_refl _))
    unfold qEq qAdd qOfInt; simp only [ofNat_one_eq, Nat.mul_one, Int.mul_one, ofNat_add_exp]

def checkNodesSortedInRange (rScale prevR xScale : Nat) (nodeNums : List Int) : Bool :=
  match nodeNums with
  | [] => false
  | n0 :: _ =>
    let k := nodeNums.length - 1
    decide (Int.ofNat prevR * Int.ofNat xScale ≤ n0 * Int.ofNat rScale) &&
    (List.range k).all (fun i => decide (nodeNums.getD i 0 < nodeNums.getD (i + 1) 0)) &&
    decide (nodeNums.getD k 0 ≤ Int.ofNat xScale)

def checkLagrangeAnnihilation (k : Nat) (nodeNums weights : List Int) : Bool :=
  (List.range k).all (fun j =>
    finSumInt (k + 1) (fun i => weights.getD i 0 * intPow (nodeNums.getD i 0) (2 * j + 1)) == 0)

def checkTransition (rScale : Nat) (rBounds : List Nat) (t : LagrangeTransition) : Bool :=
  let k := t.stepCost
  let b := t.budget
  decide (2 ≤ k) &&
  decide (k ≤ 5) &&
  decide (k ≤ b) &&
  decide (b < rBounds.length) &&
  decide (0 < t.xScale) &&
  (t.nodeNums.length == k + 1) &&
  (t.weights.length == k + 1) &&
  checkNodesSortedInRange rScale (rBounds.getD (b - k) 0) t.xScale t.nodeNums &&
  checkLagrangeAnnihilation k t.nodeNums t.weights &&
  let sumAbsW := finSumNat (k + 1) (fun i => (t.weights.getD i 0).natAbs)
  let sumW := finSumInt (k + 1) (fun i => t.weights.getD i 0)
  let absSumW := sumW.natAbs
  decide (0 < sumAbsW) &&
  decide (Int.ofNat rScale * (Int.ofNat sumAbsW - Int.ofNat absSumW) ≤
          Int.ofNat (rBounds.getD b 0) * (Int.ofNat sumAbsW + Int.ofNat absSumW))

def checkRBoundsWellFormed (cert : PolyOptLowerBoundCert) : Bool :=
  decide (0 < cert.rScale) &&
  (cert.rBounds.length == cert.cheaperBudget + 1) &&
  decide (cert.domainLo * Int.ofNat cert.rScale ≤ Int.ofNat (cert.rBounds.getD 0 0) * cert.domainHi) &&
  (List.range (cert.cheaperBudget + 1)).all (fun b =>
    decide (0 < cert.rBounds.getD b 0) && decide (cert.rBounds.getD b 0 ≤ cert.rScale)) &&
  (List.range cert.cheaperBudget).all (fun b =>
    decide (cert.rBounds.getD b 0 ≤ cert.rBounds.getD (b + 1) 0))

def checkAllTransitions (cert : PolyOptLowerBoundCert) : Bool :=
  (List.range (cert.cheaperBudget + 1)).all (fun b =>
    if b < 2 then true
    else
      ([2, 3, 4, 5] : List Nat).all (fun k =>
        if k > b then true
        else
          cert.transitions.any (fun t =>
            (t.budget == b) && (t.stepCost == k) && checkTransition cert.rScale cert.rBounds t)))

def checkPolyOptLowerBound (spec : PolyApproxSpec) (cert : PolyOptLowerBoundCert) : Bool :=
  (cert.oddOnly == true) &&
  (spec.oddOnly == true) &&
  (cert.maxDegree == 9) &&
  (spec.maxDegree == 9) &&
  (cert.domainScale == spec.domainScale) &&
  (cert.domainLo == spec.domainLo) &&
  (cert.domainHi == spec.domainHi) &&
  (cert.targetScale == spec.targetScale) &&
  (cert.targetCoeffs == spec.targetCoeffs) &&
  (cert.targetScale == 1) &&
  (cert.targetCoeffs == [1]) &&
  (cert.epsNum == spec.epsNum) &&
  (cert.epsDen == spec.epsDen) &&
  decide (0 < cert.domainScale) &&
  decide (0 < cert.domainLo) &&
  decide (cert.domainLo ≤ cert.domainHi) &&
  decide (0 < cert.epsDen) &&
  decide (cert.epsNum < cert.epsDen) &&
  checkRBoundsWellFormed cert &&
  checkAllTransitions cert &&
  decide (cert.rBounds.getD cert.cheaperBudget 0 * (cert.epsDen + cert.epsNum) <
          cert.rScale * (cert.epsDen - cert.epsNum))

def checkPolyOptLowerBoundFor (expectedRaceId expectedCaseId : String) (expectedSpecVersion : Nat)
    (spec : PolyApproxSpec) (cert : PolyOptLowerBoundCert) : Bool :=
  (cert.raceId == expectedRaceId) &&
  (cert.caseId == expectedCaseId) &&
  (cert.specVersion == expectedSpecVersion) &&
  checkPolyOptLowerBound spec cert

/-! ## Lagrange Annihilation Soundness -/

private theorem lagrange_annihilates_odd
    (cs : List RatQ) (hodd : isOddRatPoly cs)
    (k xScale : Nat) (hxS : 0 < xScale)
    (nodeNums weights : List Int)
    (hlen : cs.length ≤ 2 * k)
    (hann : checkLagrangeAnnihilation k nodeNums weights = true) :
    qEq (finSumQ (k + 1) (fun i =>
      qMul (qOfInt (weights.getD i 0))
           (evalRatPoly cs (qScaled (nodeNums.getD i 0) xScale hxS))))
      (qOfInt 0) := by
  unfold evalRatPoly
  have h1 : qEq
      (finSumQ (k + 1) (fun i =>
        qMul (qOfInt (weights.getD i 0))
             (finSumQ cs.length (fun m =>
               qMul (cs.getD m (qOfInt 0)) (qPow (qScaled (nodeNums.getD i 0) xScale hxS) m)))))
      (finSumQ (k + 1) (fun i =>
        finSumQ cs.length (fun m =>
          qMul (cs.getD m (qOfInt 0))
               (qMul (qOfInt (weights.getD i 0)) (qPow (qScaled (nodeNums.getD i 0) xScale hxS) m))))) := by
    apply finSumQ_congr; intro i _
    apply qEq_trans (qEq_symm (finSumQ_mul_left cs.length _ _))
    apply finSumQ_congr; intro m _
    exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
  apply qEq_trans h1
  apply qEq_trans (finSumQ_swap (k + 1) cs.length _)
  apply finSumQ_zero
  intro m hm
  apply qEq_trans (finSumQ_mul_left (k + 1) (cs.getD m (qOfInt 0)) _)
  by_cases he : m % 2 = 0
  · exact qEq_trans (qMul_congr (hodd m hm he) (qEq_refl _)) (qMul_zero_left _)
  · let j := m / 2
    have hm_eq : m = 2 * j + 1 := by omega
    have hj_lt : j < k := by omega
    have hsum_zero := list_all_getD_true
      (fun j' => finSumInt (k + 1) (fun i => weights.getD i 0 * intPow (nodeNums.getD i 0) (2 * j' + 1)) == 0)
      k j hj_lt hann
    have hInt0 : finSumInt (k + 1) (fun i => weights.getD i 0 * intPow (nodeNums.getD i 0) m) = 0 := by
      rw [hm_eq]; exact eq_of_beq hsum_zero
    have hinner : qEq
        (finSumQ (k + 1) (fun i => qMul (qOfInt (weights.getD i 0)) (qPow (qScaled (nodeNums.getD i 0) xScale hxS) m)))
        (qScaled (finSumInt (k + 1) (fun i => weights.getD i 0 * intPow (nodeNums.getD i 0) m))
                 (natPow xScale m) (natPow_pos hxS m)) := by
      apply qEq_trans _ (qScaled_finSumInt (k + 1) _ (natPow xScale m) (natPow_pos hxS m))
      apply finSumQ_congr; intro i _
      apply qEq_trans (qMul_congr (qEq_refl _) (qPow_qScaled (nodeNums.getD i 0) xScale hxS m))
      unfold qEq qMul qOfInt qScaled; simp only [Nat.one_mul]
    have h0 : qEq (finSumQ (k + 1) (fun i => qMul (qOfInt (weights.getD i 0)) (qPow (qScaled (nodeNums.getD i 0) xScale hxS) m)))
        (qOfInt 0) := by
      apply qEq_trans hinner
      rw [hInt0]; unfold qEq qScaled qOfInt; simp only [Int.zero_mul]
    exact qEq_trans (qMul_congr (qEq_refl _) h0) (qMul_zero_right _)

private theorem fin_min_max_exists (n : Nat) (hn : 0 < n) (f : Nat → RatQ) :
    ∃ (imin imax : Nat), imin < n ∧ imax < n ∧
      ∀ i, i < n → qLe (f imin) (f i) ∧ qLe (f i) (f imax) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, 0, Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst this; exact ⟨qLe_refl _, qLe_refl _⟩
    | succ k' =>
      rcases ih (Nat.zero_lt_succ k') with ⟨imin, imax, hmin, hmax, hbd⟩
      have hmin_ex : ∃ m', m' < k' + 2 ∧ ∀ i, i < k' + 2 → qLe (f m') (f i) := by
        cases qLe_total (f (k' + 1)) (f imin) with
        | inl hl =>
          refine ⟨k' + 1, Nat.lt_succ_self _, ?_⟩
          intro i hi
          by_cases hie : i = k' + 1
          · subst hie; exact qLe_refl _
          · exact qLe_trans hl (hbd i (by omega)).1
        | inr hr =>
          refine ⟨imin, Nat.lt_succ_of_lt hmin, ?_⟩
          intro i hi
          by_cases hie : i = k' + 1
          · subst hie; exact hr
          · exact (hbd i (by omega)).1
      have hmax_ex : ∃ M', M' < k' + 2 ∧ ∀ i, i < k' + 2 → qLe (f i) (f M') := by
        cases qLe_total (f imax) (f (k' + 1)) with
        | inl hl =>
          refine ⟨k' + 1, Nat.lt_succ_self _, ?_⟩
          intro i hi
          by_cases hie : i = k' + 1
          · subst hie; exact qLe_refl _
          · exact qLe_trans (hbd i (by omega)).2 hl
        | inr hr =>
          refine ⟨imax, Nat.lt_succ_of_lt hmax, ?_⟩
          intro i hi
          by_cases hie : i = k' + 1
          · subst hie; exact hr
          · exact (hbd i (by omega)).2
      rcases hmin_ex with ⟨m', hm', hmb⟩
      rcases hmax_ex with ⟨M', hM', hMb⟩
      exact ⟨m', M', hm', hM', fun i hi => ⟨hmb i hi, hMb i hi⟩⟩

private theorem lagrange_ratio_bound
    (cs : List RatQ) (hodd : isOddRatPoly cs)
    (rScale : Nat) (rBounds : List Nat) (t : LagrangeTransition)
    (hrS : 0 < rScale)
    (hlen : cs.length ≤ 2 * t.stepCost)
    (ht : checkTransition rScale rBounds t = true)
    (hPos : ∀ i, i < t.stepCost + 1 →
      ∀ (hxS : 0 < t.xScale),
      qLt (qOfInt 0) (evalRatPoly cs (qScaled (t.nodeNums.getD i 0) t.xScale hxS))) :
    ∃ (hxS : 0 < t.xScale) (imin imax : Nat),
      imin < t.stepCost + 1 ∧ imax < t.stepCost + 1 ∧
      let mVal := evalRatPoly cs (qScaled (t.nodeNums.getD imin 0) t.xScale hxS)
      let MVal := evalRatPoly cs (qScaled (t.nodeNums.getD imax 0) t.xScale hxS)
      qLt (qOfInt 0) mVal ∧ qLe mVal MVal ∧
      qLe mVal (qMul (qScaled (Int.ofNat (rBounds.getD t.budget 0)) rScale hrS) MVal) := by
  simp only [checkTransition, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hxS⟩, _⟩, _⟩, _⟩, hann⟩, hsumPos, hratIneq⟩
  let k := t.stepCost
  let f : Nat → RatQ := fun i => evalRatPoly cs (qScaled (t.nodeNums.getD i 0) t.xScale hxS)
  rcases fin_min_max_exists (k + 1) (Nat.zero_lt_succ k) f with ⟨imin, imax, hmin, hmax, hbd⟩
  have hmPos : qLt (qOfInt 0) (f imin) := hPos imin hmin hxS
  have hmLeM : qLe (f imin) (f imax) := (hbd imax hmax).1
  let mVal := f imin
  let MVal := f imax
  refine ⟨hxS, imin, imax, hmin, hmax, hmPos, hmLeM, ?_⟩
  let A := qHalf (qAdd mVal MVal)
  let B := qHalf (qSub MVal mVal)
  have hApos : qLt (qOfInt 0) A := by
    apply qHalf_pos
    have hMpos := qLt_of_qLt_of_qLe hmPos hmLeM
    exact qLt_of_qEq_left (qAdd_zero_left (qOfInt 0))
      (qLt_of_qLt_of_qLe (qAdd_lt_add_left hMpos)
        (qAdd_le_add_right (qLe_of_qLt hmPos)))
  have hBnn : qLe (qOfInt 0) B := by
    apply qLe_of_qMul_le_pos (by unfold qLt qOfInt; decide : qLt (qOfInt 0) (qOfInt 2))
    have h2B := qMul_two_qHalf (qSub MVal mVal)
    have hsub_nn : qLe (qOfInt 0) (qSub MVal mVal) := by
      have := qAdd_le_add_right (c := qNeg mVal) hmLeM
      exact qLe_of_qEq_left (qAdd_neg_cancel mVal) (qLe_of_qEq_right (qEq_symm (qSub_eq_qAdd_qNeg _ _)) this)
    exact qLe_of_qEq_left (qEq_symm (qMul_zero_right _)) (qLe_of_qEq_right (qEq_symm h2B) hsub_nn)
  have hAnn0 := lagrange_annihilates_odd cs hodd k t.xScale hxS t.nodeNums t.weights hlen hann
  let sumW := qOfInt (finSumInt (k + 1) (fun i => t.weights.getD i 0))
  let sumAbsW := qOfInt (Int.ofNat (finSumNat (k + 1) (fun i => (t.weights.getD i 0).natAbs)))
  have hSplit : qEq (qMul A sumW)
      (qNeg (finSumQ (k + 1) (fun i => qMul (qOfInt (t.weights.getD i 0)) (qSub (f i) A)))) := by
    have h0 : qEq (finSumQ (k + 1) (fun i => qMul (qOfInt (t.weights.getD i 0)) (f i))) (qOfInt 0) := hAnn0
    have hsum_eq : qEq (finSumQ (k + 1) (fun i => qMul (qOfInt (t.weights.getD i 0)) (qSub (f i) A)))
        (qSub (finSumQ (k + 1) (fun i => qMul (qOfInt (t.weights.getD i 0)) (f i)))
              (finSumQ (k + 1) (fun i => qMul (qOfInt (t.weights.getD i 0)) A))) := by
      apply qEq_trans (finSumQ_congr (fun i _ => qMul_sub _ _ _))
      exact finSumQ_sub (k + 1) _ _
    have hpullA : qEq (finSumQ (k + 1) (fun i => qMul (qOfInt (t.weights.getD i 0)) A)) (qMul A sumW) := by
      apply qEq_trans (finSumQ_mul_right (k + 1) _ A)
      apply qEq_trans (qMul_comm _ A)
      exact qMul_congr (qEq_refl A) (qOfInt_finSumInt (k + 1) _)
    have hneg_sub : qEq (qSub (qOfInt 0) (qMul A sumW)) (qNeg (qMul A sumW)) := by
      unfold qEq qSub qNeg qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.zero_sub, Int.mul_one, Nat.one_mul]
    have hchain := qEq_trans hsum_eq (qEq_trans (qSub_congr h0 hpullA) hneg_sub)
    exact qEq_trans (qEq_symm (qNeg_neg (qMul A sumW))) (qNeg_congr (qEq_symm hchain))
  have hdev : ∀ i, i < k + 1 → qLe (qAbs (qSub (f i) A)) B := by
    intro i hi
    rcases hbd i hi with ⟨hlo_i, hhi_i⟩
    have hAmB : qEq (qSub A B) mVal := by
      have h2pos : qLt (qOfInt 0) (qOfInt 2) := by unfold qLt qOfInt; decide
      have h2eq : qEq (qMul (qOfInt 2) (qSub A B)) (qMul (qOfInt 2) mVal) := by
        have h1 := qMul_sub (qOfInt 2) A B
        have h2 := qSub_congr (qMul_two_qHalf (qAdd mVal MVal)) (qMul_two_qHalf (qSub MVal mVal))
        have h3 : qEq (qSub (qAdd mVal MVal) (qSub MVal mVal)) (qAdd mVal mVal) := by
          have ha := qSub_eq_qAdd_qNeg (qAdd mVal MVal) (qSub MVal mVal)
          have hnegSub : qEq (qNeg (qSub MVal mVal)) (qSub mVal MVal) := by
            unfold qEq qNeg qSub; dsimp only
            rw [show -(MVal.num * Int.ofNat mVal.den - mVal.num * Int.ofNat MVal.den) =
                    mVal.num * Int.ofNat MVal.den - MVal.num * Int.ofNat mVal.den by omega, Nat.mul_comm mVal.den MVal.den]
          apply qEq_trans ha
          apply qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans hnegSub (qSub_eq_qAdd_qNeg mVal MVal)))
          apply qEq_trans (qAdd_assoc mVal MVal (qAdd mVal (qNeg MVal)))
          have hc : qEq (qAdd MVal (qAdd mVal (qNeg MVal))) mVal :=
            qEq_trans (qAdd_congr (qEq_refl _) (qAdd_comm mVal (qNeg MVal)))
              (qEq_trans (qEq_symm (qAdd_assoc MVal (qNeg MVal) mVal))
                (qEq_trans (qAdd_congr (qAdd_neg_cancel MVal) (qEq_refl mVal)) (qAdd_zero_left mVal)))
          exact qAdd_congr (qEq_refl mVal) hc
        have h4 : qEq (qAdd mVal mVal) (qMul (qOfInt 2) mVal) := by
          unfold qEq qAdd qMul qOfInt; simp only [ofNat_one_eq, Nat.one_mul, ofNat_mul_exp]
          rw [show (2 : Int) * mVal.num = mVal.num + mVal.num by omega, Int.add_mul, Int.add_mul]
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
        exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))
      exact qEq_of_qLe_antisymm
        (qLe_of_qMul_le_pos h2pos (qLe_of_qEq_left (qEq_symm h2eq) (qLe_refl _)))
        (qLe_of_qMul_le_pos h2pos (qLe_of_qEq_right (qEq_symm h2eq) (qLe_refl _)))
    have hApB : qEq (qAdd A B) MVal := by
      have h2pos : qLt (qOfInt 0) (qOfInt 2) := by unfold qLt qOfInt; decide
      have h2eq : qEq (qMul (qOfInt 2) (qAdd A B)) (qMul (qOfInt 2) MVal) := by
        have h1 := qMul_add (qOfInt 2) A B
        have h2 := qAdd_congr (qMul_two_qHalf (qAdd mVal MVal)) (qMul_two_qHalf (qSub MVal mVal))
        have h3 : qEq (qAdd (qAdd mVal MVal) (qSub MVal mVal)) (qAdd MVal MVal) := by
          apply qEq_trans (qAdd_assoc mVal MVal (qSub MVal mVal))
          apply qEq_trans (qAdd_comm mVal _)
          apply qEq_trans (qAdd_assoc MVal (qSub MVal mVal) mVal)
          exact qAdd_congr (qEq_refl MVal) (qEq_trans (qAdd_comm _ _) (qAdd_sub_cancel MVal mVal))
        have h4 : qEq (qAdd MVal MVal) (qMul (qOfInt 2) MVal) := by
          unfold qEq qAdd qMul qOfInt; simp only [ofNat_one_eq, Nat.one_mul, ofNat_mul_exp]
          rw [show (2 : Int) * MVal.num = MVal.num + MVal.num by omega, Int.add_mul, Int.add_mul]
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
        exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))
      exact qEq_of_qLe_antisymm
        (qLe_of_qMul_le_pos h2pos (qLe_of_qEq_left (qEq_symm h2eq) (qLe_refl _)))
        (qLe_of_qMul_le_pos h2pos (qLe_of_qEq_right (qEq_symm h2eq) (qLe_refl _)))
    apply qAbs_le_of_bounds
    · have := qAdd_le_add_right (c := qNeg A) (qLe_of_qEq_left (qEq_symm hAmB) hlo_i)
      have eL : qEq (qAdd (qSub A B) (qNeg A)) (qNeg B) := by
        apply qEq_trans (qAdd_congr (qSub_eq_qAdd_qNeg A B) (qEq_refl _))
        apply qEq_trans (qAdd_comm _ _)
        apply qEq_trans (qEq_symm (qAdd_assoc _ _ _))
        exact qEq_trans (qAdd_congr (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel A)) (qEq_refl _)) (qAdd_zero_left _)
      exact qLe_of_qEq_left eL (qLe_of_qEq_right (qEq_symm (qSub_eq_qAdd_qNeg _ _)) this)
    · have := qAdd_le_add_right (c := qNeg A) (qLe_of_qEq_right (qEq_symm hApB) hhi_i)
      have eR : qEq (qAdd (qAdd A B) (qNeg A)) B := by
        apply qEq_trans (qAdd_comm _ _)
        apply qEq_trans (qEq_symm (qAdd_assoc _ _ _))
        exact qEq_trans (qAdd_congr (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel A)) (qEq_refl _)) (qAdd_zero_left _)
      exact qLe_of_qEq_left (qEq_symm (qSub_eq_qAdd_qNeg _ _)) (qLe_of_qEq_right eR this)
  have hAbsIneq : qLe (qMul A (qAbs sumW)) (qMul B sumAbsW) := by
    have hL : qEq (qAbs (qMul A sumW)) (qMul A (qAbs sumW)) :=
      qEq_trans (qAbs_mul A sumW) (qMul_congr (qAbs_of_nonneg (qLe_of_qLt hApos)) (qEq_refl _))
    have h1 := qLe_of_qEq_left (qEq_symm (qEq_trans (qAbs_congr hSplit) (qAbs_neg _))) (finSumQ_abs_le (k + 1) _)
    have h2 : qLe
        (finSumQ (k + 1) (fun i => qAbs (qMul (qOfInt (t.weights.getD i 0)) (qSub (f i) A))))
        (finSumQ (k + 1) (fun i => qMul (qOfInt (Int.ofNat (t.weights.getD i 0).natAbs)) B)) := by
      apply finSumQ_le; intro i hi
      have hm := qAbs_mul (qOfInt (t.weights.getD i 0)) (qSub (f i) A)
      have hw : qEq (qAbs (qOfInt (t.weights.getD i 0))) (qOfInt (Int.ofNat (t.weights.getD i 0).natAbs)) := rfl
      exact qLe_of_qEq_left (qEq_symm (qEq_trans hm (qMul_congr hw (qEq_refl _))))
        (qMul_le_mul_nonneg_left (by unfold qLe qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _) (hdev i hi))
    have h3 : qEq (finSumQ (k + 1) (fun i => qMul (qOfInt (Int.ofNat (t.weights.getD i 0).natAbs)) B))
        (qMul B sumAbsW) := by
      apply qEq_trans (finSumQ_mul_right (k + 1) _ B)
      apply qEq_trans (qMul_comm _ B)
      exact qMul_congr (qEq_refl B) (qOfInt_finSumNat (k + 1) _)
    exact qLe_of_qEq_left hL (qLe_trans h1 (qLe_of_qEq_right h3 h2))
  -- Double both sides: (m + M) * |sumW| ≤ (M - m) * sumAbsW
  have h2Ineq : qLe (qMul (qAdd mVal MVal) (qAbs sumW)) (qMul (qSub MVal mVal) sumAbsW) := by
    have hm := qMul_le_mul_nonneg_left (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 2)) hAbsIneq
    have eL : qEq (qMul (qOfInt 2) (qMul A (qAbs sumW))) (qMul (qAdd mVal MVal) (qAbs sumW)) :=
      qEq_trans (qEq_symm (qMul_assoc _ _ _)) (qMul_congr (qMul_two_qHalf (qAdd mVal MVal)) (qEq_refl _))
    have eR : qEq (qMul (qOfInt 2) (qMul B sumAbsW)) (qMul (qSub MVal mVal) sumAbsW) :=
      qEq_trans (qEq_symm (qMul_assoc _ _ _)) (qMul_congr (qMul_two_qHalf (qSub MVal mVal)) (qEq_refl _))
    exact qLe_of_qEq_left eL (qLe_of_qEq_right eR hm)
  -- Rearrange: m * (sumAbsW + |sumW|) ≤ M * (sumAbsW - |sumW|)
  have hRearrange : qLe (qMul mVal (qAdd sumAbsW (qAbs sumW))) (qMul MVal (qSub sumAbsW (qAbs sumW))) := by
    have eL : qEq (qMul (qAdd mVal MVal) (qAbs sumW)) (qAdd (qMul mVal (qAbs sumW)) (qMul MVal (qAbs sumW))) :=
      qAdd_mul _ _ _
    have eR : qEq (qMul (qSub MVal mVal) sumAbsW) (qSub (qMul MVal sumAbsW) (qMul mVal sumAbsW)) :=
      qSub_mul _ _ _
    have h1 := qLe_of_qEq_left eL (qLe_of_qEq_right eR h2Ineq)
    have h2 := qAdd_le_add_right (c := qSub (qMul mVal sumAbsW) (qMul MVal (qAbs sumW))) h1
    have sL : qEq (qAdd (qAdd (qMul mVal (qAbs sumW)) (qMul MVal (qAbs sumW)))
                        (qSub (qMul mVal sumAbsW) (qMul MVal (qAbs sumW))))
                  (qMul mVal (qAdd sumAbsW (qAbs sumW))) := by
      let a := qMul mVal (qAbs sumW)
      let b := qMul MVal (qAbs sumW)
      let c := qMul mVal sumAbsW
      have h1 : qEq (qAdd (qAdd a b) (qSub c b)) (qAdd a c) := by
        apply qEq_trans (qAdd_congr (qEq_refl _) (qSub_eq_qAdd_qNeg c b))
        apply qEq_trans (qAdd_assoc a b (qAdd c (qNeg b)))
        apply qAdd_congr (qEq_refl a)
        apply qEq_trans (qAdd_congr (qEq_refl b) (qAdd_comm c (qNeg b)))
        apply qEq_trans (qEq_symm (qAdd_assoc b (qNeg b) c))
        exact qEq_trans (qAdd_congr (qAdd_neg_cancel b) (qEq_refl c)) (qAdd_zero_left c)
      exact qEq_trans h1 (qEq_trans (qAdd_comm a c) (qEq_symm (qMul_add mVal sumAbsW (qAbs sumW))))
    have sR : qEq (qAdd (qSub (qMul MVal sumAbsW) (qMul mVal sumAbsW))
                        (qSub (qMul mVal sumAbsW) (qMul MVal (qAbs sumW))))
                  (qMul MVal (qSub sumAbsW (qAbs sumW))) :=
      qEq_trans (qSub_add_sub_cancel (qMul MVal sumAbsW) (qMul mVal sumAbsW) (qMul MVal (qAbs sumW)))
        (qEq_symm (qMul_sub MVal sumAbsW (qAbs sumW)))
    exact qLe_of_qEq_left sL (qLe_of_qEq_right sR h2)
  -- Combine with certificate bound: rScale * (sumAbsW - |sumW|) ≤ rB * (sumAbsW + |sumW|)
  let denomQ := qAdd sumAbsW (qAbs sumW)
  have hdenPos : qLt (qOfInt 0) denomQ := by
    show (0 : Int) * Int.ofNat (1 * 1) <
      (Int.ofNat (finSumNat (k + 1) fun i => (t.weights.getD i 0).natAbs) * Int.ofNat 1 +
       Int.ofNat (finSumInt (k + 1) fun i => t.weights.getD i 0).natAbs * Int.ofNat 1) * Int.ofNat 1
    simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
    exact Int.add_pos_of_pos_of_nonneg (ofNat_pos hsumPos) (ofNat_nonneg _)
  have hCertQ : qLe (qSub sumAbsW (qAbs sumW))
      (qMul (qScaled (Int.ofNat (rBounds.getD t.budget 0)) rScale hrS) denomQ) := by
    show (Int.ofNat (finSumNat (k + 1) fun i => (t.weights.getD i 0).natAbs) * Int.ofNat 1 -
          Int.ofNat (finSumInt (k + 1) fun i => t.weights.getD i 0).natAbs * Int.ofNat 1) *
          Int.ofNat (rScale * (1 * 1)) ≤
         (Int.ofNat (rBounds.getD t.budget 0) *
          (Int.ofNat (finSumNat (k + 1) fun i => (t.weights.getD i 0).natAbs) * Int.ofNat 1 +
           Int.ofNat (finSumInt (k + 1) fun i => t.weights.getD i 0).natAbs * Int.ofNat 1)) *
          Int.ofNat (1 * 1)
    simp only [ofNat_one_eq, Nat.mul_one, Int.mul_one]
    rw [Int.mul_comm _ (Int.ofNat rScale)]
    exact hratIneq
  have hMnn : qLe (qOfInt 0) MVal := qLe_of_qLt (qLt_of_qLt_of_qLe hmPos hmLeM)
  have hStep := qLe_trans hRearrange (qMul_le_mul_nonneg_left hMnn hCertQ)
  have hswap : qEq (qMul MVal (qMul (qScaled (Int.ofNat (rBounds.getD t.budget 0)) rScale hrS) denomQ))
      (qMul denomQ (qMul (qScaled (Int.ofNat (rBounds.getD t.budget 0)) rScale hrS) MVal)) := by
    apply qEq_trans (qEq_symm (qMul_assoc _ _ _))
    apply qEq_trans (qMul_congr (qMul_comm _ _) (qEq_refl _))
    exact qMul_comm _ _
  have hLcomm := qMul_comm mVal denomQ
  exact qLe_of_qMul_le_pos hdenPos (qLe_of_qEq_left hLcomm (qLe_of_qEq_right hswap hStep))

/-! ## Inductive Invariant over Schedule Composition -/

def ApproachesZero (F : RatQ → RatQ) (a b : RatQ) : Prop :=
  ∀ δ : RatQ, qLt (qOfInt 0) δ →
    ∃ s : RatQ, qLe a s ∧ qLe s b ∧ qLe (qAbs (F s)) δ

def CoversRatioInterval (F : RatQ → RatQ) (a b r : RatQ) : Prop :=
  ∃ (neg : Bool) (m M : RatQ),
    qLt (qOfInt 0) m ∧ qLe m M ∧ qLe m (qMul r M) ∧
    (∀ x : RatQ, qLe m x → qLe x M →
      ∀ δ : RatQ, qLt (qOfInt 0) δ →
        ∃ s : RatQ, qLe a s ∧ qLe s b ∧ qLe (qAbs (qSub (sgnQ neg (F s)) x)) δ)

def IndClaim (F : RatQ → RatQ) (a b r : RatQ) : Prop :=
  ApproachesZero F a b ∨ CoversRatioInterval F a b r

private theorem approachesZero_compose_odd
    {F : RatQ → RatQ} {a b : RatQ} {cs : List RatQ}
    (hF : ApproachesZero F a b) (hodd : isOddRatPoly cs) :
    ApproachesZero (fun s => evalRatPoly cs (F s)) a b := by
  intro δ hδ
  let L := polyLipConst cs (qOfInt 1)
  have hL0 : qLe (qOfInt 0) L := polyLipConst_nonneg cs (by unfold qLe qOfInt; decide)
  let Lp1 := qAdd L (qOfInt 1)
  have hLp1_pos : qLt (qOfInt 0) Lp1 := by
    show (0 : Int) * Int.ofNat (L.den * 1) < (L.num * Int.ofNat 1 + 1 * Int.ofNat L.den) * Int.ofNat 1
    simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, Int.one_mul]
    have h1 := qNonneg_num_nonneg hL0
    have h2 := ofNat_pos L.den_pos
    omega
  have hLp1_ne : Lp1.num ≠ 0 := by have := qPos_num_pos hLp1_pos; omega
  let δ0 := qDiv δ Lp1 hLp1_ne
  have hδ0_pos : qLt (qOfInt 0) δ0 := qDiv_pos hδ hLp1_pos
  let δ' := if qLe δ0 (qOfInt 1) then δ0 else qOfInt 1
  have hδ'_pos : qLt (qOfInt 0) δ' := by
    dsimp only [δ']; split
    · exact hδ0_pos
    · unfold qLt qOfInt; decide
  have hδ'_le1 : qLe δ' (qOfInt 1) := by
    dsimp only [δ']; split
    · assumption
    · exact qLe_refl _
  have hδ'_le_δ0 : qLe δ' δ0 := by
    dsimp only [δ']; split
    · exact qLe_refl _
    · rename_i hnot
      cases qLt_or_qLe (qOfInt 1) δ0 with
      | inl hl => exact qLe_of_qLt hl
      | inr hr => exact absurd hr hnot
  rcases hF δ' hδ'_pos with ⟨s, hlo, hhi, hFs⟩
  refine ⟨s, hlo, hhi, ?_⟩
  have hLip := evalRatPoly_lipschitz cs (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 1))
    (qLe_trans hFs hδ'_le1) (qLe_of_qEq_left (qEq_symm qAbs_zero) (by unfold qLe qOfInt; decide))
  have h0eq := evalRatPoly_zero_of_odd hodd
  have h1 : qEq (qAbs (qSub (evalRatPoly cs (F s)) (evalRatPoly cs (qOfInt 0))))
      (qAbs (evalRatPoly cs (F s))) :=
    qAbs_congr (qEq_trans (qSub_congr (qEq_refl _) h0eq) (qSub_zero_right _))
  have h2 : qEq (qAbs (qSub (F s) (qOfInt 0))) (qAbs (F s)) := qAbs_congr (qSub_zero_right _)
  have h3 := qLe_of_qEq_left h1 (qLe_of_qEq_right (qMul_congr (qEq_refl L) h2) hLip)
  have h4 := qLe_trans h3 (qMul_le_mul_nonneg_left hL0 hFs)
  have hL_le_Lp1 : qLe L Lp1 := by
    have := qAdd_le_add_left (c := L) (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 1))
    exact qLe_of_qEq_left (qAdd_zero_right L) this
  have h5 := qLe_trans h4 (qMul_le_mul_nonneg_right (qLe_of_qLt hδ'_pos) hL_le_Lp1)
  have h6 := qLe_trans h5 (qMul_le_mul_nonneg_left (qLe_of_qLt hLp1_pos) hδ'_le_δ0)
  exact qLe_of_qEq_right (qMul_div_cancel_left δ Lp1 hLp1_ne) h6

private theorem covers_compose_point
    {F : RatQ → RatQ} {a b m M : RatQ} {neg : Bool} {cs : List RatQ}
    (hodd : isOddRatPoly cs)
    (hmPos : qLt (qOfInt 0) m) (hmLeM : qLe m M)
    (hCov : ∀ x : RatQ, qLe m x → qLe x M →
      ∀ δ : RatQ, qLt (qOfInt 0) δ →
        ∃ s : RatQ, qLe a s ∧ qLe s b ∧ qLe (qAbs (qSub (sgnQ neg (F s)) x)) δ)
    {r xStar δ : RatQ}
    (hmrM : qLe m (qMul r M)) (hrx : qLe r xStar) (hx1 : qLe xStar (qOfInt 1))
    (hδ : qLt (qOfInt 0) δ) :
    ∃ s : RatQ, qLe a s ∧ qLe s b ∧
      qLe (qAbs (qSub (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly (scalePolyRat cs M) xStar))) δ := by
  have hMpos : qLt (qOfInt 0) M := qLt_of_qLt_of_qLe hmPos hmLeM
  let y := qMul M xStar
  have hyLo : qLe m y := by
    have := qMul_le_mul_nonneg_left (qLe_of_qLt hMpos) hrx
    exact qLe_trans hmrM (qLe_of_qEq_left (qMul_comm M r) this)
  have hyHi : qLe y M := by
    have := qMul_le_mul_nonneg_left (qLe_of_qLt hMpos) hx1
    exact qLe_of_qEq_right (qMul_one_right M) this
  let B := qAdd M (qOfInt 1)
  have hB0 : qLe (qOfInt 0) B := by
    have := qAdd_le_add (qLe_of_qLt hMpos) (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 1))
    exact qLe_of_qEq_left (qAdd_zero_left _) this
  let L := polyLipConst cs B
  have hL0 : qLe (qOfInt 0) L := polyLipConst_nonneg cs hB0
  let Lp1 := qAdd L (qOfInt 1)
  have hLp1_pos : qLt (qOfInt 0) Lp1 := by
    show (0 : Int) * Int.ofNat (L.den * 1) < (L.num * Int.ofNat 1 + 1 * Int.ofNat L.den) * Int.ofNat 1
    simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, Int.one_mul]
    have h1 := qNonneg_num_nonneg hL0
    have h2 := ofNat_pos L.den_pos
    omega
  have hLp1_ne : Lp1.num ≠ 0 := by have := qPos_num_pos hLp1_pos; omega
  let δ0 := qDiv δ Lp1 hLp1_ne
  have hδ0_pos : qLt (qOfInt 0) δ0 := qDiv_pos hδ hLp1_pos
  let δ' := if qLe δ0 (qOfInt 1) then δ0 else qOfInt 1
  have hδ'_pos : qLt (qOfInt 0) δ' := by
    dsimp only [δ']; split
    · exact hδ0_pos
    · unfold qLt qOfInt; decide
  have hδ'_le1 : qLe δ' (qOfInt 1) := by
    dsimp only [δ']; split
    · assumption
    · exact qLe_refl _
  have hδ'_le_δ0 : qLe δ' δ0 := by
    dsimp only [δ']; split
    · exact qLe_refl _
    · rename_i hnot
      cases qLt_or_qLe (qOfInt 1) δ0 with
      | inl hl => exact qLe_of_qLt hl
      | inr hr => exact absurd hr hnot
  rcases hCov y hyLo hyHi δ' hδ'_pos with ⟨s, hsLo, hsHi, hsDist⟩
  refine ⟨s, hsLo, hsHi, ?_⟩
  let g := sgnQ neg (F s)
  have hy_abs : qLe (qAbs y) B := by
    have hy0 : qLe (qOfInt 0) y := qLe_trans (qLe_of_qLt hmPos) hyLo
    have hMleB : qLe M B := by
      have := qAdd_le_add_left (c := M) (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 1))
      exact qLe_of_qEq_left (qAdd_zero_right M) this
    exact qLe_of_qEq_left (qEq_symm (qAbs_of_nonneg hy0)) (qLe_trans hyHi hMleB)
  have hg_abs : qLe (qAbs g) B := by
    have htri := qSub_tri g y (qOfInt 0)
    have h1 := qLe_of_qEq_left (qAbs_congr (qSub_zero_right g)) (qLe_of_qEq_right (qAdd_congr (qEq_refl _) (qAbs_congr (qSub_zero_right y))) htri)
    have h2 : qLe (qAdd (qAbs (qSub g y)) (qAbs y)) (qAdd (qOfInt 1) M) :=
      qAdd_le_add (qLe_trans hsDist hδ'_le1)
        (qLe_of_qEq_left (qEq_symm (qAbs_of_nonneg (qLe_trans (qLe_of_qLt hmPos) hyLo))) hyHi)
    exact qLe_trans h1 (qLe_of_qEq_right (qAdd_comm _ _) h2)
  have hLip := evalRatPoly_lipschitz cs hB0 hg_abs hy_abs
  have hodd_s : qEq (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly cs g) := by
    cases neg
    · exact qEq_refl _
    · exact qEq_symm (evalRatPoly_odd hodd (F s))
  have hscale_y := evalRatPoly_scalePolyRat cs M xStar
  have hEqL : qEq (qAbs (qSub (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly (scalePolyRat cs M) xStar)))
      (qAbs (qSub (evalRatPoly cs g) (evalRatPoly cs y))) :=
    qAbs_congr (qSub_congr hodd_s hscale_y)
  have hstep := qLe_of_qEq_left (qEq_symm hEqL) hLip
  have h1 := qLe_trans hstep (qMul_le_mul_nonneg_left hL0 hsDist)
  have hL_le_Lp1 : qLe L Lp1 := by
    have := qAdd_le_add_left (c := L) (by unfold qLe qOfInt; decide : qLe (qOfInt 0) (qOfInt 1))
    exact qLe_of_qEq_left (qAdd_zero_right L) this
  have h2 := qLe_trans h1 (qMul_le_mul_nonneg_right (qLe_of_qLt hδ'_pos) hL_le_Lp1)
  have h3 := qLe_trans h2 (qMul_le_mul_nonneg_left (qLe_of_qLt hLp1_pos) hδ'_le_δ0)
  exact qLe_of_qEq_right (qMul_div_cancel_left δ Lp1 hLp1_ne) h3

private theorem covers_compose_pos_nodes
    {F : RatQ → RatQ} {a b m M : RatQ} {neg flip : Bool} {cs qcs : List RatQ}
    {rPrev rNext : RatQ} {uMin uMax : RatQ}
    (hodd : isOddRatPoly cs)
    (hqcs_eq : ∀ x, qEq (evalRatPoly qcs x) (sgnQ flip (evalRatPoly (scalePolyRat cs M) x)))
    (hmPos : qLt (qOfInt 0) m) (hmLeM : qLe m M) (hmrM : qLe m (qMul rPrev M))
    (hrPrev0 : qLe (qOfInt 0) rPrev)
    (huMinLo : qLe rPrev uMin) (huMinHi : qLe uMin (qOfInt 1))
    (huMaxLo : qLe rPrev uMax) (huMaxHi : qLe uMax (qOfInt 1))
    (hm'Pos : qLt (qOfInt 0) (evalRatPoly qcs uMin))
    (hm'LeM' : qLe (evalRatPoly qcs uMin) (evalRatPoly qcs uMax))
    (hratio : qLe (evalRatPoly qcs uMin) (qMul rNext (evalRatPoly qcs uMax)))
    (hCov : ∀ x : RatQ, qLe m x → qLe x M →
      ∀ δ : RatQ, qLt (qOfInt 0) δ →
        ∃ s : RatQ, qLe a s ∧ qLe s b ∧ qLe (qAbs (qSub (sgnQ neg (F s)) x)) δ) :
    CoversRatioInterval (fun s => evalRatPoly cs (F s)) a b rNext := by
  refine ⟨xor flip neg, evalRatPoly qcs uMin, evalRatPoly qcs uMax, hm'Pos, hm'LeM', hratio, ?_⟩
  intro y hyLo hyHi δ hδ
  let δh := qHalf δ
  have hδh_pos : qLt (qOfInt 0) δh := qHalf_pos hδ
  rcases bisect_poly_on_01 qcs hrPrev0 (qLe_refl _) huMinLo huMinHi huMaxLo huMaxHi hyLo hyHi hδh_pos with
    ⟨xStar, hxLo, hxHi, hxErr⟩
  rcases covers_compose_point hodd hmPos hmLeM hCov hmrM hxLo hxHi hδh_pos with
    ⟨s, hsLo, hsHi, hsErr⟩
  refine ⟨s, hsLo, hsHi, ?_⟩
  have hEq1 : qEq (qAbs (qSub (sgnQ (xor flip neg) (evalRatPoly cs (F s))) (evalRatPoly qcs xStar)))
      (qAbs (qSub (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly (scalePolyRat cs M) xStar))) := by
    have h1 := qEq_symm (sgnQ_xor flip neg (evalRatPoly cs (F s)))
    have h2 := hqcs_eq xStar
    have h3 := qSub_congr h1 h2
    have h4 := sgnQ_sub flip (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly (scalePolyRat cs M) xStar)
    exact qEq_trans (qAbs_congr (qEq_trans h3 h4)) (sgnQ_abs flip _)
  have htri := qSub_tri (sgnQ (xor flip neg) (evalRatPoly cs (F s))) (evalRatPoly qcs xStar) y
  exact qLe_trans htri (qLe_of_qEq_right (qHalf_add_self δ)
    (qAdd_le_add (qLe_of_qEq_left (qEq_symm hEq1) hsErr) hxErr))

private theorem indClaim_mono_ratio {F : RatQ → RatQ} {a b r1 r2 : RatQ}
    (h : IndClaim F a b r1) (hr : qLe r1 r2) : IndClaim F a b r2 := by
  rcases h with hz | ⟨neg, m, M, hm, hmM, hmr, hcov⟩
  · exact Or.inl hz
  · refine Or.inr ⟨neg, m, M, hm, hmM, ?_, hcov⟩
    exact qLe_trans hmr (qMul_le_mul_nonneg_right (qLe_of_qLt (qLt_of_qLt_of_qLe hm hmM)) hr)

private theorem indClaim_step_linear
    {F : RatQ → RatQ} {a b rPrev : RatQ} {cs : List RatQ}
    (hIH : IndClaim F a b rPrev) (hodd : isOddRatPoly cs)
    (hlen : cs.length = 2) (hr0 : qLe (qOfInt 0) rPrev) (hr1 : qLe rPrev (qOfInt 1)) :
    IndClaim (fun s => evalRatPoly cs (F s)) a b rPrev := by
  rcases hIH with hz | ⟨neg, m, M, hmPos, hmLeM, hmrM, hCov⟩
  · exact Or.inl (approachesZero_compose_odd hz hodd)
  · have hMpos : qLt (qOfInt 0) M := qLt_of_qLt_of_qLe hmPos hmLeM
    let qcs := scalePolyRat cs M
    have hq_odd := isOddRatPoly_scalePolyRat hodd M
    have hq_len : qcs.length = 2 := by rw [scalePolyRat_length]; exact hlen
    have hq_eval : ∀ x : RatQ, qEq (evalRatPoly qcs x) (qMul (qcs.getD 1 (qOfInt 0)) x) := by
      intro x; unfold evalRatPoly; rw [hq_len]; simp only [finSumQ]
      have h0 : qEq (qMul (qcs.getD 0 (qOfInt 0)) (qPow x 0)) (qOfInt 0) :=
        qEq_trans (qMul_congr (hq_odd 0 (by rw [hq_len]; omega) rfl) (qEq_refl _)) (qMul_zero_left _)
      exact qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (qEq_refl _) h0) (qAdd_zero_left _))
        (qMul_congr (qEq_refl _) (qMul_one_right x))) (qAdd_zero_left _)
    let c1 := qcs.getD 1 (qOfInt 0)
    by_cases hc0 : qEq c1 (qOfInt 0)
    · left; intro δ hδ
      rcases covers_compose_point hodd hmPos hmLeM hCov hmrM (qLe_refl rPrev) hr1 hδ with ⟨s, hlo, hhi, hdist⟩
      refine ⟨s, hlo, hhi, ?_⟩
      have hqz : qEq (evalRatPoly qcs rPrev) (qOfInt 0) :=
        qEq_trans (hq_eval rPrev) (qEq_trans (qMul_congr hc0 (qEq_refl _)) (qMul_zero_left _))
      have h1 : qEq (qAbs (qSub (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly qcs rPrev)))
          (qAbs (evalRatPoly cs (F s))) :=
        qEq_trans (qAbs_congr (qEq_trans (qSub_congr (qEq_refl _) hqz) (qSub_zero_right _)))
          (sgnQ_abs neg (evalRatPoly cs (F s)))
      exact qLe_of_qEq_left h1 hdist
    · cases qLt_or_qLe (qOfInt 0) c1 with
      | inl hcPos =>
        right
        refine covers_compose_pos_nodes (flip := false) (qcs := qcs) (uMin := rPrev) (uMax := qOfInt 1)
          hodd (fun _ => qEq_refl _) hmPos hmLeM hmrM hr0 (qLe_refl _) hr1 hr1 (qLe_refl _) ?_ ?_ ?_ hCov
        · have hrPos : qLt (qOfInt 0) rPrev := by
            cases qLt_or_qLe (qOfInt 0) rPrev with
            | inl hl => exact hl
            | inr hr =>
              have hrEq0 := qEq_of_qLe_antisymm hr hr0
              have hm0 : qLe m (qOfInt 0) :=
                qLe_of_qEq_right (qEq_trans (qMul_congr hrEq0 (qEq_refl M)) (qMul_zero_left M)) hmrM
              exact absurd (qLt_of_qLt_of_qLe hmPos hm0) (qLt_irrefl _)
          exact qLt_of_qEq_right (qEq_symm (hq_eval rPrev)) (qMul_pos hcPos hrPos)
        · exact qLe_of_qEq_left (qEq_symm (hq_eval rPrev))
            (qLe_of_qEq_right (qEq_symm (hq_eval (qOfInt 1)))
              (qMul_le_mul_nonneg_left (qLe_of_qLt hcPos) hr1))
        · have h1 := qEq_trans (hq_eval (qOfInt 1)) (qMul_one_right c1)
          have h2 := qEq_trans (hq_eval rPrev) (qMul_comm c1 rPrev)
          exact qLe_of_qEq_left (qEq_symm h2) (qLe_of_qEq_right (qMul_congr (qEq_refl rPrev) (qEq_symm h1)) (qLe_refl _))
      | inr hcLe0 =>
        have hcNeg : qLt (qOfInt 0) (qNeg c1) := by
          have : c1.num < 0 := by
            unfold qLe qOfInt at hcLe0; simp only [ofNat_one_eq, Int.mul_one, Int.zero_mul] at hcLe0
            have hne : c1.num ≠ 0 := fun hz => hc0 (by unfold qEq qOfInt; simp [hz])
            omega
          unfold qLt qNeg qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; omega
        let nqcs := negPolyRat qcs
        have hnq_eval : ∀ x : RatQ, qEq (evalRatPoly nqcs x) (qMul (qNeg c1) x) := fun x =>
          qEq_trans (evalRatPoly_negPolyRat qcs x)
            (qEq_trans (qNeg_congr (hq_eval x)) (qEq_symm (qMul_neg_left c1 x)))
        right
        refine covers_compose_pos_nodes (flip := true) (qcs := nqcs) (uMin := rPrev) (uMax := qOfInt 1)
          hodd (fun x => evalRatPoly_negPolyRat qcs x) hmPos hmLeM hmrM hr0 (qLe_refl _) hr1 hr1 (qLe_refl _) ?_ ?_ ?_ hCov
        · have hrPos : qLt (qOfInt 0) rPrev := by
            cases qLt_or_qLe (qOfInt 0) rPrev with
            | inl hl => exact hl
            | inr hr =>
              have hrEq0 := qEq_of_qLe_antisymm hr hr0
              have hm0 : qLe m (qOfInt 0) :=
                qLe_of_qEq_right (qEq_trans (qMul_congr hrEq0 (qEq_refl M)) (qMul_zero_left M)) hmrM
              exact absurd (qLt_of_qLt_of_qLe hmPos hm0) (qLt_irrefl _)
          exact qLt_of_qEq_right (qEq_symm (hnq_eval rPrev)) (qMul_pos hcNeg hrPos)
        · exact qLe_of_qEq_left (qEq_symm (hnq_eval rPrev))
            (qLe_of_qEq_right (qEq_symm (hnq_eval (qOfInt 1)))
              (qMul_le_mul_nonneg_left (qLe_of_qLt hcNeg) hr1))
        · have h1 := qEq_trans (hnq_eval (qOfInt 1)) (qMul_one_right (qNeg c1))
          have h2 := qEq_trans (hnq_eval rPrev) (qMul_comm (qNeg c1) rPrev)
          exact qLe_of_qEq_left (qEq_symm h2) (qLe_of_qEq_right (qMul_congr (qEq_refl rPrev) (qEq_symm h1)) (qLe_refl _))

private theorem indClaim_step_lagrange
    {F : RatQ → RatQ} {a b : RatQ} {cs : List RatQ}
    (rScale : Nat) (rBounds : List Nat) (t : LagrangeTransition)
    (hrS : 0 < rScale) (_hrPrev0 : 0 < rBounds.getD (t.budget - t.stepCost) 0)
    (hIH : IndClaim F a b (qScaled (Int.ofNat (rBounds.getD (t.budget - t.stepCost) 0)) rScale hrS))
    (hodd : isOddRatPoly cs)
    (hlen : cs.length ≤ 2 * t.stepCost)
    (ht : checkTransition rScale rBounds t = true) :
    IndClaim (fun s => evalRatPoly cs (F s)) a b
             (qScaled (Int.ofNat (rBounds.getD t.budget 0)) rScale hrS) := by
  let rPrev := qScaled (Int.ofNat (rBounds.getD (t.budget - t.stepCost) 0)) rScale hrS
  let rNext := qScaled (Int.ofNat (rBounds.getD t.budget 0)) rScale hrS
  have hrPrev_nn : qLe (qOfInt 0) rPrev := by
    show (0 : Int) * Int.ofNat rScale ≤ Int.ofNat (rBounds.getD (t.budget - t.stepCost) 0) * Int.ofNat 1
    simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _
  rcases hIH with hz | ⟨neg, m, M, hmPos, hmLeM, hmrM, hCov⟩
  · exact Or.inl (approachesZero_compose_odd hz hodd)
  · have hMpos : qLt (qOfInt 0) M := qLt_of_qLt_of_qLe hmPos hmLeM
    let qcs := scalePolyRat cs M
    have hq_odd := isOddRatPoly_scalePolyRat hodd M
    have hq_len : qcs.length ≤ 2 * t.stepCost := by rw [scalePolyRat_length]; exact hlen
    have ht_copy := ht
    simp only [checkTransition, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht_copy
    rcases ht_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hxS⟩, hnodesLen⟩, _⟩, hsorted⟩, _⟩, _, _⟩
    have hnode_in_range : ∀ i, i < t.stepCost + 1 →
        qLe rPrev (qScaled (t.nodeNums.getD i 0) t.xScale hxS) ∧
        qLe (qScaled (t.nodeNums.getD i 0) t.xScale hxS) (qOfInt 1) := by
      cases hn : t.nodeNums with
      | nil => simp [hn] at hnodesLen
      | cons n0 rest =>
        simp only [checkNodesSortedInRange, hn, Bool.and_eq_true, decide_eq_true_eq] at hsorted
        have hlenR : (n0 :: rest).length - 1 = t.stepCost := by rw [← hn, hnodesLen]; omega
        rw [hlenR] at hsorted
        rcases hsorted with ⟨⟨hfirst, hinc⟩, hlast⟩
        have hmono : ∀ a b, a ≤ b → b ≤ t.stepCost →
            (n0 :: rest).getD a 0 ≤ (n0 :: rest).getD b 0 := by
          intro p q hpq hqb
          induction q with
          | zero =>
            have hp0 : p = 0 := by omega
            rw [hp0]
            exact Int.le_refl _
          | succ q' ihq =>
            by_cases hEq : p = q' + 1
            · subst hEq; exact Int.le_refl _
            · have hlt := list_all_getD_true
                (fun i => decide ((n0 :: rest).getD i 0 < (n0 :: rest).getD (i + 1) 0))
                t.stepCost q' (by omega) hinc
              simp only [decide_eq_true_eq] at hlt
              exact Int.le_trans (ihq (by omega) (by omega)) (Int.le_of_lt hlt)
        intro i hi
        constructor
        · unfold qLe qScaled rPrev
          have h0i := hmono 0 i (Nat.zero_le i) (by omega)
          have h0m := Int.mul_le_mul_of_nonneg_right h0i (ofNat_nonneg rScale)
          exact Int.le_trans hfirst h0m
        · show (n0 :: rest).getD i 0 * Int.ofNat 1 ≤ (1 : Int) * Int.ofNat t.xScale
          simp only [ofNat_one_eq, Int.mul_one, Int.one_mul]
          exact Int.le_trans (hmono i t.stepCost (by omega) (Nat.le_refl _)) hlast
    by_cases hallPos : ∀ x : RatQ, qLe rPrev x → qLe x (qOfInt 1) → qLt (qOfInt 0) (evalRatPoly qcs x)
    · right
      have hNodesPos : ∀ i, i < t.stepCost + 1 → ∀ (hx : 0 < t.xScale),
          qLt (qOfInt 0) (evalRatPoly qcs (qScaled (t.nodeNums.getD i 0) t.xScale hx)) := by
        intro i hi hx
        rcases hnode_in_range i hi with ⟨hlo, hhi⟩
        exact hallPos _ hlo hhi
      rcases lagrange_ratio_bound qcs hq_odd rScale rBounds t hrS hq_len ht hNodesPos with
        ⟨_, imin, imax, hmin, hmax, hm'Pos, hm'LeM', hratio⟩
      rcases hnode_in_range imin hmin with ⟨hminLo, hminHi⟩
      rcases hnode_in_range imax hmax with ⟨hmaxLo, hmaxHi⟩
      exact covers_compose_pos_nodes (flip := false) hodd (fun _ => qEq_refl _)
        hmPos hmLeM hmrM hrPrev_nn hminLo hminHi hmaxLo hmaxHi hm'Pos hm'LeM' hratio hCov
    · by_cases hallNeg : ∀ x : RatQ, qLe rPrev x → qLe x (qOfInt 1) → qLt (evalRatPoly qcs x) (qOfInt 0)
      · right
        let nqcs := negPolyRat qcs
        have hnq_odd := isOddRatPoly_negPolyRat hq_odd
        have hnq_len : nqcs.length ≤ 2 * t.stepCost := by rw [negPolyRat_length]; exact hq_len
        have hNodesPos : ∀ i, i < t.stepCost + 1 → ∀ (hx : 0 < t.xScale),
            qLt (qOfInt 0) (evalRatPoly nqcs (qScaled (t.nodeNums.getD i 0) t.xScale hx)) := by
          intro i hi hx
          rcases hnode_in_range i hi with ⟨hlo, hhi⟩
          have hneg := hallNeg _ hlo hhi
          have hp : qLt (qOfInt 0) (qNeg (evalRatPoly qcs (qScaled (t.nodeNums.getD i 0) t.xScale hx))) :=
            qLt_of_qEq_left qNeg_zero (qNeg_lt_qNeg hneg)
          exact qLt_of_qEq_right (qEq_symm (evalRatPoly_negPolyRat qcs _)) hp
        rcases lagrange_ratio_bound nqcs hnq_odd rScale rBounds t hrS hnq_len ht hNodesPos with
          ⟨_, imin, imax, hmin, hmax, hm'Pos, hm'LeM', hratio⟩
        rcases hnode_in_range imin hmin with ⟨hminLo, hminHi⟩
        rcases hnode_in_range imax hmax with ⟨hmaxLo, hmaxHi⟩
        exact covers_compose_pos_nodes (flip := true) hodd (fun x => evalRatPoly_negPolyRat qcs x)
          hmPos hmLeM hmrM hrPrev_nn hminLo hminHi hmaxLo hmaxHi hm'Pos hm'LeM' hratio hCov
      · -- Sign crossing or zero hit: constructive rational bisection proves ApproachesZero
        left
        have exLe : ∃ u : RatQ, qLe rPrev u ∧ qLe u (qOfInt 1) ∧ qLe (evalRatPoly qcs u) (qOfInt 0) := by
          apply Classical.byContradiction; intro hno; apply hallPos
          intro x hxl hxh
          cases qLt_or_qLe (qOfInt 0) (evalRatPoly qcs x) with
          | inl hl => exact hl
          | inr hr => exact absurd ⟨x, hxl, hxh, hr⟩ hno
        have exGe : ∃ v : RatQ, qLe rPrev v ∧ qLe v (qOfInt 1) ∧ qLe (qOfInt 0) (evalRatPoly qcs v) := by
          apply Classical.byContradiction; intro hno; apply hallNeg
          intro x hxl hxh
          cases qLt_or_qLe (evalRatPoly qcs x) (qOfInt 0) with
          | inl hl => exact hl
          | inr hr => exact absurd ⟨x, hxl, hxh, hr⟩ hno
        rcases exLe with ⟨u, hul, huh, hfu⟩
        rcases exGe with ⟨v, hvl, hvh, hfv⟩
        intro δ hδ
        let δh := qHalf δ
        have hδh_pos : qLt (qOfInt 0) δh := qHalf_pos hδ
        rcases bisect_poly_on_01 qcs hrPrev_nn (qLe_refl _) hul huh hvl hvh hfu hfv hδh_pos with
          ⟨xStar, hxLo, hxHi, hxErr⟩
        rcases covers_compose_point hodd hmPos hmLeM hCov hmrM hxLo hxHi hδh_pos with
          ⟨s, hsLo, hsHi, hsErr⟩
        refine ⟨s, hsLo, hsHi, ?_⟩
        have htri := qSub_tri (sgnQ neg (evalRatPoly cs (F s))) (evalRatPoly qcs xStar) (qOfInt 0)
        have hL : qEq (qAbs (qSub (sgnQ neg (evalRatPoly cs (F s))) (qOfInt 0)))
            (qAbs (evalRatPoly cs (F s))) :=
          qEq_trans (qAbs_congr (qSub_zero_right _)) (sgnQ_abs neg (evalRatPoly cs (F s)))
        exact qLe_of_qEq_left hL (qLe_trans htri (qLe_of_qEq_right (qHalf_add_self δ)
          (qAdd_le_add hsErr hxErr)))

private theorem rBounds_mono {rBounds : List Nat} {B : Nat}
    (_hlen : rBounds.length = B + 1)
    (hmono : (List.range B).all (fun b => decide (rBounds.getD b 0 ≤ rBounds.getD (b + 1) 0)) = true) :
    ∀ b1 b2, b1 ≤ b2 → b2 ≤ B → rBounds.getD b1 0 ≤ rBounds.getD b2 0 := by
  intro b1 b2 h12 h2B
  induction b2 with
  | zero =>
    have h0 : b1 = 0 := by omega
    rw [h0]
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hEq : b1 = k + 1
    · subst hEq; exact Nat.le_refl _
    · have hstep := list_all_getD_true
        (fun b => decide (rBounds.getD b 0 ≤ rBounds.getD (b + 1) 0)) B k (by omega) hmono
      simp only [decide_eq_true_eq] at hstep
      exact Nat.le_trans (ih (by omega) (by omega)) hstep

private theorem indClaim_of_compose_from
    (Q : Nat) (hQ : 0 < Q) (maxCoeffAbs : Nat)
    (a b : RatQ) (cert : PolyOptLowerBoundCert)
    (hrS : 0 < cert.rScale)
    (_hRlen : cert.rBounds.length = cert.cheaperBudget + 1)
    (hRpos : ∀ j, j ≤ cert.cheaperBudget → 0 < cert.rBounds.getD j 0 ∧ cert.rBounds.getD j 0 ≤ cert.rScale)
    (hRmono : ∀ b1 b2, b1 ≤ b2 → b2 ≤ cert.cheaperBudget → cert.rBounds.getD b1 0 ≤ cert.rBounds.getD b2 0)
    (hTrans : checkAllTransitions cert = true) :
    ∀ (steps : List (List Int)) (b0 : Nat) (F : RatQ → RatQ),
      allStepsValid true 9 maxCoeffAbs steps = true →
      b0 + totalMatmuls true steps ≤ cert.cheaperBudget →
      IndClaim F a b (qScaled (Int.ofNat (cert.rBounds.getD b0 0)) cert.rScale hrS) →
      IndClaim (fun s => evalComposedPolyQ Q hQ steps (F s)) a b
               (qScaled (Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0)) cert.rScale hrS) := by
  intro steps
  induction steps with
  | nil =>
    intro b0 F _ hbud hIH
    have hle : qLe (qScaled (Int.ofNat (cert.rBounds.getD b0 0)) cert.rScale hrS)
        (qScaled (Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0)) cert.rScale hrS) := by
      unfold qLe qScaled
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hRmono b0 cert.cheaperBudget (by omega) (Nat.le_refl _)))
        (ofNat_nonneg cert.rScale)
    exact indClaim_mono_ratio hIH hle
  | cons p rest ih =>
    intro b0 F hValid hbud hIH
    simp only [allStepsValid, Bool.and_eq_true] at hValid
    simp only [totalMatmuls] at hbud
    rcases checkStepValid_odd_implies_isOddRatPoly Q hQ hValid.1 with ⟨hodd, hlenLe, hlenEven⟩
    have hlenPos : 0 < p.length := by
      cases p with
      | nil => simp [checkStepValid] at hValid
      | cons _ _ => exact Nat.zero_lt_succ _
    let cs := polyToRat Q hQ p
    have hF_eq : ∀ s, qEq (evalPolyQ Q hQ p (F s)) (evalRatPoly cs (F s)) :=
      fun s => evalPolyQ_eq_evalRatPoly Q hQ p (F s)
    let k := stepMatmuls true p
    have hIndEq : ∀ (G1 G2 : RatQ → RatQ) (r : RatQ), (∀ s, qEq (G1 s) (G2 s)) →
        IndClaim G2 a b r → IndClaim G1 a b r := by
      intro G1 G2 r hG h
      rcases h with hz | ⟨neg, m, M, hm, hmM, hmr, hcov⟩
      · left; intro δ hδ
        rcases hz δ hδ with ⟨s, hl, hh, ha⟩
        exact ⟨s, hl, hh, qLe_of_qEq_left (qEq_symm (qAbs_congr (hG s))) ha⟩
      · right; refine ⟨neg, m, M, hm, hmM, hmr, ?_⟩
        intro x hx1 hx2 δ hδ
        rcases hcov x hx1 hx2 δ hδ with ⟨s, hl, hh, ha⟩
        exact ⟨s, hl, hh, qLe_of_qEq_left (qEq_symm (qAbs_congr (qSub_congr (sgnQ_congr neg (hG s)) (qEq_refl x)))) ha⟩
    have hd_cases : p.length = 2 ∨ p.length = 4 ∨ p.length = 6 ∨ p.length = 8 ∨ p.length = 10 := by
      omega
    rcases hd_cases with h2 | h4 | h6 | h8 | h10
    · have hrb := hRpos b0 (by omega)
      have hr0 : qLe (qOfInt 0) (qScaled (Int.ofNat (cert.rBounds.getD b0 0)) cert.rScale hrS) := by
        show (0 : Int) * Int.ofNat cert.rScale ≤ Int.ofNat (cert.rBounds.getD b0 0) * Int.ofNat 1
        simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _
      have hr1 : qLe (qScaled (Int.ofNat (cert.rBounds.getD b0 0)) cert.rScale hrS) (qOfInt 1) := by
        show Int.ofNat (cert.rBounds.getD b0 0) * Int.ofNat 1 ≤ (1 : Int) * Int.ofNat cert.rScale
        simp only [ofNat_one_eq, Int.mul_one, Int.one_mul]; exact Int.ofNat_le.mpr hrb.2
      have hstep := indClaim_step_linear hIH hodd (by simp [cs, polyToRat, h2]) hr0 hr1
      exact ih b0 (fun s => evalPolyQ Q hQ p (F s)) hValid.2 (by simp [stepMatmuls, polyDegree, h2] at hbud ⊢; omega) (hIndEq _ _ _ hF_eq hstep)
    · have hsm : stepMatmuls true p = 2 := by
        cases hp : p with
        | nil => simp [hp] at h4
        | cons _ _ => simp [stepMatmuls, polyDegree, ← hp, h4]
      rw [hsm] at hbud
      have hb_le : b0 + 2 ≤ cert.cheaperBudget := by omega
      have hb0_le : b0 ≤ cert.cheaperBudget := by omega
      let b1 := b0 + 2
      have hb_all := list_all_getD_true
        (fun b' => if b' < 2 then true else ([2, 3, 4, 5] : List Nat).all (fun k' =>
          if k' > b' then true else cert.transitions.any (fun t =>
            (t.budget == b') && (t.stepCost == k') && checkTransition cert.rScale cert.rBounds t)))
        (cert.cheaperBudget + 1) b1 (by omega) hTrans
      have hnotlt : ¬ (b1 < 2) := by omega
      simp only [hnotlt, ↓reduceIte, List.all_eq_true] at hb_all
      have hany := hb_all 2 (by decide)
      simp only [show ¬ (2 > b1) by omega, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      rcases hany with ⟨t, _, ⟨htB, htK⟩, htOk⟩
      have hsub : t.budget - t.stepCost = b0 := by omega
      have hIH' : IndClaim F a b (qScaled (Int.ofNat (cert.rBounds.getD (t.budget - t.stepCost) 0)) cert.rScale hrS) := by
        rw [hsub]; exact hIH
      have hstep := indClaim_step_lagrange cert.rScale cert.rBounds t hrS (by rw [hsub]; exact (hRpos b0 hb0_le).1)
        hIH' hodd (by simp [cs, polyToRat, h4, htK]) htOk
      rw [htB] at hstep
      exact ih b1 (fun s => evalPolyQ Q hQ p (F s)) hValid.2 (by dsimp only [b1]; omega) (hIndEq _ _ _ hF_eq hstep)
    · have hsm : stepMatmuls true p = 3 := by
        cases hp : p with
        | nil => simp [hp] at h6
        | cons _ _ => simp [stepMatmuls, polyDegree, ← hp, h6]
      rw [hsm] at hbud
      have hb_le : b0 + 3 ≤ cert.cheaperBudget := by omega
      have hb0_le : b0 ≤ cert.cheaperBudget := by omega
      let b1 := b0 + 3
      have hb_all := list_all_getD_true
        (fun b' => if b' < 2 then true else ([2, 3, 4, 5] : List Nat).all (fun k' =>
          if k' > b' then true else cert.transitions.any (fun t =>
            (t.budget == b') && (t.stepCost == k') && checkTransition cert.rScale cert.rBounds t)))
        (cert.cheaperBudget + 1) b1 (by omega) hTrans
      have hnotlt : ¬ (b1 < 2) := by omega
      simp only [hnotlt, ↓reduceIte, List.all_eq_true] at hb_all
      have hany := hb_all 3 (by decide)
      simp only [show ¬ (3 > b1) by omega, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      rcases hany with ⟨t, _, ⟨htB, htK⟩, htOk⟩
      have hsub : t.budget - t.stepCost = b0 := by omega
      have hIH' : IndClaim F a b (qScaled (Int.ofNat (cert.rBounds.getD (t.budget - t.stepCost) 0)) cert.rScale hrS) := by
        rw [hsub]; exact hIH
      have hstep := indClaim_step_lagrange cert.rScale cert.rBounds t hrS (by rw [hsub]; exact (hRpos b0 hb0_le).1)
        hIH' hodd (by simp [cs, polyToRat, h6, htK]) htOk
      rw [htB] at hstep
      exact ih b1 (fun s => evalPolyQ Q hQ p (F s)) hValid.2 (by dsimp only [b1]; omega) (hIndEq _ _ _ hF_eq hstep)
    · have hsm : stepMatmuls true p = 4 := by
        cases hp : p with
        | nil => simp [hp] at h8
        | cons _ _ => simp [stepMatmuls, polyDegree, ← hp, h8]
      rw [hsm] at hbud
      have hb_le : b0 + 4 ≤ cert.cheaperBudget := by omega
      have hb0_le : b0 ≤ cert.cheaperBudget := by omega
      let b1 := b0 + 4
      have hb_all := list_all_getD_true
        (fun b' => if b' < 2 then true else ([2, 3, 4, 5] : List Nat).all (fun k' =>
          if k' > b' then true else cert.transitions.any (fun t =>
            (t.budget == b') && (t.stepCost == k') && checkTransition cert.rScale cert.rBounds t)))
        (cert.cheaperBudget + 1) b1 (by omega) hTrans
      have hnotlt : ¬ (b1 < 2) := by omega
      simp only [hnotlt, ↓reduceIte, List.all_eq_true] at hb_all
      have hany := hb_all 4 (by decide)
      simp only [show ¬ (4 > b1) by omega, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      rcases hany with ⟨t, _, ⟨htB, htK⟩, htOk⟩
      have hsub : t.budget - t.stepCost = b0 := by omega
      have hIH' : IndClaim F a b (qScaled (Int.ofNat (cert.rBounds.getD (t.budget - t.stepCost) 0)) cert.rScale hrS) := by
        rw [hsub]; exact hIH
      have hstep := indClaim_step_lagrange cert.rScale cert.rBounds t hrS (by rw [hsub]; exact (hRpos b0 hb0_le).1)
        hIH' hodd (by simp [cs, polyToRat, h8, htK]) htOk
      rw [htB] at hstep
      exact ih b1 (fun s => evalPolyQ Q hQ p (F s)) hValid.2 (by dsimp only [b1]; omega) (hIndEq _ _ _ hF_eq hstep)
    · have hsm : stepMatmuls true p = 5 := by
        cases hp : p with
        | nil => simp [hp] at h10
        | cons _ _ => simp [stepMatmuls, polyDegree, ← hp, h10]
      rw [hsm] at hbud
      have hb_le : b0 + 5 ≤ cert.cheaperBudget := by omega
      have hb0_le : b0 ≤ cert.cheaperBudget := by omega
      let b1 := b0 + 5
      have hb_all := list_all_getD_true
        (fun b' => if b' < 2 then true else ([2, 3, 4, 5] : List Nat).all (fun k' =>
          if k' > b' then true else cert.transitions.any (fun t =>
            (t.budget == b') && (t.stepCost == k') && checkTransition cert.rScale cert.rBounds t)))
        (cert.cheaperBudget + 1) b1 (by omega) hTrans
      have hnotlt : ¬ (b1 < 2) := by omega
      simp only [hnotlt, ↓reduceIte, List.all_eq_true] at hb_all
      have hany := hb_all 5 (by decide)
      simp only [show ¬ (5 > b1) by omega, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      rcases hany with ⟨t, _, ⟨htB, htK⟩, htOk⟩
      have hsub : t.budget - t.stepCost = b0 := by omega
      have hIH' : IndClaim F a b (qScaled (Int.ofNat (cert.rBounds.getD (t.budget - t.stepCost) 0)) cert.rScale hrS) := by
        rw [hsub]; exact hIH
      have hstep := indClaim_step_lagrange cert.rScale cert.rBounds t hrS (by rw [hsub]; exact (hRpos b0 hb0_le).1)
        hIH' hodd (by simp [cs, polyToRat, h10, htK]) htOk
      rw [htB] at hstep
      exact ih b1 (fun s => evalPolyQ Q hQ p (F s)) hValid.2 (by dsimp only [b1]; omega) (hIndEq _ _ _ hF_eq hstep)

/-! ## Master Soundness Theorems -/

/-- Strongest continuous-domain optimality theorem:
    if `checkPolyOptLowerBound spec cert = true`, then for EVERY valid odd-polynomial
    schedule (`oddOnly = true`, `maxDegree = 9`, arbitrary `polyScale ≥ 1`, arbitrary
    `maxCoeffAbs`) with `totalMatmuls true steps ≤ cert.cheaperBudget`, there EXISTS an
    explicit rational point `s ∈ [domainLo / domainScale, domainHi / domainScale]` where
    `|F(s) - 1| > epsNum / epsDen`. -/
theorem checkPolyOptLowerBound_sound_exists_counterexample
    (spec : PolyApproxSpec) (cert : PolyOptLowerBoundCert)
    (hcert : checkPolyOptLowerBound spec cert = true) :
    ∃ (hDom : 0 < spec.domainScale) (hEps : 0 < spec.epsDen),
      ∀ (polyScale : Nat) (hPoly : 0 < polyScale) (maxCoeffAbs : Nat) (steps : List (List Int)),
        allStepsValid true 9 maxCoeffAbs steps = true →
        totalMatmuls true steps ≤ cert.cheaperBudget →
        ∃ s : RatQ,
          qLe (qScaled spec.domainLo spec.domainScale hDom) s ∧
          qLe s (qScaled spec.domainHi spec.domainScale hDom) ∧
          qLt (qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps)
              (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))) := by
  simp only [checkPolyOptLowerBound, checkRBoundsWellFormed, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hDomEq⟩, hLoEq⟩, hHiEq⟩, _⟩, _⟩, _⟩, _⟩, hENEq⟩, hEDEq⟩,
    hDomS⟩, hDomLoPos⟩, hDomLoHi⟩, hEpsDenPos⟩, hEpsLt⟩,
    ⟨⟨⟨⟨hrS, hRlen⟩, hBase⟩, hRall⟩, hRmonoB⟩⟩, hTrans⟩, hGap⟩
  have hDom : 0 < spec.domainScale := by omega
  have hEps : 0 < spec.epsDen := by omega
  refine ⟨hDom, hEps, ?_⟩
  intro polyScale hPoly maxCoeffAbs steps hValid hbud
  let a := qScaled spec.domainLo spec.domainScale hDom
  let b := qScaled spec.domainHi spec.domainScale hDom
  let eps := qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps
  let r0 := qScaled (Int.ofNat (cert.rBounds.getD 0 0)) cert.rScale hrS
  let rB := qScaled (Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0)) cert.rScale hrS
  have haPos : qLt (qOfInt 0) a := by
    unfold qLt qOfInt a qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; omega
  have haLeB : qLe a b := by
    show spec.domainLo * Int.ofNat spec.domainScale ≤ spec.domainHi * Int.ofNat spec.domainScale
    exact Int.mul_le_mul_of_nonneg_right (by omega) (ofNat_nonneg _)
  have haLeR0B : qLe a (qMul r0 b) := by
    show spec.domainLo * Int.ofNat (cert.rScale * spec.domainScale) ≤
      Int.ofNat (cert.rBounds.getD 0 0) * spec.domainHi * Int.ofNat spec.domainScale
    rw [ofNat_mul_exp, ← hLoEq, ← hHiEq]
    have hm := Int.mul_le_mul_of_nonneg_right hBase (ofNat_nonneg spec.domainScale)
    rwa [Int.mul_assoc] at hm
  have hBaseInd : IndClaim (fun s => s) a b r0 :=
    Or.inr ⟨false, a, b, haPos, haLeB, haLeR0B, fun x hxl hxh δ hδ =>
      ⟨x, hxl, hxh, qLe_of_qEq_left (qEq_symm (qEq_trans (qAbs_congr (qSub_self x)) qAbs_zero)) (qLe_of_qLt hδ)⟩⟩
  have hRpos : ∀ j, j ≤ cert.cheaperBudget → 0 < cert.rBounds.getD j 0 ∧ cert.rBounds.getD j 0 ≤ cert.rScale := by
    intro j hj
    have h := list_all_getD_true
      (fun j' => decide (0 < cert.rBounds.getD j' 0) && decide (cert.rBounds.getD j' 0 ≤ cert.rScale))
      (cert.cheaperBudget + 1) j (by omega) hRall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hRmono := rBounds_mono hRlen hRmonoB
  have hFinal := indClaim_of_compose_from polyScale hPoly maxCoeffAbs a b cert hrS hRlen hRpos hRmono hTrans
    steps 0 (fun s => s) hValid (by omega) hBaseInd
  have h1mEpsPos : qLt (qOfInt 0) (qSub (qOfInt 1) eps) := by
    show (0 : Int) * Int.ofNat (1 * spec.epsDen) <
      (1 * Int.ofNat spec.epsDen - Int.ofNat spec.epsNum * 1) * Int.ofNat 1
    simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, Int.one_mul]
    have hlt := Int.ofNat_lt.mpr (show spec.epsNum < spec.epsDen by omega)
    exact Int.sub_pos_of_lt hlt
  rcases hFinal with hz | ⟨neg, m, M, hmPos, hmLeM, hmrM, hCov⟩
  · let δ := qHalf (qSub (qOfInt 1) eps)
    rcases hz δ (qHalf_pos h1mEpsPos) with ⟨s, hlo, hhi, hFs⟩
    refine ⟨s, hlo, hhi, ?_⟩
    have htri := qSub_tri (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 0)
    have h1 := qLe_of_qEq_left (qAbs_congr (qSub_zero_right _)) htri
    have h1abs : qEq (qAbs (qOfInt 1)) (qOfInt 1) := rfl
    have hswap := qAbs_sub_symm (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1)
    have h2 : qLe (qOfInt 1) (qAdd (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1)))
                                   (qAbs (evalComposedPolyQ polyScale hPoly steps s))) :=
      qLe_of_qEq_left h1abs (qLe_of_qEq_right (qAdd_congr (qEq_symm hswap) (qAbs_congr (qSub_zero_right _))) h1)
    have hδlt := qHalf_lt_self h1mEpsPos
    apply Classical.byContradiction
    intro hnot
    have hle : qLe (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))) eps := by
      cases qLt_or_qLe eps (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))) with
      | inl hl => exact absurd hl hnot
      | inr hr => exact hr
    have hbad : qLt (qOfInt 1) (qOfInt 1) := by
      have ha1 := qLe_trans h2 (qAdd_le_add hle hFs)
      have ha2 : qLt (qAdd eps δ) (qAdd eps (qSub (qOfInt 1) eps)) := qAdd_lt_add_left hδlt
      exact qLt_of_qLe_of_qLt ha1 (qLt_of_qEq_right (qAdd_sub_cancel (qOfInt 1) eps) ha2)
    exact qLt_irrefl _ hbad
  · cases neg
    · -- neg = false: either m < 1 - eps or M > 1 + eps
      let loTgt := qSub (qOfInt 1) eps
      let hiTgt := qAdd (qOfInt 1) eps
      cases qLt_or_qLe m loTgt with
      | inl hmlt =>
        let δ := qHalf (qSub loTgt m)
        have hdPos : qLt (qOfInt 0) δ := by
          apply qHalf_pos
          have := qAdd_lt_add_left (c := qNeg m) hmlt
          exact qLt_of_qEq_left (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel m))
            (qLt_of_qEq_right (qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg _ _))) this)
        rcases hCov m (qLe_refl m) hmLeM δ hdPos with ⟨s, hlo, hhi, hdist⟩
        refine ⟨s, hlo, hhi, ?_⟩
        have hFs_le : qLe (evalComposedPolyQ polyScale hPoly steps s) (qAdd m δ) := by
          have hb := (qLe_of_qAbs_le hdist).2
          have := qAdd_le_add_right (c := m) hb
          exact qLe_of_qEq_left qSub_eq_qAdd_sub (qLe_of_qEq_right (qAdd_comm _ _) this)
        have hlt_lo : qLt (evalComposedPolyQ polyScale hPoly steps s) loTgt :=
          qLt_of_qLe_of_qLt hFs_le (qLt_of_qEq_right (qAdd_sub_cancel loTgt m)
            (qAdd_lt_add_left (qHalf_lt_self (by
              have := qAdd_lt_add_left (c := qNeg m) hmlt
              exact qLt_of_qEq_left (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel m))
                (qLt_of_qEq_right (qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg _ _))) this)))))
        have hgt : qLt eps (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s)) := by
          have h1 := qAdd_lt_add_left (c := qNeg (evalComposedPolyQ polyScale hPoly steps s)) hlt_lo
          have h2 := qAdd_lt_add_right (c := eps) h1
          have eL : qEq (qAdd (qAdd (qNeg (evalComposedPolyQ polyScale hPoly steps s))
                                    (evalComposedPolyQ polyScale hPoly steps s)) eps) eps :=
            qEq_trans (qAdd_congr (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel _)) (qEq_refl _)) (qAdd_zero_left _)
          have eR : qEq (qAdd (qAdd (qNeg (evalComposedPolyQ polyScale hPoly steps s)) loTgt) eps)
              (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s)) := by
            apply qEq_trans (qAdd_assoc _ _ _)
            apply qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qAdd_comm _ _) (qAdd_sub_cancel (qOfInt 1) eps)))
            exact qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg _ _))
          exact qLt_of_qEq_left eL (qLt_of_qEq_right eR h2)
        have hle_abs : qLe (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s))
            (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))) :=
          qLe_of_qEq_right (qAbs_sub_symm _ _) (by
            have h0 : qLe (qOfInt 0) (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s)) :=
              qLe_of_qLt (qLt_of_qLe_of_qLt (by unfold qLe qOfInt eps qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _) hgt)
            exact qLe_of_qEq_right (qEq_symm (qAbs_of_nonneg h0)) (qLe_refl _))
        exact qLt_of_qLt_of_qLe hgt hle_abs
      | inr hlo_le_m =>
        cases qLt_or_qLe hiTgt M with
        | inl hMgt =>
          let δ := qHalf (qSub M hiTgt)
          have hdPos : qLt (qOfInt 0) δ := by
            apply qHalf_pos
            have := qAdd_lt_add_left (c := qNeg hiTgt) hMgt
            exact qLt_of_qEq_left (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel hiTgt))
              (qLt_of_qEq_right (qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg _ _))) this)
          rcases hCov M hmLeM (qLe_refl M) δ hdPos with ⟨s, hlo, hhi, hdist⟩
          refine ⟨s, hlo, hhi, ?_⟩
          have hM_le_Fs : qLe (qSub M δ) (evalComposedPolyQ polyScale hPoly steps s) := by
            have hb := (qLe_of_qAbs_le hdist).1
            have := qAdd_le_add_right (c := M) hb
            exact qLe_of_qEq_left (qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg M δ)))
              (qLe_of_qEq_right qSub_eq_qAdd_sub this)
          have hgt_hi : qLt hiTgt (evalComposedPolyQ polyScale hPoly steps s) :=
            qLt_of_qLt_of_qLe
              (by
                have hsubPos : qLt (qOfInt 0) (qSub M hiTgt) := by
                  have := qAdd_lt_add_left (c := qNeg hiTgt) hMgt
                  exact qLt_of_qEq_left (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel hiTgt))
                    (qLt_of_qEq_right (qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg _ _))) this)
                have hdiff_lt : qLt (qAdd hiTgt δ) M :=
                  qLt_of_qEq_right (qAdd_sub_cancel M hiTgt) (qAdd_lt_add_left (qHalf_lt_self hsubPos))
                have hshift := qAdd_lt_add_right (c := qNeg δ) hdiff_lt
                have eL : qEq (qAdd (qAdd hiTgt δ) (qNeg δ)) hiTgt :=
                  qEq_trans (qAdd_assoc _ _ _) (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_neg_cancel δ)) (qAdd_zero_right _))
                exact qLt_of_qEq_left eL (qLt_of_qEq_right (qEq_symm (qSub_eq_qAdd_qNeg M δ)) hshift))
              hM_le_Fs
          have hgt : qLt eps (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1)) := by
            have := qAdd_lt_add_right (c := qNeg (qOfInt 1)) hgt_hi
            have eL : qEq (qAdd hiTgt (qNeg (qOfInt 1))) eps := by
              apply qEq_trans (qAdd_comm _ _)
              apply qEq_trans (qEq_symm (qAdd_assoc _ _ _))
              exact qEq_trans (qAdd_congr (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel _)) (qEq_refl _)) (qAdd_zero_left _)
            exact qLt_of_qEq_left eL (qLt_of_qEq_right (qEq_symm (qSub_eq_qAdd_qNeg _ _)) this)
          have hle_abs : qLe (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))
              (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))) := by
            have h0 : qLe (qOfInt 0) (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1)) :=
              qLe_of_qLt (qLt_of_qLe_of_qLt (by unfold qLe qOfInt eps qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _) hgt)
            exact qLe_of_qEq_right (qEq_symm (qAbs_of_nonneg h0)) (qLe_refl _)
          exact qLt_of_qLt_of_qLe hgt hle_abs
        | inr hM_le_hi =>
          -- Impossible: 1 - eps ≤ m ≤ rB * M ≤ rB * (1 + eps) < 1 - eps
          exfalso
          have hrB_nn : qLe (qOfInt 0) rB := by
            unfold qLe qOfInt rB qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact ofNat_nonneg _
          have hstrict : qLt (qMul rB hiTgt) loTgt := by
            unfold qLt qMul loTgt hiTgt qAdd qSub rB eps qOfInt qScaled
            simp only [ofNat_one_eq, ofNat_mul_exp, Int.one_mul, Int.mul_one, Nat.one_mul]
            have hposD : 0 < Int.ofNat spec.epsDen := ofNat_pos hEps
            have hgapI : Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0) *
                (Int.ofNat spec.epsDen + Int.ofNat spec.epsNum) <
                Int.ofNat cert.rScale * (Int.ofNat spec.epsDen - Int.ofNat spec.epsNum) := by
              have hltN : cert.rBounds.getD cert.cheaperBudget 0 * (spec.epsDen + spec.epsNum) <
                  cert.rScale * (spec.epsDen - spec.epsNum) := by
                rw [← hENEq, ← hEDEq]; exact hGap
              have this : Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0 * (spec.epsDen + spec.epsNum)) <
                  Int.ofNat (cert.rScale * (spec.epsDen - spec.epsNum)) := Int.ofNat_lt.mpr hltN
              rw [ofNat_mul_exp, ofNat_mul_exp, ofNat_add_exp] at this
              have hsubNat : Int.ofNat (spec.epsDen - spec.epsNum) = Int.ofNat spec.epsDen - Int.ofNat spec.epsNum :=
                Int.ofNat_sub (show spec.epsNum ≤ spec.epsDen by omega)
              rw [hsubNat] at this; exact this
            have hm := Int.mul_lt_mul_of_pos_right hgapI hposD
            have eL : Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0) *
                (Int.ofNat spec.epsDen + Int.ofNat spec.epsNum) * Int.ofNat spec.epsDen =
                Int.ofNat (cert.rBounds.getD cert.cheaperBudget 0) *
                (Int.ofNat spec.epsDen + Int.ofNat spec.epsNum) * Int.ofNat spec.epsDen := rfl
            have eR : (Int.ofNat spec.epsDen - Int.ofNat spec.epsNum) *
                (Int.ofNat cert.rScale * Int.ofNat spec.epsDen) =
                Int.ofNat cert.rScale * (Int.ofNat spec.epsDen - Int.ofNat spec.epsNum) * Int.ofNat spec.epsDen := by
              simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
            rw [eR]; exact hm
          have hbad : qLt loTgt loTgt :=
            qLt_of_qLe_of_qLt (qLe_trans hlo_le_m (qLe_trans hmrM (qMul_le_mul_nonneg_left hrB_nn hM_le_hi))) hstrict
          exact qLt_irrefl _ hbad
    · -- neg = true: pick s with -F(s) ≥ m/2 > 0, so F(s) < 0 and |F(s) - 1| > 1 > eps
      let δ := qHalf m
      rcases hCov m (qLe_refl m) hmLeM δ (qHalf_pos hmPos) with ⟨s, hlo, hhi, hdist⟩
      refine ⟨s, hlo, hhi, ?_⟩
      have hnegFs : qLe (qSub m δ) (qNeg (evalComposedPolyQ polyScale hPoly steps s)) := by
        have hb := (qLe_of_qAbs_le hdist).1
        have := qAdd_le_add_right (c := m) hb
        exact qLe_of_qEq_left (qEq_trans (qAdd_comm _ _) (qEq_symm (qSub_eq_qAdd_qNeg m δ)))
          (qLe_of_qEq_right qSub_eq_qAdd_sub this)
      have hposNeg : qLt (qOfInt 0) (qNeg (evalComposedPolyQ polyScale hPoly steps s)) := by
        have h1 : qEq (qSub m δ) δ := by
          have := qHalf_add_self m
          apply qEq_trans (qSub_congr (qEq_symm this) (qEq_refl δ))
          apply qEq_trans (qSub_eq_qAdd_qNeg _ _)
          apply qEq_trans (qAdd_assoc _ _ _)
          exact qEq_trans (qAdd_congr (qEq_refl _) (qAdd_neg_cancel δ)) (qAdd_zero_right _)
        exact qLt_of_qLt_of_qLe (qLt_of_qEq_right (qEq_symm h1) (qHalf_pos hmPos)) hnegFs
      have hFsNeg : qLt (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 0) :=
        qLt_of_qEq_left (qNeg_neg _) (qLt_of_qEq_right qNeg_zero (qNeg_lt_qNeg hposNeg))
      have hepsLt1 : qLt eps (qOfInt 1) := by
        show Int.ofNat spec.epsNum * Int.ofNat 1 < (1 : Int) * Int.ofNat spec.epsDen
        simp only [ofNat_one_eq, Int.mul_one, Int.one_mul]
        exact Int.ofNat_lt.mpr (by omega)
      have h1lt : qLt (qOfInt 1) (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s)) := by
        have := qAdd_lt_add_left (c := qOfInt 1) hposNeg
        exact qLt_of_qEq_left (qAdd_zero_right _) (qLt_of_qEq_right (qEq_symm (qSub_eq_qAdd_qNeg _ _)) this)
      have hle_abs : qLe (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s))
          (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1))) := by
        have h0 : qLe (qOfInt 0) (qSub (qOfInt 1) (evalComposedPolyQ polyScale hPoly steps s)) :=
          qLe_of_qLt (qLt_of_qLt_of_qLe (by unfold qLt qOfInt; decide) (qLe_of_qLt h1lt))
        exact qLe_of_qEq_right (qAbs_sub_symm _ _)
          (qLe_of_qEq_right (qEq_symm (qAbs_of_nonneg h0)) (qLe_refl _))
      exact qLt_of_qLt_of_qLe (qLt_of_qLt_of_qLe hepsLt1 (qLe_of_qLt h1lt)) hle_abs

/-- Negation form of `checkPolyOptLowerBound_sound_exists_counterexample`: no valid
    odd-polynomial schedule of cost `≤ cert.cheaperBudget` can achieve `|F(s) - 1| ≤ eps`
    for all rational `s ∈ [domainLo / domainScale, domainHi / domainScale]`. -/
theorem checkPolyOptLowerBound_sound_eval
    (spec : PolyApproxSpec) (cert : PolyOptLowerBoundCert)
    (hcert : checkPolyOptLowerBound spec cert = true) :
    ∃ (hDom : 0 < spec.domainScale) (hEps : 0 < spec.epsDen),
      ∀ (polyScale : Nat) (hPoly : 0 < polyScale) (maxCoeffAbs : Nat) (steps : List (List Int)),
        allStepsValid true 9 maxCoeffAbs steps = true →
        totalMatmuls true steps ≤ cert.cheaperBudget →
        ¬ (∀ s : RatQ,
          qLe (qScaled spec.domainLo spec.domainScale hDom) s →
          qLe s (qScaled spec.domainHi spec.domainScale hDom) →
          qLe (qAbs (qSub (evalComposedPolyQ polyScale hPoly steps s) (qOfInt 1)))
              (qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps)) := by
  rcases checkPolyOptLowerBound_sound_exists_counterexample spec cert hcert with ⟨hDom, hEps, hEx⟩
  refine ⟨hDom, hEps, ?_⟩
  intro polyScale hPoly maxCoeffAbs steps hValid hbud hAll
  rcases hEx polyScale hPoly maxCoeffAbs steps hValid hbud with ⟨s, hlo, hhi, hlt⟩
  exact qLt_irrefl _ (qLt_of_qLt_of_qLe hlt (hAll s hlo hhi))

/-- Master end-to-end soundness theorem against `CertifiedPolyApprox.checkPolyApproxSchedule`:
    for ANY valid schedule accepted by `checkPolyApproxSchedule` (with ANY `polyScale ≥ 1`,
    ANY `maxSteps`, `maxMatmuls`, `maxCoeffAbs`, `workScale`, `maxIntervals`, and ANY covering
    partition `intervals`), the exact matmul cost satisfies `cert.cheaperBudget < expectedCost`
    (equivalently `cert.cheaperBudget + 1 ≤ expectedCost`). -/
theorem checkPolyOptLowerBound_sound
    (spec : PolyApproxSpec) (cert : PolyOptLowerBoundCert)
    (hcert : checkPolyOptLowerBound spec cert = true) :
    ∀ (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
      (steps : List (List Int)) (intervals : List (Int × Int)),
      checkPolyApproxSchedule
        { spec with
          maxSteps := maxSteps
          maxMatmuls := maxMatmuls
          maxCoeffAbs := maxCoeffAbs
          workScale := workScale
          maxIntervals := maxIntervals }
        polyScale steps intervals expectedCost = true →
      cert.cheaperBudget < expectedCost := by
  intro polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  have hcert_copy := hcert
  simp only [checkPolyOptLowerBound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert_copy
  rcases hcert_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSpecOdd⟩, _⟩, hSpecDeg⟩, _⟩, _⟩, _⟩, hTgtSEq⟩, hTgtCEq⟩, hTgtS1⟩, hTgtC1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  let spec' : PolyApproxSpec :=
    { spec with
      maxSteps := maxSteps
      maxMatmuls := maxMatmuls
      maxCoeffAbs := maxCoeffAbs
      workScale := workScale
      maxIntervals := maxIntervals }
  have hMeta := hchk
  simp only [checkPolyApproxSchedule, checkPolyApproxMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta
  have hValidRaw : allStepsValid spec'.oddOnly spec'.maxDegree spec'.maxCoeffAbs steps = true :=
    hMeta.1.1.1.1.1.2
  have hValid : allStepsValid true 9 maxCoeffAbs steps = true := by
    have ho : spec'.oddOnly = true := hSpecOdd
    have hd : spec'.maxDegree = 9 := hSpecDeg
    rw [ho, hd] at hValidRaw; exact hValidRaw
  rcases checkPolyApproxSchedule_sound spec' polyScale steps intervals expectedCost hchk with
    ⟨hDom', hTgt', hEps', hPoly', hCost', _, _, hBound⟩
  have hCost : totalMatmuls true steps = expectedCost := by
    have ho : spec'.oddOnly = true := hSpecOdd
    rw [ho] at hCost'; exact hCost'
  rcases checkPolyOptLowerBound_sound_eval spec cert hcert with ⟨hDom, hEps, hNotAll⟩
  apply Classical.byContradiction
  intro hnot
  have hle : totalMatmuls true steps ≤ cert.cheaperBudget := by omega
  apply hNotAll polyScale hPoly' maxCoeffAbs steps hValid hle
  intro s hlo hhi
  have hb := hBound s hlo hhi
  have htgt1 : qEq (evalPolyQ spec'.targetScale hTgt' spec'.targetCoeffs s) (qOfInt 1) := by
    have hs1 : spec.targetScale = 1 := by change spec.targetScale = 1; omega
    have hc1 : spec.targetCoeffs = [1] := by rw [← hTgtCEq, hTgtC1]
    unfold evalPolyQ
    simp only [spec', hc1, hs1, List.length_singleton, finSumQ]
    exact qEq_trans (qAdd_zero_left _) (qMul_one_right _)
  exact qLe_of_qEq_left (qAbs_congr (qSub_congr (qEq_refl _) htgt1)) hb

/-- Metadata-binding wrapper for `checkPolyOptLowerBound_sound`. -/
theorem checkPolyOptLowerBoundFor_sound
    (expectedRaceId expectedCaseId : String) (expectedSpecVersion : Nat)
    (spec : PolyApproxSpec) (cert : PolyOptLowerBoundCert)
    (hcert : checkPolyOptLowerBoundFor expectedRaceId expectedCaseId expectedSpecVersion spec cert = true) :
    cert.raceId = expectedRaceId ∧
    cert.caseId = expectedCaseId ∧
    cert.specVersion = expectedSpecVersion ∧
    ∀ (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
      (steps : List (List Int)) (intervals : List (Int × Int)),
      checkPolyApproxSchedule
        { spec with
          maxSteps := maxSteps
          maxMatmuls := maxMatmuls
          maxCoeffAbs := maxCoeffAbs
          workScale := workScale
          maxIntervals := maxIntervals }
        polyScale steps intervals expectedCost = true →
      cert.cheaperBudget < expectedCost := by
  simp only [checkPolyOptLowerBoundFor, Bool.and_eq_true, beq_iff_eq] at hcert
  exact ⟨hcert.1.1.1, hcert.1.1.2, hcert.1.2, checkPolyOptLowerBound_sound spec cert hcert.2⟩

/-! ## Concrete Verified Optimality Certificates: ML061 (v1) & ML062 (v1) -/

def ml061_1_spec : PolyApproxSpec :=
  { domainScale := 10000
    domainLo := 2500
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 20
    oddOnly := true
    maxSteps := 16
    maxDegree := 9
    maxMatmuls := 16
    maxCoeffAbs := 1000000000000
    workScale := 100000000
    maxIntervals := 256 }

def ml061_1_cert : PolyOptLowerBoundCert :=
  { raceId := "ML061"
    caseId := "ML061-1"
    specVersion := 1
    domainScale := 10000
    domainLo := 2500
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 20
    oddOnly := true
    maxDegree := 9
    cheaperBudget := 4
    rScale := 1000000
    rBounds := [250000, 250000, 539950, 732232, 871607]
    transitions := [
      { budget := 2, stepCost := 2, xScale := 10000, nodeNums := [2500, 6614, 10000], weights := [62011766076, (-39062500000), 10332995981] },
      { budget := 3, stepCost := 2, xScale := 10000, nodeNums := [2500, 6614, 10000], weights := [62011766076, (-39062500000), 10332995981] },
      { budget := 3, stepCost := 3, xScale := 10000, nodeNums := [2500, 4866, 8482, 10000], weights := [(-13613328974942810029467716), 11693290943826719970703125, (-4841260524978341064453125), 1819734047756249460491929] },
      { budget := 4, stepCost := 2, xScale := 10000, nodeNums := [5400, 7813, 10000], weights := [563650524450, (-708400000000), 249101636797] },
      { budget := 4, stepCost := 3, xScale := 10000, nodeNums := [2500, 4866, 8482, 10000], weights := [(-13613328974942810029467716), 11693290943826719970703125, (-4841260524978341064453125), 1819734047756249460491929] },
      { budget := 4, stepCost := 4, xScale := 10000, nodeNums := [2500, 4048, 6904, 9165, 10000], weights := [12687119916037390699111602724755265476608, (-13376199650248543542827096042755126953125), 5706983063394972760092388404296875000000, (-3464813431026311971830553313280000000000), 1478306041978988479973424954213016521473] }
    ] }

def ml061_2_spec : PolyApproxSpec :=
  { domainScale := 10000
    domainLo := 1500
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 2
    epsDen := 25
    oddOnly := true
    maxSteps := 16
    maxDegree := 9
    maxMatmuls := 18
    maxCoeffAbs := 1000000000000
    workScale := 100000000
    maxIntervals := 256 }

def ml061_2_cert : PolyOptLowerBoundCert :=
  { raceId := "ML061"
    caseId := "ML061-2"
    specVersion := 1
    domainScale := 10000
    domainLo := 1500
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 2
    epsDen := 25
    oddOnly := true
    maxDegree := 9
    cheaperBudget := 4
    rScale := 1000000
    rBounds := [150000, 150000, 352998, 521620, 690853]
    transitions := [
      { budget := 2, stepCost := 2, xScale := 10000, nodeNums := [1500, 6252, 10000], weights := [583371515, (-224609375), 52920054] },
      { budget := 3, stepCost := 2, xScale := 10000, nodeNums := [1500, 6252, 10000], weights := [583371515, (-224609375), 52920054] },
      { budget := 3, stepCost := 3, xScale := 10000, nodeNums := [1500, 4331, 8354, 10000], weights := [(-32492228456631861752220), 17919774507986000000000, (-6106254494924937500000), 2213944934146335450333] },
      { budget := 4, stepCost := 2, xScale := 10000, nodeNums := [3530, 7018, 10000], weights := [168630298375, (-146312984375), 43155957108] },
      { budget := 4, stepCost := 3, xScale := 10000, nodeNums := [1500, 4331, 8354, 10000], weights := [(-32492228456631861752220), 17919774507986000000000, (-6106254494924937500000), 2213944934146335450333] },
      { budget := 4, stepCost := 4, xScale := 10000, nodeNums := [1500, 3416, 6649, 9104, 10000], weights := [313470647249398194768807139557166054716641280, (-222397452583448017860421717963588369850000000), 74777500526814669787266223462652313600000000, (-42324929181013580072304825637344241701953125), 17763428141211803042071989202707553266081933] }
    ] }

def ml061_3_spec : PolyApproxSpec :=
  { domainScale := 10000
    domainLo := 800
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 10
    oddOnly := true
    maxSteps := 16
    maxDegree := 9
    maxMatmuls := 20
    maxCoeffAbs := 1000000000000
    workScale := 100000000
    maxIntervals := 256 }

def ml061_3_cert : PolyOptLowerBoundCert :=
  { raceId := "ML061"
    caseId := "ML061-3"
    specVersion := 1
    domainScale := 10000
    domainLo := 800
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 10
    oddOnly := true
    maxDegree := 9
    cheaperBudget := 6
    rScale := 1000000
    rBounds := [80000, 80000, 198236, 309676, 448392, 635735, 816072]
    transitions := [
      { budget := 2, stepCost := 2, xScale := 10000, nodeNums := [800, 6018, 10000], weights := [399843918925, (-82800000000), 17841526486] },
      { budget := 3, stepCost := 2, xScale := 10000, nodeNums := [800, 6018, 10000], weights := [399843918925, (-82800000000), 17841526486] },
      { budget := 3, stepCost := 3, xScale := 10000, nodeNums := [800, 3998, 8278, 10000], weights := [(-260028221229511861593775), 79504603374112770000000, (-23167163679931770000000), 8194095363638182687502] },
      { budget := 4, stepCost := 2, xScale := 10000, nodeNums := [1983, 6423, 10000], weights := [15721649626375, (-7937594621375), 1980713904399] },
      { budget := 4, stepCost := 3, xScale := 10000, nodeNums := [800, 3998, 8278, 10000], weights := [(-260028221229511861593775), 79504603374112770000000, (-23167163679931770000000), 8194095363638182687502] },
      { budget := 4, stepCost := 4, xScale := 10000, nodeNums := [800, 3030, 6504, 9071, 10000], weights := [679021431006410779811528074139120157918175, (-275543153700717181068516697781932492800000), 75736948640598363130624493941171368750000, (-40888445702661614710092864899481600000000), 16998458791843618802205380387777833809946] },
      { budget := 5, stepCost := 2, xScale := 10000, nodeNums := [3097, 6845, 10000], weights := [30315349906250, (-23332950527250), 6582740769937] },
      { budget := 5, stepCost := 3, xScale := 10000, nodeNums := [1983, 4581, 8412, 10000], weights := [(-162822633680513445188111524000), 115052089013080560685491180000, (-43206623919339664003115126500), 15927778322902136690199450063] },
      { budget := 5, stepCost := 4, xScale := 10000, nodeNums := [800, 3030, 6504, 9071, 10000], weights := [679021431006410779811528074139120157918175, (-275543153700717181068516697781932492800000), 75736948640598363130624493941171368750000, (-40888445702661614710092864899481600000000), 16998458791843618802205380387777833809946] },
      { budget := 5, stepCost := 5, xScale := 10000, nodeNums := [800, 2476, 5294, 7774, 9424, 10000], weights := [(-3977844299640063156364698131188972636229355865708900), 1998023018516661136936709765217059036068709863219200, (-556908258254384594614519863126126340517838643200000), 272909703069478865636588696291587684292850553651200, (-189062003969354663324913380265830547341227775747625), 84356305880857923964087645231783720282990720289837] },
      { budget := 6, stepCost := 2, xScale := 10000, nodeNums := [4484, 7415, 10000], weights := [55634466937500, (-59707258016000), 19326436844089] },
      { budget := 6, stepCost := 3, xScale := 10000, nodeNums := [3097, 5213, 8569, 10000], weights := [(-283859789872607639808137625), 288949953291528461587263000, (-132702461844828558246029375), 50994505827506390584162592] },
      { budget := 6, stepCost := 4, xScale := 10000, nodeNums := [1983, 3711, 6765, 9132, 10000], weights := [26433575501333928366598305418629771978036790625, (-23484271170764553612200787347322397900465640625), 8913503414538882365511537088361358009777374000, (-5217113600144051340934673463173092998422850000), 2207518089272201614664257186370267910163456764] },
      { budget := 6, stepCost := 5, xScale := 10000, nodeNums := [800, 2476, 5294, 7774, 9424, 10000], weights := [(-3977844299640063156364698131188972636229355865708900), 1998023018516661136936709765217059036068709863219200, (-556908258254384594614519863126126340517838643200000), 272909703069478865636588696291587684292850553651200, (-189062003969354663324913380265830547341227775747625), 84356305880857923964087645231783720282990720289837] }
    ] }

def ml062_1_spec : PolyApproxSpec :=
  { domainScale := 10000
    domainLo := 2000
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 50
    oddOnly := true
    maxSteps := 16
    maxDegree := 9
    maxMatmuls := 18
    maxCoeffAbs := 1000000000000
    workScale := 100000000
    maxIntervals := 256 }

def ml062_1_cert : PolyOptLowerBoundCert :=
  { raceId := "ML062"
    caseId := "ML062-1"
    specVersion := 1
    domainScale := 10000
    domainLo := 2000
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 50
    oddOnly := true
    maxDegree := 9
    cheaperBudget := 5
    rScale := 1000000
    rBounds := [200000, 200000, 451576, 639309, 799544, 931601]
    transitions := [
      { budget := 2, stepCost := 2, xScale := 10000, nodeNums := [2000, 6429, 10000], weights := [628627180685, (-320000000000), 80002563863] },
      { budget := 3, stepCost := 2, xScale := 10000, nodeNums := [2000, 6429, 10000], weights := [628627180685, (-320000000000), 80002563863] },
      { budget := 3, stepCost := 3, xScale := 10000, nodeNums := [2000, 4591, 8415, 10000], weights := [(-204914326909346170403198835), 145867494253093250000000000, (-55001626660707164880000000), 20298967605259202252159767] },
      { budget := 4, stepCost := 2, xScale := 10000, nodeNums := [4516, 7429, 10000], weights := [2920115661500, (-3153504736000), 1024014435641] },
      { budget := 4, stepCost := 3, xScale := 10000, nodeNums := [2000, 4591, 8415, 10000], weights := [(-204914326909346170403198835), 145867494253093250000000000, (-55001626660707164880000000), 20298967605259202252159767] },
      { budget := 4, stepCost := 4, xScale := 10000, nodeNums := [2000, 3722, 6770, 9133, 10000], weights := [516163130398354829882479698682152723652305, (-461586033001302571635674609715975000000000), 175959760909783926099734808303875320000000, (-103152357774139775705681311769600000000000), 43653985622611990368780426817307438629539] },
      { budget := 5, stepCost := 2, xScale := 10000, nodeNums := [6394, 8262, 10000], weights := [296909600625, (-427980739375), 163753688232] },
      { budget := 5, stepCost := 3, xScale := 10000, nodeNums := [4516, 6102, 8804, 10000], weights := [(-177032689616230058301987625), 235651650548521539739520000, (-134397067543602191529766375), 54476503731369020202928824] },
      { budget := 5, stepCost := 4, xScale := 10000, nodeNums := [2000, 3722, 6770, 9133, 10000], weights := [516163130398354829882479698682152723652305, (-461586033001302571635674609715975000000000), 175959760909783926099734808303875320000000, (-103152357774139775705681311769600000000000), 43653985622611990368780426817307438629539] },
      { budget := 5, stepCost := 5, xScale := 10000, nodeNums := [2000, 3237, 5652, 7918, 9458, 10000], weights := [(-1359055979148962400139007300880124034406830193727778145548569555), 1425711809366595646754778798156478950105427785647336325120000000, (-580652819153503798386036365060089667469210581284751399560000000), 318070595838666068078332521705928926239398543125299826920000000, (-228718958079631886627490229897253191221129359131308926360000000), 102967349290045861688923885494802795246425266493433931295713911] }
    ] }

def ml062_2_spec : PolyApproxSpec :=
  { domainScale := 10000
    domainLo := 1200
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 50
    oddOnly := true
    maxSteps := 16
    maxDegree := 9
    maxMatmuls := 20
    maxCoeffAbs := 1000000000000
    workScale := 100000000
    maxIntervals := 256 }

def ml062_2_cert : PolyOptLowerBoundCert :=
  { raceId := "ML062"
    caseId := "ML062-2"
    specVersion := 1
    domainScale := 10000
    domainLo := 1200
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 50
    oddOnly := true
    maxDegree := 9
    cheaperBudget := 6
    rScale := 1000000
    rBounds := [120000, 120000, 289003, 437769, 602051, 790103, 924173]
    transitions := [
      { budget := 2, stepCost := 2, xScale := 10000, nodeNums := [1200, 6149, 10000], weights := [41385830525, (-12800000000), 2904420337] },
      { budget := 3, stepCost := 2, xScale := 10000, nodeNums := [1200, 6149, 10000], weights := [41385830525, (-12800000000), 2904420337] },
      { budget := 3, stepCost := 3, xScale := 10000, nodeNums := [1200, 4183, 8320, 10000], weights := [(-7811293081986840225), 3508060160000000000, (-1120017162473790625), 401787884088614627] },
      { budget := 4, stepCost := 2, xScale := 10000, nodeNums := [2891, 6764, 10000], weights := [61155921376000, (-44156227671500), 12187095527201] },
      { budget := 4, stepCost := 3, xScale := 10000, nodeNums := [1200, 4183, 8320, 10000], weights := [(-7811293081986840225), 3508060160000000000, (-1120017162473790625), 401787884088614627] },
      { budget := 4, stepCost := 4, xScale := 10000, nodeNums := [1200, 3244, 6583, 9089, 10000], weights := [247115818588885156469894365366548215516325, (-144766721957922346134464115701520120000000), 44828866022737331782315393517068800000000, (-24856068928365248112748856479444480000000), 10389264918706978807012047391468037898041] },
      { budget := 5, stepCost := 2, xScale := 10000, nodeNums := [4378, 7370, 10000], weights := [159414984375, (-167560313375), 53700070798] },
      { budget := 5, stepCost := 3, xScale := 10000, nodeNums := [2891, 5091, 8538, 10000], weights := [(-96420024732046527375104700), 93050144118605170112644700, (-41264176390688760917555000), 15734554581622823031203811] },
      { budget := 5, stepCost := 4, xScale := 10000, nodeNums := [1200, 3244, 6583, 9089, 10000], weights := [247115818588885156469894365366548215516325, (-144766721957922346134464115701520120000000), 44828866022737331782315393517068800000000, (-24856068928365248112748856479444480000000), 10389264918706978807012047391468037898041] },
      { budget := 5, stepCost := 5, xScale := 10000, nodeNums := [1200, 2710, 5399, 7815, 9434, 10000], weights := [(-13032017776141620862087577276240139128210660875218265048509975), 9283525168145354412703941868083052234225325872026727663840000, (-2981470090226350944183090974958228306087873241173600000000000), 1515139868968060038535404440007734568959941116255381411840000, (-1061743522933727605162364492286096627415971954725212500000000), 475269546219950034966947936434915995029092716350760148067597] },
      { budget := 6, stepCost := 2, xScale := 10000, nodeNums := [6021, 8092, 10000], weights := [77592245920000, (-106617792427500), 39556826363901] },
      { budget := 6, stepCost := 3, xScale := 10000, nodeNums := [4378, 6012, 8779, 10000], weights := [(-95079108755024084633895916000), 124002951973584938693537026500, (-69339053408789535227143040000), 27947814074006612086074046509] },
      { budget := 6, stepCost := 4, xScale := 10000, nodeNums := [2891, 4314, 7018, 9193, 10000], weights := [353955937867665659780004623147864450946631976000, (-411902899670939729326213996445256230058703420875), 190286761454220381442166180686135910324265618275, (-118840140330560755810671911480253101724185246400), 51072741097813896109567844132702419428127237614] },
      { budget := 6, stepCost := 5, xScale := 10000, nodeNums := [1200, 2710, 5399, 7815, 9434, 10000], weights := [(-13032017776141620862087577276240139128210660875218265048509975), 9283525168145354412703941868083052234225325872026727663840000, (-2981470090226350944183090974958228306087873241173600000000000), 1515139868968060038535404440007734568959941116255381411840000, (-1061743522933727605162364492286096627415971954725212500000000), 475269546219950034966947936434915995029092716350760148067597] }
    ] }

def ml062_3_spec : PolyApproxSpec :=
  { domainScale := 10000
    domainLo := 600
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 20
    oddOnly := true
    maxSteps := 16
    maxDegree := 9
    maxMatmuls := 24
    maxCoeffAbs := 1000000000000
    workScale := 100000000
    maxIntervals := 256 }

def ml062_3_cert : PolyOptLowerBoundCert :=
  { raceId := "ML062"
    caseId := "ML062-3"
    specVersion := 1
    domainScale := 10000
    domainLo := 600
    domainHi := 10000
    targetScale := 1
    targetCoeffs := [1]
    epsNum := 1
    epsDen := 20
    oddOnly := true
    maxDegree := 9
    cheaperBudget := 7
    rScale := 1000000
    rBounds := [60000, 60000, 150641, 238647, 354448, 523454, 713204, 863279]
    transitions := [
      { budget := 2, stepCost := 2, xScale := 10000, nodeNums := [600, 5954, 10000], weights := [800687519450, (-124550000000), 26115818833] },
      { budget := 3, stepCost := 2, xScale := 10000, nodeNums := [600, 5954, 10000], weights := [800687519450, (-124550000000), 26115818833] },
      { budget := 3, stepCost := 3, xScale := 10000, nodeNums := [600, 3910, 8259, 10000], weights := [(-1111650745371564346626482350), 257243627538793923015600000, (-71401994588364440000000000), 25087693685155627894489341] },
      { budget := 4, stepCost := 2, xScale := 10000, nodeNums := [1507, 6254, 10000], weights := [634650541560000, (-245462548595000), 57870441278221] },
      { budget := 4, stepCost := 3, xScale := 10000, nodeNums := [600, 3910, 8259, 10000], weights := [(-1111650745371564346626482350), 257243627538793923015600000, (-71401994588364440000000000), 25087693685155627894489341] },
      { budget := 4, stepCost := 4, xScale := 10000, nodeNums := [600, 2931, 6468, 9062, 10000], weights := [8050182006906778041333895273423854689727150, (-2491928618870144310131323505525017600000000), 642807614412628496375807002799261548750000, (-342311403459564456330726300926058120000000), 141807986589401813690489407552582875788871] },
      { budget := 5, stepCost := 2, xScale := 10000, nodeNums := [2387, 6572, 10000], weights := [2007244832000, (-1210211964500), 316221961671] },
      { budget := 5, stepCost := 3, xScale := 10000, nodeNums := [1507, 4334, 8354, 10000], weights := [(-12546341523592041573961280000), 6949007510749759457935951375, (-2370240187191603158715017625), 859132464826240194917049294] },
      { budget := 5, stepCost := 4, xScale := 10000, nodeNums := [600, 2931, 6468, 9062, 10000], weights := [8050182006906778041333895273423854689727150, (-2491928618870144310131323505525017600000000), 642807614412628496375807002799261548750000, (-342311403459564456330726300926058120000000), 141807986589401813690489407552582875788871] },
      { budget := 5, stepCost := 5, xScale := 10000, nodeNums := [600, 2368, 5248, 7756, 9419, 10000], weights := [(-24160992284369293832659554543605198003542062928656507632947200), 9332822808139085555131583437370739494161466568210003998906250, (-2406411176677346809460812104822713817211235092362833557890625), 1159268659276258389927890482996733126569743971819692032000000, (-798281148919739517505521951362268031530566881030176768000000), 355303923647930420419827774633735025198692189538246919976832] },
      { budget := 6, stepCost := 2, xScale := 10000, nodeNums := [3545, 7024, 10000], weights := [2118213632000, (-1844939859375), 544979024681] },
      { budget := 6, stepCost := 3, xScale := 10000, nodeNums := [2387, 4802, 8466, 10000], weights := [(-16465114984651302926656000), 13613861943189266733016625, (-5519343077195181384005625), 2065522290870220683097366] },
      { budget := 6, stepCost := 4, xScale := 10000, nodeNums := [1507, 3420, 6650, 9105, 10000], weights := [13758515539511357689552543218750000000, (-9799566703049238512719161584220897500), 3300042583153217119886334807337111200, (-1868634884135648216857601051250960000), 784907264847096284258818109022742077] },
      { budget := 6, stepCost := 5, xScale := 10000, nodeNums := [600, 2368, 5248, 7756, 9419, 10000], weights := [(-24160992284369293832659554543605198003542062928656507632947200), 9332822808139085555131583437370739494161466568210003998906250, (-2406411176677346809460812104822713817211235092362833557890625), 1159268659276258389927890482996733126569743971819692032000000, (-798281148919739517505521951362268031530566881030176768000000), 355303923647930420419827774633735025198692189538246919976832] },
      { budget := 7, stepCost := 2, xScale := 10000, nodeNums := [5235, 7740, 10000], weights := [82750713600, (-101342305900), 35118946197] },
      { budget := 7, stepCost := 3, xScale := 10000, nodeNums := [3545, 5485, 8639, 10000], weights := [(-6197642125207219152125), 6979138664604877995750, (-3447020491504715234375), 1346887578461107099736] },
      { budget := 7, stepCost := 4, xScale := 10000, nodeNums := [2387, 3972, 6872, 9157, 10000], weights := [21749368215062670079477404217135211520, (-22186233235637463140029434921622137936), 9231823835425091223560239647763050086, (-5557562109108770865262330571378129920), 2365747931866519803738554582506323747] },
      { budget := 7, stepCost := 5, xScale := 10000, nodeNums := [1507, 2904, 5490, 7852, 9442, 10000], weights := [(-248115180573335192995663141204698127782553196752277747061564756731002880000), 211890133755067182229110716392479422219830837052383977646693303170991218750, (-75036438806983622261271410305218540188366149416607313196193826628738516000), 39263726705090591914946475273151513265562373398876649341616109107600370000, (-27775937441480233537314271037769977169945775067406751922964247511137740000), 12449229698372616220866849926120806435348132926120874420914358046412172959] }
    ] }

theorem ml061_1_cert_valid :
    checkPolyOptLowerBoundFor "ML061" "ML061-1" 1 ml061_1_spec ml061_1_cert = true := by rfl

theorem ml061_2_cert_valid :
    checkPolyOptLowerBoundFor "ML061" "ML061-2" 1 ml061_2_spec ml061_2_cert = true := by rfl

theorem ml061_3_cert_valid :
    checkPolyOptLowerBoundFor "ML061" "ML061-3" 1 ml061_3_spec ml061_3_cert = true := by rfl

theorem ml062_1_cert_valid :
    checkPolyOptLowerBoundFor "ML062" "ML062-1" 1 ml062_1_spec ml062_1_cert = true := by rfl

theorem ml062_2_cert_valid :
    checkPolyOptLowerBoundFor "ML062" "ML062-2" 1 ml062_2_spec ml062_2_cert = true := by rfl

theorem ml062_3_cert_valid :
    checkPolyOptLowerBoundFor "ML062" "ML062-3" 1 ml062_3_spec ml062_3_cert = true := by rfl

theorem ml061_1_lower_bound_5
    (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int))
    (hchk : checkPolyApproxSchedule
      { ml061_1_spec with
        maxSteps := maxSteps
        maxMatmuls := maxMatmuls
        maxCoeffAbs := maxCoeffAbs
        workScale := workScale
        maxIntervals := maxIntervals }
      polyScale steps intervals expectedCost = true) :
    5 ≤ expectedCost := by
  have h := (checkPolyOptLowerBoundFor_sound "ML061" "ML061-1" 1 ml061_1_spec ml061_1_cert ml061_1_cert_valid).2.2.2
    polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  exact h

theorem ml061_2_lower_bound_5
    (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int))
    (hchk : checkPolyApproxSchedule
      { ml061_2_spec with
        maxSteps := maxSteps
        maxMatmuls := maxMatmuls
        maxCoeffAbs := maxCoeffAbs
        workScale := workScale
        maxIntervals := maxIntervals }
      polyScale steps intervals expectedCost = true) :
    5 ≤ expectedCost := by
  have h := (checkPolyOptLowerBoundFor_sound "ML061" "ML061-2" 1 ml061_2_spec ml061_2_cert ml061_2_cert_valid).2.2.2
    polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  exact h

theorem ml061_3_lower_bound_7
    (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int))
    (hchk : checkPolyApproxSchedule
      { ml061_3_spec with
        maxSteps := maxSteps
        maxMatmuls := maxMatmuls
        maxCoeffAbs := maxCoeffAbs
        workScale := workScale
        maxIntervals := maxIntervals }
      polyScale steps intervals expectedCost = true) :
    7 ≤ expectedCost := by
  have h := (checkPolyOptLowerBoundFor_sound "ML061" "ML061-3" 1 ml061_3_spec ml061_3_cert ml061_3_cert_valid).2.2.2
    polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  exact h

theorem ml062_1_lower_bound_6
    (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int))
    (hchk : checkPolyApproxSchedule
      { ml062_1_spec with
        maxSteps := maxSteps
        maxMatmuls := maxMatmuls
        maxCoeffAbs := maxCoeffAbs
        workScale := workScale
        maxIntervals := maxIntervals }
      polyScale steps intervals expectedCost = true) :
    6 ≤ expectedCost := by
  have h := (checkPolyOptLowerBoundFor_sound "ML062" "ML062-1" 1 ml062_1_spec ml062_1_cert ml062_1_cert_valid).2.2.2
    polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  exact h

theorem ml062_2_lower_bound_7
    (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int))
    (hchk : checkPolyApproxSchedule
      { ml062_2_spec with
        maxSteps := maxSteps
        maxMatmuls := maxMatmuls
        maxCoeffAbs := maxCoeffAbs
        workScale := workScale
        maxIntervals := maxIntervals }
      polyScale steps intervals expectedCost = true) :
    7 ≤ expectedCost := by
  have h := (checkPolyOptLowerBoundFor_sound "ML062" "ML062-2" 1 ml062_2_spec ml062_2_cert ml062_2_cert_valid).2.2.2
    polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  exact h

theorem ml062_3_lower_bound_8
    (polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost : Nat)
    (steps : List (List Int)) (intervals : List (Int × Int))
    (hchk : checkPolyApproxSchedule
      { ml062_3_spec with
        maxSteps := maxSteps
        maxMatmuls := maxMatmuls
        maxCoeffAbs := maxCoeffAbs
        workScale := workScale
        maxIntervals := maxIntervals }
      polyScale steps intervals expectedCost = true) :
    8 ≤ expectedCost := by
  have h := (checkPolyOptLowerBoundFor_sound "ML062" "ML062-3" 1 ml062_3_spec ml062_3_cert ml062_3_cert_valid).2.2.2
    polyScale maxSteps maxMatmuls maxCoeffAbs workScale maxIntervals expectedCost steps intervals hchk
  exact h

end RaceToZero.Families.PolyApproxLowerBound
