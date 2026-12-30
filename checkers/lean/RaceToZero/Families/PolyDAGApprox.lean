-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 17: General Polynomial DAG Approximation (`PolyDAGApprox`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `axiom`,
ZERO `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
for arbitrary bounded multi-output exact-rational polynomial DAGs:
- `var` (input variable `x`)
- `const num den` (exact rational constant `num / den`, `den > 0`)
- `lincomb terms` (exact rational linear combination `∑ (num_k / den_k) * node[idx_k]`)
- `mul a b` (product `node[a] * node[b]`; cost = count of `mul` nodes)

Enables Paterson-Stockmeyer baby-step/giant-step reuse and multi-output polynomial
evaluation, avoiding sequential-composition degree restrictions.

Proves universal supremum approximation across all `x : RatQ` in `[domainLo / domainScale, domainHi / domainScale]`:
```
  ∀ j < spec.outputs.length, ∀ x ∈ [a, b], ∀ y : RatQ,
    targetRel (spec.targets[j]) x y →
    |evalDAG dag (dag.outputs[j]) x - y| ≤ epsNum / epsDen
```
for frozen target families:
- `signOne`: `y = 1` (`x > 0`), `-1` (`x < 0`), `0` (`x = 0`)
- `invSqrt`: `y ≥ 0 ∧ x * y^2 = 1` (`x > 0`)
- `spectralFilter pNum pDen`: `y * (x^2 + λ) = x` (`λ = pNum / pDen > 0`)
- `smoothClip`: `y * (1 + |x|) = x` (`x / (1 + |x|)`)

via exact scaled-integer midpoint evaluation + algebraic certified Lipschitz
derivative bounds on every subinterval of a verified contiguous partition.
-/

namespace RaceToZero.Families.PolyDAGApprox

/-! ## Minimal Pure-Core Exact Rationals (`RatQ`) -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def qOfInt (k : Int) : RatQ := ⟨k, 1, Nat.zero_lt_one⟩

def qScaled (n : Int) (q : Nat) (hq : 0 < q) : RatQ := ⟨n, q, hq⟩

def qAdd (x y : RatQ) : RatQ :=
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qSub (x y : RatQ) : RatQ :=
  ⟨x.num * Int.ofNat y.den - y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qMul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qAbs (x : RatQ) : RatQ :=
  ⟨Int.ofNat x.num.natAbs, x.den, x.den_pos⟩

def qLe (x y : RatQ) : Prop :=
  x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den

def qLt (x y : RatQ) : Prop :=
  x.num * Int.ofNat y.den < y.num * Int.ofNat x.den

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

private theorem int_le_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hgt : b < a := by omega
  have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hgt hc
  omega

private theorem int_eq_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hab | hc0
  · omega
  · omega

private theorem int_natAbs_le_of_bounds {a b : Int} (hlo : -b ≤ a) (hhi : a ≤ b) :
    Int.ofNat a.natAbs ≤ b := by
  cases a with
  | ofNat n => simpa [Int.natAbs] using hhi
  | negSucc n =>
    have h1 : Int.ofNat (Int.negSucc n).natAbs = -(Int.negSucc n) := rfl
    rw [h1]; omega

private theorem int_natAbs_add_le (a b : Int) :
    Int.ofNat (a + b).natAbs ≤ Int.ofNat a.natAbs + Int.ofNat b.natAbs := by
  have hI : Int.ofNat (a + b).natAbs ≤ Int.ofNat (a.natAbs + b.natAbs) :=
    Int.ofNat_le.mpr (Int.natAbs_add_le a b)
  simpa only [ofNat_add_exp] using hI

private theorem int_le_natAbs (a : Int) : a ≤ Int.ofNat a.natAbs := by
  cases a with
  | ofNat n => exact Int.le_refl _
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.ofNat_zero_le _)

private theorem int_neg_natAbs_le (a : Int) : -Int.ofNat a.natAbs ≤ a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact Int.le_refl 0
    | succ k =>
      exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero k)) (Int.ofNat_zero_le (k + 1))
  | negSucc n =>
    have h1 : -Int.ofNat (Int.negSucc n).natAbs = Int.negSucc n := rfl
    rw [h1]; exact Int.le_refl _

private theorem int_ediv2_bounds (lo hi : Int) (hlh : lo ≤ hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by
  have hd := Int.ediv_add_emod (lo + hi) 2
  have h0 : 0 ≤ (lo + hi) % 2 := Int.emod_nonneg (lo + hi) (by decide : (2 : Int) ≠ 0)
  have h2 : (lo + hi) % 2 < 2 := Int.emod_lt_of_pos (lo + hi) (by decide : (0 : Int) < 2)
  omega

private theorem int_natAbs_mul_ofNat (a : Int) (b : Nat) :
    (a * Int.ofNat b).natAbs = a.natAbs * b := by
  rw [Int.natAbs_mul]; rfl

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [this]; exact Int.mul_nonneg hneg hneg

private theorem qScaled_ofNat_nonneg (n S : Nat) (hS : 0 < S) :
    qLe (qOfInt 0) (qScaled (Int.ofNat n) S hS) := by
  unfold qLe qOfInt qScaled
  simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
  exact ofNat_nonneg n

private theorem int_ofNat_eq_self {a : Int} (h : 0 ≤ a) : Int.ofNat a.natAbs = a :=
  Int.natAbs_of_nonneg h

private theorem int_ofNat_eq_neg {a : Int} (h : a ≤ 0) : Int.ofNat a.natAbs = -a := by
  have := Int.ofNat_natAbs_of_nonpos h; exact this

private theorem qEq_refl (x : RatQ) : qEq x x := rfl

theorem qEq_symm {x y : RatQ} (h : qEq x y) : qEq y x := h.symm

theorem qEq_trans {x y z : RatQ} (h1 : qEq x y) (h2 : qEq y z) : qEq x z := by
  unfold qEq at *
  apply int_eq_of_mul_pos (ofNat_pos y.den_pos)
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
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (ofNat_nonneg z.den)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (ofNat_nonneg x.den)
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

theorem qAbs_nonneg (x : RatQ) : qLe (qOfInt 0) (qAbs x) := by
  unfold qLe qOfInt qAbs
  simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
  exact ofNat_nonneg x.num.natAbs

theorem qAbs_congr {a a' : RatQ} (ha : qEq a a') : qEq (qAbs a) (qAbs a') := by
  unfold qEq qAbs at *
  dsimp only
  have h1 := congrArg Int.natAbs ha
  rw [int_natAbs_mul_ofNat, int_natAbs_mul_ofNat] at h1
  rw [← ofNat_mul_exp, ← ofNat_mul_exp, h1]

theorem qAbs_add_le (x y : RatQ) : qLe (qAbs (qAdd x y)) (qAdd (qAbs x) (qAbs y)) := by
  unfold qLe qAbs qAdd
  simp only [ofNat_mul_exp]
  have htri := int_natAbs_add_le (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den)
  rw [int_natAbs_mul_ofNat, int_natAbs_mul_ofNat, ofNat_mul_exp, ofNat_mul_exp] at htri
  exact Int.mul_le_mul_of_nonneg_right htri (Int.mul_nonneg (ofNat_nonneg x.den) (ofNat_nonneg y.den))

theorem qAbs_mul (x y : RatQ) : qEq (qAbs (qMul x y)) (qMul (qAbs x) (qAbs y)) := by
  unfold qEq qAbs qMul
  rw [Int.natAbs_mul]
  simp only [ofNat_mul_exp]

theorem qAdd_le_add {a a' b b' : RatQ} (ha : qLe a a') (hb : qLe b b') :
    qLe (qAdd a b) (qAdd a' b') := by
  unfold qLe qAdd at *
  simp only [ofNat_mul_exp, Int.add_mul]
  have ha' := Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (ofNat_nonneg b.den) (ofNat_nonneg b'.den))
  have hb' := Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg (ofNat_nonneg a.den) (ofNat_nonneg a'.den))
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
    have h1 : 0 ≤ a.num * Int.ofNat a'.den := Int.mul_nonneg ha0 (ofNat_nonneg a'.den)
    apply Classical.byContradiction; intro hlt
    have : a'.num * Int.ofNat a.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) (ofNat_pos a.den_pos)
    omega
  have m1 := Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg hb0 (ofNat_nonneg b'.den))
  have m2 := Int.mul_le_mul_of_nonneg_left hb (Int.mul_nonneg ha'0 (ofNat_nonneg a.den))
  have e1 : a.num * b.num * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (a.num * Int.ofNat a'.den) * (b.num * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : a'.num * b'.num * (Int.ofNat a.den * Int.ofNat b.den) =
      (a'.num * Int.ofNat a.den) * (b'.num * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

theorem qSub_symm_abs (x y : RatQ) : qEq (qAbs (qSub x y)) (qAbs (qSub y x)) := by
  unfold qEq qAbs qSub
  have hswap : (x.num * Int.ofNat y.den - y.num * Int.ofNat x.den).natAbs =
      (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den).natAbs := by
    have : x.num * Int.ofNat y.den - y.num * Int.ofNat x.den =
        -(y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) := by omega
    rw [this, Int.natAbs_neg]
  change Int.ofNat (x.num * Int.ofNat y.den - y.num * Int.ofNat x.den).natAbs * Int.ofNat (y.den * x.den) =
    Int.ofNat (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den).natAbs * Int.ofNat (x.den * y.den)
  rw [hswap, Nat.mul_comm y.den x.den]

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
        z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den) := by omega
    have hR' := congrArg (· * (Int.ofNat x.den * Int.ofNat z.den)) hcancel
    simp only [Int.add_mul, Int.sub_mul] at hR'
    have f1 : x.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den)) =
        x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat z.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have f2 : z.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat z.den)) =
        z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat z.den) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    omega
  exact qLe_of_qEq_left (qEq_symm (qAbs_congr heq)) (qAbs_add_le (qSub x y) (qSub y z))

private theorem qAdd_sub_tri_add (x1 y1 x2 y2 : RatQ) :
    qLe (qAbs (qSub (qAdd x1 x2) (qAdd y1 y2)))
        (qAdd (qAbs (qSub x1 y1)) (qAbs (qSub x2 y2))) := by
  have heq : qEq (qSub (qAdd x1 x2) (qAdd y1 y2)) (qAdd (qSub x1 y1) (qSub x2 y2)) := by
    unfold qEq qSub qAdd
    simp only [ofNat_mul_exp, Int.add_mul, Int.sub_mul]
    have a1 : x1.num * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den) * (Int.ofNat x1.den * Int.ofNat y1.den * (Int.ofNat x2.den * Int.ofNat y2.den)) =
        x1.num * Int.ofNat y1.den * (Int.ofNat x2.den * Int.ofNat y2.den) * (Int.ofNat x1.den * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den)) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have a2 : x2.num * Int.ofNat x1.den * (Int.ofNat y1.den * Int.ofNat y2.den) * (Int.ofNat x1.den * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den)) =
        x2.num * Int.ofNat y2.den * (Int.ofNat x1.den * Int.ofNat y1.den) * (Int.ofNat x1.den * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den)) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have a2' : x2.num * Int.ofNat x1.den * (Int.ofNat y1.den * Int.ofNat y2.den) * (Int.ofNat x1.den * Int.ofNat y1.den * (Int.ofNat x2.den * Int.ofNat y2.den)) =
        x2.num * Int.ofNat y2.den * (Int.ofNat x1.den * Int.ofNat y1.den) * (Int.ofNat x1.den * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den)) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have a3 : y1.num * Int.ofNat y2.den * (Int.ofNat x1.den * Int.ofNat x2.den) * (Int.ofNat x1.den * Int.ofNat y1.den * (Int.ofNat x2.den * Int.ofNat y2.den)) =
        y1.num * Int.ofNat x1.den * (Int.ofNat x2.den * Int.ofNat y2.den) * (Int.ofNat x1.den * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den)) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have a4 : y2.num * Int.ofNat y1.den * (Int.ofNat x1.den * Int.ofNat x2.den) * (Int.ofNat x1.den * Int.ofNat y1.den * (Int.ofNat x2.den * Int.ofNat y2.den)) =
        y2.num * Int.ofNat x2.den * (Int.ofNat x1.den * Int.ofNat y1.den) * (Int.ofNat x1.den * Int.ofNat x2.den * (Int.ofNat y1.den * Int.ofNat y2.den)) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    omega
  exact qLe_of_qEq_left (qEq_symm (qAbs_congr heq)) (qAbs_add_le _ _)

private theorem qAdd_mul_right (a b c : RatQ) :
    qEq (qAdd (qMul a c) (qMul b c)) (qMul (qAdd a b) c) := by
  unfold qEq qAdd qMul
  simp only [ofNat_mul_exp, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

private theorem qMul_sub_mul_cross (y ym dx dm : RatQ) :
    qEq (qMul (qSub y ym) (qMul dx dm))
        (qSub (qMul (qMul y dx) dm) (qMul (qMul ym dm) dx)) := by
  unfold qEq qMul qSub
  simp only [ofNat_mul_exp, Int.sub_mul, Int.mul_sub]
  have a1 : y.num * Int.ofNat ym.den * (dx.num * dm.num) *
      (Int.ofNat y.den * Int.ofNat dx.den * Int.ofNat dm.den *
       (Int.ofNat ym.den * Int.ofNat dm.den * Int.ofNat dx.den)) =
      y.num * dx.num * dm.num * (Int.ofNat ym.den * Int.ofNat dm.den * Int.ofNat dx.den) *
      (Int.ofNat y.den * Int.ofNat ym.den * (Int.ofNat dx.den * Int.ofNat dm.den)) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have a2 : ym.num * Int.ofNat y.den * (dx.num * dm.num) *
      (Int.ofNat y.den * Int.ofNat dx.den * Int.ofNat dm.den *
       (Int.ofNat ym.den * Int.ofNat dm.den * Int.ofNat dx.den)) =
      ym.num * dm.num * dx.num * (Int.ofNat y.den * Int.ofNat dx.den * Int.ofNat dm.den) *
      (Int.ofNat y.den * Int.ofNat ym.den * (Int.ofNat dx.den * Int.ofNat dm.den)) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [a1, a2]

private theorem qSpectral_cross_rhs (x mQ lamQ : RatQ) :
    let dx := qAdd (qMul x x) lamQ
    let dm := qAdd (qMul mQ mQ) lamQ
    qEq (qSub (qMul x dm) (qMul mQ dx))
        (qMul (qSub x mQ) (qSub lamQ (qMul x mQ))) := by
  intro dx dm
  dsimp only [qEq, qSub, qAdd, qMul, dm, dx]
  simp only [ofNat_mul_exp, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  let xn := x.num; let xd := Int.ofNat x.den
  let mn := mQ.num; let md := Int.ofNat mQ.den
  let ln := lamQ.num; let ld := Int.ofNat lamQ.den
  have h1 : (xn * (mn * mn * ld + ln * (md * md)) * (md * (xd * xd * ld)) -
      mn * (xn * xn * ld + ln * (xd * xd)) * (xd * (md * md * ld))) =
      (xn * md - mn * xd) * (ln * (xd * md) - xn * mn * ld) * (xd * md * ld) := by
    rw [Int.mul_add xn, Int.mul_add mn]
    rw [Int.add_mul _ _ (md * (xd * xd * ld)), Int.add_mul _ _ (xd * (md * md * ld))]
    have t1 : xn * (mn * mn * ld) * (md * (xd * xd * ld)) = xn * mn * ld * (mn * xd) * (xd * md * ld) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have t2 : xn * (ln * (md * md)) * (md * (xd * xd * ld)) = xn * md * (ln * (xd * md)) * (xd * md * ld) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have t3 : mn * (xn * xn * ld) * (xd * (md * md * ld)) = xn * mn * ld * (xn * md) * (xd * md * ld) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have t4 : mn * (ln * (xd * xd)) * (xd * (md * md * ld)) = mn * xd * (ln * (xd * md)) * (xd * md * ld) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have s1 : (xn * md * (ln * (xd * md)) - mn * xd * (ln * (xd * md))) =
        (xn * md - mn * xd) * (ln * (xd * md)) := (Int.sub_mul _ _ _).symm
    have s2 : (xn * mn * ld * (xn * md) - xn * mn * ld * (mn * xd)) =
        (xn * md - mn * xd) * (xn * mn * ld) := by
      rw [← Int.mul_sub, Int.mul_comm]
    rw [t1, t2, t3, t4]
    have hpull : (xn * mn * ld * (mn * xd) * (xd * md * ld) + xn * md * (ln * (xd * md)) * (xd * md * ld)) -
        (xn * mn * ld * (xn * md) * (xd * md * ld) + mn * xd * (ln * (xd * md)) * (xd * md * ld)) =
        ((xn * md * (ln * (xd * md)) - mn * xd * (ln * (xd * md))) -
         (xn * mn * ld * (xn * md) - xn * mn * ld * (mn * xd))) * (xd * md * ld) := by
      simp only [Int.sub_mul]; omega
    rw [hpull, s1, s2, ← Int.mul_sub]
  have h2 : (xn * (mn * mn * ld + ln * (md * md)) * (md * (xd * xd * ld)) -
        mn * (xn * xn * ld + ln * (xd * xd)) * (xd * (md * md * ld))) *
        (xd * md * (ld * (xd * md))) =
      (xn * md - mn * xd) * (ln * (xd * md) - xn * mn * ld) *
      (xd * (md * md * ld) * (md * (xd * xd * ld))) := by
    rw [h1]; simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  simpa only [xn, xd, mn, md, ln, ld, Int.mul_assoc, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] using h2

/-- Safe integer floor division (`Nat` divisor `> 0`) remainder bound. -/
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

/-- Integer square root floor via bounded binary search (pure core, kernel-friendly). -/
private def natSqrtLoop (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo + 1 then
      if hi * hi ≤ n then hi else lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then natSqrtLoop n mid hi fuel
      else natSqrtLoop n lo mid fuel

def natSqrtFloor (n : Nat) : Nat :=
  if n ≤ 1 then n else natSqrtLoop n 1 n 128

def natSqrtCeil (n : Nat) : Nat :=
  let s := natSqrtFloor n
  if s * s < n then s + 1 else s

private theorem qAdd_scaled_le (a b c S : Nat) (hS : 0 < S) (hab : a + b ≤ c) :
    qLe (qAdd (qScaled (Int.ofNat a) S hS) (qScaled (Int.ofNat b) S hS))
        (qScaled (Int.ofNat c) S hS) := by
  unfold qLe qAdd qScaled
  simp only [ofNat_mul_exp]
  have h1 : Int.ofNat (a + b) ≤ Int.ofNat c := Int.ofNat_le.mpr hab
  rw [ofNat_add_exp] at h1
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (ofNat_nonneg S) (ofNat_nonneg S))
  have hL : (Int.ofNat a * Int.ofNat S + Int.ofNat b * Int.ofNat S) * Int.ofNat S =
      (Int.ofNat a + Int.ofNat b) * (Int.ofNat S * Int.ofNat S) := by
    rw [← Int.add_mul, Int.mul_assoc]
  have hR : Int.ofNat c * (Int.ofNat S * Int.ofNat S) =
      Int.ofNat c * (Int.ofNat S * Int.ofNat S) := rfl
  rw [hL]; exact h2

private theorem qMul_scaled_le_ceil (a b S : Nat) (hS : 0 < S) :
    qLe (qMul (qScaled (Int.ofNat a) S hS) (qScaled (Int.ofNat b) S hS))
        (qScaled (Int.ofNat (ceilDivNat (a * b) S)) S hS) := by
  unfold qLe qMul qScaled
  simp only [ofNat_mul_exp]
  have hc : Int.ofNat (a * b) ≤ Int.ofNat (ceilDivNat (a * b) S * S) :=
    Int.ofNat_le.mpr (le_ceilDivNat_mul hS)
  simp only [ofNat_mul_exp] at hc
  have hm := Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg S)
  have hR : Int.ofNat (ceilDivNat (a * b) S) * (Int.ofNat S * Int.ofNat S) =
      Int.ofNat (ceilDivNat (a * b) S) * Int.ofNat S * Int.ofNat S := by
    simp only [Int.mul_assoc]
  rw [hR]; exact hm

private theorem qMul_scaled_bound_sub {a b : RatQ} {ma : Int} {S ea bb : Nat} (hS : 0 < S)
    (ha : qLe (qAbs a) (qScaled (Int.ofNat (ma.natAbs + ea)) S hS))
    (hb : qLe (qAbs b) (qScaled (Int.ofNat bb) S hS)) :
    qLe (qAbs (qMul a b)) (qScaled (Int.ofNat (ceilDivNat ((ma.natAbs + ea) * bb) S)) S hS) := by
  have h1 := qMul_le_mul_nonneg (qAbs_nonneg a) (qAbs_nonneg b) ha hb
  have h2 := qLe_of_qEq_left (qEq_symm (qAbs_mul a b)) h1
  exact qLe_trans h2 (qMul_scaled_le_ceil (ma.natAbs + ea) bb S hS)

private theorem qAbs_le_of_sub_scaled {v : RatQ} {m : Int} {S e : Nat} (hS : 0 < S)
    (h : qLe (qAbs (qSub v (qScaled m S hS))) (qScaled (Int.ofNat e) S hS)) :
    qLe (qAbs v) (qScaled (Int.ofNat (m.natAbs + e)) S hS) := by
  have htri := qSub_tri v (qScaled m S hS) (qOfInt 0)
  have h0 : qEq (qAbs (qSub v (qOfInt 0))) (qAbs v) := by
    unfold qEq qAbs qSub qOfInt
    simp only [ofNat_one_eq, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.mul_one]
  have hm0 : qEq (qAbs (qSub (qScaled m S hS) (qOfInt 0))) (qScaled (Int.ofNat m.natAbs) S hS) := by
    unfold qEq qAbs qSub qScaled qOfInt
    simp only [ofNat_one_eq, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.mul_one]
  have h1 := qLe_of_qEq_left h0 htri
  have h2 := qAdd_le_add h (qLe_of_qEq_left (qEq_symm hm0) (qLe_refl _))
  have h3 := qAdd_scaled_le e m.natAbs (m.natAbs + e) S hS (by omega)
  exact qLe_trans (qLe_trans h1 h2) h3

private theorem qAbs_scaled_ofNat (n S : Nat) (hS : 0 < S) :
    qEq (qAbs (qScaled (Int.ofNat n) S hS)) (qScaled (Int.ofNat n) S hS) := by
  unfold qEq qAbs qScaled; rfl

private theorem qAbs_scaled_int (m : Int) (S : Nat) (hS : 0 < S) :
    qEq (qAbs (qScaled m S hS)) (qScaled (Int.ofNat m.natAbs) S hS) := by
  unfold qEq qAbs qScaled; rfl

/-! ## Polynomial DAG Syntax & Exact Rational Semantics -/

structure LinTerm where
  idx : Nat
  num : Int
  den : Nat
  deriving Repr, BEq, DecidableEq

inductive PolyDAGNode where
  | var
  | const (num : Int) (den : Nat)
  | lincomb (terms : List LinTerm)
  | mul (a : Nat) (b : Nat)
  deriving Repr, BEq, DecidableEq

structure PolyDAG where
  nodes : List PolyDAGNode
  outputs : List Nat
  deriving Repr, BEq, DecidableEq

def PolyDAGNode.isMul : PolyDAGNode → Bool
  | .mul _ _ => true
  | _ => false

/-- Exact multiplication-gate cost of a polynomial DAG (counts `mul` nodes). -/
def dagMulCost (dag : PolyDAG) : Nat :=
  (dag.nodes.filter (fun n => n.isMul)).length

/-- Evaluate a linear combination given the already-evaluated node values array. -/
def evalLinTerms (vals : List RatQ) : List LinTerm → RatQ
  | [] => qOfInt 0
  | t :: rest =>
    let v := vals.getD t.idx (qOfInt 0)
    let c := if h : 0 < t.den then qScaled t.num t.den h else qOfInt 0
    qAdd (qMul c v) (evalLinTerms vals rest)

/-- Evaluate one node given values of all earlier nodes `0 .. idx - 1`. -/
def evalSingleNode (vals : List RatQ) (x : RatQ) : PolyDAGNode → RatQ
  | .var => x
  | .const num den => if h : 0 < den then qScaled num den h else qOfInt 0
  | .lincomb terms => evalLinTerms vals terms
  | .mul a b => qMul (vals.getD a (qOfInt 0)) (vals.getD b (qOfInt 0))

/-- Forward-evaluate all DAG nodes in topological order. -/
def evalDAGNodes (x : RatQ) : List PolyDAGNode → List RatQ → List RatQ
  | [], acc => acc
  | n :: rest, acc =>
    let v := evalSingleNode acc x n
    evalDAGNodes x rest (acc ++ [v])

/-- Evaluate output `idx` of a `PolyDAG` at exact rational `x`. -/
def evalDAG (dag : PolyDAG) (outIdx : Nat) (x : RatQ) : RatQ :=
  let vals := evalDAGNodes x dag.nodes []
  vals.getD outIdx (qOfInt 0)

/-! ## Frozen Target Functions & Exact Algebraic Relations -/

inductive TargetKind where
  | signOne
  | invSqrt
  | spectralFilter (paramNum : Int) (paramDen : Nat)
  | smoothClip
  deriving Repr, BEq, DecidableEq

/-- Exact target specification relation `targetRel kind x y` over `RatQ`.
    Avoids irrational functions by stating exact algebraic defining equations. -/
def targetRel (kind : TargetKind) (x y : RatQ) : Prop :=
  match kind with
  | .signOne =>
    (qLt (qOfInt 0) x ∧ qEq y (qOfInt 1)) ∨
    (qLt x (qOfInt 0) ∧ qEq y (qOfInt (-1))) ∨
    (qEq x (qOfInt 0) ∧ qEq y (qOfInt 0))
  | .invSqrt =>
    qLt (qOfInt 0) x ∧ qLe (qOfInt 0) y ∧ qEq (qMul x (qMul y y)) (qOfInt 1)
  | .spectralFilter pNum pDen =>
    ∃ h : 0 < pDen,
      qEq (qMul y (qAdd (qMul x x) (qScaled pNum pDen h))) x
  | .smoothClip =>
    qEq (qMul y (qAdd (qOfInt 1) (qAbs x))) x

/-! ## Specification Structure & Validation -/

structure PolyDAGSpec where
  domainScale : Nat
  domainLo : Int
  domainHi : Int
  epsNum : Nat
  epsDen : Nat
  targets : List TargetKind
  maxNodes : Nat
  maxMuls : Nat
  maxTerms : Nat
  maxCoeffAbs : Nat
  maxDenom : Nat
  workScale : Nat
  maxIntervals : Nat
  deriving Repr, BEq, DecidableEq

def validLinTerm (idx maxTerms maxCoeffAbs maxDenom : Nat) (t : LinTerm) : Bool :=
  let _ := maxTerms
  decide (t.idx < idx) &&
  decide (0 < t.den) &&
  decide (t.den ≤ maxDenom) &&
  decide (t.num.natAbs ≤ maxCoeffAbs) &&
  (t.num != 0)

def validTermsStrict : List LinTerm → Bool
  | [] => false
  | [_] => true
  | t1 :: t2 :: rest => decide (t1.idx < t2.idx) && validTermsStrict (t2 :: rest)

def validDAGNode (idx : Nat) (spec : PolyDAGSpec) : PolyDAGNode → Bool
  | .var => true
  | .const num den =>
    decide (0 < den) &&
    decide (den ≤ spec.maxDenom) &&
    decide (num.natAbs ≤ spec.maxCoeffAbs)
  | .lincomb terms =>
    !terms.isEmpty &&
    decide (terms.length ≤ spec.maxTerms) &&
    validTermsStrict terms &&
    terms.all (validLinTerm idx spec.maxTerms spec.maxCoeffAbs spec.maxDenom)
  | .mul a b => decide (a < idx) && decide (b < idx)

def validDAGNodesAux (idx : Nat) (spec : PolyDAGSpec) : List PolyDAGNode → Bool
  | [] => true
  | n :: rest => validDAGNode idx spec n && validDAGNodesAux (idx + 1) spec rest

def validTarget (t : TargetKind) (spec : PolyDAGSpec) : Bool :=
  match t with
  | .signOne => true
  | .invSqrt => decide (0 < spec.domainLo)
  | .spectralFilter pNum pDen => decide (0 < pNum) && decide (0 < pDen)
  | .smoothClip => true

def validPolyDAGSpec (spec : PolyDAGSpec) : Bool :=
  decide (0 < spec.domainScale) &&
  decide (spec.domainLo ≤ spec.domainHi) &&
  decide (0 < spec.epsDen) &&
  decide (0 < spec.workScale) &&
  decide (0 < spec.targets.length) &&
  spec.targets.all (fun t => validTarget t spec)

def validPolyDAG (spec : PolyDAGSpec) (dag : PolyDAG) : Bool :=
  !dag.nodes.isEmpty &&
  decide (dag.nodes.length ≤ spec.maxNodes) &&
  decide (dagMulCost dag ≤ spec.maxMuls) &&
  (dag.outputs.length == spec.targets.length) &&
  dag.outputs.all (fun o => decide (o < dag.nodes.length)) &&
  validDAGNodesAux 0 spec dag.nodes

/-! ## Scaled-Integer Enclosure Propagation with Certified Lipschitz Bounds -/

structure NodeEnv where
  vM : Int      -- approximate midpoint value at scale S
  vErr : Nat    -- certified |eval(m0/S) - vM/S| ≤ vErr/S
  lip : Nat     -- certified |eval(x) - eval(m0/S)| ≤ (lip/S) * |x - m0/S| on [lo/S, hi/S]
  bound : Nat   -- certified |eval(x)| ≤ bound/S on [lo/S, hi/S]
  deriving Repr, BEq, DecidableEq

/-- Propagate a linear combination `∑ (num/den) * env[idx]` at scale `S`. -/
def envLinTerms (S : Nat) (envs : List NodeEnv) : List LinTerm → NodeEnv
  | [] => { vM := 0, vErr := 0, lip := 0, bound := 0 }
  | t :: rest =>
    let rEnv := envLinTerms S envs rest
    let e := envs.getD t.idx { vM := 0, vErr := 0, lip := 0, bound := 0 }
    if t.den == 0 then rEnv
    else
      let prodM := t.num * e.vM
      let termM := prodM / Int.ofNat t.den
      let remM := (prodM - termM * Int.ofNat t.den).natAbs
      let termErr := ceilDivNat (t.num.natAbs * e.vErr + remM) t.den
      let termLip := ceilDivNat (t.num.natAbs * e.lip) t.den
      let termB := ceilDivNat (t.num.natAbs * e.bound) t.den
      { vM := termM + rEnv.vM
        vErr := termErr + rEnv.vErr
        lip := termLip + rEnv.lip
        bound := termB + rEnv.bound }

/-- Compute certified `(vM, vErr, lip, bound)` for one node over `[lo/S, hi/S]`. -/
def envSingleNode (S : Nat) (lo hi m0 : Int) (r0 : Nat) (envs : List NodeEnv) : PolyDAGNode → NodeEnv
  | .var =>
    { vM := m0, vErr := 0, lip := S, bound := Nat.max lo.natAbs hi.natAbs }
  | .const num den =>
    if den == 0 then { vM := 0, vErr := 0, lip := 0, bound := 0 }
    else
      let numS := num * Int.ofNat S
      let vM := numS / Int.ofNat den
      let rem := (numS - vM * Int.ofNat den).natAbs
      let vErr := ceilDivNat rem den
      { vM := vM, vErr := vErr, lip := 0, bound := vM.natAbs + vErr }
  | .lincomb terms =>
    let raw := envLinTerms S envs terms
    let lipB := raw.vM.natAbs + raw.vErr + ceilDivNat (raw.lip * r0) S
    { raw with bound := Nat.min raw.bound lipB }
  | .mul a b =>
    let ea := envs.getD a { vM := 0, vErr := 0, lip := 0, bound := 0 }
    let eb := envs.getD b { vM := 0, vErr := 0, lip := 0, bound := 0 }
    let prodM := ea.vM * eb.vM
    let vM := prodM / Int.ofNat S
    let remM := (prodM - vM * Int.ofNat S).natAbs
    let errNum := ea.vErr * (eb.vM.natAbs + eb.vErr) + ea.vM.natAbs * eb.vErr + remM
    let vErr := ceilDivNat errNum S
    let lipNum := ea.lip * eb.bound + (ea.vM.natAbs + ea.vErr) * eb.lip
    let lip := ceilDivNat lipNum S
    let directB := ceilDivNat (ea.bound * eb.bound) S
    let lipB := vM.natAbs + vErr + ceilDivNat (lip * r0) S
    { vM := vM, vErr := vErr, lip := lip, bound := Nat.min directB lipB }

/-- Forward-propagate certified node enclosures across the entire DAG. -/
def envDAGNodes (S : Nat) (lo hi m0 : Int) (r0 : Nat) : List PolyDAGNode → List NodeEnv → List NodeEnv
  | [], acc => acc
  | n :: rest, acc =>
    let e := envSingleNode S lo hi m0 r0 acc n
    envDAGNodes S lo hi m0 r0 rest (acc ++ [e])

/-- Certified target enclosure `(tM, tR)` at scale `S`:
    `∀ x ∈ [lo/S, hi/S], ∀ y, targetRel target x y → |y - tM/S| ≤ tR/S`. -/
def targetEnclosure (S : Nat) (target : TargetKind) (lo hi m0 : Int) (r0 : Nat) : Option (Int × Nat) :=
  match target with
  | .signOne =>
    if 0 < lo then some (Int.ofNat S, 0)
    else if hi < 0 then some (-Int.ofNat S, 0)
    else some (0, S)
  | .invSqrt =>
    if decide (0 < lo) then
      let s3 := S * S * S
      let yLo := natSqrtFloor (s3 / hi.toNat)
      let yHi := natSqrtCeil (ceilDivNat s3 lo.toNat)
      if decide (yLo ≤ yHi) &&
         decide (hi.toNat * yLo * yLo ≤ s3) &&
         decide (s3 ≤ lo.toNat * yHi * yHi) then
        some (Int.ofNat ((yLo + yHi) / 2), (yHi - yLo + 1) / 2)
      else none
    else none
  | .spectralFilter pNum pDen =>
    if decide (0 < pNum) && decide (0 < pDen) then
      let lamN := pNum.toNat
      let numM := m0 * Int.ofNat (S * S * pDen)
      let denM := m0.natAbs * m0.natAbs * pDen + lamN * S * S
      let tM := numM / Int.ofNat denM
      let remM := (numM - tM * Int.ofNat denM).natAbs
      let errM := ceilDivNat remM denM
      let minSq := if decide (lo ≤ 0) && decide (0 ≤ hi) then 0
        else Nat.min (lo.natAbs * lo.natAbs) (hi.natAbs * hi.natAbs)
      let dMin := minSq * pDen + lamN * S * S
      let maxAbs := Nat.max lo.natAbs hi.natAbs
      let lNum := lamN * S * S + maxAbs * m0.natAbs * pDen
      let errLip := ceilDivNat (r0 * lNum * (S * S * pDen)) (dMin * denM)
      some (tM, errM + errLip)
    else none
  | .smoothClip =>
    let numM := m0 * Int.ofNat S
    let denM := S + m0.natAbs
    let tM := numM / Int.ofNat denM
    let remM := (numM - tM * Int.ofNat denM).natAbs
    let errM := ceilDivNat remM denM
    let dMin := if decide (lo ≤ 0) && decide (0 ≤ hi) then 0
      else Nat.min lo.natAbs hi.natAbs
    let errLip := ceilDivNat (r0 * S * S) ((S + dMin) * (S + dMin))
    some (tM, errM + errLip)

def checkOutputsOnInterval (spec : PolyDAGSpec) (envs : List NodeEnv) (lo hi m0 : Int) (r0 : Nat) :
    List Nat → List TargetKind → Bool
  | [], [] => true
  | outIdx :: oRest, tgt :: tRest =>
    match envs[outIdx]?, targetEnclosure spec.workScale tgt lo hi m0 r0 with
    | some e, some (tM, tR) =>
      let fRad := e.vErr + ceilDivNat (e.lip * r0) spec.workScale
      let totalErrNum := fRad + (e.vM - tM).natAbs + tR
      decide (totalErrNum * spec.epsDen ≤ spec.epsNum * spec.workScale) &&
      checkOutputsOnInterval spec envs lo hi m0 r0 oRest tRest
    | _, _ => false
  | _, _ => false

/-- Check all output targets on one subinterval `[lo/S, hi/S]`. -/
def checkSubinterval (spec : PolyDAGSpec) (dag : PolyDAG) (lo hi : Int) : Bool :=
  if decide (hi < lo) then false
  else
    let S := spec.workScale
    let m0 := (lo + hi) / 2
    let r0 := ((hi - lo).natAbs + 1) / 2
    let covOk := decide (m0 - Int.ofNat r0 ≤ lo) && decide (hi ≤ m0 + Int.ofNat r0)
    let envs := envDAGNodes S lo hi m0 r0 dag.nodes []
    covOk && checkOutputsOnInterval spec envs lo hi m0 r0 dag.outputs spec.targets

def checkSubintervalsList (spec : PolyDAGSpec) (dag : PolyDAG) : List (Int × Int) → Bool
  | [] => true
  | (lo, hi) :: rest =>
    checkSubinterval spec dag lo hi &&
    checkSubintervalsList spec dag rest

theorem checkSubintervalsList_append (spec : PolyDAGSpec) (dag : PolyDAG)
    (l1 l2 : List (Int × Int))
    (h1 : checkSubintervalsList spec dag l1 = true)
    (h2 : checkSubintervalsList spec dag l2 = true) :
    checkSubintervalsList spec dag (l1 ++ l2) = true := by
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

def checkPartitionCovers (spec : PolyDAGSpec) (intervals : List (Int × Int)) : Bool :=
  match intervals with
  | [] => false
  | (lo0, hi0) :: rest =>
    let lastHi := rest.foldl (fun _ p => p.2) hi0
    decide (lo0 * Int.ofNat spec.domainScale ≤ spec.domainLo * Int.ofNat spec.workScale) &&
    decide (spec.domainHi * Int.ofNat spec.workScale ≤ lastHi * Int.ofNat spec.domainScale) &&
    checkContiguous intervals

def checkPolyDAGMeta (spec : PolyDAGSpec) (dag : PolyDAG)
    (intervals : List (Int × Int)) (expectedCost : Nat) : Bool :=
  validPolyDAGSpec spec &&
  validPolyDAG spec dag &&
  (dagMulCost dag == expectedCost) &&
  decide (intervals.length ≤ spec.maxIntervals) &&
  checkPartitionCovers spec intervals

/-- Master executable verifier for `PolyDAGApprox`. -/
def checkPolyDAGApprox (spec : PolyDAGSpec) (dag : PolyDAG)
    (intervals : List (Int × Int)) (expectedCost : Nat) : Bool :=
  checkPolyDAGMeta spec dag intervals expectedCost &&
  checkSubintervalsList spec dag intervals

theorem checkPolyDAGApprox_intro (spec : PolyDAGSpec) (dag : PolyDAG)
    (intervals : List (Int × Int)) (expectedCost : Nat)
    (hMeta : checkPolyDAGMeta spec dag intervals expectedCost = true)
    (hIvs : checkSubintervalsList spec dag intervals = true) :
    checkPolyDAGApprox spec dag intervals expectedCost = true := by
  simp [checkPolyDAGApprox, hMeta, hIvs]

theorem checkPolyDAGApprox_false_of_meta_false (spec : PolyDAGSpec) (dag : PolyDAG)
    (intervals : List (Int × Int)) (expectedCost : Nat)
    (hMeta : checkPolyDAGMeta spec dag intervals expectedCost = false) :
    checkPolyDAGApprox spec dag intervals expectedCost = false := by
  simp [checkPolyDAGApprox, hMeta]

/-! ## Core Soundness Proofs -/

private theorem qAdd_congr_left {a a' b : RatQ} (h : qEq a a') : qEq (qAdd a b) (qAdd a' b) := by
  unfold qEq qAdd at *
  simp only [ofNat_mul_exp, Int.add_mul]
  have e1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b.den) =
      a.num * Int.ofNat a'.den * (Int.ofNat b.den * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : a'.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat b.den) =
      a'.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b.den) =
      b.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [e1, e2, e3, h]

private theorem qAdd_congr_right {a b b' : RatQ} (h : qEq b b') : qEq (qAdd a b) (qAdd a b') := by
  unfold qEq qAdd at *
  simp only [ofNat_mul_exp, Int.add_mul]
  have e1 : a.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat b'.den) =
      a.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e2 : b.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b'.den) =
      b.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat a.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have e3 : b'.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den) =
      b'.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat a.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [e1, e2, e3, h]

private theorem qMul_congr_q {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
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

private theorem qSub_congr_q {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by
  unfold qEq qSub at *
  simp only [ofNat_mul_exp, Int.sub_mul]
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
  rw [t1, t1', t2, t2', ha, hb]

private theorem qMul_sub_decomp' (a b a0 b0 : RatQ) :
    qEq (qSub (qMul a b) (qMul a0 b0))
        (qAdd (qMul (qSub a a0) b) (qMul a0 (qSub b b0))) := by
  unfold qEq qSub qAdd qMul
  simp only [ofNat_mul_exp, Int.sub_mul, Int.mul_sub, Int.add_mul]
  let A := a.num; let B := b.num; let A0 := a0.num; let B0 := b0.num
  let dA := Int.ofNat a.den; let dB := Int.ofNat b.den
  let dA0 := Int.ofNat a0.den; let dB0 := Int.ofNat b0.den
  have lhs_eq : (A * B * (dA0 * dB0) - A0 * B0 * (dA * dB)) *
      (dA * dA0 * dB * (dA0 * (dB * dB0))) =
      (A * B * dA0 * dB0 - A0 * B0 * dA * dB) * (dA * dA0 * dB * (dA0 * dB * dB0)) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have rhs_t1 : (A * dA0 * B - A0 * dA * B) * (dA0 * (dB * dB0)) =
      (A * B * dA0 * dB0 - A0 * B * dA * dB0) * (dA0 * dB) := by
    rw [Int.sub_mul, Int.sub_mul]
    congr 1 <;> simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have rhs_t2 : (A0 * (B * dB0) - A0 * (B0 * dB)) * (dA * dA0 * dB) =
      (A0 * B * dA * dB0 - A0 * B0 * dA * dB) * (dA0 * dB) := by
    rw [Int.sub_mul, Int.sub_mul]
    congr 1 <;> simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have rhs_sum : ((A * dA0 * B - A0 * dA * B) * (dA0 * (dB * dB0)) +
      (A0 * (B * dB0) - A0 * (B0 * dB)) * (dA * dA0 * dB)) =
      (A * B * dA0 * dB0 - A0 * B0 * dA * dB) * (dA0 * dB) := by
    rw [rhs_t1, rhs_t2, ← Int.add_mul]
    congr 1; omega
  have hgoal : (A * B * (dA0 * dB0) - A0 * B0 * (dA * dB)) * (dA * dA0 * dB * (dA0 * (dB * dB0))) =
    ((A * dA0 * B - A0 * dA * B) * (dA0 * (dB * dB0)) +
     (A0 * (B * dB0) - A0 * (B0 * dB)) * (dA * dA0 * dB)) * (dA * dB * (dA0 * dB0)) := by
    rw [lhs_eq, rhs_sum]
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  simpa only [A, B, A0, B0, dA, dB, dA0, dB0, Int.mul_assoc, Int.sub_mul, Int.mul_sub, Int.add_mul] using hgoal

private theorem qMul_scaled_int_add_eq (a b : Int) (S : Nat) (hS : 0 < S) :
    qEq (qAdd (qScaled a S hS) (qScaled b S hS)) (qScaled (a + b) S hS) := by
  unfold qEq qAdd qScaled
  simp only [ofNat_mul_exp, Int.add_mul, Int.mul_assoc]

private theorem qSub_scaled_int_eq (a b : Int) (S : Nat) (hS : 0 < S) :
    qEq (qAbs (qSub (qScaled a S hS) (qScaled b S hS)))
        (qScaled (Int.ofNat (a - b).natAbs) S hS) := by
  unfold qEq qAbs qSub qScaled
  have hf : (a * Int.ofNat S - b * Int.ofNat S).natAbs = (a - b).natAbs * S := by
    rw [← Int.sub_mul, int_natAbs_mul_ofNat]
  rw [hf]
  simp only [ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]

private theorem qDist_midpoint_le {S : Nat} (hS : 0 < S) {lo hi m0 : Int} {r0 : Nat}
    (hCovLo : m0 - Int.ofNat r0 ≤ lo) (hCovHi : hi ≤ m0 + Int.ofNat r0)
    (x : RatQ) (hLo : qLe (qScaled lo S hS) x) (hHi : qLe x (qScaled hi S hS)) :
    qLe (qAbs (qSub x (qScaled m0 S hS))) (qScaled (Int.ofNat r0) S hS) := by
  unfold qLe qScaled at hLo hHi
  unfold qLe qAbs qSub qScaled
  dsimp only at hLo hHi ⊢
  have h1 : (m0 - Int.ofNat r0) * Int.ofNat x.den ≤ x.num * Int.ofNat S :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hCovLo (ofNat_nonneg x.den)) hLo
  have h2 : x.num * Int.ofNat S ≤ (m0 + Int.ofNat r0) * Int.ofNat x.den :=
    Int.le_trans hHi (Int.mul_le_mul_of_nonneg_right hCovHi (ofNat_nonneg x.den))
  rw [Int.sub_mul] at h1; rw [Int.add_mul] at h2
  have habs := int_natAbs_le_of_bounds (a := x.num * Int.ofNat S - m0 * Int.ofNat x.den)
    (b := Int.ofNat r0 * Int.ofNat x.den) (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right habs (ofNat_nonneg S)
  rw [ofNat_mul_exp]
  have hR : Int.ofNat r0 * Int.ofNat x.den * Int.ofNat S =
      Int.ofNat r0 * (Int.ofNat x.den * Int.ofNat S) := Int.mul_assoc _ _ _
  rw [← hR]; exact hm

/-- Parameterized soundness invariant for node values as functions of `x`. -/
def NodeFnOk (S : Nat) (hS : 0 < S) (m0 : Int)
    (fx fm : RatQ) (x : RatQ) (e : NodeEnv) : Prop :=
  qLe (qAbs (qSub fm (qScaled e.vM S hS))) (qScaled (Int.ofNat e.vErr) S hS) ∧
  qLe (qAbs (qSub fx fm)) (qMul (qScaled (Int.ofNat e.lip) S hS) (qAbs (qSub x (qScaled m0 S hS)))) ∧
  qLe (qAbs fx) (qScaled (Int.ofNat e.bound) S hS)

private theorem nodeFnOk_lip_rad {S : Nat} {hS : 0 < S} {m0 : Int} {r0 : Nat}
    {fx fm x : RatQ} {e : NodeEnv}
    (hdist : qLe (qAbs (qSub x (qScaled m0 S hS))) (qScaled (Int.ofNat r0) S hS))
    (hok : NodeFnOk S hS m0 fx fm x e) :
    qLe (qAbs (qSub fx (qScaled e.vM S hS)))
        (qScaled (Int.ofNat (e.vErr + ceilDivNat (e.lip * r0) S)) S hS) := by
  have htri := qSub_tri fx fm (qScaled e.vM S hS)
  have hlip0 : qLe (qOfInt 0) (qScaled (Int.ofNat e.lip) S hS) := by
    unfold qLe qOfInt qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
    exact ofNat_nonneg e.lip
  have h1 := qMul_le_mul_nonneg hlip0 (qAbs_nonneg _) (qLe_refl _) hdist
  have h2 := qLe_trans hok.2.1 (qLe_trans h1 (qMul_scaled_le_ceil e.lip r0 S hS))
  have h3 := qAdd_le_add h2 hok.1
  have h4 := qAdd_scaled_le (ceilDivNat (e.lip * r0) S) e.vErr
    (e.vErr + ceilDivNat (e.lip * r0) S) S hS (by omega)
  exact qLe_trans htri (qLe_trans h3 h4)

private theorem qScaled_err_round {S den : Nat} (hS : 0 < S) (hden : 0 < den)
    (num m : Int) :
    qLe (qAbs (qSub (qScaled num den hden) (qScaled m S hS)))
        (qScaled (Int.ofNat (ceilDivNat (num * Int.ofNat S - m * Int.ofNat den).natAbs den)) S hS) := by
  unfold qLe qAbs qSub qScaled
  simp only [ofNat_mul_exp]
  have hc : Int.ofNat (num * Int.ofNat S - m * Int.ofNat den).natAbs ≤
      Int.ofNat (ceilDivNat (num * Int.ofNat S - m * Int.ofNat den).natAbs den * den) :=
    Int.ofNat_le.mpr (le_ceilDivNat_mul hden)
  simp only [ofNat_mul_exp] at hc
  have hm := Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg S)
  have hR : Int.ofNat (ceilDivNat (num * Int.ofNat S - m * Int.ofNat den).natAbs den) *
      (Int.ofNat den * Int.ofNat S) =
      Int.ofNat (ceilDivNat (num * Int.ofNat S - m * Int.ofNat den).natAbs den) *
      Int.ofNat den * Int.ofNat S := by simp only [Int.mul_assoc]
  rw [hR]; exact hm

private theorem linTerm_round_err {S den : Nat} (hS : 0 < S) (hden : 0 < den)
    (num m : Int) {v : RatQ} {vErr : Nat}
    (hv : qLe (qAbs (qSub v (qScaled m S hS))) (qScaled (Int.ofNat vErr) S hS)) :
    let termM := (num * m) / Int.ofNat den
    let remM := (num * m - termM * Int.ofNat den).natAbs
    qLe (qAbs (qSub (qMul (qScaled num den hden) v) (qScaled termM S hS)))
        (qScaled (Int.ofNat (ceilDivNat (num.natAbs * vErr + remM) den)) S hS) := by
  intro termM remM
  have htri := qSub_tri (qMul (qScaled num den hden) v)
    (qMul (qScaled num den hden) (qScaled m S hS)) (qScaled termM S hS)
  have hp1 : qEq (qSub (qMul (qScaled num den hden) v) (qMul (qScaled num den hden) (qScaled m S hS)))
      (qMul (qScaled num den hden) (qSub v (qScaled m S hS))) := by
    have hd := qMul_sub_decomp' (qScaled num den hden) v (qScaled num den hden) (qScaled m S hS)
    have hz : qEq (qSub (qScaled num den hden) (qScaled num den hden)) (qOfInt 0) := by
      unfold qEq qSub qOfInt; simp only [Int.sub_self, Int.zero_mul]
    have hmul0 : qEq (qMul (qSub (qScaled num den hden) (qScaled num den hden)) v) (qOfInt 0) := by
      unfold qEq qMul qSub qOfInt; simp only [Int.sub_self, Int.zero_mul]
    have hadd0 : qEq (qAdd (qMul (qSub (qScaled num den hden) (qScaled num den hden)) v)
        (qMul (qScaled num den hden) (qSub v (qScaled m S hS))))
        (qMul (qScaled num den hden) (qSub v (qScaled m S hS))) := by
      apply qEq_trans (qAdd_congr_left hmul0)
      unfold qEq qAdd qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
    exact qEq_trans hd hadd0
  have hb1 : qLe (qAbs (qSub (qMul (qScaled num den hden) v) (qMul (qScaled num den hden) (qScaled m S hS))))
      (qScaled (Int.ofNat (num.natAbs * vErr)) (den * S) (Nat.mul_pos hden hS)) := by
    have h1 := qLe_of_qEq_left (qEq_symm (qAbs_congr hp1))
      (qLe_of_qEq_left (qEq_symm (qAbs_mul _ _))
        (qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (qLe_refl _) hv))
    have h2 : qEq (qMul (qAbs (qScaled num den hden)) (qScaled (Int.ofNat vErr) S hS))
        (qScaled (Int.ofNat (num.natAbs * vErr)) (den * S) (Nat.mul_pos hden hS)) := by
      unfold qEq qMul qAbs qScaled; simp only [ofNat_mul_exp]
    exact qLe_of_qEq_right h2 h1
  have hb2 : qLe (qAbs (qSub (qMul (qScaled num den hden) (qScaled m S hS)) (qScaled termM S hS)))
      (qScaled (Int.ofNat remM) (den * S) (Nat.mul_pos hden hS)) := by
    unfold qLe qAbs qSub qMul qScaled
    simp only [ofNat_mul_exp]
    have hrem : (num * (m * Int.ofNat S) - termM * (Int.ofNat den * Int.ofNat S)).natAbs = remM * S := by
      have : num * (m * Int.ofNat S) - termM * (Int.ofNat den * Int.ofNat S) =
          (num * m - termM * Int.ofNat den) * Int.ofNat S := by
        rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
      rw [this, int_natAbs_mul_ofNat]
    have hgoal : Int.ofNat (num * (m * Int.ofNat S) - termM * (Int.ofNat den * Int.ofNat S)).natAbs * Int.ofNat (den * S) ≤
      Int.ofNat remM * (Int.ofNat den * Int.ofNat S * Int.ofNat S) := by
      rw [hrem, ofNat_mul_exp, ofNat_mul_exp]
      have hle : Int.ofNat remM * Int.ofNat S * (Int.ofNat den * Int.ofNat S) =
          Int.ofNat remM * (Int.ofNat den * Int.ofNat S * Int.ofNat S) := by
        simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
      rw [hle]; exact Int.le_refl _
    simpa only [Int.mul_assoc, ofNat_mul_exp] using hgoal
  have hcomb := qLe_trans htri (qAdd_le_add hb1 hb2)
  have hceil : qLe (qAdd (qScaled (Int.ofNat (num.natAbs * vErr)) (den * S) (Nat.mul_pos hden hS))
                         (qScaled (Int.ofNat remM) (den * S) (Nat.mul_pos hden hS)))
                   (qScaled (Int.ofNat (ceilDivNat (num.natAbs * vErr + remM) den)) S hS) := by
    unfold qLe qAdd qScaled
    simp only [ofNat_mul_exp]
    have hc : Int.ofNat (num.natAbs * vErr + remM) ≤
        Int.ofNat (ceilDivNat (num.natAbs * vErr + remM) den * den) :=
      Int.ofNat_le.mpr (le_ceilDivNat_mul hden)
    rw [ofNat_add_exp, ofNat_mul_exp] at hc
    have hfactor : (0 : Int) ≤ (Int.ofNat den * Int.ofNat S) * Int.ofNat S :=
      Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg den) (ofNat_nonneg S)) (ofNat_nonneg S)
    have hm := Int.mul_le_mul_of_nonneg_right hc hfactor
    have hL : (Int.ofNat num.natAbs * Int.ofNat vErr * (Int.ofNat den * Int.ofNat S) +
        Int.ofNat remM * (Int.ofNat den * Int.ofNat S)) * Int.ofNat S =
        (Int.ofNat num.natAbs * Int.ofNat vErr + Int.ofNat remM) * (Int.ofNat den * Int.ofNat S * Int.ofNat S) := by
      rw [← Int.add_mul, Int.mul_assoc]
    have hR : Int.ofNat (ceilDivNat (num.natAbs * vErr + remM) den) *
        (Int.ofNat den * Int.ofNat S * (Int.ofNat den * Int.ofNat S)) =
        Int.ofNat (ceilDivNat (num.natAbs * vErr + remM) den) * Int.ofNat den *
        (Int.ofNat den * Int.ofNat S * Int.ofNat S) := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    rw [hL, hR]; exact hm
  exact qLe_trans hcomb hceil

private theorem qMul_scaled_div_le_ceil {S den : Nat} (hS : 0 < S) (hden : 0 < den)
    (num : Int) (k : Nat) :
    qLe (qMul (qAbs (qScaled num den hden)) (qScaled (Int.ofNat k) S hS))
        (qScaled (Int.ofNat (ceilDivNat (num.natAbs * k) den)) S hS) := by
  unfold qLe qMul qAbs qScaled
  simp only [ofNat_mul_exp]
  have hc : Int.ofNat (num.natAbs * k) ≤ Int.ofNat (ceilDivNat (num.natAbs * k) den * den) :=
    Int.ofNat_le.mpr (le_ceilDivNat_mul hden)
  simp only [ofNat_mul_exp] at hc
  have hm := Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg S)
  have hR : Int.ofNat (ceilDivNat (num.natAbs * k) den) * (Int.ofNat den * Int.ofNat S) =
      Int.ofNat (ceilDivNat (num.natAbs * k) den) * Int.ofNat den * Int.ofNat S := by
    simp only [Int.mul_assoc]
  rw [hR]; exact hm

private theorem envLinTerms_sound {S : Nat} (hS : 0 < S) {m0 : Int}
    {valsX valsM : List RatQ} {envs : List NodeEnv} {x : RatQ}
    (hPrev : ∀ i, i < envs.length →
      NodeFnOk S hS m0 (valsX.getD i (qOfInt 0)) (valsM.getD i (qOfInt 0)) x
        (envs.getD i { vM := 0, vErr := 0, lip := 0, bound := 0 }))
    (terms : List LinTerm)
    (hValid : ∀ t ∈ terms, t.idx < envs.length ∧ 0 < t.den) :
    let e := envLinTerms S envs terms
    qLe (qAbs (qSub (evalLinTerms valsM terms) (qScaled e.vM S hS))) (qScaled (Int.ofNat e.vErr) S hS) ∧
    qLe (qAbs (qSub (evalLinTerms valsX terms) (evalLinTerms valsM terms)))
        (qMul (qScaled (Int.ofNat e.lip) S hS) (qAbs (qSub x (qScaled m0 S hS)))) ∧
    qLe (qAbs (evalLinTerms valsX terms)) (qScaled (Int.ofNat e.bound) S hS) := by
  induction terms with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · unfold evalLinTerms envLinTerms qLe qAbs qSub qOfInt qScaled; simp
    · unfold evalLinTerms envLinTerms qLe qAbs qSub qOfInt qMul qScaled; simp
    · unfold evalLinTerms envLinTerms qLe qAbs qOfInt qScaled; simp
  | cons t rest ih =>
    have ht := hValid t (List.Mem.head _)
    have hrest := ih (fun t' ht' => hValid t' (List.Mem.tail _ ht'))
    have hden : 0 < t.den := ht.2
    have hdenB : (t.den == 0) = false := by
      cases h : (t.den == 0)
      · rfl
      · have := eq_of_beq h; omega
    have hnode := hPrev t.idx ht.1
    let e := envs.getD t.idx { vM := 0, vErr := 0, lip := 0, bound := 0 }
    let rEnv := envLinTerms S envs rest
    let termM := (t.num * e.vM) / Int.ofNat t.den
    let remM := (t.num * e.vM - termM * Int.ofNat t.den).natAbs
    let termErr := ceilDivNat (t.num.natAbs * e.vErr + remM) t.den
    let termLip := ceilDivNat (t.num.natAbs * e.lip) t.den
    let termB := ceilDivNat (t.num.natAbs * e.bound) t.den
    have heq_env : envLinTerms S envs (t :: rest) =
        { vM := termM + rEnv.vM, vErr := termErr + rEnv.vErr,
          lip := termLip + rEnv.lip, bound := termB + rEnv.bound } := by
      simp only [envLinTerms, hdenB, Bool.false_eq_true, ↓reduceIte]
    have hevalX : evalLinTerms valsX (t :: rest) =
        qAdd (qMul (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0))) (evalLinTerms valsX rest) := by
      simp only [evalLinTerms, hden, ↓reduceDIte]
    have hevalM : evalLinTerms valsM (t :: rest) =
        qAdd (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0))) (evalLinTerms valsM rest) := by
      simp only [evalLinTerms, hden, ↓reduceDIte]
    rw [heq_env, hevalX, hevalM]
    refine ⟨?_, ?_, ?_⟩
    · have htErr := linTerm_round_err hS hden t.num e.vM hnode.1
      have hsum := qAdd_sub_tri_add
        (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0)))
        (qScaled termM S hS)
        (evalLinTerms valsM rest)
        (qScaled rEnv.vM S hS)
      have hsubEq : qEq (qAbs (qSub
          (qAdd (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0))) (evalLinTerms valsM rest))
          (qScaled (termM + rEnv.vM) S hS)))
          (qAbs (qSub
          (qAdd (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0))) (evalLinTerms valsM rest))
          (qAdd (qScaled termM S hS) (qScaled rEnv.vM S hS)))) :=
        qAbs_congr (qSub_congr_q (qEq_refl _) (qEq_symm (qMul_scaled_int_add_eq termM rEnv.vM S hS)))
      have hadd := qAdd_le_add htErr hrest.1
      exact qLe_of_qEq_left (qEq_symm hsubEq)
        (qLe_trans hsum (qLe_trans hadd (qAdd_scaled_le termErr rEnv.vErr (termErr + rEnv.vErr) S hS (Nat.le_refl _))))
    · have hsum := qAdd_sub_tri_add
        (qMul (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0)))
        (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0)))
        (evalLinTerms valsX rest)
        (evalLinTerms valsM rest)
      have hp1 : qEq (qSub (qMul (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0)))
          (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0))))
          (qMul (qScaled t.num t.den hden) (qSub (valsX.getD t.idx (qOfInt 0)) (valsM.getD t.idx (qOfInt 0)))) := by
        have hd := qMul_sub_decomp' (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0))
          (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0))
        have hz : qEq (qMul (qSub (qScaled t.num t.den hden) (qScaled t.num t.den hden))
            (valsX.getD t.idx (qOfInt 0))) (qOfInt 0) := by
          unfold qEq qMul qSub qOfInt; simp only [Int.sub_self, Int.zero_mul]
        apply qEq_trans hd (qEq_trans (qAdd_congr_left hz) _)
        unfold qEq qAdd qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
      have htLip : qLe (qAbs (qSub (qMul (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0)))
          (qMul (qScaled t.num t.den hden) (valsM.getD t.idx (qOfInt 0)))))
          (qMul (qScaled (Int.ofNat termLip) S hS) (qAbs (qSub x (qScaled m0 S hS)))) := by
        have h1 := qMul_le_mul_nonneg (qAbs_nonneg (qScaled t.num t.den hden))
          (qAbs_nonneg (qSub (valsX.getD t.idx (qOfInt 0)) (valsM.getD t.idx (qOfInt 0))))
          (qLe_refl _) hnode.2.1
        have hassoc : qEq (qMul (qAbs (qScaled t.num t.den hden))
            (qMul (qScaled (Int.ofNat e.lip) S hS) (qAbs (qSub x (qScaled m0 S hS)))))
            (qMul (qMul (qAbs (qScaled t.num t.den hden)) (qScaled (Int.ofNat e.lip) S hS))
                  (qAbs (qSub x (qScaled m0 S hS)))) := by
          unfold qEq qMul; simp only [ofNat_mul_exp, Int.mul_assoc]
        have hnn_term : qLe (qOfInt 0) (qMul (qAbs (qScaled t.num t.den hden)) (qScaled (Int.ofNat e.lip) S hS)) := by
          unfold qLe qOfInt qMul qAbs qScaled
          simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
          exact Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
        have h2 := qMul_le_mul_nonneg hnn_term
          (qAbs_nonneg (qSub x (qScaled m0 S hS)))
          (qMul_scaled_div_le_ceil hS hden t.num e.lip)
          (qLe_refl (qAbs (qSub x (qScaled m0 S hS))))
        exact qLe_trans (qLe_of_qEq_left (qEq_symm (qAbs_congr hp1)) (qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) h1))
          (qLe_trans (qLe_of_qEq_left (qEq_symm hassoc) (qLe_refl _)) h2)
      have hadd := qAdd_le_add htLip hrest.2.1
      have hdist_add := qAdd_mul_right
        (qScaled (Int.ofNat termLip) S hS)
        (qScaled (Int.ofNat rEnv.lip) S hS)
        (qAbs (qSub x (qScaled m0 S hS)))
      have hlip_sum := qMul_le_mul_nonneg
        (by unfold qLe qAdd qOfInt qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
            exact Int.add_nonneg (Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
              (Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)))
        (qAbs_nonneg (qSub x (qScaled m0 S hS)))
        (qAdd_scaled_le termLip rEnv.lip (termLip + rEnv.lip) S hS (Nat.le_refl _))
        (qLe_refl (qAbs (qSub x (qScaled m0 S hS))))
      exact qLe_trans hsum (qLe_trans hadd (qLe_trans (qLe_of_qEq_left (qEq_symm hdist_add) (qLe_refl _)) hlip_sum))
    · have htri := qAbs_add_le
        (qMul (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0)))
        (evalLinTerms valsX rest)
      have htB : qLe (qAbs (qMul (qScaled t.num t.den hden) (valsX.getD t.idx (qOfInt 0))))
          (qScaled (Int.ofNat termB) S hS) := by
        have h1 := qMul_le_mul_nonneg
          (qAbs_nonneg (qScaled t.num t.den hden))
          (qAbs_nonneg (valsX.getD t.idx (qOfInt 0)))
          (qLe_refl (qAbs (qScaled t.num t.den hden)))
          hnode.2.2
        exact qLe_trans (qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) h1)
          (qMul_scaled_div_le_ceil hS hden t.num e.bound)
      exact qLe_trans htri (qLe_trans (qAdd_le_add htB hrest.2.2)
        (qAdd_scaled_le termB rEnv.bound (termB + rEnv.bound) S hS (Nat.le_refl _)))

private theorem qAbs_le_max_bounds {S : Nat} (hS : 0 < S) {lo hi : Int} {x : RatQ}
    (hLo : qLe (qScaled lo S hS) x) (hHi : qLe x (qScaled hi S hS)) :
    qLe (qAbs x) (qScaled (Int.ofNat (Nat.max lo.natAbs hi.natAbs)) S hS) := by
  unfold qLe qScaled at hLo hHi
  unfold qLe qAbs qScaled
  dsimp only at hLo hHi ⊢
  have hloAbs : -Int.ofNat (Nat.max lo.natAbs hi.natAbs) ≤ lo := by
    have h1 : lo.natAbs ≤ Nat.max lo.natAbs hi.natAbs := Nat.le_max_left _ _
    have h2 : Int.ofNat lo.natAbs ≤ Int.ofNat (Nat.max lo.natAbs hi.natAbs) := Int.ofNat_le.mpr h1
    have h3 := int_neg_natAbs_le lo
    omega
  have hhiAbs : hi ≤ Int.ofNat (Nat.max lo.natAbs hi.natAbs) := by
    have h1 : hi.natAbs ≤ Nat.max lo.natAbs hi.natAbs := Nat.le_max_right _ _
    have h2 : Int.ofNat hi.natAbs ≤ Int.ofNat (Nat.max lo.natAbs hi.natAbs) := Int.ofNat_le.mpr h1
    have h3 := int_le_natAbs hi
    omega
  have hm1 := Int.mul_le_mul_of_nonneg_right hloAbs (ofNat_nonneg x.den)
  have hm2 := Int.mul_le_mul_of_nonneg_right hhiAbs (ofNat_nonneg x.den)
  rw [Int.neg_mul] at hm1
  have habs := int_natAbs_le_of_bounds (a := x.num * Int.ofNat S)
    (b := Int.ofNat (Nat.max lo.natAbs hi.natAbs) * Int.ofNat x.den) (by omega) (by omega)
  rw [int_natAbs_mul_ofNat, ofNat_mul_exp] at habs
  exact int_le_of_mul_pos (ofNat_pos hS) (Int.mul_le_mul_of_nonneg_right habs (ofNat_nonneg S))

private theorem envSingleNode_sound {S : Nat} (hS : 0 < S) {lo hi m0 : Int} {r0 : Nat}
    {spec : PolyDAGSpec} {valsX valsM : List RatQ} {envs : List NodeEnv} {x : RatQ}
    (hCovLo : m0 - Int.ofNat r0 ≤ lo) (hCovHi : hi ≤ m0 + Int.ofNat r0)
    (hLo : qLe (qScaled lo S hS) x) (hHi : qLe x (qScaled hi S hS))
    (hPrev : ∀ i, i < envs.length →
      NodeFnOk S hS m0 (valsX.getD i (qOfInt 0)) (valsM.getD i (qOfInt 0)) x
        (envs.getD i { vM := 0, vErr := 0, lip := 0, bound := 0 }))
    (node : PolyDAGNode) (hVal : validDAGNode envs.length spec node = true) :
    NodeFnOk S hS m0
      (evalSingleNode valsX x node) (evalSingleNode valsM (qScaled m0 S hS) node)
      x (envSingleNode S lo hi m0 r0 envs node) := by
  have hdist := qDist_midpoint_le hS hCovLo hCovHi x hLo hHi
  cases node with
  | var =>
    simp only [evalSingleNode, envSingleNode]
    refine ⟨?_, ?_, qAbs_le_max_bounds hS hLo hHi⟩
    · unfold qLe qAbs qSub qScaled; simp
    · unfold qLe qMul qScaled; simp only [ofNat_mul_exp]
      have hcomm : Int.ofNat S * Int.ofNat (x.num * Int.ofNat S - m0 * Int.ofNat x.den).natAbs =
          Int.ofNat (x.num * Int.ofNat S - m0 * Int.ofNat x.den).natAbs * Int.ofNat S :=
        Int.mul_comm _ _
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
      exact Int.le_refl _
  | const num den =>
    simp only [validDAGNode, Bool.and_eq_true, decide_eq_true_eq] at hVal
    have hden : 0 < den := hVal.1.1
    have hdenB : (den == 0) = false := by
      cases h : (den == 0)
      · rfl
      · have := eq_of_beq h; omega
    simp only [evalSingleNode, envSingleNode, hden, ↓reduceDIte, hdenB, Bool.false_eq_true]
    have hmid := qScaled_err_round hS hden num ((num * Int.ofNat S) / Int.ofNat den)
    refine ⟨hmid, ?_, qAbs_le_of_sub_scaled hS hmid⟩
    dsimp only [qLe, qAbs, qSub, qMul, qScaled]
    rw [Int.sub_self]
    change (0 : Int) * _ ≤ (0 : Int) * _ * _
    simp
  | lincomb terms =>
    simp only [validDAGNode, Bool.and_eq_true, List.all_eq_true] at hVal
    have hvt : ∀ t ∈ terms, t.idx < envs.length ∧ 0 < t.den := by
      intro t ht
      have h := hVal.2 t ht
      simp only [validLinTerm, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1.1, h.1.1.1.2⟩
    have hlin := envLinTerms_sound hS hPrev terms hvt
    simp only [evalSingleNode, envSingleNode]
    let raw := envLinTerms S envs terms
    let lipB := raw.vM.natAbs + raw.vErr + ceilDivNat (raw.lip * r0) S
    refine ⟨hlin.1, hlin.2.1, ?_⟩
    have hmin_cases : Nat.min raw.bound lipB = raw.bound ∨ Nat.min raw.bound lipB = lipB := by
      by_cases hle : raw.bound ≤ lipB
      · left; exact Nat.min_eq_left hle
      · right; exact Nat.min_eq_right (by omega)
    rcases hmin_cases with heq | heq
    · rw [heq]; exact hlin.2.2
    · rw [heq]
      have hlip_b := nodeFnOk_lip_rad hdist ⟨hlin.1, hlin.2.1, hlin.2.2⟩
      have hbound := qAbs_le_of_sub_scaled hS hlip_b
      have hassoc : raw.vM.natAbs + (raw.vErr + ceilDivNat (raw.lip * r0) S) = lipB := by
        dsimp only [lipB]; omega
      exact qLe_of_qEq_right (by unfold qEq qScaled; rw [hassoc]) hbound
  | mul a b =>
    simp only [validDAGNode, Bool.and_eq_true, decide_eq_true_eq] at hVal
    have ha := hPrev a hVal.1
    have hb := hPrev b hVal.2
    simp only [evalSingleNode, envSingleNode]
    let ea := envs.getD a { vM := 0, vErr := 0, lip := 0, bound := 0 }
    let eb := envs.getD b { vM := 0, vErr := 0, lip := 0, bound := 0 }
    let vax := valsX.getD a (qOfInt 0)
    let vam := valsM.getD a (qOfInt 0)
    let vbx := valsX.getD b (qOfInt 0)
    let vbm := valsM.getD b (qOfInt 0)
    let prodM := ea.vM * eb.vM
    let vM := prodM / Int.ofNat S
    let remM := (prodM - vM * Int.ofNat S).natAbs
    let errNum := ea.vErr * (eb.vM.natAbs + eb.vErr) + ea.vM.natAbs * eb.vErr + remM
    let vErr := ceilDivNat errNum S
    let lipNum := ea.lip * eb.bound + (ea.vM.natAbs + ea.vErr) * eb.lip
    let lip := ceilDivNat lipNum S
    let directB := ceilDivNat (ea.bound * eb.bound) S
    let lipB := vM.natAbs + vErr + ceilDivNat (lip * r0) S
    have hmid : qLe (qAbs (qSub (qMul vam vbm) (qScaled vM S hS))) (qScaled (Int.ofNat vErr) S hS) := by
      have htri := qSub_tri (qMul vam vbm) (qMul (qScaled ea.vM S hS) (qScaled eb.vM S hS)) (qScaled vM S hS)
      have hdec := qMul_sub_decomp' vam vbm (qScaled ea.vM S hS) (qScaled eb.vM S hS)
      have hvbm_abs := qAbs_le_of_sub_scaled hS hb.1
      have h1a : qLe (qAbs (qMul (qSub vam (qScaled ea.vM S hS)) vbm))
          (qScaled (Int.ofNat (ea.vErr * (eb.vM.natAbs + eb.vErr))) (S * S) (Nat.mul_pos hS hS)) := by
        have hm := qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) ha.1 hvbm_abs
        have he : qEq (qMul (qScaled (Int.ofNat ea.vErr) S hS)
            (qScaled (Int.ofNat (eb.vM.natAbs + eb.vErr)) S hS))
            (qScaled (Int.ofNat (ea.vErr * (eb.vM.natAbs + eb.vErr))) (S * S) (Nat.mul_pos hS hS)) := by
          unfold qEq qMul qScaled; simp only [ofNat_mul_exp]
        exact qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) (qLe_of_qEq_right he hm)
      have h1b : qLe (qAbs (qMul (qScaled ea.vM S hS) (qSub vbm (qScaled eb.vM S hS))))
          (qScaled (Int.ofNat (ea.vM.natAbs * eb.vErr)) (S * S) (Nat.mul_pos hS hS)) := by
        have hm := qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _)
          (qLe_of_qEq_left (qEq_symm (qAbs_scaled_int ea.vM S hS)) (qLe_refl _)) hb.1
        have he : qEq (qMul (qScaled (Int.ofNat ea.vM.natAbs) S hS) (qScaled (Int.ofNat eb.vErr) S hS))
            (qScaled (Int.ofNat (ea.vM.natAbs * eb.vErr)) (S * S) (Nat.mul_pos hS hS)) := by
          unfold qEq qMul qScaled; simp only [ofNat_mul_exp]
        exact qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) (qLe_of_qEq_right he hm)
      have h1 := qLe_of_qEq_left (qEq_symm (qAbs_congr hdec))
        (qLe_trans (qAbs_add_le _ _) (qAdd_le_add h1a h1b))
      have h2 : qLe (qAbs (qSub (qMul (qScaled ea.vM S hS) (qScaled eb.vM S hS)) (qScaled vM S hS)))
          (qScaled (Int.ofNat remM) (S * S) (Nat.mul_pos hS hS)) := by
        unfold qLe qAbs qSub qMul qScaled
        simp only [ofNat_mul_exp]
        have hr : (ea.vM * (eb.vM * Int.ofNat S) - vM * (Int.ofNat S * Int.ofNat S)).natAbs = remM * S := by
          have : ea.vM * (eb.vM * Int.ofNat S) - vM * (Int.ofNat S * Int.ofNat S) =
              (ea.vM * eb.vM - vM * Int.ofNat S) * Int.ofNat S := by
            rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
          rw [this, int_natAbs_mul_ofNat]
        have hg : Int.ofNat (ea.vM * (eb.vM * Int.ofNat S) - vM * (Int.ofNat S * Int.ofNat S)).natAbs * Int.ofNat (S * S) ≤
          Int.ofNat remM * (Int.ofNat S * Int.ofNat S * Int.ofNat S) := by
          rw [hr, ofNat_mul_exp, ofNat_mul_exp]
          have : Int.ofNat remM * Int.ofNat S * (Int.ofNat S * Int.ofNat S) =
              Int.ofNat remM * (Int.ofNat S * Int.ofNat S * Int.ofNat S) := by simp only [Int.mul_assoc]
          rw [this]; exact Int.le_refl _
        simpa only [Int.mul_assoc, ofNat_mul_exp] using hg
      have hsum_err : qLe
          (qAdd (qAdd (qScaled (Int.ofNat (ea.vErr * (eb.vM.natAbs + eb.vErr))) (S * S) (Nat.mul_pos hS hS))
                      (qScaled (Int.ofNat (ea.vM.natAbs * eb.vErr)) (S * S) (Nat.mul_pos hS hS)))
                (qScaled (Int.ofNat remM) (S * S) (Nat.mul_pos hS hS)))
          (qScaled (Int.ofNat vErr) S hS) := by
        have hs1 := qAdd_scaled_le (ea.vErr * (eb.vM.natAbs + eb.vErr)) (ea.vM.natAbs * eb.vErr)
          (ea.vErr * (eb.vM.natAbs + eb.vErr) + ea.vM.natAbs * eb.vErr) (S * S) (Nat.mul_pos hS hS) (Nat.le_refl _)
        have hs2 := qAdd_scaled_le (ea.vErr * (eb.vM.natAbs + eb.vErr) + ea.vM.natAbs * eb.vErr) remM
          errNum (S * S) (Nat.mul_pos hS hS) (Nat.le_refl _)
        have hstep := qLe_trans (qAdd_le_add hs1 (qLe_refl _)) hs2
        have hceil : qLe (qScaled (Int.ofNat errNum) (S * S) (Nat.mul_pos hS hS))
            (qScaled (Int.ofNat vErr) S hS) := by
          unfold qLe qScaled
          have hc : Int.ofNat errNum ≤ Int.ofNat (vErr * S) := Int.ofNat_le.mpr (le_ceilDivNat_mul hS)
          simp only [ofNat_mul_exp] at hc ⊢
          have hm := Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg S)
          have hR : Int.ofNat vErr * (Int.ofNat S * Int.ofNat S) =
              Int.ofNat vErr * Int.ofNat S * Int.ofNat S := by simp only [Int.mul_assoc]
          rw [hR]; exact hm
        exact qLe_trans hstep hceil
      exact qLe_trans htri (qLe_trans (qAdd_le_add h1 h2) hsum_err)
    have hlip : qLe (qAbs (qSub (qMul vax vbx) (qMul vam vbm)))
        (qMul (qScaled (Int.ofNat lip) S hS) (qAbs (qSub x (qScaled m0 S hS)))) := by
      have hdec := qMul_sub_decomp' vax vbx vam vbm
      have hvam_abs := qAbs_le_of_sub_scaled hS ha.1
      have hd_nn := qAbs_nonneg (qSub x (qScaled m0 S hS))
      have h1a : qLe (qAbs (qMul (qSub vax vam) vbx))
          (qMul (qScaled (Int.ofNat (ea.lip * eb.bound)) (S * S) (Nat.mul_pos hS hS))
                (qAbs (qSub x (qScaled m0 S hS)))) := by
        have hm := qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) ha.2.1 hb.2.2
        have hre : qEq (qMul (qMul (qScaled (Int.ofNat ea.lip) S hS) (qAbs (qSub x (qScaled m0 S hS))))
                             (qScaled (Int.ofNat eb.bound) S hS))
            (qMul (qScaled (Int.ofNat (ea.lip * eb.bound)) (S * S) (Nat.mul_pos hS hS))
                  (qAbs (qSub x (qScaled m0 S hS)))) := by
          unfold qEq qMul qScaled; simp only [ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
        exact qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) (qLe_of_qEq_right hre hm)
      have h1b : qLe (qAbs (qMul vam (qSub vbx vbm)))
          (qMul (qScaled (Int.ofNat ((ea.vM.natAbs + ea.vErr) * eb.lip)) (S * S) (Nat.mul_pos hS hS))
                (qAbs (qSub x (qScaled m0 S hS)))) := by
        have hm := qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) hvam_abs hb.2.1
        have hre : qEq (qMul (qScaled (Int.ofNat (ea.vM.natAbs + ea.vErr)) S hS)
                             (qMul (qScaled (Int.ofNat eb.lip) S hS) (qAbs (qSub x (qScaled m0 S hS)))))
            (qMul (qScaled (Int.ofNat ((ea.vM.natAbs + ea.vErr) * eb.lip)) (S * S) (Nat.mul_pos hS hS))
                  (qAbs (qSub x (qScaled m0 S hS)))) := by
          unfold qEq qMul qScaled; simp only [ofNat_mul_exp, Int.mul_assoc]
        exact qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) (qLe_of_qEq_right hre hm)
      have hcomb := qLe_of_qEq_left (qEq_symm (qAbs_congr hdec))
        (qLe_trans (qAbs_add_le _ _) (qAdd_le_add h1a h1b))
      have hfac := qAdd_mul_right
        (qScaled (Int.ofNat (ea.lip * eb.bound)) (S * S) (Nat.mul_pos hS hS))
        (qScaled (Int.ofNat ((ea.vM.natAbs + ea.vErr) * eb.lip)) (S * S) (Nat.mul_pos hS hS))
        (qAbs (qSub x (qScaled m0 S hS)))
      have hadd := qAdd_scaled_le (ea.lip * eb.bound) ((ea.vM.natAbs + ea.vErr) * eb.lip)
        lipNum (S * S) (Nat.mul_pos hS hS) (Nat.le_refl _)
      have hceil : qLe (qScaled (Int.ofNat lipNum) (S * S) (Nat.mul_pos hS hS))
          (qScaled (Int.ofNat lip) S hS) := by
        unfold qLe qScaled
        have hc : Int.ofNat lipNum ≤ Int.ofNat (lip * S) := Int.ofNat_le.mpr (le_ceilDivNat_mul hS)
        simp only [ofNat_mul_exp] at hc ⊢
        have hm := Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg S)
        have hR : Int.ofNat lip * (Int.ofNat S * Int.ofNat S) = Int.ofNat lip * Int.ofNat S * Int.ofNat S := by
          simp only [Int.mul_assoc]
        rw [hR]; exact hm
      have hnn : qLe (qOfInt 0)
          (qAdd (qScaled (Int.ofNat (ea.lip * eb.bound)) (S * S) (Nat.mul_pos hS hS))
                (qScaled (Int.ofNat ((ea.vM.natAbs + ea.vErr) * eb.lip)) (S * S) (Nat.mul_pos hS hS))) := by
        unfold qLe qAdd qOfInt qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
        exact Int.add_nonneg (Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
          (Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
      have hmul_lip := qMul_le_mul_nonneg hnn hd_nn (qLe_trans hadd hceil) (qLe_refl _)
      exact qLe_trans hcomb (qLe_trans (qLe_of_qEq_left (qEq_symm hfac) (qLe_refl _)) hmul_lip)
    refine ⟨hmid, hlip, ?_⟩
    have hmin_cases : Nat.min directB lipB = directB ∨ Nat.min directB lipB = lipB := by
      by_cases hle : directB ≤ lipB
      · left; exact Nat.min_eq_left hle
      · right; exact Nat.min_eq_right (by omega)
    rcases hmin_cases with heq | heq
    · rw [heq]
      have hm := qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) ha.2.2 hb.2.2
      exact qLe_trans (qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) hm)
        (qMul_scaled_le_ceil ea.bound eb.bound S hS)
    · rw [heq]
      have hdir : qLe (qAbs (qMul vax vbx)) (qScaled (Int.ofNat directB) S hS) := by
        have hm := qMul_le_mul_nonneg (qAbs_nonneg _) (qAbs_nonneg _) ha.2.2 hb.2.2
        exact qLe_trans (qLe_of_qEq_left (qEq_symm (qAbs_mul _ _)) hm)
          (qMul_scaled_le_ceil ea.bound eb.bound S hS)
      have hrad := nodeFnOk_lip_rad
        (e := { vM := vM, vErr := vErr, lip := lip, bound := directB })
        hdist ⟨hmid, hlip, hdir⟩
      have hbound := qAbs_le_of_sub_scaled hS hrad
      have hassoc : vM.natAbs + (vErr + ceilDivNat (lip * r0) S) = lipB := by
        dsimp only [lipB]; omega
      have heq_s : qEq (qScaled (Int.ofNat (vM.natAbs + (vErr + ceilDivNat (lip * r0) S))) S hS)
          (qScaled (Int.ofNat lipB) S hS) := by
        rw [hassoc]; rfl
      exact qLe_of_qEq_right heq_s hbound

private theorem getD_append_lt {α : Type} (xs : List α) (v : α) (i : Nat) (d : α)
    (hi : i < xs.length) :
    (xs ++ [v]).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih k (by omega)

private theorem getD_append_eq {α : Type} (xs : List α) (v : α) (d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, List.length_cons, List.getD_cons_succ, ih]

private theorem evalDAGNodes_sound {S : Nat} (hS : 0 < S) {lo hi m0 : Int} {r0 : Nat}
    {spec : PolyDAGSpec} {x : RatQ}
    (hCovLo : m0 - Int.ofNat r0 ≤ lo) (hCovHi : hi ≤ m0 + Int.ofNat r0)
    (hLo : qLe (qScaled lo S hS) x) (hHi : qLe x (qScaled hi S hS))
    (nodes : List PolyDAGNode) :
    ∀ (accX accM : List RatQ) (accE : List NodeEnv),
      accX.length = accE.length →
      accM.length = accE.length →
      (∀ i, i < accE.length →
        NodeFnOk S hS m0 (accX.getD i (qOfInt 0)) (accM.getD i (qOfInt 0)) x
          (accE.getD i { vM := 0, vErr := 0, lip := 0, bound := 0 })) →
      validDAGNodesAux accE.length spec nodes = true →
      let outX := evalDAGNodes x nodes accX
      let outM := evalDAGNodes (qScaled m0 S hS) nodes accM
      let outE := envDAGNodes S lo hi m0 r0 nodes accE
      outX.length = outE.length ∧
      outM.length = outE.length ∧
      (∀ i, i < outE.length →
        NodeFnOk S hS m0 (outX.getD i (qOfInt 0)) (outM.getD i (qOfInt 0)) x
          (outE.getD i { vM := 0, vErr := 0, lip := 0, bound := 0 })) := by
  induction nodes with
  | nil =>
    intro accX accM accE hX hM hPrev _
    exact ⟨hX, hM, hPrev⟩
  | cons n rest ih =>
    intro accX accM accE hX hM hPrev hVal
    simp only [validDAGNodesAux, Bool.and_eq_true] at hVal
    have hcur := envSingleNode_sound hS hCovLo hCovHi hLo hHi hPrev n hVal.1
    let vx := evalSingleNode accX x n
    let vm := evalSingleNode accM (qScaled m0 S hS) n
    let e := envSingleNode S lo hi m0 r0 accE n
    have hX' : (accX ++ [vx]).length = (accE ++ [e]).length := by simp [hX]
    have hM' : (accM ++ [vm]).length = (accE ++ [e]).length := by simp [hM]
    have hPrev' : ∀ i, i < (accE ++ [e]).length →
        NodeFnOk S hS m0 ((accX ++ [vx]).getD i (qOfInt 0))
          ((accM ++ [vm]).getD i (qOfInt 0)) x
          ((accE ++ [e]).getD i { vM := 0, vErr := 0, lip := 0, bound := 0 }) := by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < accE.length
      · rw [getD_append_lt accX vx i (qOfInt 0) (by omega),
            getD_append_lt accM vm i (qOfInt 0) (by omega),
            getD_append_lt accE e i _ hlt]
        exact hPrev i hlt
      · have heq : i = accE.length := by omega
        subst heq
        rw [← hX, getD_append_eq, hX, ← hM, getD_append_eq, hM, getD_append_eq]
        exact hcur
    have hVal' : validDAGNodesAux (accE ++ [e]).length spec rest = true := by
      simpa [List.length_append] using hVal.2
    exact ih (accX ++ [vx]) (accM ++ [vm]) (accE ++ [e]) hX' hM' hPrev' hVal'

private theorem qEq_of_le_antisymm {x y : RatQ} (h1 : qLe x y) (h2 : qLe y x) : qEq x y := by
  unfold qLe qEq at *; omega

private theorem qLe_of_sq_le_nonneg {a b : RatQ} (_ha : qLe (qOfInt 0) a) (hb : qLe (qOfInt 0) b)
    (hsq : qLe (qMul a a) (qMul b b)) : qLe a b := by
  apply Classical.byContradiction
  intro hnot
  unfold qLe qOfInt qMul at *
  simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, ofNat_mul_exp] at *
  have hgt : b.num * Int.ofNat a.den < a.num * Int.ofNat b.den := by omega
  have hnonneg : 0 ≤ b.num * Int.ofNat a.den := Int.mul_nonneg hb (ofNat_nonneg a.den)
  have hpos_a : 0 < a.num * Int.ofNat b.den := by omega
  have hm1 : (b.num * Int.ofNat a.den) * (b.num * Int.ofNat a.den) ≤
      (a.num * Int.ofNat b.den) * (b.num * Int.ofNat a.den) :=
    Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) hnonneg
  have hm2 : (a.num * Int.ofNat b.den) * (b.num * Int.ofNat a.den) <
      (a.num * Int.ofNat b.den) * (a.num * Int.ofNat b.den) :=
    Int.mul_lt_mul_of_pos_left hgt hpos_a
  have hsq_lt : (b.num * Int.ofNat a.den) * (b.num * Int.ofNat a.den) <
      (a.num * Int.ofNat b.den) * (a.num * Int.ofNat b.den) := by omega
  have eL : (a.num * a.num) * (Int.ofNat b.den * Int.ofNat b.den) =
      (a.num * Int.ofNat b.den) * (a.num * Int.ofNat b.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  have eR : (b.num * b.num) * (Int.ofNat a.den * Int.ofNat a.den) =
      (b.num * Int.ofNat a.den) * (b.num * Int.ofNat a.den) := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  omega

private theorem qScaled_err_round_scaled {S den : Nat} (hS : 0 < S) (hden : 0 < den)
    (num m : Int) :
    qLe (qAbs (qSub (qScaled num (den * S) (Nat.mul_pos hden hS)) (qScaled m S hS)))
        (qScaled (Int.ofNat (ceilDivNat (num - m * Int.ofNat den).natAbs den)) S hS) := by
  unfold qLe qAbs qSub qScaled
  simp only [ofNat_mul_exp]
  have hnum : num * Int.ofNat S - m * (Int.ofNat den * Int.ofNat S) =
      (num - m * Int.ofNat den) * Int.ofNat S := by
    rw [Int.sub_mul, Int.mul_assoc]
  rw [hnum, Int.natAbs_mul, show (Int.ofNat S).natAbs = S from rfl, ofNat_mul_exp]
  have hc : Int.ofNat (num - m * Int.ofNat den).natAbs ≤
      Int.ofNat (ceilDivNat (num - m * Int.ofNat den).natAbs den * den) :=
    Int.ofNat_le.mpr (le_ceilDivNat_mul hden)
  simp only [ofNat_mul_exp] at hc
  have hm := Int.mul_le_mul_of_nonneg_right hc (Int.mul_nonneg (ofNat_nonneg S) (ofNat_nonneg S))
  simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using hm

private theorem cancel_spectral_bound {diffNum r0 lNum S pDen dMin denM errLip diffDen : Nat}
    (hS : 0 < S) (hpD : 0 < pDen) (hdMin : 0 < dMin) (hdenM : 0 < denM) (hdiffDen : 0 < diffDen)
    (herr : errLip = ceilDivNat (r0 * lNum * (S * S * pDen)) (dMin * denM))
    (hlhs : qLe
      (qMul (qScaled (Int.ofNat diffNum) diffDen hdiffDen)
            (qMul (qScaled (Int.ofNat dMin) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))
                  (qScaled (Int.ofNat denM) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))))
      (qMul (qScaled (Int.ofNat r0) S hS)
            (qScaled (Int.ofNat lNum) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD)))) :
    Int.ofNat diffNum * Int.ofNat S ≤ Int.ofNat errLip * Int.ofNat diffDen := by
  dsimp only [qLe, qMul, qScaled] at hlhs
  simp only [ofNat_mul_exp] at hlhs
  let pS : Int := Int.ofNat S * Int.ofNat S * Int.ofNat pDen
  have hpos_d : (0 : Int) < Int.ofNat dMin * Int.ofNat denM :=
    Int.mul_pos (ofNat_pos hdMin) (ofNat_pos hdenM)
  have hpos_s : (0 : Int) < pS :=
    Int.mul_pos (Int.mul_pos (ofNat_pos hS) (ofNat_pos hS)) (ofNat_pos hpD)
  have hpos_ps : (0 : Int) < Int.ofNat S * pS :=
    Int.mul_pos (ofNat_pos hS) hpos_s
  have hcore : Int.ofNat diffNum * Int.ofNat S * (Int.ofNat dMin * Int.ofNat denM) ≤
      Int.ofNat r0 * Int.ofNat lNum * pS * Int.ofNat diffDen := by
    apply int_le_of_mul_pos hpos_ps
    have hL : Int.ofNat diffNum * Int.ofNat S * (Int.ofNat dMin * Int.ofNat denM) * (Int.ofNat S * pS) =
        Int.ofNat diffNum * (Int.ofNat dMin * Int.ofNat denM) * (Int.ofNat S * pS) * Int.ofNat S := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    have hR : Int.ofNat r0 * Int.ofNat lNum * pS * Int.ofNat diffDen * (Int.ofNat S * pS) =
        Int.ofNat r0 * Int.ofNat lNum * (Int.ofNat diffDen * (pS * pS)) * Int.ofNat S := by
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    rw [hL, hR]
    have hlhs' : Int.ofNat diffNum * (Int.ofNat dMin * Int.ofNat denM) * (Int.ofNat S * pS) ≤
        Int.ofNat r0 * Int.ofNat lNum * (Int.ofNat diffDen * (pS * pS)) := by
      dsimp only [pS] at hlhs ⊢
      simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using hlhs
    exact Int.mul_le_mul_of_nonneg_right hlhs' (ofNat_nonneg S)
  have hc : Int.ofNat (r0 * lNum * (S * S * pDen)) ≤ Int.ofNat (errLip * (dMin * denM)) := by
    rw [herr]; exact Int.ofNat_le.mpr (le_ceilDivNat_mul (Nat.mul_pos hdMin hdenM))
  simp only [ofNat_mul_exp] at hc
  have hstep : Int.ofNat r0 * Int.ofNat lNum * pS * Int.ofNat diffDen ≤
      Int.ofNat errLip * (Int.ofNat dMin * Int.ofNat denM) * Int.ofNat diffDen := by
    dsimp only [pS]
    exact Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg diffDen)
  apply int_le_of_mul_pos hpos_d
  have hR : Int.ofNat errLip * Int.ofNat diffDen * (Int.ofNat dMin * Int.ofNat denM) =
      Int.ofNat errLip * (Int.ofNat dMin * Int.ofNat denM) * Int.ofNat diffDen := by
    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
  rw [hR]
  exact Int.le_trans hcore hstep

private theorem cancel_clip_bound {diffNum r0 S dMin errLip diffDen : Nat}
    (hS : 0 < S)
    (herr : errLip = ceilDivNat (r0 * S * S) ((S + dMin) * (S + dMin)))
    (h1 : Int.ofNat diffNum * (Int.ofNat (S + dMin) * Int.ofNat (S + dMin)) * Int.ofNat S ≤
          Int.ofNat r0 * (Int.ofNat diffDen * (Int.ofNat S * Int.ofNat S))) :
    Int.ofNat diffNum * Int.ofNat S ≤ Int.ofNat errLip * Int.ofNat diffDen := by
  have hc : Int.ofNat (r0 * S * S) ≤ Int.ofNat (errLip * ((S + dMin) * (S + dMin))) := by
    rw [herr]
    exact Int.ofNat_le.mpr (le_ceilDivNat_mul (Nat.mul_pos (Nat.add_pos_left hS _) (Nat.add_pos_left hS _)))
  simp only [ofNat_mul_exp] at hc
  have hpos : (0 : Int) < Int.ofNat (S + dMin) * Int.ofNat (S + dMin) :=
    Int.mul_pos (ofNat_pos (Nat.add_pos_left hS _)) (ofNat_pos (Nat.add_pos_left hS _))
  have h1' : Int.ofNat diffNum * Int.ofNat S * (Int.ofNat (S + dMin) * Int.ofNat (S + dMin)) ≤
      Int.ofNat r0 * Int.ofNat S * Int.ofNat S * Int.ofNat diffDen := by
    simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using h1
  have hstep := Int.mul_le_mul_of_nonneg_right hc (ofNat_nonneg diffDen)
  have h2' : Int.ofNat r0 * Int.ofNat S * Int.ofNat S * Int.ofNat diffDen ≤
      Int.ofNat errLip * Int.ofNat diffDen * (Int.ofNat (S + dMin) * Int.ofNat (S + dMin)) := by
    simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using hstep
  apply int_le_of_mul_pos hpos
  exact Int.le_trans h1' h2'

private theorem targetEnclosure_sound {S : Nat} (hS : 0 < S) {target : TargetKind}
    {lo hi m0 : Int} {r0 : Nat} {tM : Int} {tR : Nat}
    (hlh : lo ≤ hi) (hm0 : m0 = (lo + hi) / 2)
    (hCovLo : m0 - Int.ofNat r0 ≤ lo) (hCovHi : hi ≤ m0 + Int.ofNat r0)
    (hEnc : targetEnclosure S target lo hi m0 r0 = some (tM, tR))
    (x y : RatQ) (hLo : qLe (qScaled lo S hS) x) (hHi : qLe x (qScaled hi S hS))
    (hRel : targetRel target x y) :
    qLe (qAbs (qSub y (qScaled tM S hS))) (qScaled (Int.ofNat tR) S hS) := by
  cases target with
  | signOne =>
    unfold targetEnclosure at hEnc
    unfold targetRel at hRel
    by_cases hpos : 0 < lo
    · simp only [hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEnc
      rcases hEnc with ⟨rfl, rfl⟩
      have hxpos : qLt (qOfInt 0) x := by
        unfold qLe qScaled at hLo; unfold qLt qOfInt
        simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
        have hpos_mul : (0 : Int) < lo * Int.ofNat x.den := Int.mul_pos hpos (ofNat_pos x.den_pos)
        have hxpos_mul : (0 : Int) < x.num * Int.ofNat S := Int.lt_of_lt_of_le hpos_mul hLo
        apply Classical.byContradiction; intro hn
        have : x.num * Int.ofNat S ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (ofNat_nonneg S)
        omega
      rcases hRel with ⟨_, hy1⟩ | ⟨hxneg, _⟩ | ⟨hx0, _⟩
      · have hzero : qEq (qAbs (qSub y (qScaled (Int.ofNat S) S hS))) (qOfInt 0) := by
          have hs1 : qEq (qScaled (Int.ofNat S) S hS) (qOfInt 1) := by
            unfold qEq qScaled qOfInt; simp only [ofNat_one_eq, Int.mul_one, Int.one_mul]
          have hsub := qSub_congr_q hy1 hs1
          have h0 : qEq (qSub (qOfInt 1) (qOfInt 1)) (qOfInt 0) := by
            unfold qEq qSub qOfInt; simp
          exact qEq_trans (qAbs_congr (qEq_trans hsub h0)) (by unfold qEq qAbs qOfInt; simp)
        exact qLe_of_qEq_left (qEq_symm hzero) (by unfold qLe qOfInt qScaled; simp)
      · have h1 : (0 : Int) < x.num := by simpa only [qLt, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hxpos
        have h2 : x.num < 0 := by simpa only [qLt, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hxneg
        omega
      · have h1 : (0 : Int) < x.num := by simpa only [qLt, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hxpos
        have h2 : x.num = 0 := by simpa only [qEq, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hx0
        omega
    · simp only [hpos, ↓reduceIte] at hEnc
      by_cases hneg : hi < 0
      · simp only [hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEnc
        rcases hEnc with ⟨rfl, rfl⟩
        have hxneg : qLt x (qOfInt 0) := by
          unfold qLe qScaled at hHi; unfold qLt qOfInt
          simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]
          have hneg_mul : hi * Int.ofNat x.den < 0 := Int.mul_neg_of_neg_of_pos hneg (ofNat_pos x.den_pos)
          have hxneg_mul : x.num * Int.ofNat S < 0 := Int.lt_of_le_of_lt hHi hneg_mul
          apply Classical.byContradiction; intro hn
          have : 0 ≤ x.num * Int.ofNat S := Int.mul_nonneg (by omega) (ofNat_nonneg S)
          omega
        rcases hRel with ⟨hxpos, _⟩ | ⟨_, hym1⟩ | ⟨hx0, _⟩
        · have h1 : (0 : Int) < x.num := by simpa only [qLt, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hxpos
          have h2 : x.num < 0 := by simpa only [qLt, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hxneg
          omega
        · have hzero : qEq (qAbs (qSub y (qScaled (-Int.ofNat S) S hS))) (qOfInt 0) := by
            have hsm1 : qEq (qScaled (-Int.ofNat S) S hS) (qOfInt (-1)) := by
              unfold qEq qScaled qOfInt; simp only [ofNat_one_eq, Int.mul_one]; omega
            have hsub := qSub_congr_q hym1 hsm1
            have h0 : qEq (qSub (qOfInt (-1)) (qOfInt (-1))) (qOfInt 0) := by
              unfold qEq qSub qOfInt; simp
            exact qEq_trans (qAbs_congr (qEq_trans hsub h0)) (by unfold qEq qAbs qOfInt; simp)
          exact qLe_of_qEq_left (qEq_symm hzero) (by unfold qLe qOfInt qScaled; simp)
        · have h1 : x.num < 0 := by simpa only [qLt, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hxneg
          have h2 : x.num = 0 := by simpa only [qEq, qOfInt, ofNat_one_eq, Int.zero_mul, Int.mul_one] using hx0
          omega
      · simp only [hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEnc
        rcases hEnc with ⟨rfl, rfl⟩
        rcases hRel with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
        · have h1 : qEq (qAbs (qSub y (qScaled 0 S hS))) (qOfInt 1) := by
            have h0 : qEq (qScaled 0 S hS) (qOfInt 0) := by unfold qEq qScaled qOfInt; simp
            exact qEq_trans (qAbs_congr (qSub_congr_q hy h0)) (by unfold qEq qAbs qSub qOfInt; simp)
          exact qLe_of_qEq_left (qEq_symm h1) (by unfold qLe qOfInt qScaled; simp)
        · have h1 : qEq (qAbs (qSub y (qScaled 0 S hS))) (qOfInt 1) := by
            have h0 : qEq (qScaled 0 S hS) (qOfInt 0) := by unfold qEq qScaled qOfInt; simp
            exact qEq_trans (qAbs_congr (qSub_congr_q hy h0)) (by unfold qEq qAbs qSub qOfInt; simp)
          exact qLe_of_qEq_left (qEq_symm h1) (by unfold qLe qOfInt qScaled; simp)
        · have h0 : qEq (qAbs (qSub y (qScaled 0 S hS))) (qOfInt 0) := by
            have hs0 : qEq (qScaled 0 S hS) (qOfInt 0) := by unfold qEq qScaled qOfInt; simp
            exact qEq_trans (qAbs_congr (qSub_congr_q hy hs0)) (by unfold qEq qAbs qSub qOfInt; simp)
          exact qLe_of_qEq_left (qEq_symm h0) (by unfold qLe qOfInt qScaled; simp; exact ofNat_nonneg S)
  | invSqrt =>
    unfold targetEnclosure at hEnc
    unfold targetRel at hRel
    rcases hRel with ⟨hxpos, hy_nn, hxy2⟩
    by_cases hlo_pos : 0 < lo
    · simp only [hlo_pos, decide_eq_true hlo_pos, ↓reduceIte] at hEnc
      let s3 := S * S * S
      let yLo := natSqrtFloor (s3 / hi.toNat)
      let yHi := natSqrtCeil (ceilDivNat s3 lo.toNat)
      by_cases hchk : (decide (yLo ≤ yHi) && decide (hi.toNat * yLo * yLo ≤ s3) &&
          decide (s3 ≤ lo.toNat * yHi * yHi)) = true
      · have hEnc' : some (Int.ofNat ((yLo + yHi) / 2), (yHi - yLo + 1) / 2) = some (tM, tR) := by
          simpa only [s3, yLo, yHi, hchk, ↓reduceIte] using hEnc
        simp only [Option.some.injEq, Prod.mk.injEq] at hEnc'
        rcases hEnc' with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hy_ord, hlo_sq⟩, hhi_sq⟩
        have hlo_eq : Int.ofNat lo.toNat = lo := Int.toNat_of_nonneg (Int.le_of_lt hlo_pos)
        have hhi_eq : Int.ofNat hi.toNat = hi := Int.toNat_of_nonneg (Int.le_trans (Int.le_of_lt hlo_pos) hlh)
        have hyLo_le : qLe (qScaled (Int.ofNat yLo) S hS) y := by
          apply qLe_of_sq_le_nonneg (qScaled_ofNat_nonneg _ _ _) hy_nn
          have h1 : qLe (qMul x (qMul (qScaled (Int.ofNat yLo) S hS) (qScaled (Int.ofNat yLo) S hS)))
              (qMul (qScaled hi S hS) (qMul (qScaled (Int.ofNat yLo) S hS) (qScaled (Int.ofNat yLo) S hS))) :=
            qMul_le_mul_nonneg (by unfold qLt qOfInt at hxpos; unfold qLe qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at hxpos ⊢; exact Int.le_of_lt hxpos)
              (by unfold qLe qOfInt qMul qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
              hHi (qLe_refl _)
          have h2 : qLe (qMul (qScaled hi S hS) (qMul (qScaled (Int.ofNat yLo) S hS) (qScaled (Int.ofNat yLo) S hS)))
              (qOfInt 1) := by
            unfold qLe qMul qScaled qOfInt
            simp only [ofNat_one_eq, Int.mul_one, Int.one_mul, ofNat_mul_exp]
            have hI : Int.ofNat (hi.toNat * yLo * yLo) ≤ Int.ofNat (S * S * S) := Int.ofNat_le.mpr hlo_sq
            simp only [ofNat_mul_exp, hhi_eq] at hI
            simpa only [Int.mul_assoc] using hI
          have h3 : qLe (qMul x (qMul (qScaled (Int.ofNat yLo) S hS) (qScaled (Int.ofNat yLo) S hS)))
              (qMul x (qMul y y)) := qLe_of_qEq_right (qEq_symm hxy2) (qLe_trans h1 h2)
          unfold qLe qMul at h3 ⊢
          have hxposI : (0 : Int) < x.num := by
            unfold qLt qOfInt at hxpos; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at hxpos; exact hxpos
          apply int_le_of_mul_pos hxposI
          have hdpos := ofNat_pos x.den_pos
          apply int_le_of_mul_pos hdpos
          have eL : Int.ofNat yLo * Int.ofNat yLo * Int.ofNat (y.den * y.den) * x.num * Int.ofNat x.den =
              x.num * (Int.ofNat yLo * Int.ofNat yLo) * Int.ofNat (y.den * y.den) * Int.ofNat x.den := by
            simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
          have eR : y.num * y.num * Int.ofNat (S * S) * x.num * Int.ofNat x.den =
              x.num * (y.num * y.num) * Int.ofNat (S * S) * Int.ofNat x.den := by
            simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
          change Int.ofNat yLo * Int.ofNat yLo * Int.ofNat (y.den * y.den) * x.num * Int.ofNat x.den ≤
            y.num * y.num * Int.ofNat (S * S) * x.num * Int.ofNat x.den
          rw [eL, eR]
          have h3' : x.num * (Int.ofNat yLo * Int.ofNat yLo) * (Int.ofNat x.den * Int.ofNat (y.den * y.den)) ≤
              x.num * (y.num * y.num) * (Int.ofNat x.den * Int.ofNat (S * S)) := by
            simpa only [ofNat_mul_exp] using h3
          simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using h3'
        have hy_le_Hi : qLe y (qScaled (Int.ofNat yHi) S hS) := by
          apply qLe_of_sq_le_nonneg hy_nn (qScaled_ofNat_nonneg yHi S hS)
          have h1 : qLe (qOfInt 1)
              (qMul (qScaled lo S hS) (qMul (qScaled (Int.ofNat yHi) S hS) (qScaled (Int.ofNat yHi) S hS))) := by
            unfold qLe qMul qScaled qOfInt
            simp only [ofNat_one_eq, Int.mul_one, Int.one_mul, ofNat_mul_exp]
            have hI : Int.ofNat (S * S * S) ≤ Int.ofNat (lo.toNat * yHi * yHi) := Int.ofNat_le.mpr hhi_sq
            simp only [ofNat_mul_exp, hlo_eq] at hI
            simpa only [Int.mul_assoc] using hI
          have h2 : qLe (qMul (qScaled lo S hS) (qMul (qScaled (Int.ofNat yHi) S hS) (qScaled (Int.ofNat yHi) S hS)))
              (qMul x (qMul (qScaled (Int.ofNat yHi) S hS) (qScaled (Int.ofNat yHi) S hS))) :=
            qMul_le_mul_nonneg (by unfold qLe qOfInt qScaled; simp; omega)
              (by unfold qLe qOfInt qMul qScaled; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
              hLo (qLe_refl _)
          have h3 : qLe (qMul x (qMul y y))
              (qMul x (qMul (qScaled (Int.ofNat yHi) S hS) (qScaled (Int.ofNat yHi) S hS))) :=
            qLe_of_qEq_left (qEq_symm hxy2) (qLe_trans h1 h2)
          unfold qLe qMul at h3 ⊢
          have hxposI : (0 : Int) < x.num := by
            unfold qLt qOfInt at hxpos; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at hxpos; exact hxpos
          apply int_le_of_mul_pos hxposI
          apply int_le_of_mul_pos (ofNat_pos x.den_pos)
          have h3' : x.num * (y.num * y.num) * (Int.ofNat x.den * Int.ofNat (S * S)) ≤
              x.num * (Int.ofNat yHi * Int.ofNat yHi) * (Int.ofNat x.den * Int.ofNat (y.den * y.den)) := by
            simpa only [ofNat_mul_exp] using h3
          simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using h3'
        -- Interval [yLo/S, yHi/S] covered by midpoint (yLo+yHi)/2 and radius (yHi-yLo+1)/2
        have hnat_lo : (yLo + yHi) / 2 ≤ yLo + (yHi - yLo + 1) / 2 := by omega
        have hnat_hi : yHi ≤ (yLo + yHi) / 2 + (yHi - yLo + 1) / 2 := by omega
        have hmid_lo : Int.ofNat ((yLo + yHi) / 2) - Int.ofNat ((yHi - yLo + 1) / 2) ≤ Int.ofNat yLo := by
          have h := Int.ofNat_le.mpr hnat_lo
          rw [Int.ofNat_add] at h
          have hsub : ∀ a b c : Int, a ≤ b + c → a - c ≤ b := by intro a b c hab; omega
          exact hsub _ _ _ h
        have hmid_hi : Int.ofNat yHi ≤ Int.ofNat ((yLo + yHi) / 2) + Int.ofNat ((yHi - yLo + 1) / 2) := by
          have := Int.ofNat_le.mpr hnat_hi; rw [Int.ofNat_add] at this; exact this
        exact qDist_midpoint_le hS hmid_lo hmid_hi y hyLo_le hy_le_Hi
      · simp only [s3, yLo, yHi, hchk, Bool.false_eq_true, ↓reduceIte] at hEnc; cases hEnc
    · simp only [hlo_pos, decide_eq_false hlo_pos, Bool.false_eq_true, ↓reduceIte] at hEnc; cases hEnc
  | spectralFilter pNum pDen =>
    unfold targetEnclosure at hEnc
    unfold targetRel at hRel
    rcases hRel with ⟨hpD, hyRel⟩
    by_cases hpok : 0 < pNum ∧ 0 < pDen
    · have hb : (decide (0 < pNum) && decide (0 < pDen)) = true := by
        simp [hpok.1, hpok.2]
      simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEnc
      rcases hEnc with ⟨rfl, rfl⟩
      have hdist := qDist_midpoint_le hS hCovLo hCovHi x hLo hHi
      let lamN := pNum.toNat
      have hlamEq : Int.ofNat lamN = pNum := by
        have h1 : 0 ≤ pNum := Int.le_of_lt hpok.1
        exact Int.toNat_of_nonneg h1
      let lamQ : RatQ := qScaled pNum pDen hpD
      let mQ : RatQ := qScaled m0 S hS
      let numM := m0 * Int.ofNat (S * S * pDen)
      let denM := m0.natAbs * m0.natAbs * pDen + lamN * S * S
      have hdenM_pos : 0 < denM := by
        have : 0 < lamN := by omega
        exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos this hS) hS)
      let ym : RatQ := qScaled numM (denM * S) (Nat.mul_pos hdenM_pos hS)
      let tM := numM / Int.ofNat denM
      let remM := (numM - tM * Int.ofNat denM).natAbs
      let errM := ceilDivNat remM denM
      have htri := qSub_tri y ym (qScaled tM S hS)
      have hmid_err : qLe (qAbs (qSub ym (qScaled tM S hS))) (qScaled (Int.ofNat errM) S hS) := by
        dsimp only [ym, tM, errM, remM]
        exact qScaled_err_round_scaled hS hdenM_pos numM (numM / Int.ofNat denM)
      let minSq := if decide (lo ≤ 0) && decide (0 ≤ hi) then 0
        else Nat.min (lo.natAbs * lo.natAbs) (hi.natAbs * hi.natAbs)
      let dMin := minSq * pDen + lamN * S * S
      have hdMin_pos : 0 < dMin := by
        have : 0 < lamN := by omega
        exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos this hS) hS)
      let maxAbs := Nat.max lo.natAbs hi.natAbs
      let lNum := lamN * S * S + maxAbs * m0.natAbs * pDen
      let errLip := ceilDivNat (r0 * lNum * (S * S * pDen)) (dMin * denM)
      have hdx_pos : qLe (qScaled (Int.ofNat dMin) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))
          (qAdd (qMul x x) lamQ) := by
        have hmin_sq_le : qLe (qScaled (Int.ofNat minSq) (S * S) (Nat.mul_pos hS hS)) (qMul x x) := by
          unfold qLe qScaled qMul
          simp only [ofNat_mul_exp]
          by_cases h0 : lo ≤ 0 ∧ 0 ≤ hi
          · have hzb : (decide (lo ≤ 0) && decide (0 ≤ hi)) = true := by simp [h0.1, h0.2]
            change Int.ofNat (if decide (lo ≤ 0) && decide (0 ≤ hi) then 0
              else Nat.min (lo.natAbs * lo.natAbs) (hi.natAbs * hi.natAbs)) * Int.ofNat (x.den * x.den) ≤
              x.num * x.num * (Int.ofNat S * Int.ofNat S)
            rw [hzb]; simp only [↓reduceIte]
            change (0 : Int) * _ ≤ _
            rw [Int.zero_mul]
            exact Int.mul_nonneg (int_mul_self_nonneg _) (int_mul_self_nonneg _)
          · have hzb : (decide (lo ≤ 0) && decide (0 ≤ hi)) = false := by
              cases hb1 : (decide (lo ≤ 0) && decide (0 ≤ hi))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1; exact absurd hb1 h0
            have hcases : 0 < lo ∨ hi < 0 := by omega
            change Int.ofNat (if decide (lo ≤ 0) && decide (0 ≤ hi) then 0
              else Nat.min (lo.natAbs * lo.natAbs) (hi.natAbs * hi.natAbs)) * Int.ofNat (x.den * x.den) ≤
              x.num * x.num * (Int.ofNat S * Int.ofNat S)
            rw [hzb, ofNat_mul_exp]; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hcases with hpos | hneg
            · have hle_nat : lo.natAbs ≤ hi.natAbs := by
                have h1 : Int.ofNat lo.natAbs ≤ Int.ofNat hi.natAbs := by
                  rw [int_ofNat_eq_self (by omega), int_ofNat_eq_self (by omega)]; exact hlh
                exact Int.ofNat_le.mp h1
              have hmin_l : (lo.natAbs * lo.natAbs).min (hi.natAbs * hi.natAbs) = lo.natAbs * lo.natAbs := by
                have := Nat.mul_le_mul hle_nat hle_nat; unfold Nat.min; omega
              rw [hmin_l, ofNat_mul_exp, int_ofNat_eq_self (by omega : 0 ≤ lo)]
              unfold qLe qScaled at hLo
              have hlo_nn : 0 ≤ lo * Int.ofNat x.den := Int.mul_nonneg (by omega) (ofNat_nonneg x.den)
              have hsq : (lo * Int.ofNat x.den) * (lo * Int.ofNat x.den) ≤
                  (x.num * Int.ofNat S) * (x.num * Int.ofNat S) :=
                Int.le_trans (Int.mul_le_mul_of_nonneg_right hLo hlo_nn)
                  (Int.mul_le_mul_of_nonneg_left hLo (Int.le_trans hlo_nn hLo))
              have hfin : lo * lo * (Int.ofNat x.den * Int.ofNat x.den) ≤
                  x.num * x.num * (Int.ofNat S * Int.ofNat S) := by
                simpa only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm] using hsq
              exact hfin
            · have hle_nat : hi.natAbs ≤ lo.natAbs := by
                have h1 : Int.ofNat hi.natAbs ≤ Int.ofNat lo.natAbs := by
                  rw [int_ofNat_eq_neg (by omega), int_ofNat_eq_neg (by omega)]; omega
                exact Int.ofNat_le.mp h1
              have hmin_r : (lo.natAbs * lo.natAbs).min (hi.natAbs * hi.natAbs) = hi.natAbs * hi.natAbs := by
                have := Nat.mul_le_mul hle_nat hle_nat; unfold Nat.min; omega
              rw [hmin_r, ofNat_mul_exp, int_ofNat_eq_neg (by omega : hi ≤ 0)]
              dsimp only [qLe, qScaled] at hHi
              have hneg_hi : 0 ≤ (-hi) * Int.ofNat x.den := Int.mul_nonneg (by omega) (ofNat_nonneg x.den)
              have hneg_le : (-hi) * Int.ofNat x.den ≤ (-x.num) * Int.ofNat S := by
                have : -(hi * Int.ofNat x.den) ≤ -(x.num * Int.ofNat S) := by omega
                simpa only [Int.neg_mul] using this
              have hsq : ((-hi) * Int.ofNat x.den) * ((-hi) * Int.ofNat x.den) ≤
                  ((-x.num) * Int.ofNat S) * ((-x.num) * Int.ofNat S) :=
                Int.le_trans (Int.mul_le_mul_of_nonneg_right hneg_le hneg_hi)
                  (Int.mul_le_mul_of_nonneg_left hneg_le (Int.le_trans hneg_hi hneg_le))
              have hns : (-x.num) * (-x.num) = x.num * x.num := Int.neg_mul_neg x.num x.num
              calc (-hi) * (-hi) * (Int.ofNat x.den * Int.ofNat x.den)
                  = ((-hi) * Int.ofNat x.den) * ((-hi) * Int.ofNat x.den) := by
                    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
                _ ≤ ((-x.num) * Int.ofNat S) * ((-x.num) * Int.ofNat S) := hsq
                _ = ((-x.num) * (-x.num)) * (Int.ofNat S * Int.ofNat S) := by
                    simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
                _ = x.num * x.num * (Int.ofNat S * Int.ofNat S) := by rw [hns]
        have hadd := qAdd_le_add hmin_sq_le (qLe_refl lamQ)
        have heq_l : qEq (qScaled (Int.ofNat dMin) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))
            (qAdd (qScaled (Int.ofNat minSq) (S * S) (Nat.mul_pos hS hS)) lamQ) := by
          dsimp only [qEq, qAdd, qScaled, lamQ, dMin]
          simp only [ofNat_add_exp, ofNat_mul_exp, hlamEq]
          congr 1; congr 1; simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
        exact qLe_of_qEq_left (qEq_symm heq_l) hadd
      have hdm_eq : qEq (qAdd (qMul mQ mQ) lamQ)
          (qScaled (Int.ofNat denM) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD)) := by
        dsimp only [qEq, qAdd, qMul, qScaled, mQ, lamQ, denM]
        have hm2 : Int.ofNat (m0.natAbs * m0.natAbs) = m0 * m0 := by
          rw [ofNat_mul_exp]
          by_cases hm : 0 ≤ m0
          · rw [int_ofNat_eq_self hm]
          · rw [int_ofNat_eq_neg (by omega : m0 ≤ 0), Int.neg_mul_neg]
        simp only [ofNat_add_exp, ofNat_mul_exp, hlamEq, hm2]
        congr 1; congr 1; simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
      have hym_rel : qEq (qMul ym (qAdd (qMul mQ mQ) lamQ)) mQ := by
        apply qEq_trans (qMul_congr_q (qEq_refl ym) hdm_eq)
        dsimp only [qEq, qMul, qScaled, ym, mQ, numM]
        simp only [ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
      let dx := qAdd (qMul x x) lamQ
      let dm := qAdd (qMul mQ mQ) lamQ
      have hcross : qEq (qMul (qSub y ym) (qMul dx dm))
          (qMul (qSub x mQ) (qSub lamQ (qMul x mQ))) :=
        qEq_trans (qMul_sub_mul_cross y ym dx dm)
          (qEq_trans (qSub_congr_q (qMul_congr_q hyRel (qEq_refl dm)) (qMul_congr_q hym_rel (qEq_refl dx)))
            (qSpectral_cross_rhs x mQ lamQ))
      have hlam_xm_abs : qLe (qAbs (qSub lamQ (qMul x mQ)))
          (qScaled (Int.ofNat lNum) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD)) := by
        have htri : qLe (qAbs (qSub lamQ (qMul x mQ))) (qAdd (qAbs lamQ) (qAbs (qMul x mQ))) := by
          have he := qSub_tri lamQ (qOfInt 0) (qMul x mQ)
          have h1 : qEq (qAbs (qSub lamQ (qOfInt 0))) (qAbs lamQ) := by
            unfold qEq qAbs qSub qOfInt; simp
          have h2 : qEq (qAbs (qSub (qOfInt 0) (qMul x mQ))) (qAbs (qMul x mQ)) := by
            unfold qEq qAbs qSub qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, Int.zero_sub, Int.natAbs_neg, Nat.one_mul]
          exact qLe_trans he (qAdd_le_add (qLe_of_qEq_left (qEq_symm h1) (qLe_refl _)) (qLe_of_qEq_left (qEq_symm h2) (qLe_refl _)))
        have hxb := qAbs_le_max_bounds hS hLo hHi
        have hmb := qAbs_scaled_int m0 S hS
        have hxm := qMul_le_mul_nonneg (qAbs_nonneg x) (qAbs_nonneg mQ) hxb (qLe_of_qEq_left (qEq_symm hmb) (qLe_refl _))
        have hxm' := qLe_of_qEq_left (qEq_symm (qAbs_mul x mQ)) hxm
        have hlam_abs : qEq (qAbs lamQ) (qScaled (Int.ofNat lamN) pDen hpD) := by
          dsimp only [qEq, qAbs, lamQ, qScaled]
          rw [← hlamEq]; rfl
        have hcomb := qLe_trans htri (qAdd_le_add (qLe_of_qEq_left (qEq_symm hlam_abs) (qLe_refl _)) hxm')
        have hrhs : qEq (qAdd (qScaled (Int.ofNat lamN) pDen hpD)
            (qMul (qScaled (Int.ofNat maxAbs) S hS) (qScaled (Int.ofNat m0.natAbs) S hS)))
            (qScaled (Int.ofNat lNum) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD)) := by
          dsimp only [qEq, qAdd, qMul, qScaled, lNum]
          simp only [ofNat_add_exp, ofNat_mul_exp, Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
        exact qLe_of_qEq_right hrhs hcomb
      have hlip_err : qLe (qAbs (qSub y ym)) (qScaled (Int.ofNat errLip) S hS) := by
        have hd_prod : qLe (qMul (qScaled (Int.ofNat dMin) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))
            (qScaled (Int.ofNat denM) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD)))
            (qMul dx dm) :=
          qMul_le_mul_nonneg (qScaled_ofNat_nonneg _ _ _) (qScaled_ofNat_nonneg _ _ _)
            hdx_pos (qLe_of_qEq_left hdm_eq (qLe_refl _))
        have hd_nn : qLe (qOfInt 0) (qMul dx dm) :=
          qLe_trans (qMul_le_mul_nonneg (qLe_refl _) (qLe_refl _)
            (qScaled_ofNat_nonneg _ _ _) (qScaled_ofNat_nonneg _ _ _)) hd_prod
        have hd_abs : qEq (qAbs (qMul dx dm)) (qMul dx dm) := by
          dsimp only [qEq, qAbs]; unfold qLe qOfInt at hd_nn; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one] at hd_nn
          rw [int_ofNat_eq_self hd_nn]
        have hlhs : qLe (qMul (qAbs (qSub y ym))
            (qMul (qScaled (Int.ofNat dMin) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))
                  (qScaled (Int.ofNat denM) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))))
            (qMul (qScaled (Int.ofNat r0) S hS)
                  (qScaled (Int.ofNat lNum) (S * S * pDen) (Nat.mul_pos (Nat.mul_pos hS hS) hpD))) := by
          have s1 := qMul_le_mul_nonneg (qAbs_nonneg (qSub y ym))
            (by dsimp only [qLe, qOfInt, qMul, qScaled]; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one]; exact Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
            (qLe_refl (qAbs (qSub y ym))) hd_prod
          have s2 := qEq_trans (qMul_congr_q (qEq_refl (qAbs (qSub y ym))) (qEq_symm hd_abs))
            (qEq_trans (qEq_symm (qAbs_mul (qSub y ym) (qMul dx dm)))
              (qEq_trans (qAbs_congr hcross) (qAbs_mul (qSub x mQ) (qSub lamQ (qMul x mQ)))))
          have s3 := qMul_le_mul_nonneg (qAbs_nonneg (qSub x mQ)) (qAbs_nonneg (qSub lamQ (qMul x mQ))) hdist hlam_xm_abs
          exact qLe_trans s1 (qLe_of_qEq_left (qEq_symm s2) s3)
        exact cancel_spectral_bound (diffDen := (qSub y ym).den) hS hpD hdMin_pos hdenM_pos (qSub y ym).den_pos rfl hlhs
      have hsum := qAdd_le_add hlip_err hmid_err
      exact qLe_trans htri (qLe_trans hsum (qAdd_scaled_le errLip errM (errM + errLip) S hS (by omega)))
    · have hb : (decide (0 < pNum) && decide (0 < pDen)) = false := by
        cases h : (decide (0 < pNum) && decide (0 < pDen))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hpok
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hEnc; cases hEnc
  | smoothClip =>
    unfold targetEnclosure at hEnc
    unfold targetRel at hRel
    simp only [Option.some.injEq, Prod.mk.injEq] at hEnc
    rcases hEnc with ⟨rfl, rfl⟩
    have hdist := qDist_midpoint_le hS hCovLo hCovHi x hLo hHi
    let mQ : RatQ := qScaled m0 S hS
    let numM := m0 * Int.ofNat S
    let denM := S + m0.natAbs
    have hdenM_pos : 0 < denM := Nat.add_pos_left hS _
    let ym : RatQ := qScaled numM (denM * S) (Nat.mul_pos hdenM_pos hS)
    let tM := numM / Int.ofNat denM
    let remM := (numM - tM * Int.ofNat denM).natAbs
    let errM := ceilDivNat remM denM
    let dMin := if decide (lo ≤ 0) && decide (0 ≤ hi) then 0 else Nat.min lo.natAbs hi.natAbs
    let errLip := ceilDivNat (r0 * S * S) ((S + dMin) * (S + dMin))
    have hmid_err : qLe (qAbs (qSub ym (qScaled tM S hS))) (qScaled (Int.ofNat errM) S hS) := by
      dsimp only [ym, tM, errM, remM]
      exact qScaled_err_round_scaled hS hdenM_pos numM (numM / Int.ofNat denM)
    have h_mid_bounds : lo ≤ m0 ∧ m0 ≤ hi := by rw [hm0]; exact int_ediv2_bounds lo hi hlh
    have hdx_pos : qLe (qScaled (Int.ofNat (S + dMin)) S hS) (qAdd (qOfInt 1) (qAbs x)) := by
      have hmin_le : qLe (qScaled (Int.ofNat dMin) S hS) (qAbs x) := by
        dsimp only [qLe, qScaled, qAbs]
        by_cases h0 : lo ≤ 0 ∧ 0 ≤ hi
        · have hb : (decide (lo ≤ 0) && decide (0 ≤ hi)) = true := by simp [h0.1, h0.2]
          dsimp only [dMin]; rw [hb]; simp only [↓reduceIte]
          change (0 : Int) * _ ≤ _
          rw [Int.zero_mul]
          exact Int.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
        · have hb : (decide (lo ≤ 0) && decide (0 ≤ hi)) = false := by
            cases h : (decide (lo ≤ 0) && decide (0 ≤ hi))
            · rfl
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h h0
          dsimp only [dMin]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [qLe, qScaled] at hLo hHi
          rcases (by omega : 0 < lo ∨ hi < 0) with hpos | hneg
          · have hle_nat : lo.natAbs ≤ hi.natAbs := by
              have h1 : Int.ofNat lo.natAbs ≤ Int.ofNat hi.natAbs := by
                rw [int_ofNat_eq_self (by omega), int_ofNat_eq_self (by omega)]; exact hlh
              exact Int.ofNat_le.mp h1
            have hmin_l : lo.natAbs.min hi.natAbs = lo.natAbs := by unfold Nat.min; omega
            rw [hmin_l, int_ofNat_eq_self (by omega : 0 ≤ lo)]
            have hxn : 0 ≤ x.num := by
              have : 0 < lo * Int.ofNat x.den := Int.mul_pos hpos (ofNat_pos x.den_pos)
              apply Classical.byContradiction; intro hn
              have : x.num * Int.ofNat S < 0 := Int.mul_neg_of_neg_of_pos (by omega) (ofNat_pos hS)
              omega
            rw [int_ofNat_eq_self hxn]; exact hLo
          · have hle_nat : hi.natAbs ≤ lo.natAbs := by
              have h1 : Int.ofNat hi.natAbs ≤ Int.ofNat lo.natAbs := by
                rw [int_ofNat_eq_neg (by omega), int_ofNat_eq_neg (by omega)]; omega
              exact Int.ofNat_le.mp h1
            have hmin_r : lo.natAbs.min hi.natAbs = hi.natAbs := by unfold Nat.min; omega
            rw [hmin_r, int_ofNat_eq_neg (by omega : hi ≤ 0)]
            have hxn : x.num ≤ 0 := by
              have : hi * Int.ofNat x.den < 0 := Int.mul_neg_of_neg_of_pos hneg (ofNat_pos x.den_pos)
              apply Classical.byContradiction; intro hn
              have : 0 < x.num * Int.ofNat S := Int.mul_pos (by omega) (ofNat_pos hS)
              omega
            rw [int_ofNat_eq_neg hxn]; have : -(hi * Int.ofNat x.den) ≤ -(x.num * Int.ofNat S) := by omega
            simpa only [Int.neg_mul] using this
      have h1 := qAdd_le_add (qLe_refl (qOfInt 1)) hmin_le
      have heq : qEq (qScaled (Int.ofNat (S + dMin)) S hS)
          (qAdd (qOfInt 1) (qScaled (Int.ofNat dMin) S hS)) := by
        dsimp only [qEq, qAdd, qOfInt, qScaled]
        simp only [ofNat_one_eq, ofNat_add_exp, Int.one_mul, Int.mul_one, Nat.one_mul]
      exact qLe_of_qEq_left (qEq_symm heq) h1
    have hdm_ge : qLe (qScaled (Int.ofNat (S + dMin)) S hS) (qAdd (qOfInt 1) (qAbs mQ)) := by
      have hd_le_m : dMin ≤ m0.natAbs := by
        by_cases h0 : lo ≤ 0 ∧ 0 ≤ hi
        · have hb : (decide (lo ≤ 0) && decide (0 ≤ hi)) = true := by simp [h0.1, h0.2]
          dsimp only [dMin]; rw [hb]; simp
        · have hb : (decide (lo ≤ 0) && decide (0 ≤ hi)) = false := by
            cases h : (decide (lo ≤ 0) && decide (0 ≤ hi))
            · rfl
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h h0
          dsimp only [dMin]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hmlo : lo ≤ m0 := h_mid_bounds.1
          have hmhi : m0 ≤ hi := h_mid_bounds.2
          rcases (by omega : 0 < lo ∨ hi < 0) with hpos | hneg
          · have h1 : Int.ofNat lo.natAbs ≤ Int.ofNat m0.natAbs := by
              rw [int_ofNat_eq_self (a := lo) (by omega), int_ofNat_eq_self (a := m0) (by omega)]; exact hmlo
            exact Nat.le_trans (Nat.min_le_left _ _) (Int.ofNat_le.mp h1)
          · have h1 : Int.ofNat hi.natAbs ≤ Int.ofNat m0.natAbs := by
              rw [int_ofNat_eq_neg (a := hi) (by omega), int_ofNat_eq_neg (a := m0) (by omega)]; omega
            exact Nat.le_trans (Nat.min_le_right _ _) (Int.ofNat_le.mp h1)
      dsimp only [qLe, qAdd, qOfInt, qAbs, qScaled, mQ]
      simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul, ofNat_add_exp]
      have hsub : Int.ofNat dMin * Int.ofNat S ≤ Int.ofNat m0.natAbs * Int.ofNat S :=
        Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hd_le_m) (ofNat_nonneg S)
      rw [Int.add_mul, Int.add_mul]
      exact Int.add_le_add_left hsub _
    have hym_rel : qEq (qMul ym (qAdd (qOfInt 1) (qAbs mQ))) mQ := by
      dsimp only [qEq, qMul, qAdd, qOfInt, qAbs, qScaled, ym, mQ, numM, denM]
      simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul, ofNat_add_exp, ofNat_mul_exp]
      simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
    -- Key inequality: |y - ym| * (1 + dMin/S)^2 ≤ |x - mQ|
    have hkey : qLe (qMul (qAbs (qSub y ym))
        (qMul (qScaled (Int.ofNat (S + dMin)) S hS) (qScaled (Int.ofNat (S + dMin)) S hS)))
        (qAbs (qSub x mQ)) := by
      let dx := qAdd (qOfInt 1) (qAbs x)
      let dm := qAdd (qOfInt 1) (qAbs mQ)
      have hsame_sign : ((0 ≤ x.num ∧ 0 ≤ m0) ∨ (x.num ≤ 0 ∧ m0 ≤ 0)) →
          qLe (qMul (qAbs (qSub y ym)) (qMul dx dm)) (qAbs (qSub x mQ)) := by
        intro hss
        have hcross : qEq (qMul (qSub y ym) (qMul dx dm))
            (qSub (qMul x dm) (qMul mQ dx)) :=
          qEq_trans (qMul_sub_mul_cross y ym dx dm)
            (qSub_congr_q (qMul_congr_q hRel (qEq_refl dm)) (qMul_congr_q hym_rel (qEq_refl dx)))
        have hdiff_eq : qEq (qAbs (qSub (qMul x dm) (qMul mQ dx))) (qAbs (qSub x mQ)) := by
          dsimp only [qEq, qAbs, qSub, qAdd, qMul, qOfInt, qScaled, dm, dx, mQ]
          simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul, ofNat_mul_exp]
          have hcancel : x.num * Int.ofNat m0.natAbs = m0 * Int.ofNat x.num.natAbs := by
            rcases hss with ⟨hx0, hm0⟩ | ⟨hx0, hm0⟩
            · have e1 : Int.ofNat x.num.natAbs = x.num := Int.natAbs_of_nonneg hx0
              have e2 : Int.ofNat m0.natAbs = m0 := Int.natAbs_of_nonneg hm0
              rw [e1, e2, Int.mul_comm]
            · have e1 : Int.ofNat x.num.natAbs = -x.num := Int.ofNat_natAbs_of_nonpos hx0
              have e2 : Int.ofNat m0.natAbs = -m0 := Int.ofNat_natAbs_of_nonpos hm0
              rw [e1, e2, Int.mul_neg, Int.mul_neg, Int.mul_comm]
          have hnum_eq : x.num * (Int.ofNat S + Int.ofNat m0.natAbs) * (Int.ofNat S * Int.ofNat x.den) -
              m0 * (Int.ofNat x.den + Int.ofNat x.num.natAbs) * (Int.ofNat x.den * Int.ofNat S) =
              (x.num * Int.ofNat S - m0 * Int.ofNat x.den) * (Int.ofNat x.den * Int.ofNat S) := by
            rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.sub_mul]
            have t1 : x.num * Int.ofNat m0.natAbs * (Int.ofNat S * Int.ofNat x.den) =
                m0 * Int.ofNat x.num.natAbs * (Int.ofNat x.den * Int.ofNat S) := by
              rw [hcancel, Int.mul_comm (Int.ofNat S) (Int.ofNat x.den)]
            have t2 : x.num * Int.ofNat S * (Int.ofNat S * Int.ofNat x.den) =
                x.num * Int.ofNat S * (Int.ofNat x.den * Int.ofNat S) := by
              simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
            omega
          rw [hnum_eq, Int.natAbs_mul]
          have : (Int.ofNat x.den * Int.ofNat S).natAbs = x.den * S := by
            rw [← ofNat_mul_exp]; rfl
          rw [this, ofNat_mul_exp, ofNat_mul_exp]
          simp only [Int.mul_assoc, int_mul_left_comm, Int.mul_comm]
        have hdx_abs : qEq (qAbs dx) dx := by
          dsimp only [qEq, qAbs, qAdd, qOfInt, dx]
          simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul]
          have : (Int.ofNat x.den + Int.ofNat x.num.natAbs).natAbs = x.den + x.num.natAbs := by
            rw [← ofNat_add_exp]; rfl
          rw [this, ofNat_add_exp]
        have hdm_abs : qEq (qAbs dm) dm := by
          dsimp only [qEq, qAbs, qAdd, qOfInt, dm]
          simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul]
          have : (Int.ofNat mQ.den + Int.ofNat mQ.num.natAbs).natAbs = mQ.den + mQ.num.natAbs := by
            rw [← ofNat_add_exp]; rfl
          rw [this, ofNat_add_exp]
        have hd_abs : qEq (qAbs (qMul dx dm)) (qMul dx dm) :=
          qEq_trans (qAbs_mul dx dm) (qMul_congr_q hdx_abs hdm_abs)
        have hLHS_eq : qEq (qMul (qAbs (qSub y ym)) (qMul dx dm))
            (qAbs (qSub (qMul x dm) (qMul mQ dx))) :=
          qEq_trans (qMul_congr_q (qEq_refl _) (qEq_symm hd_abs))
            (qEq_trans (qEq_symm (qAbs_mul (qSub y ym) (qMul dx dm))) (qAbs_congr hcross))
        exact qLe_of_qEq_left (qEq_symm hLHS_eq) (qLe_of_qEq_left (qEq_symm hdiff_eq) (qLe_refl _))
      by_cases hss : (0 ≤ x.num ∧ 0 ≤ m0) ∨ (x.num ≤ 0 ∧ m0 ≤ 0)
      · exact qLe_trans (qMul_le_mul_nonneg (qAbs_nonneg _)
          (qMul_le_mul_nonneg (qLe_refl _) (qLe_refl _) (qScaled_ofNat_nonneg _ _ _) (qScaled_ofNat_nonneg _ _ _))
          (qLe_refl _)
          (qMul_le_mul_nonneg (qScaled_ofNat_nonneg _ _ _) (qScaled_ofNat_nonneg _ _ _) hdx_pos hdm_ge))
          (hsame_sign hss)
      · have hd0 : dMin = 0 := by
          have hlo0 : lo ≤ 0 := by
            rcases (by omega : (0 < x.num ∧ m0 < 0) ∨ (x.num < 0 ∧ 0 < m0)) with ⟨_, hmneg⟩ | ⟨hxneg, _⟩
            · exact Int.le_trans h_mid_bounds.1 (Int.le_of_lt hmneg)
            · dsimp only [qLe, qScaled] at hLo
              have : x.num * Int.ofNat S < 0 := Int.mul_neg_of_neg_of_pos hxneg (ofNat_pos hS)
              apply Classical.byContradiction; intro hpos
              have : 0 < lo * Int.ofNat x.den := Int.mul_pos (by omega) (ofNat_pos x.den_pos)
              omega
          have hhi0 : 0 ≤ hi := by
            rcases (by omega : (0 < x.num ∧ m0 < 0) ∨ (x.num < 0 ∧ 0 < m0)) with ⟨hxpos, _⟩ | ⟨_, hmpos⟩
            · dsimp only [qLe, qScaled] at hHi
              have : 0 < x.num * Int.ofNat S := Int.mul_pos hxpos (ofNat_pos hS)
              apply Classical.byContradiction; intro hneg
              have : hi * Int.ofNat x.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) (ofNat_pos x.den_pos)
              omega
            · exact Int.le_trans (Int.le_of_lt hmpos) h_mid_bounds.2
          dsimp only [dMin]; simp [hlo0, hhi0]
        rw [hd0, Nat.add_zero]
        have hs1 : qEq (qMul (qScaled (Int.ofNat S) S hS) (qScaled (Int.ofNat S) S hS)) (qOfInt 1) := by
          unfold qEq qMul qScaled qOfInt; simp only [ofNat_one_eq, Int.mul_one, Int.one_mul, ofNat_mul_exp]
        have hLHS : qEq (qMul (qAbs (qSub y ym)) (qMul (qScaled (Int.ofNat S) S hS) (qScaled (Int.ofNat S) S hS)))
            (qAbs (qSub y ym)) :=
          qEq_trans (qMul_congr_q (qEq_refl _) hs1) (by
            unfold qEq qMul qOfInt; simp only [ofNat_one_eq, Int.mul_one, Nat.mul_one])
        apply qLe_of_qEq_left (qEq_symm hLHS)
        have htri := qSub_tri y (qOfInt 0) ym
        have h1_eq : qEq (qAbs (qSub y (qOfInt 0))) (qAbs y) := by unfold qEq qAbs qSub qOfInt; simp
        have h2_eq : qEq (qAbs (qSub (qOfInt 0) ym)) (qAbs ym) := by
          unfold qEq qAbs qSub qOfInt; simp only [ofNat_one_eq, Int.zero_mul, Int.mul_one, Int.zero_sub, Int.natAbs_neg, Nat.one_mul]
        have hy_le_x : qLe (qAbs y) (qAbs x) := by
          have hge1 : qLe (qOfInt 1) dx := by
            dsimp only [qLe, qAdd, qOfInt, qAbs, dx]; simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul]
            exact Int.le_add_of_nonneg_right (ofNat_nonneg _)
          have hmul := qMul_le_mul_nonneg (qAbs_nonneg y) (by dsimp only [qLe, qOfInt]; decide) (qLe_refl (qAbs y)) hge1
          have hl : qEq (qMul (qAbs y) (qOfInt 1)) (qAbs y) := by unfold qEq qMul qOfInt; simp
          have hr : qEq (qMul (qAbs y) dx) (qAbs x) := by
            have hda : qEq (qAbs dx) dx := by
              dsimp only [qEq, qAbs, qAdd, qOfInt, dx]; simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul]
              have : (Int.ofNat x.den + Int.ofNat x.num.natAbs).natAbs = x.den + x.num.natAbs := by
                rw [← ofNat_add_exp]; rfl
              rw [this, ofNat_add_exp]
            exact qEq_trans (qMul_congr_q (qEq_refl _) (qEq_symm hda)) (qEq_trans (qEq_symm (qAbs_mul y dx)) (qAbs_congr hRel))
          exact qLe_of_qEq_left hl (qLe_of_qEq_right hr hmul)
        have hym_le_m : qLe (qAbs ym) (qAbs mQ) := by
          have hge1 : qLe (qOfInt 1) dm := by
            dsimp only [qLe, qAdd, qOfInt, qAbs, dm]; simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul]
            exact Int.le_add_of_nonneg_right (ofNat_nonneg _)
          have hmul := qMul_le_mul_nonneg (qAbs_nonneg ym) (by dsimp only [qLe, qOfInt]; decide) (qLe_refl (qAbs ym)) hge1
          have hl : qEq (qMul (qAbs ym) (qOfInt 1)) (qAbs ym) := by unfold qEq qMul qOfInt; simp
          have hr : qEq (qMul (qAbs ym) dm) (qAbs mQ) := by
            have hda : qEq (qAbs dm) dm := by
              dsimp only [qEq, qAbs, qAdd, qOfInt, dm]; simp only [ofNat_one_eq, Int.one_mul, Int.mul_one, Nat.one_mul]
              have : (Int.ofNat mQ.den + Int.ofNat mQ.num.natAbs).natAbs = mQ.den + mQ.num.natAbs := by
                rw [← ofNat_add_exp]; rfl
              rw [this, ofNat_add_exp]
            exact qEq_trans (qMul_congr_q (qEq_refl _) (qEq_symm hda)) (qEq_trans (qEq_symm (qAbs_mul ym dm)) (qAbs_congr hym_rel))
          exact qLe_of_qEq_left hl (qLe_of_qEq_right hr hmul)
        have hsum_eq : qEq (qAdd (qAbs x) (qAbs mQ)) (qAbs (qSub x mQ)) := by
          dsimp only [qEq, qAdd, qAbs, qSub, qScaled, mQ]
          have habs_add : x.num.natAbs * S + m0.natAbs * x.den = (x.num * Int.ofNat S - m0 * Int.ofNat x.den).natAbs := by
            rcases (by omega : (0 < x.num ∧ m0 < 0) ∨ (x.num < 0 ∧ 0 < m0)) with ⟨hxpos, hmneg⟩ | ⟨hxneg, hmpos⟩
            · have hp1 : 0 ≤ x.num * Int.ofNat S := Int.mul_nonneg (by omega) (ofNat_nonneg S)
              have hp2 : 0 ≤ (-m0) * Int.ofNat x.den := Int.mul_nonneg (by omega) (ofNat_nonneg x.den)
              have heq : x.num * Int.ofNat S - m0 * Int.ofNat x.den = x.num * Int.ofNat S + (-m0) * Int.ofNat x.den := by
                rw [Int.neg_mul]; omega
              have h1 : Int.ofNat (x.num * Int.ofNat S - m0 * Int.ofNat x.den).natAbs =
                  Int.ofNat (x.num.natAbs * S + m0.natAbs * x.den) := by
                rw [heq, int_ofNat_eq_self (Int.add_nonneg hp1 hp2), ofNat_add_exp, ofNat_mul_exp, ofNat_mul_exp,
                    int_ofNat_eq_self (by omega : 0 ≤ x.num), int_ofNat_eq_neg (by omega : m0 ≤ 0)]
              exact Int.ofNat.inj h1.symm
            · have hp1 : 0 ≤ (-x.num) * Int.ofNat S := Int.mul_nonneg (by omega) (ofNat_nonneg S)
              have hp2 : 0 ≤ m0 * Int.ofNat x.den := Int.mul_nonneg (by omega) (ofNat_nonneg x.den)
              have heq : -(x.num * Int.ofNat S - m0 * Int.ofNat x.den) = (-x.num) * Int.ofNat S + m0 * Int.ofNat x.den := by
                rw [Int.neg_mul]; omega
              have h1 : Int.ofNat (x.num * Int.ofNat S - m0 * Int.ofNat x.den).natAbs =
                  Int.ofNat (x.num.natAbs * S + m0.natAbs * x.den) := by
                rw [← Int.natAbs_neg, heq, int_ofNat_eq_self (Int.add_nonneg hp1 hp2), ofNat_add_exp, ofNat_mul_exp, ofNat_mul_exp,
                    int_ofNat_eq_self (by omega : 0 ≤ m0), int_ofNat_eq_neg (by omega : x.num ≤ 0)]
              exact Int.ofNat.inj h1.symm
          have hr_eq : (Int.ofNat x.num.natAbs * Int.ofNat S + Int.ofNat m0.natAbs * Int.ofNat x.den) =
              Int.ofNat (x.num * Int.ofNat S - m0 * Int.ofNat x.den).natAbs := by
            rw [← ofNat_mul_exp, ← ofNat_mul_exp, ← ofNat_add_exp, habs_add]
          rw [hr_eq]
        exact qLe_trans htri (qLe_of_qEq_right hsum_eq
          (qAdd_le_add (qLe_of_qEq_left (qEq_symm h1_eq) hy_le_x) (qLe_of_qEq_left (qEq_symm h2_eq) hym_le_m)))
    have hlip_err : qLe (qAbs (qSub y ym)) (qScaled (Int.ofNat errLip) S hS) := by
      have h1 := qLe_trans hkey hdist
      dsimp only [qLe, qMul, qAbs, qScaled] at h1 ⊢
      simp only [ofNat_mul_exp] at h1
      exact cancel_clip_bound (diffNum := (qSub y ym).num.natAbs) (diffDen := (qSub y ym).den)
        hS rfl h1
    exact qLe_trans (qSub_tri y ym (qScaled tM S hS))
      (qLe_trans (qAdd_le_add hlip_err hmid_err) (qAdd_scaled_le errLip errM (errM + errLip) S hS (by omega)))

private theorem checkOutputsOnInterval_sound (spec : PolyDAGSpec) (hS : 0 < spec.workScale)
    (hE : 0 < spec.epsDen) {lo hi m0 : Int} {r0 : Nat}
    {valsX valsM : List RatQ} {envs : List NodeEnv} {x : RatQ}
    (hlh : lo ≤ hi) (hm0 : m0 = (lo + hi) / 2)
    (hCovLo : m0 - Int.ofNat r0 ≤ lo) (hCovHi : hi ≤ m0 + Int.ofNat r0)
    (hLo : qLe (qScaled lo spec.workScale hS) x) (hHi : qLe x (qScaled hi spec.workScale hS))
    (hAll : ∀ i, i < envs.length →
      NodeFnOk spec.workScale hS m0 (valsX.getD i (qOfInt 0)) (valsM.getD i (qOfInt 0)) x
        (envs.getD i { vM := 0, vErr := 0, lip := 0, bound := 0 })) :
    ∀ (outs : List Nat) (tgts : List TargetKind),
      checkOutputsOnInterval spec envs lo hi m0 r0 outs tgts = true →
      outs.length = tgts.length ∧
      (∀ j, j < outs.length → ∀ y : RatQ,
        targetRel (tgts.getD j .signOne) x y →
        qLe (qAbs (qSub (valsX.getD (outs.getD j 0) (qOfInt 0)) y))
            (qScaled (Int.ofNat spec.epsNum) spec.epsDen hE)) := by
  intro outs
  induction outs with
  | nil =>
    intro tgts hchk
    cases tgts with
    | nil => exact ⟨rfl, fun _ hj => by simp at hj⟩
    | cons _ _ => simp [checkOutputsOnInterval] at hchk
  | cons o oRest ih =>
    intro tgts hchk
    cases tgts with
    | nil => simp [checkOutputsOnInterval] at hchk
    | cons t tRest =>
      simp only [checkOutputsOnInterval] at hchk
      cases he : envs[o]? with
      | none => rw [he] at hchk; simp at hchk
      | some e =>
        cases ht : targetEnclosure spec.workScale t lo hi m0 r0 with
        | none => rw [he, ht] at hchk; simp at hchk
        | some pr =>
          rcases pr with ⟨tM, tR⟩
          rw [he, ht] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨hRestLen, hRestOk⟩ := ih tRest hchk.2
          refine ⟨by simp [hRestLen], ?_⟩
          intro j hj y hRel
          cases j with
          | zero =>
            have ho_lt : o < envs.length := by
              by_cases hlt : o < envs.length
              · exact hlt
              · have := List.getElem?_eq_none (by omega : envs.length ≤ o)
                rw [he] at this; cases this
            have he_eq : envs.getD o { vM := 0, vErr := 0, lip := 0, bound := 0 } = e := by
              have := List.getElem?_eq_getElem ho_lt
              rw [he] at this
              have hval : envs[o]'ho_lt = e := Option.some.inj this.symm
              simp [List.getD, ho_lt, hval]
            have hnode : NodeFnOk spec.workScale hS m0
                (valsX.getD o (qOfInt 0)) (valsM.getD o (qOfInt 0)) x e := by
              rw [← he_eq]; exact hAll o ho_lt
            have hdist := qDist_midpoint_le hS hCovLo hCovHi x hLo hHi
            have hF := nodeFnOk_lip_rad hdist hnode
            have hT := targetEnclosure_sound hS hlh hm0 hCovLo hCovHi ht x y hLo hHi hRel
            have hTsym := qLe_of_qEq_left (qEq_symm (qSub_symm_abs (qScaled tM spec.workScale hS) y)) hT
            have hMid := qSub_scaled_int_eq e.vM tM spec.workScale hS
            have htri1 := qSub_tri (valsX.getD o (qOfInt 0)) (qScaled e.vM spec.workScale hS) y
            have htri2 := qSub_tri (qScaled e.vM spec.workScale hS) (qScaled tM spec.workScale hS) y
            have hbound := qLe_trans htri1
              (qAdd_le_add hF (qLe_trans htri2 (qAdd_le_add (qLe_of_qEq_left (qEq_symm hMid) (qLe_refl _)) hTsym)))
            let fRad := e.vErr + ceilDivNat (e.lip * r0) spec.workScale
            have hs1 := qAdd_scaled_le (e.vM - tM).natAbs tR ((e.vM - tM).natAbs + tR) spec.workScale hS (Nat.le_refl _)
            have hs2 := qAdd_scaled_le fRad ((e.vM - tM).natAbs + tR) (fRad + (e.vM - tM).natAbs + tR) spec.workScale hS (by omega)
            have hsum := qLe_trans hbound (qLe_trans (qAdd_le_add (qLe_refl _) hs1) hs2)
            have hEps : qLe (qScaled (Int.ofNat (fRad + (e.vM - tM).natAbs + tR)) spec.workScale hS)
                (qScaled (Int.ofNat spec.epsNum) spec.epsDen hE) := by
              unfold qLe qScaled
              have : Int.ofNat ((fRad + (e.vM - tM).natAbs + tR) * spec.epsDen) ≤
                  Int.ofNat (spec.epsNum * spec.workScale) := Int.ofNat_le.mpr hchk.1
              simpa only [ofNat_mul_exp] using this
            exact qLe_trans hsum hEps
          | succ j' =>
            simp only [List.length_cons] at hj
            exact hRestOk j' (by omega) y hRel

private theorem contiguous_cover_exists {S : Nat} (hS : 0 < S) :
    ∀ (intervals : List (Int × Int)) (lo0 hi0 : Int) (rest : List (Int × Int)),
      intervals = (lo0, hi0) :: rest →
      checkContiguous intervals = true →
      ∀ (x : RatQ),
        qLe (qScaled lo0 S hS) x →
        qLe x (qScaled (rest.foldl (fun _ p => p.2) hi0) S hS) →
        ∃ iv, iv ∈ intervals ∧ qLe (qScaled iv.1 S hS) x ∧ qLe x (qScaled iv.2 S hS) := by
  intro intervals
  induction intervals with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
    intro lo0 hi0 rest hEq hCont x hLo hHi
    cases hEq
    cases tl with
    | nil => exact ⟨(lo0, hi0), List.Mem.head _, hLo, hHi⟩
    | cons hd2 tl2 =>
      rcases hd2 with ⟨lo2, hi2⟩
      simp only [checkContiguous, Bool.and_eq_true, decide_eq_true_eq] at hCont
      rcases hCont with ⟨hStep, hContRest⟩
      by_cases hIn : x.num * Int.ofNat S ≤ hi0 * Int.ofNat x.den
      · exact ⟨(lo0, hi0), List.Mem.head _, hLo, hIn⟩
      · have hGe2 : qLe (qScaled lo2 S hS) x := by
          unfold qLe qScaled; dsimp only
          have hm := Int.mul_le_mul_of_nonneg_right hStep (ofNat_nonneg x.den)
          omega
        rcases ih lo2 hi2 tl2 rfl hContRest x hGe2 hHi with ⟨iv, hmem, hl, hr⟩
        exact ⟨iv, List.Mem.tail _ hmem, hl, hr⟩

private theorem checkSubintervalsList_mem {spec : PolyDAGSpec} {dag : PolyDAG}
    {intervals : List (Int × Int)} {iv : Int × Int}
    (h : checkSubintervalsList spec dag intervals = true) (hmem : iv ∈ intervals) :
    checkSubinterval spec dag iv.1 iv.2 = true := by
  induction intervals with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    simp only [checkSubintervalsList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

/-- **Master Soundness Theorem (`checkPolyDAGApprox_sound`)**:
    Acceptance proves:
    1. `dagMulCost dag = expectedCost ≤ spec.maxMuls` and `dag.nodes.length ≤ spec.maxNodes`.
    2. `dag.outputs.length = spec.targets.length` and every output index is in bounds.
    3. For EVERY rational `x : RatQ` in `[domainLo / domainScale, domainHi / domainScale]`,
       every output `j < dag.outputs.length`, and every `y : RatQ` satisfying
       `targetRel (spec.targets[j]) x y`:
       `|evalDAG dag (dag.outputs[j]) x - y| ≤ epsNum / epsDen`. -/
theorem checkPolyDAGApprox_sound
    (spec : PolyDAGSpec) (dag : PolyDAG)
    (intervals : List (Int × Int)) (expectedCost : Nat)
    (h : checkPolyDAGApprox spec dag intervals expectedCost = true) :
    ∃ (hDom : 0 < spec.domainScale) (hEps : 0 < spec.epsDen),
      dagMulCost dag = expectedCost ∧
      expectedCost ≤ spec.maxMuls ∧
      dag.nodes.length ≤ spec.maxNodes ∧
      dag.outputs.length = spec.targets.length ∧
      (∀ x : RatQ,
        qLe (qScaled spec.domainLo spec.domainScale hDom) x →
        qLe x (qScaled spec.domainHi spec.domainScale hDom) →
        ∀ j, j < dag.outputs.length →
          ∀ y : RatQ,
            targetRel (spec.targets.getD j .signOne) x y →
            qLe (qAbs (qSub (evalDAG dag (dag.outputs.getD j 0) x) y))
                (qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps)) := by
  simp only [checkPolyDAGApprox, checkPolyDAGMeta, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hvSpec, hvDag⟩, hCost⟩, _⟩, hCov⟩, hIvs⟩
  simp only [validPolyDAGSpec, Bool.and_eq_true, decide_eq_true_eq] at hvSpec
  rcases hvSpec with ⟨⟨⟨⟨⟨hDom, _⟩, hEps⟩, hWork⟩, _⟩, _⟩
  simp only [validPolyDAG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvDag
  rcases hvDag with ⟨⟨⟨⟨⟨_, hMaxNodes⟩, hMaxMuls⟩, hOutLen⟩, _⟩, hNodesOk⟩
  refine ⟨hDom, hEps, hCost, hCost ▸ hMaxMuls, hMaxNodes, hOutLen, ?_⟩
  cases hIvCase : intervals with
  | nil => simp [hIvCase, checkPartitionCovers] at hCov
  | cons hd rest =>
    rcases hd with ⟨lo0, hi0⟩
    simp only [hIvCase, checkPartitionCovers, Bool.and_eq_true, decide_eq_true_eq] at hCov
    rcases hCov with ⟨⟨hLoCov, hHiCov⟩, hCont⟩
    intro x hxLo hxHi j hj y hRel
    have hLoS : qLe (qScaled lo0 spec.workScale hWork) x :=
      qLe_trans (show qLe (qScaled lo0 spec.workScale hWork) (qScaled spec.domainLo spec.domainScale hDom) from hLoCov) hxLo
    have hHiS : qLe x (qScaled (rest.foldl (fun _ p => p.2) hi0) spec.workScale hWork) :=
      qLe_trans hxHi (show qLe (qScaled spec.domainHi spec.domainScale hDom)
        (qScaled (rest.foldl (fun _ p => p.2) hi0) spec.workScale hWork) from hHiCov)
    rcases contiguous_cover_exists hWork ((lo0, hi0) :: rest) lo0 hi0 rest rfl hCont x hLoS hHiS with
      ⟨iv, hmem, hivLo, hivHi⟩
    rw [hIvCase] at hIvs
    have hSub := checkSubintervalsList_mem hIvs hmem
    unfold checkSubinterval at hSub
    by_cases hbad : iv.2 < iv.1
    · have : decide (iv.2 < iv.1) = true := decide_eq_true hbad
      simp [this] at hSub
    · have hbf : decide (iv.2 < iv.1) = false := decide_eq_false hbad
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSub
      rcases hSub with ⟨⟨hCovLo, hCovHi⟩, hOuts⟩
      let m0 := (iv.1 + iv.2) / 2
      let r0 := ((iv.2 - iv.1).natAbs + 1) / 2
      have hdag := evalDAGNodes_sound hWork hCovLo hCovHi hivLo hivHi dag.nodes [] [] [] rfl rfl
        (fun _ hi => by simp at hi) hNodesOk
      obtain ⟨_, hOutOk⟩ := checkOutputsOnInterval_sound spec hWork hEps (by omega) rfl hCovLo hCovHi hivLo hivHi
        hdag.2.2 dag.outputs spec.targets hOuts
      exact hOutOk j hj y hRel

end RaceToZero.Families.PolyDAGApprox
