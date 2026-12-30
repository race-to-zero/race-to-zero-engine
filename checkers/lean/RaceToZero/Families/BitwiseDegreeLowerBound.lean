-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.BitwiseCircuit

/-!
# Formal Boyar-Peralta GF(2) Algebraic Degree Lower Bound (`BitwiseDegreeLowerBound`)

Pure core Lean 4.14.0 proof of the classical algebraic degree lower bound for
multiplicative complexity over GF(2) (matching
`RaceToZero.Families.BitwiseCircuit.checkBitDAG` in `BitCostMode.nonlinear`):

> Every straight-line Boolean circuit over `{AND, OR, XOR, NOT, CONST}` with
> `k` nonlinear (`AND`/`OR`) gates computes only Boolean functions of GF(2)
> Algebraic Normal Form (ANF) degree at most `k + 1`.
> Equivalently, **`anfDegree n f - 1 ≤ bitCost .nonlinear ops`**.

Proof strategy (classic cofactor-restriction induction on nonlinear gate count):
- Base case (`0` nonlinear gates): every register is GF(2)-affine (`deg ≤ 1`).
- Inductive step at the first nonlinear gate `g = u ∧ v` (or `u ∨ v`):
  - If `u` is constant on `{0,1}^n`, `g` is already affine, leaving `k - 1` gates.
  - Otherwise `u(x) = x_j ⊕ r(x')` for some variable `x_j`. Restricting `x_j` to
    make `u = 0` or `u = 1` preserves affineness of all earlier registers and
    collapses `g` to a constant or `v`, giving two `(k - 1)`-gate circuits for
    `f^{(0)}` and `f^{(1)}`, each of degree `≤ k`.
  - Reconstructing `f(x) = f^{(0)}(x) ⊕ u(x) · (f^{(0)}(x) ⊕ f^{(1)}(x))` yields
    `deg(f) ≤ 1 + k = k + 1`!

Scope classification: **`full_contract`** (covers ALL straight-line circuits
accepted by `checkBitDAG` in `.nonlinear` mode for ANY `maxOps` and ANY `numInputs`).

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO
`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace RaceToZero.Families.BitwiseDegreeLowerBound

open RaceToZero.Families.BitwiseCircuit

/-- Number of set bits in `mask` across bit positions `0 .. k - 1`. -/
def popcountAux (mask : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.testBit mask k then 1 else 0) + popcountAux mask k

/-- GF(2) Möbius-transform ANF coefficient of monomial `S` over variables `0 .. k - 1`. -/
def submaskXor (f : Nat → Bool) (S : Nat) : Nat → Bool
  | 0 => f 0
  | k + 1 =>
    let prev := submaskXor f S k
    if Nat.testBit S k then
      xor prev (submaskXor (fun m => f (m ||| (2 ^ k))) S k)
    else
      prev

/-- `f` has GF(2) ANF degree `≤ d` over variables `0 .. k - 1`. -/
def hasDegLe (k d : Nat) (f : Nat → Bool) : Prop :=
  ∀ S : Nat, S < 2 ^ k → d < popcountAux S k → submaskXor f S k = false

/-- Computable GF(2) ANF degree of a truth table `tt` over `n` Boolean inputs. -/
def anfDegree (n : Nat) (tt : List Bool) : Nat :=
  let f : Nat → Bool := fun m => tt.getD m false
  (List.range (2 ^ n)).foldl (fun acc S =>
    if submaskXor f S n then Nat.max acc (popcountAux S n) else acc) 0

/-- Maximum ANF degree across a list of target truth tables. -/
def maxAnfDegree (n : Nat) (target : List (List Bool)) : Nat :=
  target.foldl (fun acc tt => Nat.max acc (anfDegree n tt)) 0

/-- Linear form over GF(2): `⨁_{i < n, coeffs i = true} bit_i(m)`. -/
def xorLinear (coeffs : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (if coeffs k then Nat.testBit m k else false) (xorLinear coeffs m k)

/-- Explicit GF(2)-affine Boolean function over variables `0 .. n - 1`. -/
def isAffine (n : Nat) (f : Nat → Bool) : Prop :=
  ∃ (c0 : Bool) (coeffs : Nat → Bool), ∀ m : Nat, m < 2 ^ n →
    f m = xor c0 (xorLinear coeffs m n)

-- ============================================================================
-- Elementary Bit & Boolean Identities
-- ============================================================================

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem bool_false_xor (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem bool_and_xor_distrib (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_and_expand (f0 f1 g0 g1 : Bool) :
    xor (f0 && g0) (f1 && g1) =
    xor (f0 && xor g0 g1) (xor (xor f0 f1 && g0) (xor f0 f1 && xor g0 g1)) := by
  cases f0 <;> cases f1 <;> cases g0 <;> cases g1 <;> rfl

private theorem bool_or_eq_xor (a b : Bool) : (a || b) = xor (xor a b) (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bool_not_eq_xor (a : Bool) : (!a) = xor a true := by
  cases a <;> rfl

private theorem testBit_pow2 (i j : Nat) :
    Nat.testBit (2 ^ i) j = (i == j) := by
  rw [Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · have hbeq : (i == j) = false := by
      cases hb : (i == j)
      · rfl
      · exact absurd (eq_of_beq hb) h
    simp [h, hbeq]

private theorem testBit_or_pow2_eq (m j : Nat) :
    Nat.testBit (m ||| (2 ^ j)) j = true := by
  rw [Nat.testBit_or, testBit_pow2]
  simp

private theorem testBit_or_pow2_ne (m j i : Nat) (hne : i ≠ j) :
    Nat.testBit (m ||| (2 ^ j)) i = Nat.testBit m i := by
  rw [Nat.testBit_or, testBit_pow2]
  have hbeq : (j == i) = false := by
    cases h : (j == i)
    · rfl
    · exact absurd (eq_of_beq h).symm hne
  simp [hbeq]

private theorem lt_pow_succ_of_lt {m k : Nat} (hm : m < 2 ^ k) : m < 2 ^ (k + 1) := by
  rw [Nat.pow_succ]; omega

private theorem lt_pow_of_testBit_false {x r : Nat}
    (hx : ∀ i ≥ r, Nat.testBit x i = false) : x < 2 ^ r := by
  induction r generalizing x with
  | zero =>
    have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
    omega
  | succ r' ihr =>
    have hdiv : x / 2 < 2 ^ r' := ihr (fun i hi => by
      have := hx (i + 1) (by omega); rw [Nat.testBit_succ] at this; exact this)
    rw [Nat.pow_succ]; omega

private theorem testBit_false_of_lt_pow {m k i : Nat} (hm : m < 2 ^ k) (hki : k ≤ i) :
    Nat.testBit m i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hki
  have hdiv : m / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm hpow)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem or_pow2_lt_pow_succ {m k : Nat} (hm : m < 2 ^ k) :
    m ||| (2 ^ k) < 2 ^ (k + 1) := by
  apply lt_pow_of_testBit_false
  intro i hi
  rw [Nat.testBit_or, testBit_false_of_lt_pow hm (by omega), testBit_pow2]
  have hne : (k == i) = false := by
    cases hb : (k == i)
    · rfl
    · have := eq_of_beq hb; omega
  simp [hne]

private theorem eq_of_testBit_eq_lt {a b k : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hbit : ∀ i < k, Nat.testBit a i = Nat.testBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact hbit i hi
  · rw [testBit_false_of_lt_pow ha (by omega), testBit_false_of_lt_pow hb (by omega)]

-- ============================================================================
-- Algebraic Properties of `submaskXor` and `hasDegLe`
-- ============================================================================

private theorem submaskXor_congr (f g : Nat → Bool) (S k : Nat)
    (h : ∀ m : Nat, m < 2 ^ k → f m = g m) :
    submaskXor f S k = submaskXor g S k := by
  induction k generalizing f g with
  | zero =>
    simp only [submaskXor]
    exact h 0 (by simp)
  | succ j ih =>
    simp only [submaskXor]
    have h0 := ih f g (fun m hm => h m (lt_pow_succ_of_lt hm))
    have h1 := ih (fun m => f (m ||| 2 ^ j)) (fun m => g (m ||| 2 ^ j))
      (fun m hm => h (m ||| 2 ^ j) (or_pow2_lt_pow_succ hm))
    rw [h0, h1]

private theorem submaskXor_false (S k : Nat) :
    submaskXor (fun _ => false) S k = false := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [submaskXor, ih]
    cases Nat.testBit S j <;> rfl

private theorem submaskXor_xor (f g : Nat → Bool) (S k : Nat) :
    submaskXor (fun m => xor (f m) (g m)) S k =
    xor (submaskXor f S k) (submaskXor g S k) := by
  induction k generalizing f g with
  | zero => rfl
  | succ j ih =>
    simp only [submaskXor, ih]
    cases Nat.testBit S j
    · rfl
    · simp only [↓reduceIte]
      generalize submaskXor f S j = a
      generalize submaskXor g S j = b
      generalize submaskXor (fun m => f (m ||| 2 ^ j)) S j = c
      generalize submaskXor (fun m => g (m ||| 2 ^ j)) S j = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem submaskXor_zero_iff_all_false (k : Nat) (f : Nat → Bool) :
    (∀ S : Nat, S < 2 ^ k → submaskXor f S k = false) →
    (∀ m : Nat, m < 2 ^ k → f m = false) := by
  induction k generalizing f with
  | zero =>
    intro h m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact h 0 (by simp)
  | succ j ih =>
    intro h m hm
    have h0 : ∀ S < 2 ^ j, submaskXor f S j = false := by
      intro S hS
      have h' := h S (lt_pow_succ_of_lt hS)
      simp only [submaskXor, testBit_false_of_lt_pow hS (Nat.le_refl j),
        Bool.false_eq_true, ↓reduceIte] at h'
      exact h'
    have h1 : ∀ S < 2 ^ j, submaskXor (fun x => f (x ||| 2 ^ j)) S j = false := by
      intro S hS
      have h' := h (S ||| 2 ^ j) (or_pow2_lt_pow_succ hS)
      simp only [submaskXor, testBit_or_pow2_eq, ↓reduceIte] at h'
      have hS0 : submaskXor f (S ||| 2 ^ j) j = submaskXor f S j := by
        have hcong : ∀ (g : Nat → Bool) (r : Nat), r ≤ j →
            submaskXor g (S ||| 2 ^ j) r = submaskXor g S r := by
          intro g r hr
          induction r generalizing g with
          | zero => rfl
          | succ r' ihr =>
            simp only [submaskXor, testBit_or_pow2_ne S j r' (by omega),
              ihr g (by omega), ihr (fun x => g (x ||| 2 ^ r')) (by omega)]
        exact hcong f j (Nat.le_refl j)
      have hS1 : submaskXor (fun x => f (x ||| 2 ^ j)) (S ||| 2 ^ j) j =
          submaskXor (fun x => f (x ||| 2 ^ j)) S j := by
        have hcong : ∀ (g : Nat → Bool) (r : Nat), r ≤ j →
            submaskXor g (S ||| 2 ^ j) r = submaskXor g S r := by
          intro g r hr
          induction r generalizing g with
          | zero => rfl
          | succ r' ihr =>
            simp only [submaskXor, testBit_or_pow2_ne S j r' (by omega),
              ihr g (by omega), ihr (fun x => g (x ||| 2 ^ r')) (by omega)]
        exact hcong (fun x => f (x ||| 2 ^ j)) j (Nat.le_refl j)
      rw [hS0, hS1, h0 S hS, bool_false_xor] at h'
      exact h'
    have hf0 := ih f h0
    have hf1 := ih (fun x => f (x ||| 2 ^ j)) h1
    by_cases hbit : Nat.testBit m j = true
    · have hmlo : m ^^^ (2 ^ j) < 2 ^ j := by
        have hbits : ∀ i ≥ j, Nat.testBit (m ^^^ (2 ^ j)) i = false := by
          intro i hi
          rw [Nat.testBit_xor]
          by_cases hieq : i = j
          · subst hieq; rw [hbit, testBit_pow2]; simp
          · rw [testBit_false_of_lt_pow hm (by omega), testBit_pow2]
            have : (j == i) = false := by
              cases h : (j == i)
              · rfl
              · exact absurd (eq_of_beq h).symm hieq
            simp [this]
        have hlt_pow : ∀ x r, (∀ i ≥ r, Nat.testBit x i = false) → x < 2 ^ r := by
          intro x r
          induction r generalizing x with
          | zero =>
            intro hx
            have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
            omega
          | succ r' ihr =>
            intro hx
            have hdiv : x / 2 < 2 ^ r' := by
              apply ihr
              intro i hi
              have := hx (i + 1) (by omega)
              rw [Nat.testBit_succ] at this
              exact this
            rw [Nat.pow_succ]; omega
        exact hlt_pow (m ^^^ (2 ^ j)) j hbits
      have heq_m : (m ^^^ (2 ^ j)) ||| (2 ^ j) = m := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, Nat.testBit_xor, testBit_pow2]
        by_cases hieq : i = j
        · subst hieq; simp [hbit]
        · have : (j == i) = false := by
            cases h : (j == i)
            · rfl
            · exact absurd (eq_of_beq h).symm hieq
          simp [this]
      have := hf1 (m ^^^ (2 ^ j)) hmlo
      dsimp only at this
      rw [heq_m] at this
      exact this
    · have hbitf : Nat.testBit m j = false := by
        cases h : Nat.testBit m j
        · rfl
        · exact absurd h hbit
      have hmlo : m < 2 ^ j := by
        have hlt_pow : ∀ x r, (∀ i ≥ r, Nat.testBit x i = false) → x < 2 ^ r := by
          intro x r
          induction r generalizing x with
          | zero =>
            intro hx
            have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
            omega
          | succ r' ihr =>
            intro hx
            have hdiv : x / 2 < 2 ^ r' := by
              apply ihr
              intro i hi
              have := hx (i + 1) (by omega)
              rw [Nat.testBit_succ] at this
              exact this
            rw [Nat.pow_succ]; omega
        apply hlt_pow m j
        intro i hi
        by_cases hieq : i = j
        · subst hieq; exact hbitf
        · exact testBit_false_of_lt_pow hm (by omega)
      exact hf0 m hmlo

private theorem submaskXor_drop_high_bit (g : Nat → Bool) (S j r : Nat) (hr : r ≤ j) :
    submaskXor g (S ||| 2 ^ j) r = submaskXor g S r := by
  induction r generalizing g with
  | zero => rfl
  | succ r' ihr =>
    simp only [submaskXor, testBit_or_pow2_ne S j r' (by omega),
      ihr g (by omega), ihr (fun x => g (x ||| 2 ^ r')) (by omega)]

private theorem popcountAux_drop_high_bit (S j r : Nat) (hr : r ≤ j) :
    popcountAux (S ||| 2 ^ j) r = popcountAux S r := by
  induction r with
  | zero => rfl
  | succ r' ihr =>
    simp only [popcountAux, testBit_or_pow2_ne S j r' (by omega), ihr (by omega)]

private theorem hasDegLe_congr (k d : Nat) (f g : Nat → Bool)
    (h : ∀ m : Nat, m < 2 ^ k → f m = g m) (hf : hasDegLe k d f) : hasDegLe k d g := by
  intro S hS hpop
  rw [← submaskXor_congr f g S k h]
  exact hf S hS hpop

private theorem hasDegLe_mono (k d1 d2 : Nat) (f : Nat → Bool)
    (hle : d1 ≤ d2) (hf : hasDegLe k d1 f) : hasDegLe k d2 f :=
  fun S hS hpop => hf S hS (by omega)

private theorem hasDegLe_xor (k d : Nat) (f g : Nat → Bool)
    (hf : hasDegLe k d f) (hg : hasDegLe k d g) :
    hasDegLe k d (fun m => xor (f m) (g m)) := by
  intro S hS hpop
  rw [submaskXor_xor, hf S hS hpop, hg S hS hpop]
  rfl

private theorem hasDegLe_and_const_right (k d : Nat) (f : Nat → Bool) (g : Nat → Bool)
    (hg : hasDegLe k 0 g) (hf : hasDegLe k d f) :
    hasDegLe k d (fun m => f m && g m) := by
  by_cases hc : g 0 = false
  · have hzero : ∀ S < 2 ^ k, submaskXor g S k = false := by
      intro S hS
      by_cases hpop : 0 < popcountAux S k
      · exact hg S hS hpop
      · have hS0 : S = 0 := by
          have hall0 : ∀ r, popcountAux S r = 0 → ∀ i < r, Nat.testBit S i = false := by
            intro r
            induction r with
            | zero => intro _ _ hi; omega
            | succ r' ihr =>
              intro hp i hi
              simp only [popcountAux] at hp
              have hcur : Nat.testBit S r' = false := by
                cases h : Nat.testBit S r'
                · rfl
                · rw [h] at hp; simp at hp
              by_cases hieq : i = r'
              · subst hieq; exact hcur
              · exact ihr (by rw [hcur] at hp; simpa using hp) i (by omega)
          exact eq_of_testBit_eq_lt hS (by have : 0 < 2 ^ k := Nat.two_pow_pos k; omega)
            (fun i hi => by rw [hall0 k (by omega) i hi, Nat.zero_testBit])
        subst hS0
        have hsub0 : ∀ r, submaskXor g 0 r = g 0 := by
          intro r; induction r with
          | zero => rfl
          | succ r' ihr => simp [submaskXor, Nat.zero_testBit, ihr]
        rw [hsub0, hc]
    have hallf := submaskXor_zero_iff_all_false k g hzero
    intro S hS _
    rw [submaskXor_congr _ (fun _ => false) S k (fun m hm => by rw [hallf m hm]; simp)]
    exact submaskXor_false S k
  · have hct : g 0 = true := by cases h : g 0 <;> simp_all
    have hgx : ∀ S < 2 ^ k, submaskXor (fun m => xor (g m) true) S k = false := by
      intro S hS
      rw [submaskXor_xor]
      have hconstT : submaskXor (fun _ => true) S k =
          if popcountAux S k = 0 then true else false := by
        have hgen : ∀ r, submaskXor (fun _ => true) S r =
            if popcountAux S r = 0 then true else false := by
          intro r
          induction r with
          | zero => simp [submaskXor, popcountAux]
          | succ r' ihr =>
            simp only [submaskXor, popcountAux]
            have hcases : Nat.testBit S r' = false ∨ Nat.testBit S r' = true := by
              cases Nat.testBit S r' <;> simp
            rcases hcases with hb | hb <;> simp [hb, ihr, bool_xor_self]
        exact hgen k
      rw [hconstT]
      by_cases hp : popcountAux S k = 0
      · have hS0 : S = 0 := by
          have hall0 : ∀ r, popcountAux S r = 0 → ∀ i < r, Nat.testBit S i = false := by
            intro r
            induction r with
            | zero => intro _ _ hi; omega
            | succ r' ihr =>
              intro hp' i hi
              simp only [popcountAux] at hp'
              have hcur : Nat.testBit S r' = false := by
                cases h : Nat.testBit S r'
                · rfl
                · rw [h] at hp'; simp at hp'
              by_cases hieq : i = r'
              · subst hieq; exact hcur
              · exact ihr (by rw [hcur] at hp'; simpa using hp') i (by omega)
          exact eq_of_testBit_eq_lt hS (Nat.two_pow_pos k)
            (fun i hi => by rw [hall0 k hp i hi, Nat.zero_testBit])
        subst hS0
        have hsub0 : ∀ r, submaskXor g 0 r = g 0 := by
          intro r; induction r with
          | zero => rfl
          | succ r' ihr => simp [submaskXor, Nat.zero_testBit, ihr]
        simp [hsub0, hct, hp]
      · simp [hp, hg S hS (by omega)]
    have hallt := submaskXor_zero_iff_all_false k (fun m => xor (g m) true) hgx
    apply hasDegLe_congr k d f (fun m => f m && g m) _ hf
    intro m hm
    have hg1 : g m = true := by
      have := hallt m hm
      cases h : g m <;> simp [h] at this ⊢
    simp [hg1]

private theorem hasDegLe_and (k : Nat) :
    ∀ (d1 d2 : Nat) (f g : Nat → Bool),
      hasDegLe k d1 f → hasDegLe k d2 g → hasDegLe k (d1 + d2) (fun m => f m && g m) := by
  induction k with
  | zero =>
    intro d1 d2 f g hf hg S hS hpop
    simp [popcountAux] at hpop
  | succ j ih =>
    intro d1 d2 f g hf hg S hS hpop
    have hsplit_mask : ∀ (h : Nat → Bool) (T : Nat), T < 2 ^ j →
        submaskXor h T j = submaskXor h T (j + 1) := by
      intro h T hT
      simp only [submaskXor, testBit_false_of_lt_pow hT (Nat.le_refl j),
        Bool.false_eq_true, ↓reduceIte]
    have hsplit_pop : ∀ (T : Nat), T < 2 ^ j →
        popcountAux T j = popcountAux T (j + 1) := by
      intro T hT
      simp only [popcountAux, testBit_false_of_lt_pow hT (Nat.le_refl j),
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hf0 : hasDegLe j d1 f := by
      intro T hT hp
      rw [hsplit_mask f T hT]
      exact hf T (lt_pow_succ_of_lt hT) (by rw [← hsplit_pop T hT]; exact hp)
    have hg0 : hasDegLe j d2 g := by
      intro T hT hp
      rw [hsplit_mask g T hT]
      exact hg T (lt_pow_succ_of_lt hT) (by rw [← hsplit_pop T hT]; exact hp)
    let df : Nat → Bool := fun m => xor (f m) (f (m ||| 2 ^ j))
    let dg : Nat → Bool := fun m => xor (g m) (g (m ||| 2 ^ j))
    have hdf_eq : ∀ T : Nat, T < 2 ^ j →
        submaskXor df T j = submaskXor f (T ||| 2 ^ j) (j + 1) := by
      intro T _
      simp only [submaskXor, testBit_or_pow2_eq, ↓reduceIte,
        submaskXor_drop_high_bit f T j j (Nat.le_refl j),
        submaskXor_drop_high_bit (fun m => f (m ||| 2 ^ j)) T j j (Nat.le_refl j)]
      exact submaskXor_xor f (fun m => f (m ||| 2 ^ j)) T j
    have hdg_eq : ∀ T : Nat, T < 2 ^ j →
        submaskXor dg T j = submaskXor g (T ||| 2 ^ j) (j + 1) := by
      intro T _
      simp only [submaskXor, testBit_or_pow2_eq, ↓reduceIte,
        submaskXor_drop_high_bit g T j j (Nat.le_refl j),
        submaskXor_drop_high_bit (fun m => g (m ||| 2 ^ j)) T j j (Nat.le_refl j)]
      exact submaskXor_xor g (fun m => g (m ||| 2 ^ j)) T j
    have hdf_zero_of_d0 : d1 = 0 → ∀ m < 2 ^ j, df m = false := by
      intro hd0
      apply submaskXor_zero_iff_all_false j df
      intro T hT
      rw [hdf_eq T hT]
      apply hf (T ||| 2 ^ j) (or_pow2_lt_pow_succ hT)
      simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
        popcountAux_drop_high_bit T j j (Nat.le_refl j)]
      omega
    have hdg_zero_of_d0 : d2 = 0 → ∀ m < 2 ^ j, dg m = false := by
      intro hd0
      apply submaskXor_zero_iff_all_false j dg
      intro T hT
      rw [hdg_eq T hT]
      apply hg (T ||| 2 ^ j) (or_pow2_lt_pow_succ hT)
      simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
        popcountAux_drop_high_bit T j j (Nat.le_refl j)]
      omega
    have hS_lo : (S &&& (2 ^ j - 1)) < 2 ^ j := by
      have := Nat.and_le_right (n := S) (m := 2 ^ j - 1)
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      omega
    cases hbit : Nat.testBit S j with
    | false =>
      have hSlt : S < 2 ^ j := by
        have hlt_pow : ∀ x r, (∀ i ≥ r, Nat.testBit x i = false) → x < 2 ^ r := by
          intro x r; induction r generalizing x with
          | zero =>
            intro hx
            have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
            omega
          | succ r' ihr =>
            intro hx
            have hdiv : x / 2 < 2 ^ r' := ihr (x / 2) (fun i hi => by
              have := hx (i + 1) (by omega); rw [Nat.testBit_succ] at this; exact this)
            rw [Nat.pow_succ]; omega
        apply hlt_pow S j
        intro i hi
        by_cases hieq : i = j
        · subst hieq; exact hbit
        · exact testBit_false_of_lt_pow hS (by omega)
      simp only [submaskXor, hbit, Bool.false_eq_true, ↓reduceIte]
      have hpop' : d1 + d2 < popcountAux S j := by
        simp only [popcountAux, hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpop
        exact hpop
      exact ih d1 d2 f g hf0 hg0 S hSlt hpop'
    | true =>
      let S' := S ^^^ (2 ^ j)
      have hS'_lt : S' < 2 ^ j := by
        have hlt_pow : ∀ x r, (∀ i ≥ r, Nat.testBit x i = false) → x < 2 ^ r := by
          intro x r; induction r generalizing x with
          | zero =>
            intro hx
            have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
            omega
          | succ r' ihr =>
            intro hx
            have hdiv : x / 2 < 2 ^ r' := ihr (x / 2) (fun i hi => by
              have := hx (i + 1) (by omega); rw [Nat.testBit_succ] at this; exact this)
            rw [Nat.pow_succ]; omega
        apply hlt_pow S' j
        intro i hi
        rw [Nat.testBit_xor]
        by_cases hieq : i = j
        · subst hieq; rw [hbit, testBit_pow2]; simp
        · rw [testBit_false_of_lt_pow hS (by omega), testBit_pow2]
          have : (j == i) = false := by
            cases h : (j == i)
            · rfl
            · exact absurd (eq_of_beq h).symm hieq
          simp [this]
      have hSeq : S = S' ||| 2 ^ j := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, Nat.testBit_xor, testBit_pow2]
        by_cases hieq : i = j
        · subst hieq; simp [hbit]
        · have : (j == i) = false := by
            cases h : (j == i)
            · rfl
            · exact absurd (eq_of_beq h).symm hieq
          simp [this]
      have hpop' : d1 + d2 ≤ popcountAux S' j := by
        rw [hSeq] at hpop
        simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
          popcountAux_drop_high_bit S' j j (Nat.le_refl j)] at hpop
        omega
      rw [hSeq]
      simp only [submaskXor, testBit_or_pow2_eq, ↓reduceIte,
        submaskXor_drop_high_bit (fun m => f m && g m) S' j j (Nat.le_refl j),
        submaskXor_drop_high_bit (fun m => f (m ||| 2 ^ j) && g (m ||| 2 ^ j)) S' j j (Nat.le_refl j)]
      rw [← submaskXor_xor (fun m => f m && g m) (fun m => f (m ||| 2 ^ j) && g (m ||| 2 ^ j)) S' j]
      have hexp : ∀ m : Nat,
          xor (f m && g m) (f (m ||| 2 ^ j) && g (m ||| 2 ^ j)) =
          xor (f m && dg m) (xor (df m && g m) (df m && dg m)) :=
        fun m => bool_xor_and_expand (f m) (f (m ||| 2 ^ j)) (g m) (g (m ||| 2 ^ j))
      rw [submaskXor_congr _ _ S' j (fun m _ => hexp m), submaskXor_xor, submaskXor_xor]
      have ht1 : submaskXor (fun m => f m && dg m) S' j = false := by
        cases d2 with
        | zero =>
          rw [submaskXor_congr _ (fun _ => false) S' j (fun m hm => by rw [hdg_zero_of_d0 rfl m hm]; simp)]
          exact submaskXor_false S' j
        | succ d2' =>
          have hdg : hasDegLe j d2' dg := by
            intro T hT hp
            rw [hdg_eq T hT]
            apply hg (T ||| 2 ^ j) (or_pow2_lt_pow_succ hT)
            simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
              popcountAux_drop_high_bit T j j (Nat.le_refl j)]
            omega
          exact ih d1 d2' f dg hf0 hdg S' hS'_lt (by omega)
      have ht2 : submaskXor (fun m => df m && g m) S' j = false := by
        cases d1 with
        | zero =>
          rw [submaskXor_congr _ (fun _ => false) S' j (fun m hm => by rw [hdf_zero_of_d0 rfl m hm]; simp)]
          exact submaskXor_false S' j
        | succ d1' =>
          have hdf : hasDegLe j d1' df := by
            intro T hT hp
            rw [hdf_eq T hT]
            apply hf (T ||| 2 ^ j) (or_pow2_lt_pow_succ hT)
            simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
              popcountAux_drop_high_bit T j j (Nat.le_refl j)]
            omega
          exact ih d1' d2 df g hdf hg0 S' hS'_lt (by omega)
      have ht3 : submaskXor (fun m => df m && dg m) S' j = false := by
        cases d1 with
        | zero =>
          rw [submaskXor_congr _ (fun _ => false) S' j (fun m hm => by rw [hdf_zero_of_d0 rfl m hm]; simp)]
          exact submaskXor_false S' j
        | succ d1' =>
          cases d2 with
          | zero =>
            rw [submaskXor_congr _ (fun _ => false) S' j (fun m hm => by rw [hdg_zero_of_d0 rfl m hm]; simp)]
            exact submaskXor_false S' j
          | succ d2' =>
            have hdf : hasDegLe j d1' df := by
              intro T hT hp
              rw [hdf_eq T hT]
              apply hf (T ||| 2 ^ j) (or_pow2_lt_pow_succ hT)
              simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
                popcountAux_drop_high_bit T j j (Nat.le_refl j)]
              omega
            have hdg : hasDegLe j d2' dg := by
              intro T hT hp
              rw [hdg_eq T hT]
              apply hg (T ||| 2 ^ j) (or_pow2_lt_pow_succ hT)
              simp only [popcountAux, testBit_or_pow2_eq, ↓reduceIte,
                popcountAux_drop_high_bit T j j (Nat.le_refl j)]
              omega
            exact ih d1' d2' df dg hdf hdg S' hS'_lt (by omega)
      rw [ht1, ht2, ht3]
      rfl

-- ============================================================================
-- GF(2)-Affine Functions & Cofactor Restriction
-- ============================================================================

private theorem xorLinear_congr (c1 c2 : Nat → Bool) (m k : Nat)
    (h : ∀ i < k, c1 i = c2 i) : xorLinear c1 m k = xorLinear c2 m k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [xorLinear, h r (by omega), ih (fun i hi => h i (by omega))]

private theorem xorLinear_xor (c1 c2 : Nat → Bool) (m k : Nat) :
    xorLinear (fun i => xor (c1 i) (c2 i)) m k =
    xor (xorLinear c1 m k) (xorLinear c2 m k) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [xorLinear, ih]
    have h1 : c1 r = false ∨ c1 r = true := by cases c1 r <;> simp
    have h2 : c2 r = false ∨ c2 r = true := by cases c2 r <;> simp
    have hm : Nat.testBit m r = false ∨ Nat.testBit m r = true := by cases Nat.testBit m r <;> simp
    have hx : xorLinear c1 m r = false ∨ xorLinear c1 m r = true := by cases xorLinear c1 m r <;> simp
    have hy : xorLinear c2 m r = false ∨ xorLinear c2 m r = true := by cases xorLinear c2 m r <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hm with hm | hm <;>
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [h1, h2, hm, hx, hy]

private theorem xorLinear_false (m k : Nat) : xorLinear (fun _ => false) m k = false := by
  induction k with
  | zero => rfl
  | succ r ih => simp [xorLinear, ih]

private theorem xorLinear_single (j m k : Nat) :
    xorLinear (fun i => i == j) m k =
    if j < k then Nat.testBit m j else false := by
  induction k with
  | zero => simp [xorLinear]
  | succ r ih =>
    simp only [xorLinear, ih]
    by_cases h : r = j
    · subst h
      have hnr : ¬ r < r := by omega
      have hlt : r < r + 1 := by omega
      simp [hnr, hlt, bool_xor_false]
    · have hbeq : (r == j) = false := by
        cases hb : (r == j)
        · rfl
        · exact absurd (eq_of_beq hb) h
      have hiff : j < r + 1 ↔ j < r := by omega
      simp [hbeq, hiff, bool_false_xor]

private theorem isAffine_const (n : Nat) (v : Bool) : isAffine n (fun _ => v) :=
  ⟨v, fun _ => false, fun m _ => by simp [xorLinear_false, bool_xor_false]⟩

private theorem isAffine_input (n j : Nat) (hj : j < n) :
    isAffine n (fun m => Nat.testBit m j) :=
  ⟨false, fun i => i == j, fun m _ => by simp [xorLinear_single, hj, bool_false_xor]⟩

private theorem isAffine_xor {n : Nat} {f g : Nat → Bool}
    (hf : isAffine n f) (hg : isAffine n g) :
    isAffine n (fun m => xor (f m) (g m)) := by
  rcases hf with ⟨cf, af, hfeq⟩
  rcases hg with ⟨cg, ag, hgeq⟩
  refine ⟨xor cf cg, fun i => xor (af i) (ag i), ?_⟩
  intro m hm
  dsimp only
  rw [hfeq m hm, hgeq m hm, xorLinear_xor]
  generalize xorLinear af m n = x
  generalize xorLinear ag m n = y
  cases cf <;> cases cg <;> cases x <;> cases y <;> rfl

private theorem isAffine_not {n : Nat} {f : Nat → Bool} (hf : isAffine n f) :
    isAffine n (fun m => !f m) := by
  have := isAffine_xor hf (isAffine_const n true)
  simpa only [bool_not_eq_xor] using this

private theorem hasDegLe_const_zero (k : Nat) (v : Bool) : hasDegLe k 0 (fun _ => v) := by
  intro S _ hpop
  cases v
  · exact submaskXor_false S k
  · have hgen : ∀ r, submaskXor (fun _ => true) S r =
        if popcountAux S r = 0 then true else false := by
      intro r; induction r with
      | zero => simp [submaskXor, popcountAux]
      | succ r' ihr =>
        simp only [submaskXor, popcountAux]
        have hcases : Nat.testBit S r' = false ∨ Nat.testBit S r' = true := by
          cases Nat.testBit S r' <;> simp
        rcases hcases with hb | hb <;> simp [hb, ihr, bool_xor_self]
    rw [hgen k]
    have hne : popcountAux S k ≠ 0 := by omega
    simp [hne]

private theorem hasDegLe_bit_one (k j : Nat) : hasDegLe k 1 (fun m => Nat.testBit m j) := by
  induction k generalizing j with
  | zero => intro S _ hpop; simp [popcountAux] at hpop
  | succ r ih =>
    intro S hS hpop
    simp only [submaskXor]
    by_cases hcur : Nat.testBit S r = true
    · simp only [hcur, ↓reduceIte]
      have hpop' : 0 < popcountAux S r := by
        simp only [popcountAux, hcur, ↓reduceIte] at hpop; omega
      by_cases hjr : j = r
      · subst hjr
        have hconst : ∀ (s : Nat) (t : Nat), 0 < popcountAux s t →
            submaskXor (fun _ => true) s t = false := by
          intro s t hp
          have hg : ∀ t', submaskXor (fun _ => true) s t' =
              if popcountAux s t' = 0 then true else false := by
            intro t'; induction t' with
            | zero => simp [submaskXor, popcountAux]
            | succ t'' iht =>
              simp only [submaskXor, popcountAux]
              have hcases : Nat.testBit s t'' = false ∨ Nat.testBit s t'' = true := by
                cases Nat.testBit s t'' <;> simp
              rcases hcases with hb | hb <;> simp [hb, iht, bool_xor_self]
          rw [hg t]; simp [show popcountAux s t ≠ 0 by omega]
        have hsame : ∀ (t : Nat), t ≤ j → 0 < popcountAux S t →
            submaskXor (fun m => Nat.testBit m j) S t = false := by
          intro t htj _
          rw [submaskXor_congr _ (fun _ => false) S t (fun m hm => testBit_false_of_lt_pow hm htj)]
          exact submaskXor_false S t
        have hr2 : submaskXor (fun m => Nat.testBit (m ||| 2 ^ j) j) S j = false := by
          rw [submaskXor_congr _ (fun _ => true) S j (fun _ _ => testBit_or_pow2_eq _ _)]
          exact hconst S j hpop'
        rw [hsame j (Nat.le_refl j) hpop', hr2]; rfl
      · have heq : submaskXor (fun m => Nat.testBit (m ||| 2 ^ r) j) S r =
            submaskXor (fun m => Nat.testBit m j) S r :=
          submaskXor_congr _ _ S r (fun m _ => testBit_or_pow2_ne m r j hjr)
        rw [heq, bool_xor_self]
    · have hcurf : Nat.testBit S r = false := by
        cases h : Nat.testBit S r <;> simp_all
      simp only [hcurf, Bool.false_eq_true, ↓reduceIte]
      have hpop' : 1 < popcountAux S r := by
        simp only [popcountAux, hcurf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpop; omega
      have hS_lt : S < 2 ^ r := by
        have hlt_pow : ∀ x t, (∀ i ≥ t, Nat.testBit x i = false) → x < 2 ^ t := by
          intro x t; induction t generalizing x with
          | zero =>
            intro hx
            have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
            omega
          | succ t' iht =>
            intro hx
            have hdiv : x / 2 < 2 ^ t' := iht (x / 2) (fun i hi => by
              have := hx (i + 1) (by omega); rw [Nat.testBit_succ] at this; exact this)
            rw [Nat.pow_succ]; omega
        apply hlt_pow S r
        intro i hi
        by_cases hieq : i = r
        · subst hieq; exact hcurf
        · exact testBit_false_of_lt_pow hS (by omega)
      exact ih j S hS_lt hpop'

private theorem isAffine_hasDegLe_one {n : Nat} {f : Nat → Bool} (hf : isAffine n f) :
    hasDegLe n 1 f := by
  rcases hf with ⟨c0, coeffs, heq⟩
  apply hasDegLe_congr n 1 (fun m => xor c0 (xorLinear coeffs m n)) f (fun m hm => (heq m hm).symm)
  have hlin : ∀ k, hasDegLe n 1 (fun m => xorLinear coeffs m k) := by
    intro k
    induction k with
    | zero =>
      exact hasDegLe_mono n 0 1 _ (by omega) (hasDegLe_const_zero n false)
    | succ r ih =>
      simp only [xorLinear]
      cases coeffs r
      · exact hasDegLe_xor n 1 _ _ (hasDegLe_mono n 0 1 _ (by omega) (hasDegLe_const_zero n false)) ih
      · exact hasDegLe_xor n 1 _ _ (hasDegLe_bit_one n r) ih
  exact hasDegLe_xor n 1 _ _ (hasDegLe_mono n 0 1 _ (by omega) (hasDegLe_const_zero n c0)) (hlin n)

private theorem find_true_coeff (coeffs : Nat → Bool) :
    ∀ k : Nat, (∃ j < k, coeffs j = true) ∨ (∀ j < k, coeffs j = false)
  | 0 => Or.inr (fun _ hj => by omega)
  | k + 1 =>
    match hc : coeffs k with
    | true => Or.inl ⟨k, by omega, hc⟩
    | false =>
      match find_true_coeff coeffs k with
      | Or.inl ⟨j, hj, hcj⟩ => Or.inl ⟨j, by omega, hcj⟩
      | Or.inr hall => Or.inr (fun j hj => by
          by_cases h : j = k
          · subst h; exact hc
          · exact hall j (by omega))

private def setBitVal (m j : Nat) (b : Bool) : Nat :=
  if Nat.testBit m j == b then m else m ^^^ (2 ^ j)

private theorem testBit_setBitVal_eq (m j : Nat) (b : Bool) :
    Nat.testBit (setBitVal m j b) j = b := by
  unfold setBitVal
  cases h : Nat.testBit m j <;> cases b <;> simp [h, Nat.testBit_xor, testBit_pow2]

private theorem testBit_setBitVal_ne (m j i : Nat) (b : Bool) (hne : i ≠ j) :
    Nat.testBit (setBitVal m j b) i = Nat.testBit m i := by
  unfold setBitVal
  split
  · rfl
  · rw [Nat.testBit_xor, testBit_pow2]
    have hbeq : (j == i) = false := by
      cases hb : (j == i)
      · rfl
      · exact absurd (eq_of_beq hb).symm hne
    simp [hbeq]

private theorem setBitVal_self (m j : Nat) (b : Bool) (h : Nat.testBit m j = b) :
    setBitVal m j b = m := by
  unfold setBitVal
  simp [h]

private theorem setBitVal_lt_pow {m j n : Nat} (b : Bool) (hm : m < 2 ^ n) (hj : j < n) :
    setBitVal m j b < 2 ^ n := by
  have hlt_pow : ∀ x r, (∀ i ≥ r, Nat.testBit x i = false) → x < 2 ^ r := by
    intro x r; induction r generalizing x with
    | zero =>
      intro hx
      have hx0 : x = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hx i (by omega), Nat.zero_testBit])
      omega
    | succ r' ihr =>
      intro hx
      have hdiv : x / 2 < 2 ^ r' := ihr (x / 2) (fun i hi => by
        have := hx (i + 1) (by omega); rw [Nat.testBit_succ] at this; exact this)
      rw [Nat.pow_succ]; omega
  apply hlt_pow (setBitVal m j b) n
  intro i hi
  rw [testBit_setBitVal_ne m j i b (by omega)]
  exact testBit_false_of_lt_pow hm hi

private theorem xorLinear_congr_input (coeffs : Nat → Bool) (m1 m2 k : Nat)
    (h : ∀ i < k, coeffs i = true → Nat.testBit m1 i = Nat.testBit m2 i) :
    xorLinear coeffs m1 k = xorLinear coeffs m2 k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [xorLinear]
    have hrest := ih (fun i hi hc => h i (by omega) hc)
    rw [hrest]
    cases hc : coeffs r
    · rfl
    · simp only [↓reduceIte, h r (by omega) hc]

/-- Given a non-constant affine function `u(m) = c0 ⊕ linear(uCoeffs, m)` with
    `uCoeffs j = true`, `substMap` sets bit `j` so that `u(substMap b m) = b`. -/
private def substMap (j : Nat) (c0 : Bool) (uCoeffs : Nat → Bool) (n : Nat) (b : Bool) (m : Nat) : Nat :=
  let other := xor c0 (xorLinear (fun i => if i == j then false else uCoeffs i) m n)
  setBitVal m j (xor b other)

private theorem substMap_lt_pow {j n : Nat} (c0 : Bool) (uCoeffs : Nat → Bool) (b : Bool)
    (hj : j < n) {m : Nat} (hm : m < 2 ^ n) :
    substMap j c0 uCoeffs n b m < 2 ^ n :=
  setBitVal_lt_pow _ hm hj

private theorem xorLinear_split_bit (coeffs : Nat → Bool) (m j n : Nat) (hj : j < n) :
    xorLinear coeffs m n =
    xor (if coeffs j then Nat.testBit m j else false)
        (xorLinear (fun i => if i == j then false else coeffs i) m n) := by
  have h1 : ∀ i < n, coeffs i = xor (if i == j then coeffs j else false)
      (if i == j then false else coeffs i) := by
    intro i _
    by_cases h : i = j
    · subst h; simp [bool_xor_false]
    · have hbeq : (i == j) = false := by
        cases hb : (i == j)
        · rfl
        · exact absurd (eq_of_beq hb) h
      simp [hbeq, bool_false_xor]
  rw [xorLinear_congr coeffs _ m n h1, xorLinear_xor]
  congr 1
  have h2 : ∀ i < n, (if i == j then coeffs j else false) = (coeffs j && (i == j)) := by
    intro i _; cases (i == j) <;> cases coeffs j <;> rfl
  rw [xorLinear_congr _ _ m n h2]
  cases hcj : coeffs j
  · simp [xorLinear_false]
  · simp [xorLinear_single, hj]

private theorem substMap_eval_u (j : Nat) (c0 : Bool) (uCoeffs : Nat → Bool) (n : Nat) (b : Bool)
    (hj : j < n) (huj : uCoeffs j = true) (m : Nat) :
    xor c0 (xorLinear uCoeffs (substMap j c0 uCoeffs n b m) n) = b := by
  unfold substMap
  rw [xorLinear_split_bit uCoeffs _ j n hj, huj]
  simp only [↓reduceIte, testBit_setBitVal_eq]
  have hother : xorLinear (fun i => if i == j then false else uCoeffs i)
      (setBitVal m j (xor b (xor c0 (xorLinear (fun i => if i == j then false else uCoeffs i) m n)))) n =
      xorLinear (fun i => if i == j then false else uCoeffs i) m n := by
    apply xorLinear_congr_input
    intro i _ hci
    by_cases h : i = j
    · subst h; simp at hci
    · exact testBit_setBitVal_ne m j i _ h
  rw [hother]
  generalize xorLinear (fun i => if i == j then false else uCoeffs i) m n = r
  cases c0 <;> cases b <;> cases r <;> rfl

private theorem substMap_self_of_u_eq (j : Nat) (c0 : Bool) (uCoeffs : Nat → Bool) (n : Nat) (b : Bool)
    (hj : j < n) (huj : uCoeffs j = true) (m : Nat)
    (hu : xor c0 (xorLinear uCoeffs m n) = b) :
    substMap j c0 uCoeffs n b m = m := by
  unfold substMap
  apply setBitVal_self
  rw [xorLinear_split_bit uCoeffs m j n hj, huj] at hu
  simp only [↓reduceIte] at hu
  generalize xorLinear (fun i => if i == j then false else uCoeffs i) m n = r at hu ⊢
  cases c0 <;> cases b <;> cases r <;> cases ht : Nat.testBit m j <;> simp_all

private theorem isAffine_comp_substMap (j : Nat) (c0 : Bool) (uCoeffs : Nat → Bool) (n : Nat) (b : Bool)
    (hj : j < n) {g : Nat → Bool} (hg : isAffine n g) :
    isAffine n (fun m => g (substMap j c0 uCoeffs n b m)) := by
  rcases hg with ⟨cg, gCoeffs, hgeq⟩
  let uRest : Nat → Bool := fun i => if i == j then false else uCoeffs i
  let gRest : Nat → Bool := fun i => if i == j then false else gCoeffs i
  refine ⟨xor cg (if gCoeffs j then xor b c0 else false),
          fun i => xor (gRest i) (if gCoeffs j then uRest i else false), ?_⟩
  intro m hm
  dsimp only
  have hlt := substMap_lt_pow c0 uCoeffs b hj hm
  rw [hgeq _ hlt, xorLinear_split_bit gCoeffs _ j n hj]
  have hgr_eq : xorLinear gRest (substMap j c0 uCoeffs n b m) n = xorLinear gRest m n := by
    apply xorLinear_congr_input
    intro i _ hci
    by_cases h : i = j
    · subst h; simp [gRest] at hci
    · exact testBit_setBitVal_ne m j i _ h
  have hgr_eq' : xorLinear (fun i => if i == j then false else gCoeffs i)
      (substMap j c0 uCoeffs n b m) n = xorLinear gRest m n := hgr_eq
  rw [hgr_eq', xorLinear_xor]
  cases hgj : gCoeffs j
  · simp [xorLinear_false, bool_false_xor, bool_xor_false]
  · simp only [↓reduceIte, substMap, testBit_setBitVal_eq]
    generalize xorLinear gRest m n = x
    generalize xorLinear uRest m n = y
    cases cg <;> cases c0 <;> cases b <;> cases x <;> cases y <;> rfl

-- ============================================================================
-- Functional Evaluation of `BitOp` Circuits & Boyar-Peralta Main Induction
-- ============================================================================

private def evalBitOpFn (fns : List (Nat → Bool)) : BitOp → Option (Nat → Bool)
  | .andOp l r =>
    match fns[l]?, fns[r]? with
    | some a, some b => some (fun m => a m && b m)
    | _, _ => none
  | .orOp l r =>
    match fns[l]?, fns[r]? with
    | some a, some b => some (fun m => a m || b m)
    | _, _ => none
  | .xorOp l r =>
    match fns[l]?, fns[r]? with
    | some a, some b => some (fun m => xor (a m) (b m))
    | _, _ => none
  | .notOp s =>
    match fns[s]? with
    | some a => some (fun m => !a m)
    | none => none
  | .constOp v => some (fun _ => v)

private def evalBitOpsFn (fns : List (Nat → Bool)) : List BitOp → Option (List (Nat → Bool))
  | [] => some fns
  | op :: rest =>
    match evalBitOpFn fns op with
    | some v => evalBitOpsFn (fns ++ [v]) rest
    | none => none

private theorem evalBitOpsFn_comp (σ : Nat → Nat) (ops : List BitOp) (fns : List (Nat → Bool)) :
    ∀ outFns, evalBitOpsFn fns ops = some outFns →
      evalBitOpsFn (fns.map (fun g m => g (σ m))) ops =
        some (outFns.map (fun g m => g (σ m))) := by
  induction ops generalizing fns with
  | nil =>
    intro outFns h
    simp only [evalBitOpsFn, Option.some.injEq] at h
    subst h; rfl
  | cons op rest ih =>
    intro outFns h
    simp only [evalBitOpsFn] at h
    cases hop : evalBitOpFn fns op with
    | none => rw [hop] at h; cases h
    | some v =>
      rw [hop] at h
      have hstep : evalBitOpFn (fns.map (fun g m => g (σ m))) op = some (fun m => v (σ m)) := by
        cases op with
        | andOp l r =>
          simp only [evalBitOpFn] at hop ⊢
          cases hl : fns[l]? with
          | none => rw [hl] at hop; cases hop
          | some a =>
            rw [hl] at hop
            cases hr : fns[r]? with
            | none => rw [hr] at hop; cases hop
            | some b =>
              rw [hr, Option.some.injEq] at hop; subst hop
              simp [List.getElem?_map, hl, hr]
        | orOp l r =>
          simp only [evalBitOpFn] at hop ⊢
          cases hl : fns[l]? with
          | none => rw [hl] at hop; cases hop
          | some a =>
            rw [hl] at hop
            cases hr : fns[r]? with
            | none => rw [hr] at hop; cases hop
            | some b =>
              rw [hr, Option.some.injEq] at hop; subst hop
              simp [List.getElem?_map, hl, hr]
        | xorOp l r =>
          simp only [evalBitOpFn] at hop ⊢
          cases hl : fns[l]? with
          | none => rw [hl] at hop; cases hop
          | some a =>
            rw [hl] at hop
            cases hr : fns[r]? with
            | none => rw [hr] at hop; cases hop
            | some b =>
              rw [hr, Option.some.injEq] at hop; subst hop
              simp [List.getElem?_map, hl, hr]
        | notOp s =>
          simp only [evalBitOpFn] at hop ⊢
          cases hs' : fns[s]? with
          | none => rw [hs'] at hop; cases hop
          | some a =>
            rw [hs', Option.some.injEq] at hop; subst hop
            simp [List.getElem?_map, hs']
        | constOp c =>
          simp only [evalBitOpFn, Option.some.injEq] at hop ⊢
          subst hop; rfl
      simp only [evalBitOpsFn, hstep]
      have := ih (fns ++ [v]) outFns h
      simpa [List.map_append] using this

private theorem evalBitOpsFn_replace_head (ops : List BitOp) (fns : List (Nat → Bool))
    (v1 v2 : Nat → Bool) (n : Nat)
    (heq : ∀ m < 2 ^ n, v1 m = v2 m) :
    ∀ out1, evalBitOpsFn (fns ++ [v1]) ops = some out1 →
      ∃ out2, evalBitOpsFn (fns ++ [v2]) ops = some out2 ∧
        out1.length = out2.length ∧
        ∀ (i : Nat) (h1 : i < out1.length) (h2 : i < out2.length) (m : Nat),
          m < 2 ^ n → (out1[i]'h1) m = (out2[i]'h2) m := by
  have hgen : ∀ (l1 l2 : List (Nat → Bool)),
      l1.length = l2.length →
      (∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) (m : Nat),
        m < 2 ^ n → (l1[i]'h1) m = (l2[i]'h2) m) →
      ∀ out1, evalBitOpsFn l1 ops = some out1 →
        ∃ out2, evalBitOpsFn l2 ops = some out2 ∧
          out1.length = out2.length ∧
          ∀ (i : Nat) (h1 : i < out1.length) (h2 : i < out2.length) (m : Nat),
            m < 2 ^ n → (out1[i]'h1) m = (out2[i]'h2) m := by
    induction ops with
    | nil =>
      intro l1 l2 hlen hagree out1 h
      simp only [evalBitOpsFn, Option.some.injEq] at h
      subst h
      exact ⟨l2, rfl, hlen, hagree⟩
    | cons op rest ih =>
      intro l1 l2 hlen hagree out1 h
      simp only [evalBitOpsFn] at h
      cases hop : evalBitOpFn l1 op with
      | none => rw [hop] at h; cases h
      | some w1 =>
        rw [hop] at h
        have hstep : ∃ w2, evalBitOpFn l2 op = some w2 ∧ ∀ m < 2 ^ n, w1 m = w2 m := by
          have get_eq : ∀ (idx : Nat) (a : Nat → Bool), l1[idx]? = some a →
              ∃ (b : Nat → Bool), l2[idx]? = some b ∧ ∀ m < 2 ^ n, a m = b m := by
            intro idx a ha
            have hlt1 : idx < l1.length := by
              cases hb : decide (idx < l1.length)
              · rw [List.getElem?_eq_none (by simp at hb; omega)] at ha; cases ha
              · simp at hb; exact hb
            have hlt2 : idx < l2.length := by omega
            refine ⟨l2[idx]'hlt2, List.getElem?_eq_getElem hlt2, ?_⟩
            have ha' : a = l1[idx]'hlt1 := by
              rw [List.getElem?_eq_getElem hlt1] at ha; exact (Option.some.inj ha).symm
            subst ha'
            exact hagree idx hlt1 hlt2
          cases op with
          | andOp l r =>
            simp only [evalBitOpFn] at hop ⊢
            cases hl : l1[l]? with
            | none => rw [hl] at hop; cases hop
            | some a =>
              rw [hl] at hop
              cases hr : l1[r]? with
              | none => rw [hr] at hop; cases hop
              | some b =>
                rw [hr, Option.some.injEq] at hop; subst hop
                obtain ⟨a2, ha2, hae⟩ := get_eq l a hl
                obtain ⟨b2, hb2, hbe⟩ := get_eq r b hr
                exact ⟨fun m => a2 m && b2 m, by rw [ha2, hb2], fun m hm => by dsimp only; rw [hae m hm, hbe m hm]⟩
          | orOp l r =>
            simp only [evalBitOpFn] at hop ⊢
            cases hl : l1[l]? with
            | none => rw [hl] at hop; cases hop
            | some a =>
              rw [hl] at hop
              cases hr : l1[r]? with
              | none => rw [hr] at hop; cases hop
              | some b =>
                rw [hr, Option.some.injEq] at hop; subst hop
                obtain ⟨a2, ha2, hae⟩ := get_eq l a hl
                obtain ⟨b2, hb2, hbe⟩ := get_eq r b hr
                exact ⟨fun m => a2 m || b2 m, by rw [ha2, hb2], fun m hm => by dsimp only; rw [hae m hm, hbe m hm]⟩
          | xorOp l r =>
            simp only [evalBitOpFn] at hop ⊢
            cases hl : l1[l]? with
            | none => rw [hl] at hop; cases hop
            | some a =>
              rw [hl] at hop
              cases hr : l1[r]? with
              | none => rw [hr] at hop; cases hop
              | some b =>
                rw [hr, Option.some.injEq] at hop; subst hop
                obtain ⟨a2, ha2, hae⟩ := get_eq l a hl
                obtain ⟨b2, hb2, hbe⟩ := get_eq r b hr
                exact ⟨fun m => xor (a2 m) (b2 m), by rw [ha2, hb2], fun m hm => by dsimp only; rw [hae m hm, hbe m hm]⟩
          | notOp s =>
            simp only [evalBitOpFn] at hop ⊢
            cases hs' : l1[s]? with
            | none => rw [hs'] at hop; cases hop
            | some a =>
              rw [hs', Option.some.injEq] at hop; subst hop
              obtain ⟨a2, ha2, hae⟩ := get_eq s a hs'
              exact ⟨fun m => !a2 m, by rw [ha2], fun m hm => by dsimp only; rw [hae m hm]⟩
          | constOp c =>
            simp only [evalBitOpFn, Option.some.injEq] at hop ⊢; subst hop
            exact ⟨fun _ => c, rfl, fun _ _ => rfl⟩
        obtain ⟨w2, hw2, hweq⟩ := hstep
        simp only [evalBitOpsFn, hw2]
        apply ih (l1 ++ [w1]) (l2 ++ [w2]) (by simp [hlen]) _ out1 h
        intro i hi1 hi2 m hm
        by_cases hlt : i < l1.length
        · have hlt2 : i < l2.length := by omega
          simp only [List.getElem_append_left hlt, List.getElem_append_left hlt2]
          exact hagree i hlt hlt2 m hm
        · have hi_eq : i = l1.length := by simp at hi1; omega
          subst hi_eq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          have h2eq : l1.length - l2.length = 0 := by omega
          simp only [List.getElem_append_right (show l2.length ≤ l1.length by omega), h2eq, List.getElem_singleton]
          exact hweq m hm
  apply hgen (fns ++ [v1]) (fns ++ [v2]) (by simp)
  intro i hi1 hi2 m hm
  by_cases hlt : i < fns.length
  · simp [List.getElem_append_left hlt]
  · have hi_eq : i = fns.length := by simp at hi1; omega
    subst hi_eq
    simp [heq m hm]

private theorem mem_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih (by simpa using h))

/-- **Boyar-Peralta Degree Bound (General Affine-Input Induction)**:
    Starting from ANY register list of GF(2)-affine functions over `n` variables,
    evaluating `ops` with `k = bitCost .nonlinear ops` nonlinear (`and`/`or`) gates
    produces ONLY functions of GF(2) ANF degree at most `1 + k`. -/
private theorem evalBitOpsFn_deg_bound (n : Nat) :
    ∀ (ops : List BitOp) (fns outFns : List (Nat → Bool)),
      (∀ g ∈ fns, isAffine n g) →
      evalBitOpsFn fns ops = some outFns →
      ∀ h ∈ outFns, hasDegLe n (1 + bitCost .nonlinear ops) h := by
  intro ops
  induction ops with
  | nil =>
    intro fns outFns haff heval h hh
    simp only [evalBitOpsFn, Option.some.injEq] at heval
    subst heval
    simpa [bitCost] using isAffine_hasDegLe_one (haff h hh)
  | cons op rest ih =>
    intro fns outFns haff heval h hh
    simp only [evalBitOpsFn] at heval
    cases hop : evalBitOpFn fns op with
    | none => rw [hop] at heval; cases heval
    | some v =>
      rw [hop] at heval
      -- Handle the 3 affine ops uniformly first.
      have hnonlin_case :
          (∀ (u w : Nat → Bool) (isOr : Bool),
            isAffine n u → isAffine n w →
            (∀ m, v m = if isOr then (u m || w m) else (u m && w m)) →
            hasDegLe n (1 + (bitCost .nonlinear rest + 1)) h) := by
        intro u w isOr hu hw hveq
        rcases hu with ⟨c0, uCoeffs, hueq⟩
        rcases find_true_coeff uCoeffs n with ⟨j, hj, huj⟩ | hall0
        · -- Non-constant affine `u`: restrict `u = false` and `u = true`.
          let σ0 := substMap j c0 uCoeffs n false
          let σ1 := substMap j c0 uCoeffs n true
          have haff0 : ∀ g ∈ fns.map (fun g m => g (σ0 m)), isAffine n g := by
            intro g hg; rw [List.mem_map] at hg
            rcases hg with ⟨g0, hg0, rfl⟩
            exact isAffine_comp_substMap j c0 uCoeffs n false hj (haff g0 hg0)
          have haff1 : ∀ g ∈ fns.map (fun g m => g (σ1 m)), isAffine n g := by
            intro g hg; rw [List.mem_map] at hg
            rcases hg with ⟨g0, hg0, rfl⟩
            exact isAffine_comp_substMap j c0 uCoeffs n true hj (haff g0 hg0)
          have heval0 := evalBitOpsFn_comp σ0 rest (fns ++ [v]) outFns heval
          have heval1 := evalBitOpsFn_comp σ1 rest (fns ++ [v]) outFns heval
          rw [List.map_append, List.map_singleton] at heval0 heval1
          let v0rep : Nat → Bool := if isOr then (fun m => w (σ0 m)) else (fun _ => false)
          let v1rep : Nat → Bool := if isOr then (fun _ => true) else (fun m => w (σ1 m))
          have hv0_eq : ∀ m < 2 ^ n, v (σ0 m) = v0rep m := by
            intro m hm
            rw [hveq, hueq (σ0 m) (substMap_lt_pow c0 uCoeffs false hj hm),
                substMap_eval_u j c0 uCoeffs n false hj huj m]
            cases isOr <;> simp [v0rep]
          have hv1_eq : ∀ m < 2 ^ n, v (σ1 m) = v1rep m := by
            intro m hm
            rw [hveq, hueq (σ1 m) (substMap_lt_pow c0 uCoeffs true hj hm),
                substMap_eval_u j c0 uCoeffs n true hj huj m]
            cases isOr <;> simp [v1rep]
          have hv0_aff : isAffine n v0rep := by
            cases isOr
            · exact isAffine_const n false
            · exact isAffine_comp_substMap j c0 uCoeffs n false hj hw
          have hv1_aff : isAffine n v1rep := by
            cases isOr
            · exact isAffine_comp_substMap j c0 uCoeffs n true hj hw
            · exact isAffine_const n true
          obtain ⟨out0, hout0, hlen0, hag0⟩ :=
            evalBitOpsFn_replace_head rest (fns.map (fun g m => g (σ0 m))) _ v0rep n hv0_eq _ heval0
          obtain ⟨out1, hout1, hlen1, hag1⟩ :=
            evalBitOpsFn_replace_head rest (fns.map (fun g m => g (σ1 m))) _ v1rep n hv1_eq _ heval1
          -- Extract index of `h` in `outFns`.
          have hgetIdx : ∃ (idx : Nat) (hidx : idx < outFns.length), outFns[idx]'hidx = h := by
            have : ∀ (l : List (Nat → Bool)) (x : Nat → Bool), x ∈ l →
                ∃ (idx : Nat) (hidx : idx < l.length), l[idx]'hidx = x := by
              intro l x hm
              induction l with
              | nil => cases hm
              | cons hd tl ihl =>
                simp only [List.mem_cons] at hm
                rcases hm with rfl | htl
                · exact ⟨0, by simp, rfl⟩
                · obtain ⟨i, hi, heq⟩ := ihl htl
                  exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
            exact this outFns h hh
          obtain ⟨idx, hidx, hidx_eq⟩ := hgetIdx
          have hidx_m0 : idx < (outFns.map (fun g m => g (σ0 m))).length := by simp [hidx]
          have hidx0 : idx < out0.length := hlen0 ▸ hidx_m0
          have hidx_m1 : idx < (outFns.map (fun g m => g (σ1 m))).length := by simp [hidx]
          have hidx1 : idx < out1.length := hlen1 ▸ hidx_m1
          have hdeg0 : hasDegLe n (1 + bitCost .nonlinear rest) (out0[idx]'hidx0) :=
            ih _ out0 (fun g hg => by
              rw [List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact haff0 g h1
              · exact hv0_aff) hout0 _ (List.getElem_mem hidx0)
          have hdeg1 : hasDegLe n (1 + bitCost .nonlinear rest) (out1[idx]'hidx1) :=
            ih _ out1 (fun g hg => by
              rw [List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact haff1 g h1
              · exact hv1_aff) hout1 _ (List.getElem_mem hidx1)
          have hdeg0' : hasDegLe n (1 + bitCost .nonlinear rest) (fun m => h (σ0 m)) := by
            apply hasDegLe_congr n _ (out0[idx]'hidx0) _ _ hdeg0
            intro m hm
            have := (hag0 idx hidx_m0 hidx0 m hm).symm
            simpa [hidx_eq] using this
          have hdeg1' : hasDegLe n (1 + bitCost .nonlinear rest) (fun m => h (σ1 m)) := by
            apply hasDegLe_congr n _ (out1[idx]'hidx1) _ _ hdeg1
            intro m hm
            have := (hag1 idx hidx_m1 hidx1 m hm).symm
            simpa [hidx_eq] using this
          have hrecon : ∀ m < 2 ^ n,
              h m = xor (h (σ0 m)) (u m && xor (h (σ0 m)) (h (σ1 m))) := by
            intro m hm
            cases hum : u m
            · have hσ : σ0 m = m :=
                substMap_self_of_u_eq j c0 uCoeffs n false hj huj m (by rw [← hueq m hm, hum])
              simp [hσ, bool_xor_false]
            · have hσ : σ1 m = m :=
                substMap_self_of_u_eq j c0 uCoeffs n true hj huj m (by rw [← hueq m hm, hum])
              simp only [hσ, Bool.true_and]
              cases h (σ0 m) <;> cases h m <;> rfl
          have hdu : hasDegLe n 1 u := isAffine_hasDegLe_one ⟨c0, uCoeffs, hueq⟩
          have hxor01 : hasDegLe n (1 + bitCost .nonlinear rest) (fun m => xor (h (σ0 m)) (h (σ1 m))) :=
            hasDegLe_xor n _ _ _ hdeg0' hdeg1'
          have hprod : hasDegLe n (1 + (1 + bitCost .nonlinear rest))
              (fun m => u m && xor (h (σ0 m)) (h (σ1 m))) :=
            hasDegLe_and n 1 (1 + bitCost .nonlinear rest) u _ hdu hxor01
          have hdeg0_up : hasDegLe n (1 + (1 + bitCost .nonlinear rest)) (fun m => h (σ0 m)) :=
            hasDegLe_mono n _ _ _ (Nat.le_add_left _ 1) hdeg0'
          have hcomb := hasDegLe_xor n _ _ _ hdeg0_up hprod
          have hfin := hasDegLe_congr n _ _ h (fun m hm => (hrecon m hm).symm) hcomb
          exact hasDegLe_mono n _ _ h (Nat.le_of_eq (by rw [Nat.add_comm (bitCost .nonlinear rest) 1])) hfin
        · -- Constant affine `u`: `v` is already affine, recurse on `rest`.
          have hv_aff : isAffine n v := by
            have hu_const : ∀ m < 2 ^ n, u m = c0 := by
              intro m hm
              rw [hueq m hm, xorLinear_congr uCoeffs (fun _ => false) m n (fun i hi => hall0 i hi),
                  xorLinear_false, bool_xor_false]
            rcases hw with ⟨cw, wCoeffs, hweq⟩
            cases isOr
            · cases c0
              · exact ⟨false, fun _ => false, fun m hm => by
                  rw [hveq, hu_const m hm]; simp [xorLinear_false]⟩
              · exact ⟨cw, wCoeffs, fun m hm => by
                  rw [hveq, hu_const m hm]; simp [hweq m hm]⟩
            · cases c0
              · exact ⟨cw, wCoeffs, fun m hm => by
                  rw [hveq, hu_const m hm]; simp [hweq m hm]⟩
              · exact ⟨true, fun _ => false, fun m hm => by
                  rw [hveq, hu_const m hm]; simp [xorLinear_false]⟩
          have hih := ih (fns ++ [v]) outFns (fun g hg => by
            rw [List.mem_append, List.mem_singleton] at hg
            rcases hg with h1 | rfl
            · exact haff g h1
            · exact hv_aff) heval h hh
          exact hasDegLe_mono n _ _ h (by omega) hih
      cases op with
      | andOp l r =>
        simp only [evalBitOpFn] at hop
        cases hl : fns[l]? with
        | none => rw [hl] at hop; cases hop
        | some u =>
          rw [hl] at hop
          cases hr : fns[r]? with
          | none => rw [hr] at hop; cases hop
          | some w =>
            rw [hr, Option.some.injEq] at hop; subst hop
            have hbc : bitCost .nonlinear (BitOp.andOp l r :: rest) = bitCost .nonlinear rest + 1 := by
              simp [bitCost, List.countP_cons]
            rw [hbc]
            exact hnonlin_case u w false (haff u (mem_of_getElem?_some hl))
              (haff w (mem_of_getElem?_some hr)) (fun _ => rfl)
      | orOp l r =>
        simp only [evalBitOpFn] at hop
        cases hl : fns[l]? with
        | none => rw [hl] at hop; cases hop
        | some u =>
          rw [hl] at hop
          cases hr : fns[r]? with
          | none => rw [hr] at hop; cases hop
          | some w =>
            rw [hr, Option.some.injEq] at hop; subst hop
            have hbc : bitCost .nonlinear (BitOp.orOp l r :: rest) = bitCost .nonlinear rest + 1 := by
              simp [bitCost, List.countP_cons]
            rw [hbc]
            exact hnonlin_case u w true (haff u (mem_of_getElem?_some hl))
              (haff w (mem_of_getElem?_some hr)) (fun _ => rfl)
      | xorOp l r =>
        simp only [evalBitOpFn] at hop
        cases hl : fns[l]? with
        | none => rw [hl] at hop; cases hop
        | some u =>
          rw [hl] at hop
          cases hr : fns[r]? with
          | none => rw [hr] at hop; cases hop
          | some w =>
            rw [hr, Option.some.injEq] at hop; subst hop
            have hbc : bitCost .nonlinear (BitOp.xorOp l r :: rest) = bitCost .nonlinear rest := by
              simp [bitCost, List.countP_cons]
            rw [hbc]
            exact ih (fns ++ [fun m => xor (u m) (w m)]) outFns (fun g hg => by
              rw [List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact haff g h1
              · exact isAffine_xor (haff u (mem_of_getElem?_some hl))
                  (haff w (mem_of_getElem?_some hr))) heval h hh
      | notOp s =>
        simp only [evalBitOpFn] at hop
        cases hs' : fns[s]? with
        | none => rw [hs'] at hop; cases hop
        | some u =>
          rw [hs', Option.some.injEq] at hop; subst hop
          have hbc : bitCost .nonlinear (BitOp.notOp s :: rest) = bitCost .nonlinear rest := by
            simp [bitCost, List.countP_cons]
          rw [hbc]
          exact ih (fns ++ [fun m => !u m]) outFns (fun g hg => by
            rw [List.mem_append, List.mem_singleton] at hg
            rcases hg with h1 | rfl
            · exact haff g h1
            · exact isAffine_not (haff u (mem_of_getElem?_some hs'))) heval h hh
      | constOp c =>
        simp only [evalBitOpFn, Option.some.injEq] at hop; subst hop
        have hbc : bitCost .nonlinear (BitOp.constOp c :: rest) = bitCost .nonlinear rest := by
          simp [bitCost, List.countP_cons]
        rw [hbc]
        exact ih (fns ++ [fun _ => c]) outFns (fun g hg => by
          rw [List.mem_append, List.mem_singleton] at hg
          rcases hg with h1 | rfl
          · exact haff g h1
          · exact isAffine_const n c) heval h hh

-- ============================================================================
-- Connecting `evalBitOpsFn` to `evalBitOps` and `checkBitDAG`
-- ============================================================================

private def maskToBools (m : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => (Nat.testBit m 0) :: maskToBools (m / 2) k

private theorem maskToBools_length (m n : Nat) : (maskToBools m n).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih => simp [maskToBools, ih]

private theorem boolsToMask_maskToBools (m n : Nat) (hm : m < 2 ^ n) :
    boolsToMask (maskToBools m n) = m := by
  induction n generalizing m with
  | zero => simp [maskToBools, boolsToMask]; omega
  | succ k ih =>
    simp only [maskToBools, boolsToMask]
    have hdiv : m / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
    rw [ih (m / 2) hdiv]
    rw [Nat.testBit_zero]
    by_cases hodd : m % 2 = 1 <;> simp [hodd] <;> omega

private theorem maskToBools_getElem (m n j : Nat) (hj : j < n) :
    (maskToBools m n)[j]'(by rw [maskToBools_length]; exact hj) = Nat.testBit m j := by
  induction n generalizing m j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [maskToBools, List.getElem_cons_succ]
      rw [ih (m / 2) j' (by omega), ← Nat.testBit_succ]

private theorem evalBitOpsFn_agree_evalBitOps (ops : List BitOp)
    (fns : List (Nat → Bool)) (m : Nat) :
    ∀ outFns, evalBitOpsFn fns ops = some outFns →
      evalBitOps (fns.map (fun g => g m)) ops = some (outFns.map (fun g => g m)) := by
  induction ops generalizing fns with
  | nil =>
    intro outFns h
    simp only [evalBitOpsFn, Option.some.injEq] at h
    subst h; rfl
  | cons op rest ih =>
    intro outFns h
    simp only [evalBitOpsFn] at h
    cases hop : evalBitOpFn fns op with
    | none => rw [hop] at h; cases h
    | some v =>
      rw [hop] at h
      have hstep : evalBitOp (fns.map (fun g => g m)) op = some (v m) := by
        cases op with
        | andOp l r =>
          simp only [evalBitOpFn] at hop
          cases hl : fns[l]? with
          | none => rw [hl] at hop; cases hop
          | some a =>
            rw [hl] at hop
            cases hr : fns[r]? with
            | none => rw [hr] at hop; cases hop
            | some b =>
              rw [hr, Option.some.injEq] at hop; subst hop
              simp [evalBitOp, List.getElem?_map, hl, hr]
        | orOp l r =>
          simp only [evalBitOpFn] at hop
          cases hl : fns[l]? with
          | none => rw [hl] at hop; cases hop
          | some a =>
            rw [hl] at hop
            cases hr : fns[r]? with
            | none => rw [hr] at hop; cases hop
            | some b =>
              rw [hr, Option.some.injEq] at hop; subst hop
              simp [evalBitOp, List.getElem?_map, hl, hr]
        | xorOp l r =>
          simp only [evalBitOpFn] at hop
          cases hl : fns[l]? with
          | none => rw [hl] at hop; cases hop
          | some a =>
            rw [hl] at hop
            cases hr : fns[r]? with
            | none => rw [hr] at hop; cases hop
            | some b =>
              rw [hr, Option.some.injEq] at hop; subst hop
              simp [evalBitOp, List.getElem?_map, hl, hr]
        | notOp s =>
          simp only [evalBitOpFn] at hop
          cases hs' : fns[s]? with
          | none => rw [hs'] at hop; cases hop
          | some a =>
            rw [hs', Option.some.injEq] at hop; subst hop
            simp [evalBitOp, List.getElem?_map, hs']
        | constOp c =>
          simp only [evalBitOpFn, Option.some.injEq] at hop; subst hop; rfl
      simp only [evalBitOps, hstep]
      have := ih (fns ++ [v]) outFns h
      simpa [List.map_append] using this

private theorem evalBitOpsFn_total_of_tt (ttLen : Nat) (ops : List BitOp)
    (tts : List (List Bool)) (fns : List (Nat → Bool)) (hlen : tts.length = fns.length) :
    ∀ stts, ttEvalBitOps ttLen tts ops = some stts →
      ∃ outFns, evalBitOpsFn fns ops = some outFns ∧ stts.length = outFns.length := by
  induction ops generalizing tts fns with
  | nil =>
    intro stts h
    simp only [ttEvalBitOps, Option.some.injEq] at h; subst h
    exact ⟨fns, rfl, hlen⟩
  | cons op rest ih =>
    intro stts h
    simp only [ttEvalBitOps] at h
    cases hop : ttEvalBitOp ttLen tts op with
    | none => rw [hop] at h; cases h
    | some tnew =>
      rw [hop] at h
      have hlt_some : ∀ {α β : Type} (l1 : List α) (l2 : List β) (i : Nat),
          l1.length = l2.length → (∃ a, l1[i]? = some a) → ∃ b, l2[i]? = some b := by
        intro α β l1 l2 i hl ⟨a, ha⟩
        have hlt : i < l1.length := by
          cases hb : decide (i < l1.length)
          · rw [List.getElem?_eq_none (by simp at hb; omega)] at ha; cases ha
          · simp at hb; exact hb
        have hlt2 : i < l2.length := by omega
        exact ⟨l2[i]'hlt2, List.getElem?_eq_getElem hlt2⟩
      have hstep : ∃ v, evalBitOpFn fns op = some v := by
        cases op with
        | andOp l r =>
          simp only [ttEvalBitOp] at hop
          cases hl : tts[l]? with
          | none => rw [hl] at hop; cases hop
          | some ta =>
            rw [hl] at hop
            cases hr : tts[r]? with
            | none => rw [hr] at hop; cases hop
            | some tb =>
              obtain ⟨a, ha⟩ := hlt_some tts fns l hlen ⟨ta, hl⟩
              obtain ⟨b, hb⟩ := hlt_some tts fns r hlen ⟨tb, hr⟩
              exact ⟨fun m => a m && b m, by simp [evalBitOpFn, ha, hb]⟩
        | orOp l r =>
          simp only [ttEvalBitOp] at hop
          cases hl : tts[l]? with
          | none => rw [hl] at hop; cases hop
          | some ta =>
            rw [hl] at hop
            cases hr : tts[r]? with
            | none => rw [hr] at hop; cases hop
            | some tb =>
              obtain ⟨a, ha⟩ := hlt_some tts fns l hlen ⟨ta, hl⟩
              obtain ⟨b, hb⟩ := hlt_some tts fns r hlen ⟨tb, hr⟩
              exact ⟨fun m => a m || b m, by simp [evalBitOpFn, ha, hb]⟩
        | xorOp l r =>
          simp only [ttEvalBitOp] at hop
          cases hl : tts[l]? with
          | none => rw [hl] at hop; cases hop
          | some ta =>
            rw [hl] at hop
            cases hr : tts[r]? with
            | none => rw [hr] at hop; cases hop
            | some tb =>
              obtain ⟨a, ha⟩ := hlt_some tts fns l hlen ⟨ta, hl⟩
              obtain ⟨b, hb⟩ := hlt_some tts fns r hlen ⟨tb, hr⟩
              exact ⟨fun m => xor (a m) (b m), by simp [evalBitOpFn, ha, hb]⟩
        | notOp s =>
          simp only [ttEvalBitOp] at hop
          cases hs' : tts[s]? with
          | none => rw [hs'] at hop; cases hop
          | some ta =>
            obtain ⟨a, ha⟩ := hlt_some tts fns s hlen ⟨ta, hs'⟩
            exact ⟨fun m => !a m, by simp [evalBitOpFn, ha]⟩
        | constOp c =>
          exact ⟨fun _ => c, rfl⟩
      obtain ⟨v, hv⟩ := hstep
      simp only [evalBitOpsFn, hv]
      exact ih (tts ++ [tnew]) (fns ++ [v]) (by simp [hlen]) stts h

private theorem anfDegree_le_of_hasDegLe (n d : Nat) (tt : List Bool)
    (h : hasDegLe n d (fun m => tt.getD m false)) :
    anfDegree n tt ≤ d := by
  unfold anfDegree
  have hfold : ∀ (ss : List Nat) (acc : Nat),
      acc ≤ d →
      (∀ S ∈ ss, S < 2 ^ n) →
      ss.foldl (fun a S =>
        if submaskXor (fun m => tt.getD m false) S n then Nat.max a (popcountAux S n) else a) acc ≤ d := by
    intro ss
    induction ss with
    | nil => intro acc hacc _; exact hacc
    | cons S rest ih =>
      intro acc hacc hmem
      simp only [List.foldl_cons]
      have hS : S < 2 ^ n := hmem S (List.mem_cons_self _ _)
      have hrest : ∀ T ∈ rest, T < 2 ^ n := fun T hT => hmem T (List.mem_cons_of_mem _ hT)
      cases hval : submaskXor (fun m => tt.getD m false) S n
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih acc hacc hrest
      · simp only [↓reduceIte]
        have hpop : popcountAux S n ≤ d := by
          by_cases hgt : d < popcountAux S n
          · have hf := h S hS hgt
            rw [hf] at hval; cases hval
          · omega
        exact ih (Nat.max acc (popcountAux S n)) (Nat.max_le.mpr ⟨hacc, hpop⟩) hrest
  exact hfold (List.range (2 ^ n)) 0 (Nat.zero_le d) (fun S hS => List.mem_range.mp hS)

private theorem foldr_out_get (out : List Nat) (regs : List Bool) (res : List Bool)
    (h : out.foldr (fun idx acc =>
      match regs[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some []) = some res) :
    out.length = res.length ∧
    ∀ k (hk1 : k < out.length) (hk2 : k < res.length),
      regs[out[k]'hk1]? = some (res[k]'hk2) := by
  induction out generalizing res with
  | nil =>
    simp only [List.foldr_nil, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hk => by simp at hk⟩
  | cons idx rest ih =>
    simp only [List.foldr_cons] at h
    cases hget : regs[idx]? with
    | none => rw [hget] at h; cases h
    | some v =>
      rw [hget] at h
      cases hacc : rest.foldr (fun idx acc =>
        match regs[idx]?, acc with
        | some v, some vs => some (v :: vs)
        | _, _ => none) (some []) with
      | none => rw [hacc] at h; cases h
      | some vs =>
        rw [hacc, Option.some.injEq] at h; subst h
        obtain ⟨hl, hkg⟩ := ih vs hacc
        refine ⟨by simp [hl], ?_⟩
        intro k hk1 hk2
        cases k with
        | zero => simpa using hget
        | succ k' => exact hkg k' (by simp at hk1; omega) (by simp at hk2; omega)

-- ============================================================================
-- Master Boyar-Peralta GF(2) Algebraic Degree Lower Bound Theorems
-- ============================================================================

/-- **Boyar-Peralta GF(2) Algebraic Degree Lower Bound (`bitwiseCircuit_nonlinear_ge_anfDegree_sub_one`)**:
    For EVERY straight-line Boolean circuit accepted by `checkBitDAG` in
    `BitCostMode.nonlinear` mode, and EVERY output truth table `tt ∈ target`:
    `anfDegree numInputs tt - 1 ≤ expectedCost`
    (certifying `C05-1..3` and `Q05-1..3` — 6 cases). -/
theorem bitwiseCircuit_nonlinear_ge_anfDegree_sub_one
    (numInputs maxOps : Nat)
    (target : List (List Bool))
    (p : BitDAG)
    (expectedCost : Nat)
    (h : checkBitDAG numInputs maxOps .nonlinear target p expectedCost = true) :
    ∀ tt ∈ target, anfDegree numInputs tt - 1 ≤ expectedCost := by
  obtain ⟨_, _, _, hcost, _, heval_all⟩ :=
    checkBitDAG_sound numInputs maxOps .nonlinear target p expectedCost h
  have htt_ok : ∃ stts, ttEvalBitOps (2 ^ numInputs) (initBitTT numInputs) p.ops = some stts := by
    simp only [checkBitDAG, Bool.and_eq_true] at h
    cases htt : ttEvalBitOps (2 ^ numInputs) (initBitTT numInputs) p.ops with
    | none => rw [htt] at h; cases h.2
    | some stts => exact ⟨stts, rfl⟩
  obtain ⟨stts, hstts⟩ := htt_ok
  let initFns : List (Nat → Bool) := (List.range numInputs).map (fun j m => Nat.testBit m j)
  have hinit_len : (initBitTT numInputs).length = initFns.length := by
    simp [initBitTT, initFns]
  obtain ⟨outFns, houtFns, _⟩ :=
    evalBitOpsFn_total_of_tt (2 ^ numInputs) p.ops (initBitTT numInputs) initFns hinit_len stts hstts
  have hinit_aff : ∀ g ∈ initFns, isAffine numInputs g := by
    intro g hg
    simp only [initFns, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨j, hj, rfl⟩
    exact isAffine_input numInputs j hj
  have hdeg_out : ∀ fn ∈ outFns, hasDegLe numInputs (1 + expectedCost) fn := by
    rw [← hcost]
    exact evalBitOpsFn_deg_bound numInputs p.ops initFns outFns hinit_aff houtFns
  intro tt htt_mem
  have hidx_ex : ∃ (k : Nat) (hk : k < target.length), target[k]'hk = tt := by
    have : ∀ (l : List (List Bool)) (x : List Bool), x ∈ l →
        ∃ (k : Nat) (hk : k < l.length), l[k]'hk = x := by
      intro l x hm
      induction l with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [List.mem_cons] at hm
        rcases hm with rfl | htl
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨i, hi, heq⟩ := ih htl
          exact ⟨i + 1, by simp; omega, heq⟩
    exact this target tt htt_mem
  obtain ⟨k, hk_tgt, hk_eq⟩ := hidx_ex
  -- Match output index `p.out[k]` to a function `fn ∈ outFns`.
  have h0_eval := heval_all (maskToBools 0 numInputs) (maskToBools_length 0 numInputs)
  have h0_fn := evalBitOpsFn_agree_evalBitOps p.ops initFns 0 outFns houtFns
  have h0_init : initFns.map (fun g => g 0) = maskToBools 0 numInputs := by
    apply List.ext_getElem
    · simp [initFns, maskToBools_length]
    · intro i hi1 hi2
      have hin : i < numInputs := by simp [initFns] at hi1; exact hi1
      simp only [initFns, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range]
      exact (maskToBools_getElem 0 numInputs i hin).symm
  rw [h0_init] at h0_fn
  unfold evalBitDAG at h0_eval
  rw [h0_fn] at h0_eval
  obtain ⟨hout_len, hget_out⟩ := foldr_out_get p.out (outFns.map (fun g => g 0))
    (evalBitTarget target (maskToBools 0 numInputs)) h0_eval
  have hk_out : k < p.out.length := by
    have : (evalBitTarget target (maskToBools 0 numInputs)).length = target.length := by
      simp [evalBitTarget]
    omega
  have hk_res : k < (evalBitTarget target (maskToBools 0 numInputs)).length := by
    simp [evalBitTarget, hk_tgt]
  have hreg_some := hget_out k hk_out hk_res
  rw [List.getElem?_map] at hreg_some
  cases hfn_get : outFns[p.out[k]'hk_out]? with
  | none => rw [hfn_get] at hreg_some; cases hreg_some
  | some fn =>
    have hfn_agree : ∀ m < 2 ^ numInputs, fn m = tt.getD m false := by
      intro m hm
      have hm_eval := heval_all (maskToBools m numInputs) (maskToBools_length m numInputs)
      have hm_fn := evalBitOpsFn_agree_evalBitOps p.ops initFns m outFns houtFns
      have hm_init : initFns.map (fun g => g m) = maskToBools m numInputs := by
        apply List.ext_getElem
        · simp [initFns, maskToBools_length]
        · intro i hi1 hi2
          have hin : i < numInputs := by simp [initFns] at hi1; exact hi1
          simp only [initFns, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range]
          exact (maskToBools_getElem m numInputs i hin).symm
      rw [hm_init] at hm_fn
      unfold evalBitDAG at hm_eval
      rw [hm_fn] at hm_eval
      obtain ⟨_, hget_m⟩ := foldr_out_get p.out (outFns.map (fun g => g m))
        (evalBitTarget target (maskToBools m numInputs)) hm_eval
      have hm_res : k < (evalBitTarget target (maskToBools m numInputs)).length := by
        simp [evalBitTarget, hk_tgt]
      have hgm := hget_m k hk_out hm_res
      rw [List.getElem?_map, hfn_get, Option.map_some', Option.some.injEq] at hgm
      have hrhs : (evalBitTarget target (maskToBools m numInputs))[k]'hm_res = tt.getD m false := by
        simp only [evalBitTarget, List.getElem_map, hk_eq, boolsToMask_maskToBools m numInputs hm]
      rw [hrhs] at hgm
      exact hgm
    have hfn_deg := hdeg_out fn (mem_of_getElem?_some hfn_get)
    have htt_deg := hasDegLe_congr numInputs (1 + expectedCost) fn (fun m => tt.getD m false) hfn_agree hfn_deg
    have hanf_le := anfDegree_le_of_hasDegLe numInputs (1 + expectedCost) tt htt_deg
    omega

/-- Corollary using the maximum ANF degree across all output truth tables. -/
theorem bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one
    (numInputs maxOps : Nat)
    (target : List (List Bool))
    (p : BitDAG)
    (expectedCost : Nat)
    (h : checkBitDAG numInputs maxOps .nonlinear target p expectedCost = true) :
    maxAnfDegree numInputs target - 1 ≤ expectedCost := by
  have hall := bitwiseCircuit_nonlinear_ge_anfDegree_sub_one numInputs maxOps target p expectedCost h
  have hfold : ∀ (ts : List (List Bool)) (acc : Nat),
      acc ≤ 1 + expectedCost →
      (∀ tt ∈ ts, anfDegree numInputs tt ≤ 1 + expectedCost) →
      ts.foldl (fun a tt => Nat.max a (anfDegree numInputs tt)) acc ≤ 1 + expectedCost := by
    intro ts
    induction ts with
    | nil => intro acc hacc _; exact hacc
    | cons tt rest ih =>
      intro acc hacc hm
      simp only [List.foldl_cons]
      have h1 := hm tt (List.mem_cons_self _ _)
      exact ih (Nat.max acc (anfDegree numInputs tt)) (Nat.max_le.mpr ⟨hacc, h1⟩)
        (fun t ht => hm t (List.mem_cons_of_mem _ ht))
  have hmax_le : maxAnfDegree numInputs target ≤ 1 + expectedCost := by
    unfold maxAnfDegree
    exact hfold target 0 (Nat.zero_le _) (fun tt ht => by have := hall tt ht; omega)
  omega

end RaceToZero.Families.BitwiseDegreeLowerBound
