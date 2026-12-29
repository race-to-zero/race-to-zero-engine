-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.ArithmeticCircuit

/-!
# Exact Arithmetic & Linear Circuit Lower Bounds (`ArithmeticLowerBound`)

Reusable formal lower-bound checkers for straight-line integer arithmetic DAGs
(`ArithDAG`) and linear add/sub DAGs (`LinearDAG`) in pure core Lean 4.14.0
(NO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

Formal obligations proved here:
1. **`int_matrix_rank_le`**: Exact fraction-free integer Gaussian elimination
   rank lemma — if `A` (`r × k`) and `B` (`k × r`) over `Int` satisfy
   `A * B = D · I_r` with `D ≠ 0`, then `r ≤ k`.
2. **`checkArithRankLowerBound_sound`**: Covers ALL `ArithOp` primitives
   (`.add`, `.sub`, `.neg`, `.scale c`, `.mul`), arbitrary DAG topology,
   register reuse, algebraic cancellation, and arbitrary higher-degree
   intermediates. If an integer left-inverse certificate `L * T = D · I_r`
   (`D ≠ 0`) exists on `r` nonlinear monomials (`length ≥ 2`) of `r` target
   outputs, then EVERY `ArithDAG` computing `targetPolys` MUST execute at least
   `r` `.mul` instructions (`r ≤ arithMulCount p.ops`).
3. **`checkLinearDistinctLowerBound_sound`**: For `LinearDAG` (`.add`/`.sub`
   starting from `initBasis numInputs`), if `W` contains `r` pairwise distinct
   target rows each having `rowL1 ≠ 1`, then EVERY `LinearDAG` computing `W`
   MUST execute at least `r` operations (`r ≤ p.ops.length`).
-/

namespace RaceToZero.Families.ArithmeticLowerBound

open RaceToZero.Families.ArithmeticCircuit

-- ============================================================================
-- Part A: Finite Integer Sums & Fraction-Free Integer Rank Lemma
-- ============================================================================

/-- Finite integer sum `∑_{t=0}^{k-1} f t`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k f + f k

private theorem finSum_congr (k : Nat) (f g : Nat → Int)
    (h : ∀ t, t < k → f t = g t) : finSum k f = finSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun t ht => h t (by omega)), h m (by omega)]

private theorem finSum_zero (k : Nat) (f : Nat → Int)
    (h : ∀ t, t < k → f t = 0) : finSum k f = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun t ht => h t (by omega)), h m (by omega)]
    omega

private theorem finSum_add (k : Nat) (f g : Nat → Int) :
    finSum k (fun t => f t + g t) = finSum k f + finSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_sub (k : Nat) (f g : Nat → Int) :
    finSum k (fun t => f t - g t) = finSum k f - finSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_neg (k : Nat) (f : Nat → Int) :
    finSum k (fun t => -(f t)) = -(finSum k f) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    finSum k (fun t => c * f t) = c * finSum k f := by
  induction k with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Int.mul_add]

private theorem finSum_mul_right (k : Nat) (c : Int) (f : Nat → Int) :
    finSum k (fun t => f t * c) = finSum k f * c := by
  induction k with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Int.add_mul]

private theorem finSum_swap_order (r k : Nat) (f : Nat → Nat → Int) :
    finSum r (fun u => finSum k (fun t => f u t)) =
    finSum k (fun t => finSum r (fun u => f u t)) := by
  induction r with
  | zero =>
    simp only [finSum]
    exact (finSum_zero k _ (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

private theorem finSum_exists_ne_zero (k : Nat) (f : Nat → Int)
    (h : finSum k f ≠ 0) : ∃ t, t < k ∧ f t ≠ 0 := by
  induction k with
  | zero => simp [finSum] at h
  | succ m ih =>
    simp only [finSum] at h
    by_cases hm : f m = 0
    · rw [hm, Int.add_zero] at h
      obtain ⟨t, ht, hft⟩ := ih h
      exact ⟨t, by omega, hft⟩
    · exact ⟨m, by omega, hm⟩

/-- Skip index `p` inside `{0, ..., k}`: maps `{0, ..., k-1}` bijectively to `{0, ..., k} \ {p}`. -/
def skipIdx (p t : Nat) : Nat :=
  if t < p then t else t + 1

private theorem finSum_skipIdx (k p : Nat) (hp : p < k + 1) (f : Nat → Int) :
    finSum (k + 1) f = f p + finSum k (fun t => f (skipIdx p t)) := by
  induction k generalizing p with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp [finSum]
  | succ m ih =>
    by_cases hlast : p = m + 1
    · subst hlast
      have hcongr : finSum (m + 1) (fun t => f (skipIdx (m + 1) t)) = finSum (m + 1) f := by
        apply finSum_congr
        intro t ht
        unfold skipIdx
        simp [ht]
      change finSum (m + 1) f + f (m + 1) = f (m + 1) + finSum (m + 1) (fun t => f (skipIdx (m + 1) t))
      rw [hcongr]
      omega
    · have hp' : p < m + 1 := by omega
      have hstep := ih p hp'
      have hskip_last : skipIdx p m = m + 1 := by
        unfold skipIdx
        have hnot : ¬ (m < p) := by omega
        simp [hnot]
      have hsplit : finSum (m + 1) (fun t => f (skipIdx p t)) =
          finSum m (fun t => f (skipIdx p t)) + f (m + 1) := by
        simp only [finSum, hskip_last]
      calc
        finSum (m + 2) f = finSum (m + 1) f + f (m + 1) := rfl
        _ = (f p + finSum m (fun t => f (skipIdx p t))) + f (m + 1) := by rw [hstep]
        _ = f p + (finSum m (fun t => f (skipIdx p t)) + f (m + 1)) := by omega
        _ = f p + finSum (m + 1) (fun t => f (skipIdx p t)) := by rw [← hsplit]

private theorem int_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have habs := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_zero] at habs
  have ha' : a.natAbs ≠ 0 := fun hz => ha (Int.natAbs_eq_zero.mp hz)
  have hb' : b.natAbs ≠ 0 := fun hz => hb (Int.natAbs_eq_zero.mp hz)
  rcases Nat.mul_eq_zero.mp habs with h1 | h2
  · exact ha' h1
  · exact hb' h2

/-- **Fraction-Free Integer Matrix Rank Lemma (`int_matrix_rank_le`)**:
    If `A` (`r × k`) and `B` (`k × r`) over `Int` satisfy `A * B = D · I_r`
    with `D ≠ 0`, then `r ≤ k`! Proved by exact integer cross-multiplied
    Gaussian elimination (ZERO fractions, ZERO Mathlib). -/
theorem int_matrix_rank_le (r : Nat) :
    ∀ (k : Nat) (A B : Nat → Nat → Int) (D : Int),
      D ≠ 0 →
      (∀ i j, i < r → j < r → finSum k (fun t => A i t * B t j) = if i = j then D else 0) →
      r ≤ k := by
  induction r with
  | zero => intro k _ _ _ _ _; exact Nat.zero_le k
  | succ m ih =>
    intro k A B D hD hAB
    cases k with
    | zero =>
      have h00 := hAB 0 0 (by omega) (by omega)
      simp [finSum] at h00
      exact absurd h00.symm hD
    | succ k' =>
      have h00 := hAB 0 0 (by omega) (by omega)
      simp only [↓reduceIte] at h00
      have hne0 : finSum (k' + 1) (fun t => A 0 t * B t 0) ≠ 0 := by rw [h00]; exact hD
      obtain ⟨p, hp, hprod⟩ := finSum_exists_ne_zero (k' + 1) (fun t => A 0 t * B t 0) hne0
      let a := A 0 p
      have ha : a ≠ 0 := by
        intro hz
        have : A 0 p * B p 0 = 0 := by change a * B p 0 = 0; rw [hz, Int.zero_mul]
        exact hprod this
      let A' : Nat → Nat → Int :=
        fun i t => a * A (i + 1) (skipIdx p t) - A (i + 1) p * A 0 (skipIdx p t)
      let B' : Nat → Nat → Int :=
        fun t j => B (skipIdx p t) (j + 1)
      have hD' : a * D ≠ 0 := int_mul_ne_zero ha hD
      have hAB' : ∀ i j, i < m → j < m →
          finSum k' (fun t => A' i t * B' t j) = if i = j then a * D else 0 := by
        intro i j hi hj
        have hstep1 : finSum k' (fun t => A' i t * B' t j) =
            a * finSum k' (fun t => A (i + 1) (skipIdx p t) * B (skipIdx p t) (j + 1)) -
            A (i + 1) p * finSum k' (fun t => A 0 (skipIdx p t) * B (skipIdx p t) (j + 1)) := by
          have hexp : (fun t => A' i t * B' t j) =
              (fun t =>
                a * (A (i + 1) (skipIdx p t) * B (skipIdx p t) (j + 1)) -
                A (i + 1) p * (A 0 (skipIdx p t) * B (skipIdx p t) (j + 1))) := by
            funext t
            simp only [A', B', Int.sub_mul, Int.mul_assoc]
          rw [hexp, finSum_sub, finSum_mul_left, finSum_mul_left]
        have hfull1 := hAB (i + 1) (j + 1) (by omega) (by omega)
        have hskip1 := finSum_skipIdx k' p hp (fun t => A (i + 1) t * B t (j + 1))
        have hsum1 : finSum k' (fun t => A (i + 1) (skipIdx p t) * B (skipIdx p t) (j + 1)) =
            (if i + 1 = j + 1 then D else 0) - A (i + 1) p * B p (j + 1) := by
          omega
        have hfull0 := hAB 0 (j + 1) (by omega) (by omega)
        have h0ne : ¬ (0 = j + 1) := by omega
        simp only [h0ne, ↓reduceIte] at hfull0
        have hskip0 := finSum_skipIdx k' p hp (fun t => A 0 t * B t (j + 1))
        have hsum0 : finSum k' (fun t => A 0 (skipIdx p t) * B (skipIdx p t) (j + 1)) =
            -(a * B p (j + 1)) := by
          change finSum (k' + 1) (fun t => A 0 t * B t (j + 1)) =
            a * B p (j + 1) + finSum k' (fun t => A 0 (skipIdx p t) * B (skipIdx p t) (j + 1)) at hskip0
          omega
        rw [hstep1, hsum1, hsum0]
        have hcancel :
            a * ((if i + 1 = j + 1 then D else 0) - A (i + 1) p * B p (j + 1)) -
            A (i + 1) p * -(a * B p (j + 1)) =
            a * (if i + 1 = j + 1 then D else 0) := by
          rw [Int.mul_sub, Int.mul_neg, Int.sub_neg]
          have hcomm : a * (A (i + 1) p * B p (j + 1)) = A (i + 1) p * (a * B p (j + 1)) := by
            rw [← Int.mul_assoc, Int.mul_comm a (A (i + 1) p), Int.mul_assoc]
          omega
        rw [hcancel]
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : ¬ (i + 1 = j + 1) := by omega
          simp [hij, hij']
      have hle := ih k' A' B' (a * D) hD' hAB'
      omega

-- ============================================================================
-- Part B: Exact Monomial Coefficient Projection & `ArithDAG` Span Invariant
-- ============================================================================

/-- Extract the exact integer coefficient of monomial `m` in polynomial `p`. -/
def polyCoeff (m : List Nat) : Poly → Int
  | [] => 0
  | (m', c) :: rest => (if m' == m then c else 0) + polyCoeff m rest

private theorem polyCoeff_insertTerm (m m0 : List Nat) (c : Int) (p : Poly) :
    polyCoeff m (insertTerm m0 c p) = (if m0 == m then c else 0) + polyCoeff m p := by
  induction p with
  | nil =>
    unfold insertTerm
    by_cases hc : c = 0
    · subst hc; simp [polyCoeff]
    · have hbc : (c == 0) = false := by
        cases h : (c == 0)
        · rfl
        · exact absurd (eq_of_beq h) hc
      simp [hbc, polyCoeff]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    unfold insertTerm
    by_cases hmeq : m0 = m'
    · subst hmeq
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : c + c' = 0
      · have hbs : ((c + c') == 0) = true := by simp [hs]
        simp only [hbs, ↓reduceIte, polyCoeff]
        cases (m0 == m) <;> simp <;> omega
      · have hbs : ((c + c') == 0) = false := by
          cases h : ((c + c') == 0)
          · rfl
          · exact absurd (eq_of_beq h) hs
        simp only [hbs, Bool.false_eq_true, ↓reduceIte, polyCoeff]
        cases (m0 == m) <;> simp <;> omega
    · have hbm : (m0 == m') = false := by
        cases h : (m0 == m')
        · rfl
        · exact absurd (eq_of_beq h) hmeq
      simp only [hbm, Bool.false_eq_true, ↓reduceIte]
      split
      · by_cases hc : c = 0
        · subst hc; simp [polyCoeff]
        · have hbc : (c == 0) = false := by
            cases h : (c == 0)
            · rfl
            · exact absurd (eq_of_beq h) hc
          simp only [hbc, Bool.false_eq_true, ↓reduceIte, polyCoeff]
      · simp only [polyCoeff, ih]
        omega

private theorem polyCoeff_polyAdd (m : List Nat) (p q : Poly) :
    polyCoeff m (polyAdd p q) = polyCoeff m p + polyCoeff m q := by
  unfold polyAdd
  induction q generalizing p with
  | nil => simp [polyCoeff]
  | cons t ts ih =>
    rcases t with ⟨m0, c0⟩
    simp only [List.foldl_cons, polyCoeff]
    rw [ih (insertTerm m0 c0 p), polyCoeff_insertTerm]
    omega

private theorem polyCoeff_polyScale_aux (m : List Nat) (k : Int) (acc p : Poly) :
    polyCoeff m (p.foldl (fun a t => insertTerm t.1 (k * t.2) a) acc) =
    polyCoeff m acc + k * polyCoeff m p := by
  induction p generalizing acc with
  | nil => simp [polyCoeff]
  | cons t ts ih =>
    rcases t with ⟨m0, c0⟩
    simp only [List.foldl_cons, polyCoeff]
    rw [ih (insertTerm m0 (k * c0) acc), polyCoeff_insertTerm, Int.mul_add]
    cases (m0 == m) <;> simp <;> omega

private theorem polyCoeff_polyScale (m : List Nat) (k : Int) (p : Poly) :
    polyCoeff m (polyScale k p) = k * polyCoeff m p := by
  unfold polyScale
  by_cases hk : k = 0
  · subst hk; simp [polyCoeff]
  · have hbk : (k == 0) = false := by
      cases h : (k == 0)
      · rfl
      · exact absurd (eq_of_beq h) hk
    simp only [hbk, Bool.false_eq_true, ↓reduceIte]
    rw [polyCoeff_polyScale_aux]
    simp [polyCoeff]

private theorem polyCoeff_polyNeg (m : List Nat) (p : Poly) :
    polyCoeff m (polyNeg p) = -(polyCoeff m p) := by
  unfold polyNeg
  rw [polyCoeff_polyScale]
  omega

private theorem polyCoeff_polySub (m : List Nat) (p q : Poly) :
    polyCoeff m (polySub p q) = polyCoeff m p - polyCoeff m q := by
  unfold polySub
  rw [polyCoeff_polyAdd, polyCoeff_polyNeg]
  omega

private theorem polyCoeff_initPolyBasis (numInputs : Nat) (q : Poly)
    (hq : q ∈ initPolyBasis numInputs) (m : List Nat) (hnl : 2 ≤ m.length) :
    polyCoeff m q = 0 := by
  simp only [initPolyBasis, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨i, _, rfl⟩
  simp only [polyCoeff]
  have hne : ([i] == m) = false := by
    cases hc : ([i] == m)
    · rfl
    · have heq : [i] = m := eq_of_beq hc
      have hlen := congrArg List.length heq
      simp at hlen
      omega
  simp [hne]

/-- `q`'s coefficients on all monomials in `mons` lie in the `Int`-linear span
    of the polynomials in `basis`. -/
def InPolySpan (mons : List (List Nat)) (basis : List Poly) (q : Poly) : Prop :=
  ∃ c : Nat → Int, ∀ m ∈ mons,
    polyCoeff m q = finSum basis.length (fun t => c t * polyCoeff m (basis.getD t []))

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih k (by simp at hi; omega)

private theorem getD_append_singleton_eq {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact ih

private theorem inPolySpan_append_one (mons : List (List Nat)) (basis : List Poly)
    (pnew q : Poly) (hq : InPolySpan mons basis q) :
    InPolySpan mons (basis ++ [pnew]) q := by
  rcases hq with ⟨c, hc⟩
  refine ⟨fun t => if t < basis.length then c t else 0, ?_⟩
  intro m hm
  rw [hc m hm]
  simp only [List.length_append, List.length_singleton, finSum]
  have hnot : ¬ (basis.length < basis.length) := by omega
  simp only [hnot, ↓reduceIte, Int.zero_mul, Int.add_zero]
  apply finSum_congr
  intro t ht
  simp only [ht, ↓reduceIte, getD_append_left basis [pnew] t [] ht]

private theorem inPolySpan_self_last (mons : List (List Nat)) (basis : List Poly) (pnew : Poly) :
    InPolySpan mons (basis ++ [pnew]) pnew := by
  refine ⟨fun t => if t = basis.length then 1 else 0, ?_⟩
  intro m _
  simp only [List.length_append, List.length_singleton, finSum, ↓reduceIte, Int.one_mul,
    getD_append_singleton_eq]
  have hz : finSum basis.length
      (fun t => (if t = basis.length then (1 : Int) else 0) * polyCoeff m ((basis ++ [pnew]).getD t [])) = 0 := by
    apply finSum_zero
    intro t ht
    have hne : ¬ (t = basis.length) := by omega
    simp [hne]
  rw [hz, Int.zero_add]

private theorem mem_of_getElem?_eq_some' {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih (by simpa using h))

/-- **Nonlinear Span Invariant across `symEvalArithOps`**:
    Every register produced by `ops` has all its nonlinear (`length ≥ 2`)
    monomial coefficients in the `Int`-linear span of at most `arithMulCount ops`
    multiplication-output polynomials! -/
theorem symEvalArithOps_nonlinear_span (mons : List (List Nat))
    (ops : List ArithOp) (polys basis : List Poly)
    (hspan : ∀ q ∈ polys, InPolySpan mons basis q) :
    ∀ spolys, symEvalArithOps polys ops = some spolys →
      ∃ basis' : List Poly,
        basis'.length = basis.length + arithMulCount ops ∧
        (∀ q ∈ spolys, InPolySpan mons basis' q) := by
  induction ops generalizing polys basis with
  | nil =>
    intro spolys hs
    simp only [symEvalArithOps, Option.some.injEq] at hs
    subst hs
    exact ⟨basis, by simp [arithMulCount], hspan⟩
  | cons op rest ih =>
    intro spolys hs
    simp only [symEvalArithOps] at hs
    cases hop : symEvalArithOp polys op with
    | none => rw [hop] at hs; cases hs
    | some pnew =>
      rw [hop] at hs
      cases op with
      | add l r =>
        simp only [symEvalArithOp] at hop
        cases hl : polys[l]? with
        | none => rw [hl] at hop; cases hop
        | some pa =>
          rw [hl] at hop
          cases hr : polys[r]? with
          | none => rw [hr] at hop; cases hop
          | some pb =>
            rw [hr, Option.some.injEq] at hop
            subst hop
            have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hl)
            have ⟨cb, hcb⟩ := hspan pb (mem_of_getElem?_eq_some' hr)
            have hnew : InPolySpan mons basis (polyAdd pa pb) := by
              refine ⟨fun t => ca t + cb t, ?_⟩
              intro m hm
              rw [polyCoeff_polyAdd, hca m hm, hcb m hm, ← finSum_add]
              apply finSum_congr
              intro t _; rw [Int.add_mul]
            have hspan' : ∀ q ∈ polys ++ [polyAdd pa pb], InPolySpan mons basis q := by
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hspan q h1
              · exact hnew
            obtain ⟨b', hblen, hbspan⟩ := ih (polys ++ [polyAdd pa pb]) basis hspan' spolys hs
            exact ⟨b', by simpa [arithMulCount] using hblen, hbspan⟩
      | sub l r =>
        simp only [symEvalArithOp] at hop
        cases hl : polys[l]? with
        | none => rw [hl] at hop; cases hop
        | some pa =>
          rw [hl] at hop
          cases hr : polys[r]? with
          | none => rw [hr] at hop; cases hop
          | some pb =>
            rw [hr, Option.some.injEq] at hop
            subst hop
            have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hl)
            have ⟨cb, hcb⟩ := hspan pb (mem_of_getElem?_eq_some' hr)
            have hnew : InPolySpan mons basis (polySub pa pb) := by
              refine ⟨fun t => ca t - cb t, ?_⟩
              intro m hm
              rw [polyCoeff_polySub, hca m hm, hcb m hm, ← finSum_sub]
              apply finSum_congr
              intro t _; rw [Int.sub_mul]
            have hspan' : ∀ q ∈ polys ++ [polySub pa pb], InPolySpan mons basis q := by
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hspan q h1
              · exact hnew
            obtain ⟨b', hblen, hbspan⟩ := ih (polys ++ [polySub pa pb]) basis hspan' spolys hs
            exact ⟨b', by simpa [arithMulCount] using hblen, hbspan⟩
      | neg s =>
        simp only [symEvalArithOp] at hop
        cases hs' : polys[s]? with
        | none => rw [hs'] at hop; cases hop
        | some pa =>
          rw [hs', Option.some.injEq] at hop
          subst hop
          have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hs')
          have hnew : InPolySpan mons basis (polyNeg pa) := by
            refine ⟨fun t => -(ca t), ?_⟩
            intro m hm
            rw [polyCoeff_polyNeg, hca m hm, ← finSum_neg]
            apply finSum_congr
            intro t _; rw [Int.neg_mul]
          have hspan' : ∀ q ∈ polys ++ [polyNeg pa], InPolySpan mons basis q := by
            intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact hspan q h1
            · exact hnew
          obtain ⟨b', hblen, hbspan⟩ := ih (polys ++ [polyNeg pa]) basis hspan' spolys hs
          exact ⟨b', by simpa [arithMulCount] using hblen, hbspan⟩
      | scale coeff s =>
        simp only [symEvalArithOp] at hop
        cases hs' : polys[s]? with
        | none => rw [hs'] at hop; cases hop
        | some pa =>
          rw [hs', Option.some.injEq] at hop
          subst hop
          have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hs')
          have hnew : InPolySpan mons basis (polyScale coeff pa) := by
            refine ⟨fun t => coeff * ca t, ?_⟩
            intro m hm
            rw [polyCoeff_polyScale, hca m hm, ← finSum_mul_left]
            apply finSum_congr
            intro t _; rw [Int.mul_assoc]
          have hspan' : ∀ q ∈ polys ++ [polyScale coeff pa], InPolySpan mons basis q := by
            intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact hspan q h1
            · exact hnew
          obtain ⟨b', hblen, hbspan⟩ := ih (polys ++ [polyScale coeff pa]) basis hspan' spolys hs
          exact ⟨b', by simpa [arithMulCount] using hblen, hbspan⟩
      | mul l r =>
        have hspan' : ∀ q ∈ polys ++ [pnew], InPolySpan mons (basis ++ [pnew]) q := by
          intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | h2
          · exact inPolySpan_append_one mons basis pnew q (hspan q h1)
          · rw [h2]; exact inPolySpan_self_last mons basis pnew
        obtain ⟨b', hblen, hbspan⟩ := ih (polys ++ [pnew]) (basis ++ [pnew]) hspan' spolys hs
        refine ⟨b', ?_, hbspan⟩
        simp only [List.length_append, List.length_singleton, arithMulCount] at hblen ⊢
        omega

-- ============================================================================
-- Part C: Executable `checkArithRankLowerBound` & Soundness Theorem
-- ============================================================================

/-- Fraction-free integer rank lower-bound certificate for `ArithDAG`:
    - `outIndices`: `r` indices into `targetPolys`
    - `mons`: `r` nonlinear monomials (`m.length ≥ 2`)
    - `leftMat`: `r × r` integer matrix `L`
    - `detScale`: nonzero integer `D ≠ 0` such that `L * T = D · I_r`, where
      `T[u, j] = polyCoeff mons[j] targetPolys[outIndices[u]]`. -/
structure ArithRankCert where
  outIndices : List Nat
  mons : List (List Nat)
  leftMat : List (List Int)
  detScale : Int
  deriving Repr, BEq, DecidableEq

/-- Executable checker verifying `L * T = D · I_r` (`D ≠ 0`) on `r` nonlinear
    monomials of `r` target outputs in `targetPolys`. -/
def checkArithRankLowerBound
    (targetPolys : List Poly)
    (cert : ArithRankCert)
    (r : Nat) : Bool :=
  (cert.outIndices.length == r) &&
  (cert.mons.length == r) &&
  (cert.leftMat.length == r) &&
  decide (cert.detScale ≠ 0) &&
  cert.outIndices.all (fun oi => decide (oi < targetPolys.length)) &&
  cert.mons.all (fun m => decide (2 ≤ m.length)) &&
  cert.leftMat.all (fun row => row.length == r) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      let rowL := cert.leftMat.getD i []
      let mj := cert.mons.getD j []
      let s := finSum r (fun u =>
        let ou := cert.outIndices.getD u 0
        let pu := targetPolys.getD ou []
        rowL.getD u 0 * polyCoeff mj pu)
      s == (if i == j then cert.detScale else 0)))

private theorem getD_mem_of_lt {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih k (by simp at hi; omega))

private theorem zip_all_outputs_mem (out : List Nat) (targetPolys spolys : List Poly)
    (hlen : out.length = targetPolys.length)
    (hmatch : (out.zip targetPolys).all (fun pair =>
      match spolys[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = true) :
    ∀ tp ∈ targetPolys, tp ∈ spolys := by
  induction out generalizing targetPolys with
  | nil =>
    cases targetPolys with
    | nil => intro _ h; cases h
    | cons _ _ => simp at hlen
  | cons idx rest ih =>
    cases targetPolys with
    | nil => simp at hlen
    | cons tp trest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hmatch
      rcases hmatch with ⟨hhead, htail⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem_tail
      · cases hget : spolys[idx]? with
        | none => rw [hget] at hhead; cases hhead
        | some sp =>
          rw [hget] at hhead
          have hsp : sp = q := eq_of_beq hhead
          subst hsp
          exact mem_of_getElem?_eq_some' hget
      · exact ih trest hlen htail q hmem_tail

/-- Core symbolic lower-bound theorem: ANY `ArithDAG` whose symbolic evaluation
    produces every polynomial in `targetPolys` MUST use at least `r` `.mul` ops. -/
theorem arithRankLowerBound_of_symEval
    (numInputs r : Nat)
    (targetPolys : List Poly)
    (cert : ArithRankCert)
    (p : ArithDAG)
    (spolys : List Poly)
    (hcert : checkArithRankLowerBound targetPolys cert r = true)
    (hsym : symEvalArithOps (initPolyBasis numInputs) p.ops = some spolys)
    (hout : ∀ tp ∈ targetPolys, tp ∈ spolys) :
    r ≤ arithMulCount p.ops := by
  simp only [checkArithRankLowerBound, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hoilen, hmlen⟩, _⟩, hD⟩, hoilt⟩, hmnl⟩, _⟩, hmat⟩
  have hinit_span : ∀ q ∈ initPolyBasis numInputs, InPolySpan cert.mons [] q := by
    intro q hq
    refine ⟨fun _ => 0, ?_⟩
    intro m hm
    have hge2 : 2 ≤ m.length := hmnl m hm
    simp [finSum, polyCoeff_initPolyBasis numInputs q hq m hge2]
  obtain ⟨basis, hblen, hbspan⟩ :=
    symEvalArithOps_nonlinear_span cert.mons p.ops (initPolyBasis numInputs) [] hinit_span spolys hsym
  simp only [List.length_nil, Nat.zero_add] at hblen
  -- For each u < r, extract coefficient vector c_u expressing targetPolys[outIndices[u]] in basis
  have hexC : ∀ u : Nat, u < r →
      ∃ c : Nat → Int, ∀ m ∈ cert.mons,
        polyCoeff m (targetPolys.getD (cert.outIndices.getD u 0) []) =
        finSum basis.length (fun t => c t * polyCoeff m (basis.getD t [])) := by
    intro u hu
    have hoi_mem : cert.outIndices.getD u 0 ∈ cert.outIndices :=
      getD_mem_of_lt cert.outIndices u 0 (by omega)
    have hoi_lt : cert.outIndices.getD u 0 < targetPolys.length := hoilt _ hoi_mem
    have htp_mem : targetPolys.getD (cert.outIndices.getD u 0) [] ∈ targetPolys :=
      getD_mem_of_lt targetPolys (cert.outIndices.getD u 0) [] hoi_lt
    exact hbspan _ (hout _ htp_mem)
  -- Assemble C : Nat → Nat → Int via Classical.choose (standard axiom)
  let C : Nat → Nat → Int := fun u t =>
    if hu : u < r then Classical.choose (hexC u hu) t else 0
  have hC_spec : ∀ u, u < r → ∀ m ∈ cert.mons,
      polyCoeff m (targetPolys.getD (cert.outIndices.getD u 0) []) =
      finSum basis.length (fun t => C u t * polyCoeff m (basis.getD t [])) := by
    intro u hu m hm
    have hspec := Classical.choose_spec (hexC u hu) m hm
    rw [hspec]
    apply finSum_congr
    intro t _
    simp only [C, hu, ↓reduceDIte]
  let A : Nat → Nat → Int := fun i t =>
    finSum r (fun u => (cert.leftMat.getD i []).getD u 0 * C u t)
  let B : Nat → Nat → Int := fun t j =>
    polyCoeff (cert.mons.getD j []) (basis.getD t [])
  have hAB : ∀ i j, i < r → j < r →
      finSum basis.length (fun t => A i t * B t j) = if i = j then cert.detScale else 0 := by
    intro i j hi hj
    have hmj_mem : cert.mons.getD j [] ∈ cert.mons :=
      getD_mem_of_lt cert.mons j [] (by omega)
    have hrearr : finSum basis.length (fun t => A i t * B t j) =
        finSum r (fun u => (cert.leftMat.getD i []).getD u 0 *
          polyCoeff (cert.mons.getD j []) (targetPolys.getD (cert.outIndices.getD u 0) [])) := by
      calc
        finSum basis.length (fun t => A i t * B t j)
            = finSum basis.length (fun t =>
                finSum r (fun u => ((cert.leftMat.getD i []).getD u 0 * C u t) * B t j)) := by
              apply finSum_congr
              intro t _
              exact (finSum_mul_right r (B t j) (fun u => (cert.leftMat.getD i []).getD u 0 * C u t)).symm
        _ = finSum r (fun u =>
                finSum basis.length (fun t => ((cert.leftMat.getD i []).getD u 0 * C u t) * B t j)) :=
              (finSum_swap_order r basis.length _).symm
        _ = finSum r (fun u => (cert.leftMat.getD i []).getD u 0 *
                finSum basis.length (fun t => C u t * B t j)) := by
              apply finSum_congr
              intro u _
              rw [← finSum_mul_left]
              apply finSum_congr
              intro t _
              rw [Int.mul_assoc]
        _ = finSum r (fun u => (cert.leftMat.getD i []).getD u 0 *
                polyCoeff (cert.mons.getD j []) (targetPolys.getD (cert.outIndices.getD u 0) [])) := by
              apply finSum_congr
              intro u hu
              rw [← hC_spec u hu _ hmj_mem]
    rw [hrearr]
    have hij_mat := hmat i hi j hj
    by_cases hij : i = j
    · subst hij
      simpa [beq_self_eq_true] using hij_mat
    · have hbij : (i == j) = false := by
        cases h' : (i == j)
        · rfl
        · exact absurd (eq_of_beq h') hij
      simpa [hij, hbij] using hij_mat
  have hle := int_matrix_rank_le r basis.length A B cert.detScale hD hAB
  omega

/-- **Master Soundness Theorem (`checkArithRankLowerBound_sound`)**:
    If `checkArithRankLowerBound targetPolys cert r = true`, then NO `ArithDAG`
    accepted by `checkArithDAG` for `targetPolys` (under ANY op budget, ANY
    `maxMuls`, ANY `maxAddSubs`, ANY `maxCoeffAbs`, ANY DAG topology, reuse,
    or cancellation) can use strictly fewer than `r` `.mul` instructions! -/
theorem checkArithRankLowerBound_sound
    (numInputs r : Nat)
    (targetPolys : List Poly)
    (cert : ArithRankCert)
    (hcert : checkArithRankLowerBound targetPolys cert r = true) :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
        targetPolys p expectedMuls expectedAddSubs = true →
      r ≤ arithMulCount p.ops ∧ r ≤ expectedMuls := by
  intro maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs p hchk
  simp only [checkArithDAG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hexpMuls⟩, _⟩, _⟩, houtlen⟩, _⟩, _⟩, hmatch⟩
  cases hsym : symEvalArithOps (initPolyBasis numInputs) p.ops with
  | none => rw [hsym] at hmatch; cases hmatch
  | some spolys =>
    rw [hsym] at hmatch
    have hout := zip_all_outputs_mem p.out targetPolys spolys houtlen hmatch
    have hlb := arithRankLowerBound_of_symEval numInputs r targetPolys cert p spolys hcert hsym hout
    exact ⟨hlb, by omega⟩

-- ============================================================================
-- Part D: `LinearDAG` Distinct Non-Unit Row Lower Bound (`S02-1..3`)
-- ============================================================================

private theorem rowL1_basisVec_aux (n j offset : Nat) (hj : offset ≤ j ∧ j < offset + n) :
    rowL1 ((List.range' offset n).map (fun i => if i == j then (1 : Int) else 0)) = 1 := by
  induction n generalizing offset with
  | zero => omega
  | succ m ih =>
    simp only [List.range', List.map_cons, rowL1]
    by_cases heq : offset = j
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hrest : ∀ (off len : Nat), offset < off →
          rowL1 ((List.range' off len).map (fun i => if i == offset then (1 : Int) else 0)) = 0 := by
        intro off len
        induction len generalizing off with
        | zero => intro _; rfl
        | succ l ihl =>
          intro hlt
          simp only [List.range', List.map_cons, rowL1]
          have hne : (off == offset) = false := by
            cases hc : (off == offset)
            · rfl
            · have := eq_of_beq hc; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hrec := ihl (off + 1) (by omega)
          omega
      have hz := hrest (offset + 1) m (by omega)
      omega
    · have hne : (offset == j) = false := by
        cases hc : (offset == j)
        · rfl
        · exact absurd (eq_of_beq hc) heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (offset + 1) (by omega)
      omega

private theorem rowL1_initBasis (numInputs : Nat) (b : List Int)
    (hb : b ∈ initBasis numInputs) : rowL1 b = 1 := by
  simp only [initBasis, List.mem_map, List.mem_range] at hb
  rcases hb with ⟨j, hj, rfl⟩
  unfold basisVec
  rw [List.range_eq_range']
  exact rowL1_basisVec_aux numInputs j 0 (by omega)

private theorem symEvalOps_append_decomp (rows : List (List Int)) (ops : List Op) :
    ∀ srows, symEvalOps rows ops = some srows →
      ∃ newRows, srows = rows ++ newRows ∧ newRows.length = ops.length := by
  induction ops generalizing rows with
  | nil =>
    intro srows hs
    simp only [symEvalOps, Option.some.injEq] at hs
    subst hs
    exact ⟨[], by simp, rfl⟩
  | cons op rest ih =>
    intro srows hs
    simp only [symEvalOps] at hs
    cases hl : rows[op.lhs]? with
    | none => rw [hl] at hs; cases hs
    | some ra =>
      rw [hl] at hs
      cases hr : rows[op.rhs]? with
      | none => rw [hr] at hs; cases hs
      | some rb =>
        rw [hr] at hs
        obtain ⟨nr, hsr, hlen⟩ := ih (rows ++ [List.zipWith (applyOp op.kind) ra rb]) srows hs
        refine ⟨List.zipWith (applyOp op.kind) ra rb :: nr, ?_, ?_⟩
        · rw [hsr, List.append_assoc]; rfl
        · simp [hlen]

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self _ _)
    have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hih := ih (ys.erase a) hnd.2 hsub'
    have her : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem rowListNodupB_sound (xs : List (List Int))
    (h : xs.all (fun x => xs.count x == 1) = true) : xs.Nodup := by
  simp only [List.all_eq_true, beq_iff_eq] at h
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    apply List.nodup_cons.mpr
    have ha1 : (a :: as).count a = 1 := h a (List.mem_cons_self _ _)
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at ha1
    have hcnt0 : as.count a = 0 := by omega
    have hnotmem : a ∉ as := by
      intro hin
      have hpos := List.count_pos_iff.mpr hin
      omega
    refine ⟨hnotmem, ih ?_⟩
    intro x hx
    have hx1 : (a :: as).count x = 1 := h x (List.mem_cons_of_mem _ hx)
    have hne : x ≠ a := fun heq => hnotmem (heq ▸ hx)
    have hbx : (a == x) = false := by
      cases hc : (a == x)
      · rfl
      · exact absurd (eq_of_beq hc).symm hne
    simp only [List.count_cons, hbx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx1
    exact hx1

private theorem zip_all_linear_outputs_mem (out : List Nat) (W srows : List (List Int))
    (hlen : out.length = W.length)
    (hmatch : (out.zip W).all (fun pair =>
      match srows[pair.1]? with
      | some r => r == pair.2
      | none => false) = true) :
    ∀ wrow ∈ W, wrow ∈ srows := by
  induction out generalizing W with
  | nil =>
    cases W with
    | nil => intro _ h; cases h
    | cons _ _ => simp at hlen
  | cons idx rest ih =>
    cases W with
    | nil => simp at hlen
    | cons wrow wrest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hmatch
      rcases hmatch with ⟨hhead, htail⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem_tail
      · cases hget : srows[idx]? with
        | none => rw [hget] at hhead; cases hhead
        | some r =>
          rw [hget] at hhead
          have hr : r = q := eq_of_beq hhead
          subst hr
          exact mem_of_getElem?_eq_some' hget
      · exact ih wrest hlen htail q hmem_tail

/-- Executable checker verifying that `W` contains `r` pairwise distinct rows
    indexed by `rowIndices`, each having `rowL1 ≠ 1` (so none can equal an
    initial unit basis vector `e_j`). -/
def checkLinearDistinctLowerBound
    (W : List (List Int))
    (rowIndices : List Nat)
    (r : Nat) : Bool :=
  let selected := rowIndices.map (fun idx => W.getD idx [])
  (rowIndices.length == r) &&
  rowIndices.all (fun idx => decide (idx < W.length)) &&
  selected.all (fun row => decide (rowL1 row ≠ 1)) &&
  selected.all (fun row => selected.count row == 1)

/-- **Master Soundness Theorem (`checkLinearDistinctLowerBound_sound`)**:
    If `checkLinearDistinctLowerBound W rowIndices r = true`, then EVERY
    `LinearDAG` accepted by `checkLinearDAG` for `W` (under ANY `maxOps` and
    ANY `maxL1`) MUST execute at least `r` `.add`/`.sub` operations! -/
theorem checkLinearDistinctLowerBound_sound
    (numInputs r : Nat)
    (W : List (List Int))
    (rowIndices : List Nat)
    (hcert : checkLinearDistinctLowerBound W rowIndices r = true) :
    ∀ (maxOps maxL1 expectedCost : Nat) (p : LinearDAG),
      checkLinearDAG numInputs maxOps maxL1 W p expectedCost = true →
      r ≤ p.ops.length ∧ r ≤ expectedCost := by
  simp only [checkLinearDistinctLowerBound, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hrlen, hidxlt⟩, hnonunit⟩, hnodupB⟩
  let selected := rowIndices.map (fun idx => W.getD idx [])
  have hnd : selected.Nodup := rowListNodupB_sound selected (by
    simp only [List.all_eq_true, beq_iff_eq]
    exact hnodupB)
  have hsellen : selected.length = r := by simp [selected, hrlen]
  intro maxOps maxL1 expectedCost p hchk
  simp only [checkLinearDAG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hcost⟩, houtlen⟩, _⟩, hmatch⟩
  cases hsym : symEvalOps (initBasis numInputs) p.ops with
  | none => rw [hsym] at hmatch; cases hmatch
  | some srows =>
    rw [hsym] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨newRows, hsr_eq, hnr_len⟩ := symEvalOps_append_decomp (initBasis numInputs) p.ops srows hsym
    have hout_mem := zip_all_linear_outputs_mem p.out W srows houtlen hmatch.2
    have hsub : ∀ row ∈ selected, row ∈ newRows := by
      intro row hrow
      have hrow_in_W : row ∈ W := by
        simp only [selected, List.mem_map] at hrow
        rcases hrow with ⟨idx, hidx_mem, rfl⟩
        exact getD_mem_of_lt W idx [] (hidxlt idx hidx_mem)
      have hrow_in_srows : row ∈ srows := hout_mem row hrow_in_W
      rw [hsr_eq, List.mem_append] at hrow_in_srows
      rcases hrow_in_srows with hin_init | hin_new
      · have hl1 := rowL1_initBasis numInputs row hin_init
        exact absurd hl1 (hnonunit row hrow)
      · exact hin_new
    have hle := nodup_subset_len_le selected newRows hnd hsub
    omega

-- ============================================================================
-- Part E: Full-Space Bilinear Flattening Lower Bound (`H07-1..3`, `H08-1`)
-- Proves `pairs.length ≤ arithMulCount p.ops` over the ENTIRE unrestricted
-- `ArithDAG` space (including non-bilinear `(x+y)*(x'+y')` products,
-- arbitrary DAG topology, reuse, cancellation, and higher-degree terms!)
-- via fraction-free Gaussian elimination and quadratic-vanishing span bounds.
-- ============================================================================

/-- Symmetric quadratic coefficient of `{u, v}` in polynomial `p`:
    equals `polyCoeff [u, v] p` when `u < v`, `polyCoeff [v, u] p` when `v < u`,
    and `2 * polyCoeff [u, u] p` when `u = v`. -/
def symPairCoeff (u v : Nat) (p : Poly) : Int :=
  if u < v then polyCoeff [u, v] p
  else if v < u then polyCoeff [v, u] p
  else 2 * polyCoeff [u, u] p

private theorem symPairCoeff_polyAdd (u v : Nat) (p q : Poly) :
    symPairCoeff u v (polyAdd p q) = symPairCoeff u v p + symPairCoeff u v q := by
  unfold symPairCoeff
  split
  · exact polyCoeff_polyAdd [u, v] p q
  · split
    · exact polyCoeff_polyAdd [v, u] p q
    · rw [polyCoeff_polyAdd]; omega

private theorem symPairCoeff_polySub (u v : Nat) (p q : Poly) :
    symPairCoeff u v (polySub p q) = symPairCoeff u v p - symPairCoeff u v q := by
  unfold symPairCoeff
  split
  · exact polyCoeff_polySub [u, v] p q
  · split
    · exact polyCoeff_polySub [v, u] p q
    · rw [polyCoeff_polySub]; omega

private theorem symPairCoeff_polyNeg (u v : Nat) (p : Poly) :
    symPairCoeff u v (polyNeg p) = -(symPairCoeff u v p) := by
  unfold symPairCoeff
  split
  · exact polyCoeff_polyNeg [u, v] p
  · split
    · exact polyCoeff_polyNeg [v, u] p
    · rw [polyCoeff_polyNeg]; omega

private theorem symPairCoeff_polyScale (u v : Nat) (k : Int) (p : Poly) :
    symPairCoeff u v (polyScale k p) = k * symPairCoeff u v p := by
  unfold symPairCoeff
  split
  · exact polyCoeff_polyScale [u, v] k p
  · split
    · exact polyCoeff_polyScale [v, u] k p
    · rw [polyCoeff_polyScale]; rw [← Int.mul_assoc, Int.mul_comm 2 k, Int.mul_assoc]

private theorem symPairCoeff_initPolyBasis (numInputs u v : Nat) (q : Poly)
    (hq : q ∈ initPolyBasis numInputs) : symPairCoeff u v q = 0 := by
  unfold symPairCoeff
  split
  · exact polyCoeff_initPolyBasis numInputs q hq [u, v] (by simp)
  · split
    · exact polyCoeff_initPolyBasis numInputs q hq [v, u] (by simp)
    · rw [polyCoeff_initPolyBasis numInputs q hq [u, u] (by simp)]; rfl

/-- Predicate that a polynomial has no constant (empty-monomial) terms. -/
def polyNoConst (p : Poly) : Prop :=
  ∀ t ∈ p, t.1 ≠ []

private theorem polyNoConst_insertTerm (m : List Nat) (c : Int) (p : Poly)
    (hm : m ≠ []) (hp : polyNoConst p) : polyNoConst (insertTerm m c p) := by
  induction p with
  | nil =>
    unfold insertTerm
    split
    · intro _ h; cases h
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hm
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    have hm' : m' ≠ [] := hp (m', c') (List.mem_cons_self _ _)
    have hrest : polyNoConst rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    unfold insertTerm
    split
    · dsimp only
      split
      · exact hrest
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact hm'
        · exact hrest t ht'
    · split
      · split
        · exact hp
        · intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | rfl | ht'
          · exact hm
          · exact hm'
          · exact hrest t ht'
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact hm'
        · exact ih hrest t ht'

private theorem polyNoConst_polyAdd (p q : Poly) (hp : polyNoConst p) (hq : polyNoConst q) :
    polyNoConst (polyAdd p q) := by
  unfold polyAdd
  induction q generalizing p with
  | nil => exact hp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    exact ih (insertTerm t.1 t.2 p)
      (polyNoConst_insertTerm t.1 t.2 p (hq t (List.mem_cons_self _ _)) hp)
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))

private theorem polyNoConst_polyScale_aux (k : Int) (acc p : Poly)
    (hacc : polyNoConst acc) (hp : polyNoConst p) :
    polyNoConst (p.foldl (fun a t => insertTerm t.1 (k * t.2) a) acc) := by
  induction p generalizing acc with
  | nil => exact hacc
  | cons t ts ih =>
    simp only [List.foldl_cons]
    exact ih (insertTerm t.1 (k * t.2) acc)
      (polyNoConst_insertTerm t.1 (k * t.2) acc (hp t (List.mem_cons_self _ _)) hacc)
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))

private theorem polyNoConst_polyScale (k : Int) (p : Poly) (hp : polyNoConst p) :
    polyNoConst (polyScale k p) := by
  unfold polyScale
  split
  · intro _ h; cases h
  · exact polyNoConst_polyScale_aux k [] p (fun _ h => by cases h) hp

private theorem polyNoConst_polyNeg (p : Poly) (hp : polyNoConst p) :
    polyNoConst (polyNeg p) :=
  polyNoConst_polyScale (-1) p hp

private theorem polyNoConst_polySub (p q : Poly) (hp : polyNoConst p) (hq : polyNoConst q) :
    polyNoConst (polySub p q) :=
  polyNoConst_polyAdd p (polyNeg q) hp (polyNoConst_polyNeg q hq)

private theorem mergeMonFuel_length (fuel : Nat) (m1 m2 : List Nat)
    (hf : m1.length + m2.length ≤ fuel) :
    (mergeMonFuel fuel m1 m2).length = m1.length + m2.length := by
  induction fuel generalizing m1 m2 with
  | zero =>
    have h1 : m1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : m2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; rfl
  | succ f ih =>
    cases m1 with
    | nil => simp [mergeMonFuel]
    | cons a as =>
      cases m2 with
      | nil => simp [mergeMonFuel]
      | cons b bs =>
        simp only [mergeMonFuel]
        split
        · simp only [List.length_cons]
          rw [ih as (b :: bs) (by simp at hf ⊢; omega)]
          simp; omega
        · simp only [List.length_cons]
          rw [ih (a :: as) bs (by simp at hf ⊢; omega)]
          simp; omega

private theorem mergeMon_ne_nil (m1 m2 : List Nat) (h1 : m1 ≠ []) :
    mergeMon m1 m2 ≠ [] := by
  intro hz
  have hlen := mergeMonFuel_length (m1.length + m2.length) m1 m2 (Nat.le_refl _)
  change (mergeMon m1 m2).length = m1.length + m2.length at hlen
  rw [hz] at hlen
  cases m1 with
  | nil => exact h1 rfl
  | cons _ _ => simp at hlen; omega

private theorem polyNoConst_polyMul_inner (m1 : List Nat) (c1 : Int) (acc q : Poly)
    (hm1 : m1 ≠ []) (hacc : polyNoConst acc) (hq : polyNoConst q) :
    polyNoConst (q.foldl (fun a t2 => insertTerm (mergeMon m1 t2.1) (c1 * t2.2) a) acc) := by
  induction q generalizing acc with
  | nil => exact hacc
  | cons t2 ts ih =>
    simp only [List.foldl_cons]
    exact ih _ (polyNoConst_insertTerm _ _ acc (mergeMon_ne_nil m1 t2.1 hm1) hacc)
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))

private theorem polyNoConst_polyMul_outer (acc p q : Poly)
    (hacc : polyNoConst acc) (hp : polyNoConst p) (hq : polyNoConst q) :
    polyNoConst (p.foldl (fun a t1 =>
      q.foldl (fun a2 t2 => insertTerm (mergeMon t1.1 t2.1) (t1.2 * t2.2) a2) a) acc) := by
  induction p generalizing acc with
  | nil => exact hacc
  | cons t1 ts ih =>
    simp only [List.foldl_cons]
    have hm1 : t1.1 ≠ [] := hp t1 (List.mem_cons_self _ _)
    exact ih _ (polyNoConst_polyMul_inner t1.1 t1.2 acc q hm1 hacc hq)
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))

private theorem polyNoConst_polyMul (p q : Poly) (hp : polyNoConst p) (hq : polyNoConst q) :
    polyNoConst (polyMul p q) :=
  polyNoConst_polyMul_outer [] p q (fun _ h => by cases h) hp hq

private theorem beq_list1 (x y : Nat) : (([x] : List Nat) == [y]) = (x == y) := by
  change (x == y && true) = (x == y)
  simp

private theorem beq_list2 (x y z w : Nat) : (([x, y] : List Nat) == [z, w]) = (x == z && y == w) := by
  change (x == z && (y == w && true)) = (x == z && y == w)
  simp

private theorem mergeMon_eq_pair_lt (m1 m2 : List Nat) (u v : Nat)
    (h1 : m1 ≠ []) (h2 : m2 ≠ []) (huv : u < v) :
    (mergeMon m1 m2 == [u, v]) = ((m1 == [u] && m2 == [v]) || (m1 == [v] && m2 == [u])) := by
  cases m1 with
  | nil => exact absurd rfl h1
  | cons a as =>
    cases m2 with
    | nil => exact absurd rfl h2
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil =>
          unfold mergeMon
          simp only [List.length_singleton, mergeMonFuel]
          by_cases hab : a ≤ b
          · simp only [hab, ↓reduceIte, beq_list2, beq_list1]
            cases hau : (a == u) <;> cases hbv : (b == v) <;> cases hav : (a == v) <;> cases hbu : (b == u) <;> simp
            all_goals (try have := eq_of_beq hau)
            all_goals (try have := eq_of_beq hbv)
            all_goals (try have := eq_of_beq hav)
            all_goals (try have := eq_of_beq hbu)
            all_goals omega
          · simp only [hab, ↓reduceIte, beq_list2, beq_list1]
            cases hau : (a == u) <;> cases hbv : (b == v) <;> cases hav : (a == v) <;> cases hbu : (b == u) <;> simp
            all_goals (try have := eq_of_beq hau)
            all_goals (try have := eq_of_beq hbv)
            all_goals (try have := eq_of_beq hav)
            all_goals (try have := eq_of_beq hbu)
            all_goals omega
        | cons b' bs' =>
          have hlen := mergeMonFuel_length ([a].length + (b :: b' :: bs').length) [a] (b :: b' :: bs') (Nat.le_refl _)
          change (mergeMon [a] (b :: b' :: bs')).length = _ at hlen
          have hne : (mergeMon [a] (b :: b' :: bs') == [u, v]) = false := by
            cases hc : (mergeMon [a] (b :: b' :: bs') == [u, v])
            · rfl
            · have heq := eq_of_beq hc; rw [heq] at hlen; simp at hlen; omega
          rw [hne]; simp
      | cons a' as' =>
        have hlen := mergeMonFuel_length ((a :: a' :: as').length + (b :: bs).length) (a :: a' :: as') (b :: bs) (Nat.le_refl _)
        change (mergeMon (a :: a' :: as') (b :: bs)).length = _ at hlen
        have hne : (mergeMon (a :: a' :: as') (b :: bs) == [u, v]) = false := by
          cases hc : (mergeMon (a :: a' :: as') (b :: bs) == [u, v])
          · rfl
          · have heq := eq_of_beq hc; rw [heq] at hlen; simp at hlen; omega
        rw [hne]; simp

private theorem mergeMon_eq_pair_eq (m1 m2 : List Nat) (u : Nat)
    (h1 : m1 ≠ []) (h2 : m2 ≠ []) :
    (mergeMon m1 m2 == [u, u]) = (m1 == [u] && m2 == [u]) := by
  cases m1 with
  | nil => exact absurd rfl h1
  | cons a as =>
    cases m2 with
    | nil => exact absurd rfl h2
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil =>
          unfold mergeMon
          simp only [List.length_singleton, mergeMonFuel]
          by_cases hab : a ≤ b
          · simp only [hab, ↓reduceIte, beq_list2, beq_list1]
          · simp only [hab, ↓reduceIte, beq_list2, beq_list1, Bool.and_comm]
        | cons b' bs' =>
          have hlen := mergeMonFuel_length ([a].length + (b :: b' :: bs').length) [a] (b :: b' :: bs') (Nat.le_refl _)
          change (mergeMon [a] (b :: b' :: bs')).length = _ at hlen
          have hne : (mergeMon [a] (b :: b' :: bs') == [u, u]) = false := by
            cases hc : (mergeMon [a] (b :: b' :: bs') == [u, u])
            · rfl
            · have heq := eq_of_beq hc; rw [heq] at hlen; simp at hlen; omega
          rw [hne]; simp
      | cons a' as' =>
        have hlen := mergeMonFuel_length ((a :: a' :: as').length + (b :: bs).length) (a :: a' :: as') (b :: bs) (Nat.le_refl _)
        change (mergeMon (a :: a' :: as') (b :: bs)).length = _ at hlen
        have hne : (mergeMon (a :: a' :: as') (b :: bs) == [u, u]) = false := by
          cases hc : (mergeMon (a :: a' :: as') (b :: bs) == [u, u])
          · rfl
          · have heq := eq_of_beq hc; rw [heq] at hlen; simp at hlen; omega
        rw [hne]; simp

private theorem polyCoeff_pair_lt_polyMul_inner (u v : Nat) (huv : u < v)
    (m1 : List Nat) (c1 : Int) (acc q : Poly) (hm1 : m1 ≠ []) (hq : polyNoConst q) :
    polyCoeff [u, v] (q.foldl (fun a t2 => insertTerm (mergeMon m1 t2.1) (c1 * t2.2) a) acc) =
    polyCoeff [u, v] acc +
      (if m1 == [u] then c1 else 0) * polyCoeff [v] q +
      (if m1 == [v] then c1 else 0) * polyCoeff [u] q := by
  induction q generalizing acc with
  | nil => simp [polyCoeff]
  | cons t2 ts ih =>
    rcases t2 with ⟨m2, c2⟩
    have hm2 : m2 ≠ [] := hq (m2, c2) (List.mem_cons_self _ _)
    have hts : polyNoConst ts := fun t ht => hq t (List.mem_cons_of_mem _ ht)
    simp only [List.foldl_cons, polyCoeff]
    rw [ih _ hts, polyCoeff_insertTerm, mergeMon_eq_pair_lt m1 m2 u v hm1 hm2 huv, Int.mul_add, Int.mul_add]
    have hdisj : ¬ (m1 == [u] ∧ m1 == [v]) := by
      intro ⟨h1', h2'⟩
      have hu' := eq_of_beq h1'
      have hv' := eq_of_beq h2'
      rw [hu'] at hv'
      simp at hv'
      omega
    cases hu1 : (m1 == [u]) <;> cases hv1 : (m1 == [v])
    · simp
    · cases hu2 : (m2 == [u]) <;> simp <;> omega
    · cases hv2 : (m2 == [v]) <;> simp <;> omega
    · exact absurd ⟨hu1, hv1⟩ hdisj

private theorem polyCoeff_pair_lt_polyMul_outer (u v : Nat) (huv : u < v)
    (acc p q : Poly) (hp : polyNoConst p) (hq : polyNoConst q) :
    polyCoeff [u, v] (p.foldl (fun a t1 =>
      q.foldl (fun a2 t2 => insertTerm (mergeMon t1.1 t2.1) (t1.2 * t2.2) a2) a) acc) =
    polyCoeff [u, v] acc +
      polyCoeff [u] p * polyCoeff [v] q +
      polyCoeff [v] p * polyCoeff [u] q := by
  induction p generalizing acc with
  | nil => simp [polyCoeff]
  | cons t1 ts ih =>
    rcases t1 with ⟨m1, c1⟩
    have hm1 : m1 ≠ [] := hp (m1, c1) (List.mem_cons_self _ _)
    have hts : polyNoConst ts := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    simp only [List.foldl_cons, polyCoeff]
    rw [ih _ hts, polyCoeff_pair_lt_polyMul_inner u v huv m1 c1 acc q hm1 hq, Int.add_mul, Int.add_mul]
    omega

private theorem polyCoeff_pair_eq_polyMul_inner (u : Nat)
    (m1 : List Nat) (c1 : Int) (acc q : Poly) (hm1 : m1 ≠ []) (hq : polyNoConst q) :
    polyCoeff [u, u] (q.foldl (fun a t2 => insertTerm (mergeMon m1 t2.1) (c1 * t2.2) a) acc) =
    polyCoeff [u, u] acc + (if m1 == [u] then c1 else 0) * polyCoeff [u] q := by
  induction q generalizing acc with
  | nil => simp [polyCoeff]
  | cons t2 ts ih =>
    rcases t2 with ⟨m2, c2⟩
    have hm2 : m2 ≠ [] := hq (m2, c2) (List.mem_cons_self _ _)
    have hts : polyNoConst ts := fun t ht => hq t (List.mem_cons_of_mem _ ht)
    simp only [List.foldl_cons, polyCoeff]
    rw [ih _ hts, polyCoeff_insertTerm, mergeMon_eq_pair_eq m1 m2 u hm1 hm2, Int.mul_add]
    cases hu1 : (m1 == [u]) <;> cases hu2 : (m2 == [u]) <;> simp <;> omega

private theorem polyCoeff_pair_eq_polyMul_outer (u : Nat)
    (acc p q : Poly) (hp : polyNoConst p) (hq : polyNoConst q) :
    polyCoeff [u, u] (p.foldl (fun a t1 =>
      q.foldl (fun a2 t2 => insertTerm (mergeMon t1.1 t2.1) (t1.2 * t2.2) a2) a) acc) =
    polyCoeff [u, u] acc + polyCoeff [u] p * polyCoeff [u] q := by
  induction p generalizing acc with
  | nil => simp [polyCoeff]
  | cons t1 ts ih =>
    rcases t1 with ⟨m1, c1⟩
    have hm1 : m1 ≠ [] := hp (m1, c1) (List.mem_cons_self _ _)
    have hts : polyNoConst ts := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    simp only [List.foldl_cons, polyCoeff]
    rw [ih _ hts, polyCoeff_pair_eq_polyMul_inner u m1 c1 acc q hm1 hq, Int.add_mul]
    omega

/-- Exact symmetric quadratic coefficient of `polyMul p q` for ANY `u, v : Nat`
    whenever `p` and `q` have no constant terms (`polyNoConst`). -/
theorem symPairCoeff_polyMul (u v : Nat) (p q : Poly)
    (hp : polyNoConst p) (hq : polyNoConst q) :
    symPairCoeff u v (polyMul p q) =
    polyCoeff [u] p * polyCoeff [v] q + polyCoeff [v] p * polyCoeff [u] q := by
  unfold symPairCoeff polyMul
  by_cases huv : u < v
  · simp only [huv, ↓reduceIte]
    rw [polyCoeff_pair_lt_polyMul_outer u v huv [] p q hp hq]
    simp [polyCoeff]
  · simp only [huv, ↓reduceIte]
    by_cases hvu : v < u
    · simp only [hvu, ↓reduceIte]
      rw [polyCoeff_pair_lt_polyMul_outer v u hvu [] p q hp hq]
      simp [polyCoeff]
      omega
    · have heq : u = v := by omega
      subst heq
      simp only [hvu, ↓reduceIte]
      rw [polyCoeff_pair_eq_polyMul_outer u [] p q hp hq]
      simp [polyCoeff]
      omega

/-- Span of a polynomial's degree-2 symmetric bilinear part over a list of
    multiplication factor pairs `(pa, pb)`. -/
def InMulPairSpan (pairs : List (Poly × Poly)) (q : Poly) : Prop :=
  ∃ c : Nat → Int, ∀ u v : Nat,
    symPairCoeff u v q =
      finSum pairs.length (fun t =>
        let pr := pairs.getD t ([], [])
        c t * (polyCoeff [u] pr.1 * polyCoeff [v] pr.2 + polyCoeff [v] pr.1 * polyCoeff [u] pr.2))

private theorem inMulPairSpan_append_one (pairs : List (Poly × Poly)) (pr : Poly × Poly)
    (q : Poly) (hq : InMulPairSpan pairs q) :
    InMulPairSpan (pairs ++ [pr]) q := by
  rcases hq with ⟨c, hc⟩
  refine ⟨fun t => if t < pairs.length then c t else 0, ?_⟩
  intro u v
  rw [hc u v]
  simp only [List.length_append, List.length_singleton, finSum]
  have hnot : ¬ (pairs.length < pairs.length) := by omega
  simp only [hnot, ↓reduceIte, Int.zero_mul, Int.add_zero]
  apply finSum_congr
  intro t ht
  simp only [ht, ↓reduceIte, getD_append_left pairs [pr] t ([], []) ht]

private theorem symEvalArithOps_deg2_mul_span
    (ops : List ArithOp) (polys : List Poly) (pairs : List (Poly × Poly))
    (hnc : ∀ q ∈ polys, polyNoConst q)
    (hspan : ∀ q ∈ polys, InMulPairSpan pairs q) :
    ∀ spolys, symEvalArithOps polys ops = some spolys →
      ∃ pairs' : List (Poly × Poly),
        pairs'.length = pairs.length + arithMulCount ops ∧
        (∀ q ∈ spolys, polyNoConst q) ∧
        (∀ q ∈ spolys, InMulPairSpan pairs' q) := by
  induction ops generalizing polys pairs with
  | nil =>
    intro spolys hs
    simp only [symEvalArithOps, Option.some.injEq] at hs
    subst hs
    exact ⟨pairs, by simp [arithMulCount], hnc, hspan⟩
  | cons op rest ih =>
    intro spolys hs
    simp only [symEvalArithOps] at hs
    cases hop : symEvalArithOp polys op with
    | none => rw [hop] at hs; cases hs
    | some pnew =>
      rw [hop] at hs
      cases op with
      | add l r =>
        simp only [symEvalArithOp] at hop
        cases hl : polys[l]? with
        | none => rw [hl] at hop; cases hop
        | some pa =>
          rw [hl] at hop
          cases hr : polys[r]? with
          | none => rw [hr] at hop; cases hop
          | some pb =>
            rw [hr, Option.some.injEq] at hop; subst hop
            have hnca := hnc pa (mem_of_getElem?_eq_some' hl)
            have hncb := hnc pb (mem_of_getElem?_eq_some' hr)
            have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hl)
            have ⟨cb, hcb⟩ := hspan pb (mem_of_getElem?_eq_some' hr)
            have hnc' : ∀ q ∈ polys ++ [polyAdd pa pb], polyNoConst q := by
              intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hnc q h1
              · exact polyNoConst_polyAdd pa pb hnca hncb
            have hspan' : ∀ q ∈ polys ++ [polyAdd pa pb], InMulPairSpan pairs q := by
              intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hspan q h1
              · refine ⟨fun t => ca t + cb t, ?_⟩
                intro u v
                rw [symPairCoeff_polyAdd, hca u v, hcb u v, ← finSum_add]
                apply finSum_congr; intro t _; rw [Int.add_mul]
            obtain ⟨ps', hlen, hnc_f, hsp_f⟩ := ih (polys ++ [polyAdd pa pb]) pairs hnc' hspan' spolys hs
            exact ⟨ps', by simpa [arithMulCount] using hlen, hnc_f, hsp_f⟩
      | sub l r =>
        simp only [symEvalArithOp] at hop
        cases hl : polys[l]? with
        | none => rw [hl] at hop; cases hop
        | some pa =>
          rw [hl] at hop
          cases hr : polys[r]? with
          | none => rw [hr] at hop; cases hop
          | some pb =>
            rw [hr, Option.some.injEq] at hop; subst hop
            have hnca := hnc pa (mem_of_getElem?_eq_some' hl)
            have hncb := hnc pb (mem_of_getElem?_eq_some' hr)
            have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hl)
            have ⟨cb, hcb⟩ := hspan pb (mem_of_getElem?_eq_some' hr)
            have hnc' : ∀ q ∈ polys ++ [polySub pa pb], polyNoConst q := by
              intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hnc q h1
              · exact polyNoConst_polySub pa pb hnca hncb
            have hspan' : ∀ q ∈ polys ++ [polySub pa pb], InMulPairSpan pairs q := by
              intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hspan q h1
              · refine ⟨fun t => ca t - cb t, ?_⟩
                intro u v
                rw [symPairCoeff_polySub, hca u v, hcb u v, ← finSum_sub]
                apply finSum_congr; intro t _; rw [Int.sub_mul]
            obtain ⟨ps', hlen, hnc_f, hsp_f⟩ := ih (polys ++ [polySub pa pb]) pairs hnc' hspan' spolys hs
            exact ⟨ps', by simpa [arithMulCount] using hlen, hnc_f, hsp_f⟩
      | neg s =>
        simp only [symEvalArithOp] at hop
        cases hs' : polys[s]? with
        | none => rw [hs'] at hop; cases hop
        | some pa =>
          rw [hs', Option.some.injEq] at hop; subst hop
          have hnca := hnc pa (mem_of_getElem?_eq_some' hs')
          have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hs')
          have hnc' : ∀ q ∈ polys ++ [polyNeg pa], polyNoConst q := by
            intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact hnc q h1
            · exact polyNoConst_polyNeg pa hnca
          have hspan' : ∀ q ∈ polys ++ [polyNeg pa], InMulPairSpan pairs q := by
            intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact hspan q h1
            · refine ⟨fun t => -(ca t), ?_⟩
              intro u v
              rw [symPairCoeff_polyNeg, hca u v, ← finSum_neg]
              apply finSum_congr; intro t _; rw [Int.neg_mul]
          obtain ⟨ps', hlen, hnc_f, hsp_f⟩ := ih (polys ++ [polyNeg pa]) pairs hnc' hspan' spolys hs
          exact ⟨ps', by simpa [arithMulCount] using hlen, hnc_f, hsp_f⟩
      | scale coeff s =>
        simp only [symEvalArithOp] at hop
        cases hs' : polys[s]? with
        | none => rw [hs'] at hop; cases hop
        | some pa =>
          rw [hs', Option.some.injEq] at hop; subst hop
          have hnca := hnc pa (mem_of_getElem?_eq_some' hs')
          have ⟨ca, hca⟩ := hspan pa (mem_of_getElem?_eq_some' hs')
          have hnc' : ∀ q ∈ polys ++ [polyScale coeff pa], polyNoConst q := by
            intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact hnc q h1
            · exact polyNoConst_polyScale coeff pa hnca
          have hspan' : ∀ q ∈ polys ++ [polyScale coeff pa], InMulPairSpan pairs q := by
            intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact hspan q h1
            · refine ⟨fun t => coeff * ca t, ?_⟩
              intro u v
              rw [symPairCoeff_polyScale, hca u v, ← finSum_mul_left]
              apply finSum_congr; intro t _; rw [Int.mul_assoc]
          obtain ⟨ps', hlen, hnc_f, hsp_f⟩ := ih (polys ++ [polyScale coeff pa]) pairs hnc' hspan' spolys hs
          exact ⟨ps', by simpa [arithMulCount] using hlen, hnc_f, hsp_f⟩
      | mul l r =>
        simp only [symEvalArithOp] at hop
        cases hl : polys[l]? with
        | none => rw [hl] at hop; cases hop
        | some pa =>
          rw [hl] at hop
          cases hr : polys[r]? with
          | none => rw [hr] at hop; cases hop
          | some pb =>
            rw [hr, Option.some.injEq] at hop; subst hop
            have hnca := hnc pa (mem_of_getElem?_eq_some' hl)
            have hncb := hnc pb (mem_of_getElem?_eq_some' hr)
            have hnc' : ∀ q ∈ polys ++ [polyMul pa pb], polyNoConst q := by
              intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact hnc q h1
              · exact polyNoConst_polyMul pa pb hnca hncb
            have hspan' : ∀ q ∈ polys ++ [polyMul pa pb], InMulPairSpan (pairs ++ [(pa, pb)]) q := by
              intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h1 | rfl
              · exact inMulPairSpan_append_one pairs (pa, pb) q (hspan q h1)
              · refine ⟨fun t => if t = pairs.length then 1 else 0, ?_⟩
                intro u v
                rw [symPairCoeff_polyMul u v pa pb hnca hncb]
                simp only [List.length_append, List.length_singleton, finSum, ↓reduceIte, Int.one_mul,
                  getD_append_singleton_eq]
                have hz : finSum pairs.length (fun t =>
                    (if t = pairs.length then (1 : Int) else 0) *
                      (polyCoeff [u] ((pairs ++ [(pa, pb)]).getD t ([], [])).1 *
                       polyCoeff [v] ((pairs ++ [(pa, pb)]).getD t ([], [])).2 +
                       polyCoeff [v] ((pairs ++ [(pa, pb)]).getD t ([], [])).1 *
                       polyCoeff [u] ((pairs ++ [(pa, pb)]).getD t ([], [])).2)) = 0 := by
                  apply finSum_zero
                  intro t ht
                  have hne : ¬ (t = pairs.length) := by omega
                  simp [hne]
                rw [hz, Int.zero_add]
            obtain ⟨ps', hlen, hnc_f, hsp_f⟩ := ih (polys ++ [polyMul pa pb]) (pairs ++ [(pa, pb)]) hnc' hspan' spolys hs
            refine ⟨ps', ?_, hnc_f, hsp_f⟩
            simp only [List.length_append, List.length_singleton, arithMulCount] at hlen ⊢
            omega

-- Fraction-free finite linear algebra helpers for the quadratic-vanishing theorem

private def finProd : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | k + 1, f => finProd k f * f k

private theorem finProd_ne_zero (k : Nat) (f : Nat → Int)
    (h : ∀ t, t < k → f t ≠ 0) : finProd k f ≠ 0 := by
  induction k with
  | zero => show (1 : Int) ≠ 0; decide
  | succ m ih =>
    simp only [finProd]
    exact int_mul_ne_zero (ih (fun t ht => h t (by omega))) (h m (by omega))

private def finProdSkip (k skip : Nat) (f : Nat → Int) : Int :=
  match k with
  | 0 => 1
  | m + 1 => finProdSkip m skip f * (if m = skip then 1 else f m)

private theorem finProdSkip_mul_eq (k skip : Nat) (hskip : skip < k) (f : Nat → Int) :
    finProdSkip k skip f * f skip = finProd k f := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases heq : m = skip
    · subst heq
      simp only [finProdSkip, finProd, ↓reduceIte, Int.mul_one]
      have hsame : ∀ (n : Nat), n ≤ m → finProdSkip n m f = finProd n f := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ l ihl =>
          intro hle
          simp only [finProdSkip, finProd]
          have hne : ¬ (l = m) := by omega
          simp only [hne, ↓reduceIte, ihl (by omega)]
      rw [hsame m (Nat.le_refl m)]
    · have hlt : skip < m := by omega
      simp only [finProdSkip, finProd, heq, ↓reduceIte]
      rw [Int.mul_assoc, Int.mul_comm (f m) (f skip), ← Int.mul_assoc, ih hlt]

private theorem finSum_indicator (n p : Nat) (hp : p < n) (u : Nat → Int) (c : Int) :
    finSum n (fun j => u j * (if j = p then c else 0)) = u p * c := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [finSum]
    by_cases hmp : m = p
    · subst hmp
      simp only [↓reduceIte]
      have hz : finSum m (fun j => u j * (if j = m then c else 0)) = 0 := by
        apply finSum_zero; intro j hj
        have hne : ¬ (j = m) := by omega
        simp [hne]
      rw [hz, Int.zero_add]
    · have hlt : p < m := by omega
      simp only [hmp, ↓reduceIte, Int.mul_zero, Int.add_zero]
      exact ih hlt

private theorem finSum_yStar (n p : Nat) (hp : p < n) (a : Int)
    (Ak u y : Nat → Int) :
    let Sk := finSum n (fun j => Ak j * y j)
    let yStar : Nat → Int := fun j => if j = p then a * y p - Sk else a * y j
    finSum n (fun j => u j * yStar j) =
    finSum n (fun j => (a * u j - u p * Ak j) * y j) := by
  intro Sk yStar
  have hsplit : (fun j => u j * yStar j) =
      (fun j => a * (u j * y j) - u j * (if j = p then Sk else 0)) := by
    funext j
    simp only [yStar]
    by_cases hjp : j = p
    · subst hjp; simp [Int.mul_sub]; rw [← Int.mul_assoc, Int.mul_comm (u j) a, Int.mul_assoc]
    · simp [hjp]; rw [← Int.mul_assoc, Int.mul_comm (u j) a, Int.mul_assoc]
  rw [hsplit, finSum_sub, finSum_mul_left, finSum_indicator n p hp u Sk]
  have hrhs : (fun j => (a * u j - u p * Ak j) * y j) =
      (fun j => a * (u j * y j) - u p * (Ak j * y j)) := by
    funext j; rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  rw [hrhs, finSum_sub, finSum_mul_left, finSum_mul_left]

/-- **Fraction-Free Kernel-Containment Implies Span (`ker_subset_implies_span`)**:
    If `⋂_{t < m} ker(A_t) ⊆ ker(v)` over `ℤ^n`, then there exist `D ≠ 0` and
    `α_0, ..., α_{m-1} ∈ ℤ` such that `D · v = ∑_{t < m} α_t · A_t` on `0..n-1`. -/
theorem ker_subset_implies_span (m n : Nat) :
    ∀ (A : Nat → Nat → Int) (v : Nat → Int),
      (∀ y : Nat → Int,
        (∀ t, t < m → finSum n (fun j => A t j * y j) = 0) →
        finSum n (fun j => v j * y j) = 0) →
      ∃ (D : Int) (α : Nat → Int), D ≠ 0 ∧
        ∀ j, j < n → D * v j = finSum m (fun t => α t * A t j) := by
  induction m with
  | zero =>
    intro A v hker
    refine ⟨1, fun _ => 0, by decide, ?_⟩
    intro j hj
    have hv := hker (fun i => if i = j then 1 else 0) (fun _ ht => by omega)
    rw [finSum_indicator n j hj v 1, Int.mul_one] at hv
    simp [finSum, hv]
  | succ k ih =>
    intro A v hker
    by_cases hall0 : ∀ j, j < n → A k j = 0
    · have hker' : ∀ y : Nat → Int,
          (∀ t, t < k → finSum n (fun j => A t j * y j) = 0) →
          finSum n (fun j => v j * y j) = 0 := by
        intro y hy
        apply hker y
        intro t ht
        by_cases htk : t < k
        · exact hy t htk
        · have heq : t = k := by omega
          subst heq
          apply finSum_zero
          intro j hj
          rw [hall0 j hj, Int.zero_mul]
      obtain ⟨D, α, hD, hspan⟩ := ih A v hker'
      refine ⟨D, fun t => if t < k then α t else 0, hD, ?_⟩
      intro j hj
      simp only [finSum]
      have hnot : ¬ (k < k) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_mul, Int.add_zero]
      rw [hspan j hj]
      apply finSum_congr
      intro t ht
      simp [ht]
    · have hexp : ∃ p, p < n ∧ A k p ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hall0
        intro j hj
        apply Classical.byContradiction
        intro hne
        exact hno ⟨j, hj, hne⟩
      obtain ⟨p, hp, ha⟩ := hexp
      let a := A k p
      let A' : Nat → Nat → Int := fun t j => a * A t j - A t p * A k j
      let v' : Nat → Int := fun j => a * v j - v p * A k j
      have hker' : ∀ y : Nat → Int,
          (∀ t, t < k → finSum n (fun j => A' t j * y j) = 0) →
          finSum n (fun j => v' j * y j) = 0 := by
        intro y hy
        let Sk := finSum n (fun j => A k j * y j)
        let yStar : Nat → Int := fun j => if j = p then a * y p - Sk else a * y j
        have hyStar : ∀ t, t < k + 1 → finSum n (fun j => A t j * yStar j) = 0 := by
          intro t ht
          have hys := finSum_yStar n p hp a (A k) (A t) y
          change finSum n (fun j => A t j * yStar j) =
            finSum n (fun j => (a * A t j - A t p * A k j) * y j) at hys
          rw [hys]
          by_cases htk : t < k
          · exact hy t htk
          · have heq : t = k := by omega
            subst heq
            apply finSum_zero
            intro j _
            change (a * A t j - a * A t j) * y j = 0
            have hz : a * A t j - a * A t j = 0 := by omega
            rw [hz, Int.zero_mul]
        have hvStar := hker yStar hyStar
        have hysv := finSum_yStar n p hp a (A k) v y
        change finSum n (fun j => v j * yStar j) = finSum n (fun j => v' j * y j) at hysv
        rw [← hysv]
        exact hvStar
      obtain ⟨D', α', hD', hspan'⟩ := ih A' v' hker'
      let D := D' * a
      let αk := D' * v p - finSum k (fun t => α' t * A t p)
      let α : Nat → Int := fun t => if t < k then α' t * a else αk
      refine ⟨D, α, int_mul_ne_zero hD' ha, ?_⟩
      intro j hj
      have hsp := hspan' j hj
      have hsum_exp : finSum k (fun t => α' t * A' t j) =
          finSum k (fun t => (α' t * a) * A t j) -
          finSum k (fun t => α' t * A t p) * A k j := by
        have hpt : (fun t => α' t * A' t j) =
            (fun t => (α' t * a) * A t j - (α' t * A t p) * A k j) := by
          funext t
          simp only [A', Int.mul_sub, Int.mul_assoc]
        rw [hpt, finSum_sub, finSum_mul_right]
      simp only [v', Int.mul_sub] at hsp
      rw [hsum_exp] at hsp
      simp only [finSum]
      have hnot : ¬ (k < k) := by omega
      have hpre : finSum k (fun t => α t * A t j) = finSum k (fun t => (α' t * a) * A t j) := by
        apply finSum_congr; intro t ht; simp [α, ht]
      rw [hpre]
      simp only [α, hnot, ↓reduceIte, αk, D, Int.sub_mul]
      have h1 : D' * (a * v j) = D' * a * v j := (Int.mul_assoc D' a (v j)).symm
      have h2 : D' * (v p * A k j) = D' * v p * A k j := (Int.mul_assoc D' (v p) (A k j)).symm
      rw [h1, h2] at hsp
      omega

/-- A subspace over `ℤ` cannot be covered by the union of two proper kernels:
    if `∀ y ∈ H, f(y) = 0 ∨ g(y) = 0` for linear `f, g` and subspace `H`, then
    either `∀ y ∈ H, f(y) = 0` or `∀ y ∈ H, g(y) = 0`. -/
private theorem linear_union_dichotomy (m n : Nat) (A : Nat → Nat → Int) (u v : Nat → Int)
    (h : ∀ y : Nat → Int,
      (∀ t, t < m → finSum n (fun j => A t j * y j) = 0) →
      finSum n (fun j => u j * y j) = 0 ∨ finSum n (fun j => v j * y j) = 0) :
    (∀ y : Nat → Int, (∀ t, t < m → finSum n (fun j => A t j * y j) = 0) →
      finSum n (fun j => u j * y j) = 0) ∨
    (∀ y : Nat → Int, (∀ t, t < m → finSum n (fun j => A t j * y j) = 0) →
      finSum n (fun j => v j * y j) = 0) := by
  apply Classical.byContradiction
  intro hboth
  have h1 : ∃ y1 : Nat → Int, (∀ t, t < m → finSum n (fun j => A t j * y1 j) = 0) ∧
      finSum n (fun j => u j * y1 j) ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hboth; left
    intro y hy; apply Classical.byContradiction; intro hne; exact hno ⟨y, hy, hne⟩
  have h2 : ∃ y2 : Nat → Int, (∀ t, t < m → finSum n (fun j => A t j * y2 j) = 0) ∧
      finSum n (fun j => v j * y2 j) ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hboth; right
    intro y hy; apply Classical.byContradiction; intro hne; exact hno ⟨y, hy, hne⟩
  obtain ⟨y1, hy1H, hy1u⟩ := h1
  obtain ⟨y2, hy2H, hy2v⟩ := h2
  have hy1v : finSum n (fun j => v j * y1 j) = 0 := by
    rcases h y1 hy1H with hu0 | hv0
    · exact absurd hu0 hy1u
    · exact hv0
  have hy2u : finSum n (fun j => u j * y2 j) = 0 := by
    rcases h y2 hy2H with hu0 | hv0
    · exact hu0
    · exact absurd hv0 hy2v
  let y12 : Nat → Int := fun j => y1 j + y2 j
  have hy12H : ∀ t, t < m → finSum n (fun j => A t j * y12 j) = 0 := by
    intro t ht
    have heq : (fun j => A t j * y12 j) = (fun j => A t j * y1 j + A t j * y2 j) := by
      funext j; simp [y12, Int.mul_add]
    rw [heq, finSum_add, hy1H t ht, hy2H t ht]; rfl
  have hu12 : finSum n (fun j => u j * y12 j) = finSum n (fun j => u j * y1 j) := by
    have heq : (fun j => u j * y12 j) = (fun j => u j * y1 j + u j * y2 j) := by
      funext j; simp [y12, Int.mul_add]
    rw [heq, finSum_add, hy2u, Int.add_zero]
  have hv12 : finSum n (fun j => v j * y12 j) = finSum n (fun j => v j * y2 j) := by
    have heq : (fun j => v j * y12 j) = (fun j => v j * y1 j + v j * y2 j) := by
      funext j; simp [y12, Int.mul_add]
    rw [heq, finSum_add, hy1v, Int.zero_add]
  rcases h y12 hy12H with hu0 | hv0
  · rw [hu12] at hu0; exact hy1u hu0
  · rw [hv12] at hv0; exact hy2v hv0

/-- **Quadratic-Vanishing Span Bound (`quad_vanish_span`)**:
    If `∑_{t=0}^{q-1} lam_t · A_t(y) · B_t(y) = 0` for all `y ∈ ℤ^n` with every
    `lam_t ≠ 0`, then ALL `2q` linear forms `{A_0, ..., A_{q-1}, B_0, ..., B_{q-1}}`
    lie in the span of at most `q` vectors `G_0, ..., G_{q-1}` (with common nonzero
    integer denominator `D ≠ 0`)! -/
theorem quad_vanish_span (q n : Nat) :
    ∀ (lam : Nat → Int) (A B : Nat → Nat → Int),
      (∀ t, t < q → lam t ≠ 0) →
      (∀ y : Nat → Int,
        finSum q (fun t => lam t * finSum n (fun j => A t j * y j) *
          finSum n (fun j => B t j * y j)) = 0) →
      ∃ (G : Nat → Nat → Int) (D : Int) (cA cB : Nat → Nat → Int),
        D ≠ 0 ∧
        (∀ t j, t < q → j < n → D * A t j = finSum q (fun s => cA t s * G s j)) ∧
        (∀ t j, t < q → j < n → D * B t j = finSum q (fun s => cB t s * G s j)) := by
  induction q with
  | zero =>
    intro _ _ _ _ _
    exact ⟨fun _ _ => 0, 1, fun _ _ => 0, fun _ _ => 0, by decide,
      fun _ _ h _ => by omega, fun _ _ h _ => by omega⟩
  | succ m ih =>
    intro lam A B hlam hquad
    have hdich_raw : ∀ y : Nat → Int,
        (∀ t, t < m → finSum n (fun j => A t j * y j) = 0) →
        finSum n (fun j => A m j * y j) = 0 ∨ finSum n (fun j => B m j * y j) = 0 := by
      intro y hy
      have hq0 := hquad y
      simp only [finSum] at hq0
      have hpre : finSum m (fun t => lam t * finSum n (fun j => A t j * y j) *
          finSum n (fun j => B t j * y j)) = 0 := by
        apply finSum_zero
        intro t ht
        rw [hy t ht, Int.mul_zero, Int.zero_mul]
      rw [hpre, Int.zero_add] at hq0
      have hlm : lam m ≠ 0 := hlam m (by omega)
      by_cases ha : finSum n (fun j => A m j * y j) = 0
      · left; exact ha
      · right
        apply Classical.byContradiction
        intro hb
        exact int_mul_ne_zero (int_mul_ne_zero hlm ha) hb hq0
    -- Helper that finishes once one of `A m`, `B m` (called `U`, with partner `V`) vanishes on `⋂_{t<m} ker A_t`
    have hstep : ∀ (U V : Nat → Int),
        (∀ y : Nat → Int,
          (∀ t, t < m → finSum n (fun j => A t j * y j) = 0) →
          finSum n (fun j => U j * y j) = 0) →
        (∀ y : Nat → Int,
          finSum m (fun t => lam t * finSum n (fun j => A t j * y j) * finSum n (fun j => B t j * y j)) +
          lam m * finSum n (fun j => U j * y j) * finSum n (fun j => V j * y j) = 0) →
        ∃ (G : Nat → Nat → Int) (D : Int) (cA cB : Nat → Nat → Int) (cU cV : Nat → Int),
          D ≠ 0 ∧
          (∀ t j, t < m → j < n → D * A t j = finSum (m + 1) (fun s => cA t s * G s j)) ∧
          (∀ t j, t < m → j < n → D * B t j = finSum (m + 1) (fun s => cB t s * G s j)) ∧
          (∀ j, j < n → D * U j = finSum (m + 1) (fun s => cU s * G s j)) ∧
          (∀ j, j < n → D * V j = finSum (m + 1) (fun s => cV s * G s j)) := by
      intro U V hUker hqUV
      obtain ⟨D0, α, hD0, hUspan⟩ := ker_subset_implies_span m n A U hUker
      let B' : Nat → Nat → Int := fun t j => D0 * lam t * B t j + lam m * α t * V j
      have hquad' : ∀ y : Nat → Int,
          finSum m (fun t => (1 : Int) * finSum n (fun j => A t j * y j) *
            finSum n (fun j => B' t j * y j)) = 0 := by
        intro y
        have hUy : D0 * finSum n (fun j => U j * y j) =
            finSum m (fun t => α t * finSum n (fun j => A t j * y j)) := by
          calc
            D0 * finSum n (fun j => U j * y j)
                = finSum n (fun j => (D0 * U j) * y j) := by
                  rw [← finSum_mul_left]; apply finSum_congr; intro j _; rw [Int.mul_assoc]
            _ = finSum n (fun j => finSum m (fun t => α t * A t j) * y j) := by
                  apply finSum_congr; intro j hj; rw [hUspan j hj]
            _ = finSum n (fun j => finSum m (fun t => α t * (A t j * y j))) := by
                  apply finSum_congr; intro j _
                  rw [← finSum_mul_right]; apply finSum_congr; intro t _; rw [Int.mul_assoc]
            _ = finSum m (fun t => finSum n (fun j => α t * (A t j * y j))) :=
                  finSum_swap_order n m _
            _ = finSum m (fun t => α t * finSum n (fun j => A t j * y j)) := by
                  apply finSum_congr; intro t _; rw [finSum_mul_left]
        have hB'y : ∀ t, finSum n (fun j => B' t j * y j) =
            D0 * lam t * finSum n (fun j => B t j * y j) +
            lam m * α t * finSum n (fun j => V j * y j) := by
          intro t
          have hpt : (fun j => B' t j * y j) =
              (fun j => (D0 * lam t) * (B t j * y j) + (lam m * α t) * (V j * y j)) := by
            funext j; simp only [B', Int.add_mul, Int.mul_assoc]
          rw [hpt, finSum_add, finSum_mul_left, finSum_mul_left]
        have hsum_eq : finSum m (fun t => (1 : Int) * finSum n (fun j => A t j * y j) *
            finSum n (fun j => B' t j * y j)) =
            D0 * (finSum m (fun t => lam t * finSum n (fun j => A t j * y j) *
              finSum n (fun j => B t j * y j)) +
              lam m * finSum n (fun j => U j * y j) * finSum n (fun j => V j * y j)) := by
          have hexp : (fun t => (1 : Int) * finSum n (fun j => A t j * y j) *
              finSum n (fun j => B' t j * y j)) =
              (fun t =>
                D0 * (lam t * finSum n (fun j => A t j * y j) * finSum n (fun j => B t j * y j)) +
                (α t * finSum n (fun j => A t j * y j)) * (lam m * finSum n (fun j => V j * y j))) := by
            funext t
            rw [Int.one_mul, hB'y t, Int.mul_add]
            have t1 : finSum n (fun j => A t j * y j) * (D0 * lam t * finSum n (fun j => B t j * y j)) =
                D0 * (lam t * finSum n (fun j => A t j * y j) * finSum n (fun j => B t j * y j)) := by
              rw [Int.mul_comm (finSum n (fun j => A t j * y j)) (D0 * lam t * _),
                  Int.mul_assoc (D0 * lam t) _ _, Int.mul_assoc D0 (lam t) _,
                  Int.mul_comm (finSum n (fun j => B t j * y j)) (finSum n (fun j => A t j * y j)),
                  ← Int.mul_assoc (lam t) _ _]
            have t2 : finSum n (fun j => A t j * y j) * (lam m * α t * finSum n (fun j => V j * y j)) =
                (α t * finSum n (fun j => A t j * y j)) * (lam m * finSum n (fun j => V j * y j)) := by
              rw [← Int.mul_assoc, ← Int.mul_assoc (finSum n (fun j => A t j * y j)) (lam m) (α t),
                  Int.mul_comm (finSum n (fun j => A t j * y j)) (lam m),
                  Int.mul_assoc (lam m) (finSum n (fun j => A t j * y j)) (α t),
                  Int.mul_comm (finSum n (fun j => A t j * y j)) (α t),
                  ← Int.mul_assoc (lam m) (α t) (finSum n (fun j => A t j * y j)),
                  Int.mul_comm (lam m) (α t),
                  Int.mul_assoc (α t) (lam m) (finSum n (fun j => A t j * y j)),
                  Int.mul_comm (lam m) (finSum n (fun j => A t j * y j)),
                  ← Int.mul_assoc (α t) (finSum n (fun j => A t j * y j)) (lam m),
                  Int.mul_assoc (α t * finSum n (fun j => A t j * y j)) (lam m) _]
            rw [t1, t2]
          rw [hexp, finSum_add, finSum_mul_left, finSum_mul_right, ← hUy, Int.mul_add]
          have t3 : D0 * finSum n (fun j => U j * y j) * (lam m * finSum n (fun j => V j * y j)) =
              D0 * (lam m * finSum n (fun j => U j * y j) * finSum n (fun j => V j * y j)) := by
            rw [Int.mul_assoc D0 _ _, ← Int.mul_assoc (finSum n (fun j => U j * y j)) (lam m) _,
                Int.mul_comm (finSum n (fun j => U j * y j)) (lam m)]
          rw [t3]
        rw [hsum_eq, hqUV y, Int.mul_zero]
      obtain ⟨G', D', cA', cB', hD', hspA', hspB'⟩ :=
        ih (fun _ => 1) A B' (fun _ _ => show (1 : Int) ≠ 0 by decide) hquad'
      let fD : Nat → Int := fun t => D0 * lam t
      have hfD : ∀ t, t < m → fD t ≠ 0 := fun t ht => int_mul_ne_zero hD0 (hlam t (by omega))
      let Plam := finProd m fD
      have hPlam : Plam ≠ 0 := finProd_ne_zero m fD hfD
      let D := D' * D0 * Plam
      have hD : D ≠ 0 := int_mul_ne_zero (int_mul_ne_zero hD' hD0) hPlam
      let G : Nat → Nat → Int := fun s j => if s < m then G' s j else V j
      let cA : Nat → Nat → Int := fun t s => if s < m then (D0 * Plam) * cA' t s else 0
      let cB : Nat → Nat → Int := fun t s =>
        let mult := D0 * finProdSkip m t fD
        if s < m then mult * cB' t s else -(mult * (D' * lam m * α t))
      let cU : Nat → Int := fun s =>
        if s < m then Plam * finSum m (fun t => α t * cA' t s) else 0
      let cV : Nat → Int := fun s => if s = m then D else 0
      refine ⟨G, D, cA, cB, cU, cV, hD, ?_, ?_, ?_, ?_⟩
      · intro t j ht hj
        simp only [finSum]
        have hnot : ¬ (m < m) := by omega
        simp only [cA, hnot, ↓reduceIte, Int.zero_mul, Int.add_zero]
        have hpre : finSum m (fun s => (if s < m then (D0 * Plam) * cA' t s else 0) * G s j) =
            (D0 * Plam) * finSum m (fun s => cA' t s * G' s j) := by
          rw [← finSum_mul_left]; apply finSum_congr; intro s hs
          simp only [hs, ↓reduceIte, G, Int.mul_assoc]
        rw [hpre, ← hspA' t j ht hj]
        simp only [D]
        rw [Int.mul_comm (D0 * Plam) (D' * A t j), Int.mul_assoc D' (A t j) (D0 * Plam),
            Int.mul_comm (A t j) (D0 * Plam), ← Int.mul_assoc D' (D0 * Plam) (A t j),
            ← Int.mul_assoc D' D0 Plam]
      · intro t j ht hj
        let mult := D0 * finProdSkip m t fD
        have hmult : mult * fD t = D0 * Plam := by
          simp only [mult, Int.mul_assoc, finProdSkip_mul_eq m t ht fD, Plam]
        have hB'j := hspB' t j ht hj
        simp only [B', Int.mul_add] at hB'j
        -- D' * (D0 * lam t * B t j) = finSum m (cB' t s * G' s j) - D' * (lam m * α t * V j)
        have hB1 : D' * fD t * B t j =
            finSum m (fun s => cB' t s * G' s j) - (D' * lam m * α t) * V j := by
          have e1 : D' * (D0 * lam t * B t j) = D' * fD t * B t j := by
            simp only [fD, Int.mul_assoc]
          have e2 : D' * (lam m * α t * V j) = (D' * lam m * α t) * V j := by
            rw [← Int.mul_assoc D' (lam m * α t) (V j), ← Int.mul_assoc D' (lam m) (α t)]
          rw [e1, e2] at hB'j
          omega
        simp only [finSum]
        have hnot : ¬ (m < m) := by omega
        have hpre : finSum m (fun s => cB t s * G s j) =
            mult * finSum m (fun s => cB' t s * G' s j) := by
          rw [← finSum_mul_left]; apply finSum_congr; intro s hs
          simp only [cB, G, hs, ↓reduceIte, mult, Int.mul_assoc]
        rw [hpre]
        simp only [cB, G, hnot, ↓reduceIte]
        have hrhs : mult * finSum m (fun s => cB' t s * G' s j) +
            -(mult * (D' * lam m * α t)) * V j =
            mult * (finSum m (fun s => cB' t s * G' s j) - (D' * lam m * α t) * V j) := by
          rw [Int.mul_sub, Int.neg_mul, Int.mul_assoc mult (D' * lam m * α t) (V j)]
          omega
        rw [hrhs, ← hB1]
        have hlhs : mult * (D' * fD t * B t j) = D * B t j := by
          calc
            mult * (D' * fD t * B t j)
                = (D' * (mult * fD t)) * B t j := by
                  rw [← Int.mul_assoc, Int.mul_comm mult (D' * fD t), Int.mul_assoc D' (fD t) mult,
                      Int.mul_comm (fD t) mult]
            _ = (D' * (D0 * Plam)) * B t j := by rw [hmult]
            _ = D * B t j := by simp only [D, Int.mul_assoc]
        exact hlhs.symm
      · intro j hj
        simp only [finSum]
        have hnot : ¬ (m < m) := by omega
        simp only [cU, hnot, ↓reduceIte, Int.zero_mul, Int.add_zero]
        have hpre : finSum m (fun s => (if s < m then Plam * finSum m (fun t => α t * cA' t s) else 0) * G s j) =
            Plam * finSum m (fun s => finSum m (fun t => α t * cA' t s) * G' s j) := by
          rw [← finSum_mul_left]; apply finSum_congr; intro s hs
          simp only [hs, ↓reduceIte, G, Int.mul_assoc]
        rw [hpre]
        have hsw : finSum m (fun s => finSum m (fun t => α t * cA' t s) * G' s j) =
            D' * (D0 * U j) := by
          calc
            finSum m (fun s => finSum m (fun t => α t * cA' t s) * G' s j)
                = finSum m (fun s => finSum m (fun t => α t * (cA' t s * G' s j))) := by
                  apply finSum_congr; intro s _
                  rw [← finSum_mul_right]; apply finSum_congr; intro t _; rw [Int.mul_assoc]
            _ = finSum m (fun t => finSum m (fun s => α t * (cA' t s * G' s j))) :=
                  finSum_swap_order m m _
            _ = finSum m (fun t => α t * finSum m (fun s => cA' t s * G' s j)) := by
                  apply finSum_congr; intro t _; rw [finSum_mul_left]
            _ = finSum m (fun t => α t * (D' * A t j)) := by
                  apply finSum_congr; intro t ht; rw [← hspA' t j ht hj]
            _ = D' * finSum m (fun t => α t * A t j) := by
                  rw [← finSum_mul_left]; apply finSum_congr; intro t _
                  rw [← Int.mul_assoc, Int.mul_comm (α t) D', Int.mul_assoc]
            _ = D' * (D0 * U j) := by rw [← hUspan j hj]
        rw [hsw]
        simp only [D]
        rw [Int.mul_comm Plam (D' * (D0 * U j)), ← Int.mul_assoc D' D0 (U j),
            Int.mul_assoc (D' * D0) (U j) Plam, Int.mul_comm (U j) Plam,
            ← Int.mul_assoc (D' * D0) Plam (U j)]
      · intro j _
        simp only [finSum]
        have hnot : ¬ (m < m) := by omega
        have hz : finSum m (fun s => cV s * G s j) = 0 := by
          apply finSum_zero; intro s hs
          have hne : ¬ (s = m) := by omega
          simp [cV, hne]
        rw [hz, Int.zero_add]
        simp [cV, G, hnot]
    rcases linear_union_dichotomy m n A (A m) (B m) hdich_raw with hAker | hBker
    · obtain ⟨G, D, cA0, cB0, cU, cV, hD, hspA, hspB, hspU, hspV⟩ :=
        hstep (A m) (B m) hAker (fun y => by simpa [finSum] using hquad y)
      refine ⟨G, D,
        fun t s => if t < m then cA0 t s else cU s,
        fun t s => if t < m then cB0 t s else cV s,
        hD, ?_, ?_⟩
      · intro t j ht hj
        by_cases htm : t < m
        · simpa [htm] using hspA t j htm hj
        · have heq : t = m := by omega
          subst heq
          have hnot : ¬ (t < t) := by omega
          simpa [hnot] using hspU j hj
      · intro t j ht hj
        by_cases htm : t < m
        · simpa [htm] using hspB t j htm hj
        · have heq : t = m := by omega
          subst heq
          have hnot : ¬ (t < t) := by omega
          simpa [hnot] using hspV j hj
    · have hqSwap : ∀ y : Nat → Int,
          finSum m (fun t => lam t * finSum n (fun j => A t j * y j) * finSum n (fun j => B t j * y j)) +
          lam m * finSum n (fun j => B m j * y j) * finSum n (fun j => A m j * y j) = 0 := by
        intro y
        have hq := hquad y
        simp only [finSum] at hq
        rw [Int.mul_assoc (lam m) _ _, Int.mul_comm (finSum n (fun j => B m j * y j)) _,
            ← Int.mul_assoc (lam m) _ _]
        exact hq
      obtain ⟨G, D, cA0, cB0, cU, cV, hD, hspA, hspB, hspU, hspV⟩ :=
        hstep (B m) (A m) hBker hqSwap
      refine ⟨G, D,
        fun t s => if t < m then cA0 t s else cV s,
        fun t s => if t < m then cB0 t s else cU s,
        hD, ?_, ?_⟩
      · intro t j ht hj
        by_cases htm : t < m
        · simpa [htm] using hspA t j htm hj
        · have heq : t = m := by omega
          subst heq
          have hnot : ¬ (t < t) := by omega
          simpa [hnot] using hspV j hj
      · intro t j ht hj
        by_cases htm : t < m
        · simpa [htm] using hspB t j htm hj
        · have heq : t = m := by omega
          subst heq
          have hnot : ¬ (t < t) := by omega
          simpa [hnot] using hspU j hj

/-- Given `p` rows and `q` columns of an integer matrix `C`, there exists a
    row-combination `μ : Nat → Int` that is nonzero on every column having at
    least one nonzero entry. -/
private theorem exists_nonzero_lincomb (p q : Nat) (C : Nat → Nat → Int) :
    ∃ μ : Nat → Int, ∀ t, t < q → (∃ o, o < p ∧ C o t ≠ 0) →
      finSum p (fun o => μ o * C o t) ≠ 0 := by
  induction p with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ ⟨_, ho, _⟩ => by omega⟩
  | succ m ih =>
    obtain ⟨μ, hμ⟩ := ih
    -- Bound B > |C m t| for all t < q
    have hexB : ∃ B : Int, 1 ≤ B ∧ ∀ t, t < q → (C m t).natAbs < B.natAbs := by
      let bNat : Nat := 1 + (List.range q).foldl (fun acc t => max acc (C m t).natAbs) 0
      refine ⟨(bNat : Int), by omega, ?_⟩
      intro t ht
      have hfold : ∀ (l : List Nat) (init : Nat),
          init ≤ l.foldl (fun acc x => max acc (C m x).natAbs) init ∧
          ∀ x ∈ l, (C m x).natAbs ≤ l.foldl (fun acc x => max acc (C m x).natAbs) init := by
        intro l
        induction l with
        | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | cons a as ihl =>
          intro init
          simp only [List.foldl_cons]
          have ⟨h1, h2⟩ := ihl (max init (C m a).natAbs)
          refine ⟨by omega, ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · exact h2 x hx'
      have hle := (hfold (List.range q) 0).2 t (List.mem_range.mpr ht)
      have hba : (bNat : Int).natAbs = bNat := Int.natAbs_ofNat bNat
      omega
    obtain ⟨B, hB1, hBgt⟩ := hexB
    refine ⟨fun o => if o < m then B * μ o else 1, ?_⟩
    intro t ht ⟨o, ho, hne⟩
    simp only [finSum]
    have hnot : ¬ (m < m) := by omega
    simp only [hnot, ↓reduceIte, Int.one_mul]
    have hpre : finSum m (fun k => (if k < m then B * μ k else 1) * C k t) =
        B * finSum m (fun k => μ k * C k t) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro k hk
      simp only [hk, ↓reduceIte, Int.mul_assoc]
    rw [hpre]
    by_cases hprev : ∃ o', o' < m ∧ C o' t ≠ 0
    · have hvne : finSum m (fun k => μ k * C k t) ≠ 0 := hμ t ht hprev
      have hvpos : 1 ≤ (finSum m (fun k => μ k * C k t)).natAbs := by
        have : (finSum m (fun k => μ k * C k t)).natAbs ≠ 0 :=
          fun hz => hvne (Int.natAbs_eq_zero.mp hz)
        omega
      intro hz
      have heq : B * finSum m (fun k => μ k * C k t) = -(C m t) := by omega
      have habs := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_neg] at habs
      have hlt := hBgt t ht
      have hge : B.natAbs ≤ B.natAbs * (finSum m (fun k => μ k * C k t)).natAbs :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hzero : finSum m (fun k => μ k * C k t) = 0 := by
        apply finSum_zero; intro k hk
        have hck0 : C k t = 0 := by
          apply Classical.byContradiction; intro hck; exact hprev ⟨k, hk, hck⟩
        rw [hck0, Int.mul_zero]
      rw [hzero, Int.mul_zero, Int.zero_add]
      have hom : o = m := by
        apply Classical.byContradiction
        intro hne_om
        exact hprev ⟨o, by omega, hne⟩
      subst hom
      exact hne

/-- Reindex only the active columns `t < M` where `∃ o < p, C o t ≠ 0` into `0 .. q-1` (`q ≤ M`). -/
private theorem reindex_active_cols (M p : Nat) (C : Nat → Nat → Int) :
    ∃ (q : Nat) (idx : Nat → Nat),
      q ≤ M ∧
      (∀ s, s < q → idx s < M ∧ ∃ o, o < p ∧ C o (idx s) ≠ 0) ∧
      (∀ (o : Nat) (f : Nat → Int), o < p →
        finSum M (fun t => C o t * f t) = finSum q (fun s => C o (idx s) * f (idx s))) := by
  induction M with
  | zero =>
    exact ⟨0, fun _ => 0, Nat.le_refl 0, fun _ h => by omega, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨q, idx, hqle, hact, hsum⟩ := ih
    by_cases hlast : ∃ o, o < p ∧ C o k ≠ 0
    · refine ⟨q + 1, fun s => if s < q then idx s else k, by omega, ?_, ?_⟩
      · intro s hs
        by_cases hsq : s < q
        · have ⟨h1, h2⟩ := hact s hsq
          simp only [hsq, ↓reduceIte]
          exact ⟨by omega, h2⟩
        · simp only [hsq, ↓reduceIte]
          exact ⟨by omega, hlast⟩
      · intro o f ho
        simp only [finSum]
        have hnot : ¬ (q < q) := by omega
        simp only [hnot, ↓reduceIte]
        rw [hsum o f ho]
        congr 1
        apply finSum_congr
        intro s hs; simp [hs]
    · refine ⟨q, idx, by omega, ?_, ?_⟩
      · intro s hs
        have ⟨h1, h2⟩ := hact s hs
        exact ⟨by omega, h2⟩
      · intro o f ho
        simp only [finSum]
        have hck0 : C o k = 0 := by
          apply Classical.byContradiction; intro hne; exact hlast ⟨o, ho, hne⟩
        rw [hck0, Int.zero_mul, Int.add_zero]
        exact hsum o f ho

/-- Fraction-free bilinear flattening lower-bound certificate for `ArithDAG`:
    - `xVars`: list of `X`-variable input indices
    - `yVars`: list of `Y`-variable input indices (disjoint from `xVars`)
    - `pairs`: `r` pairs `(outIdx, xVar)` selecting `r` rows of the `(out, X) × Y` flattening
    - `rightInv`: `|yVars| × r` integer right-inverse matrix `R`
    - `detScale`: nonzero integer `D ≠ 0` such that `T * R = D · I_r`, where
      `T[i, u] = symPairCoeff pairs[i].2 yVars[u] targetPolys[pairs[i].1]`. -/
structure BilinearFlatteningCert where
  xVars : List Nat
  yVars : List Nat
  pairs : List (Nat × Nat)
  rightInv : List (List Int)
  detScale : Int
  deriving Repr, BEq, DecidableEq

/-- Executable checker for `BilinearFlatteningCert`:
    verifies every target polynomial has ZERO `(Y, Y)` quadratic part AND
    `T * R = detScale · I_r` (`detScale ≠ 0`) on the `r × |yVars|` bilinear flattening. -/
def checkBilinearFlatteningLB
    (targetPolys : List Poly)
    (cert : BilinearFlatteningCert)
    (r : Nat) : Bool :=
  let ny := cert.yVars.length
  (cert.pairs.length == r) &&
  (cert.rightInv.length == ny) &&
  decide (cert.detScale ≠ 0) &&
  cert.rightInv.all (fun row => row.length == r) &&
  cert.pairs.all (fun pr => decide (pr.1 < targetPolys.length)) &&
  targetPolys.all (fun tp =>
    cert.yVars.all (fun y1 =>
      cert.yVars.all (fun y2 => symPairCoeff y1 y2 tp == 0))) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      let pr := cert.pairs.getD i (0, 0)
      let tp := targetPolys.getD pr.1 []
      let s := finSum ny (fun u =>
        let yu := cert.yVars.getD u 0
        let ru := (cert.rightInv.getD u []).getD j 0
        symPairCoeff pr.2 yu tp * ru)
      s == (if i == j then cert.detScale else 0)))

/-- Core full-space bilinear flattening lower bound from `symEvalArithOps`:
    ANY `ArithDAG` whose symbolic evaluation produces `targetPolys` MUST use
    at least `r` `.mul` instructions (covering arbitrary non-bilinear products,
    DAG topology, reuse, cancellation, and higher-degree intermediates)! -/
theorem bilinearFlatteningLB_of_symEval
    (numInputs r : Nat)
    (targetPolys : List Poly)
    (cert : BilinearFlatteningCert)
    (p : ArithDAG)
    (spolys : List Poly)
    (hcert : checkBilinearFlatteningLB targetPolys cert r = true)
    (hsym : symEvalArithOps (initPolyBasis numInputs) p.ops = some spolys)
    (hout : ∀ tp ∈ targetPolys, tp ∈ spolys) :
    r ≤ arithMulCount p.ops := by
  simp only [checkBilinearFlatteningLB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hplen, _⟩, hDcert⟩, _⟩, hp_lt⟩, hYY0⟩, hTR⟩
  have hinit_nc : ∀ q ∈ initPolyBasis numInputs, polyNoConst q := by
    intro q hq
    simp only [initPolyBasis, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨i, _, rfl⟩
    intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
  have hinit_span : ∀ q ∈ initPolyBasis numInputs, InMulPairSpan [] q := by
    intro q hq
    refine ⟨fun _ => 0, ?_⟩
    intro u v
    simp [finSum, symPairCoeff_initPolyBasis numInputs u v q hq]
  obtain ⟨mulPairs, hmlen, _, hspan⟩ :=
    symEvalArithOps_deg2_mul_span p.ops (initPolyBasis numInputs) [] hinit_nc hinit_span spolys hsym
  simp only [List.length_nil, Nat.zero_add] at hmlen
  let M := mulPairs.length
  let nOut := targetPolys.length
  let ny := cert.yVars.length
  -- Extract coefficient function C o t for each output o < nOut
  have hexC : ∀ o : Nat, o < nOut →
      ∃ c : Nat → Int, ∀ u v : Nat,
        symPairCoeff u v (targetPolys.getD o []) =
        finSum M (fun t =>
          let pr := mulPairs.getD t ([], [])
          c t * (polyCoeff [u] pr.1 * polyCoeff [v] pr.2 + polyCoeff [v] pr.1 * polyCoeff [u] pr.2)) := by
    intro o ho
    exact hspan _ (hout _ (getD_mem_of_lt targetPolys o [] ho))
  let C : Nat → Nat → Int := fun o t =>
    if ho : o < nOut then Classical.choose (hexC o ho) t else 0
  have hC_spec : ∀ o, o < nOut → ∀ u v : Nat,
      symPairCoeff u v (targetPolys.getD o []) =
      finSum M (fun t =>
        let pr := mulPairs.getD t ([], [])
        C o t * (polyCoeff [u] pr.1 * polyCoeff [v] pr.2 + polyCoeff [v] pr.1 * polyCoeff [u] pr.2)) := by
    intro o ho u v
    rw [Classical.choose_spec (hexC o ho) u v]
    apply finSum_congr; intro t _; simp only [C, ho, ↓reduceDIte]
  -- Reindex active multiplications into 0..q-1 (q ≤ M)
  obtain ⟨q, idx, hqle, hact, hreindex⟩ := reindex_active_cols M nOut C
  let Cact : Nat → Nat → Int := fun o s => C o (idx s)
  have hact' : ∀ s, s < q → ∃ o, o < nOut ∧ Cact o s ≠ 0 := fun s hs => (hact s hs).2
  obtain ⟨μ, hμ⟩ := exists_nonzero_lincomb nOut q Cact
  let lam : Nat → Int := fun s => finSum nOut (fun o => μ o * Cact o s)
  have hlam : ∀ s, s < q → lam s ≠ 0 := fun s hs => hμ s hs (hact' s hs)
  let AY : Nat → Nat → Int := fun s u => polyCoeff [cert.yVars.getD u 0] (mulPairs.getD (idx s) ([], [])).1
  let BY : Nat → Nat → Int := fun s u => polyCoeff [cert.yVars.getD u 0] (mulPairs.getD (idx s) ([], [])).2
  -- Show ∑_{s < q} lam s * (AY s u * BY s v + AY s v * BY s u) = 0 for all u, v < ny
  have hYY_lam : ∀ u v, u < ny → v < ny →
      finSum q (fun s => lam s * (AY s u * BY s v + AY s v * BY s u)) = 0 := by
    intro u v hu hv
    let yu := cert.yVars.getD u 0
    let yv := cert.yVars.getD v 0
    have hyu_mem : yu ∈ cert.yVars := getD_mem_of_lt cert.yVars u 0 hu
    have hyv_mem : yv ∈ cert.yVars := getD_mem_of_lt cert.yVars v 0 hv
    have hout0 : ∀ o, o < nOut →
        finSum q (fun s => Cact o s * (AY s u * BY s v + AY s v * BY s u)) = 0 := by
      intro o ho
      have h1 := hC_spec o ho yu yv
      have h2 := hreindex o (fun t =>
        let pr := mulPairs.getD t ([], [])
        polyCoeff [yu] pr.1 * polyCoeff [yv] pr.2 + polyCoeff [yv] pr.1 * polyCoeff [yu] pr.2) ho
      have htp_mem : targetPolys.getD o [] ∈ targetPolys := getD_mem_of_lt targetPolys o [] ho
      have h0 := hYY0 _ htp_mem yu hyu_mem yv hyv_mem
      rw [h0] at h1
      rw [h2] at h1
      exact h1.symm
    calc
      finSum q (fun s => lam s * (AY s u * BY s v + AY s v * BY s u))
          = finSum q (fun s => finSum nOut (fun o => (μ o * Cact o s) * (AY s u * BY s v + AY s v * BY s u))) := by
            apply finSum_congr; intro s _
            exact (finSum_mul_right nOut _ (fun o => μ o * Cact o s)).symm
      _ = finSum nOut (fun o => finSum q (fun s => (μ o * Cact o s) * (AY s u * BY s v + AY s v * BY s u))) :=
            (finSum_swap_order nOut q _).symm
      _ = finSum nOut (fun o => μ o * finSum q (fun s => Cact o s * (AY s u * BY s v + AY s v * BY s u))) := by
            apply finSum_congr; intro o _
            rw [← finSum_mul_left]; apply finSum_congr; intro s _; rw [Int.mul_assoc]
      _ = 0 := by
            apply finSum_zero; intro o ho; rw [hout0 o ho, Int.mul_zero]
  -- Deduce ∑_{s < q} lam s * AY_s(y) * BY_s(y) = 0 for all y : Nat → Int
  have hquadY : ∀ y : Nat → Int,
      finSum q (fun s => lam s * finSum ny (fun u => AY s u * y u) *
        finSum ny (fun v => BY s v * y v)) = 0 := by
    intro y
    have h2eq : 2 * finSum q (fun s => lam s * finSum ny (fun u => AY s u * y u) *
        finSum ny (fun v => BY s v * y v)) =
        finSum ny (fun u => finSum ny (fun v =>
          (y u * y v) * finSum q (fun s => lam s * (AY s u * BY s v + AY s v * BY s u)))) := by
      have hterm : ∀ s,
          2 * (lam s * finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v)) =
          finSum ny (fun u => finSum ny (fun v =>
            (y u * y v) * (lam s * (AY s u * BY s v + AY s v * BY s u)))) := by
        intro s
        have hAB : finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v) =
            finSum ny (fun u => finSum ny (fun v => (y u * y v) * (AY s u * BY s v))) := by
          rw [← finSum_mul_right]
          apply finSum_congr; intro u _
          rw [← finSum_mul_left]
          apply finSum_congr; intro v _
          rw [Int.mul_assoc (AY s u) (y u) _, Int.mul_comm (y u) (BY s v * y v),
              ← Int.mul_assoc (AY s u) (BY s v * y v) (y u), ← Int.mul_assoc (AY s u) (BY s v) (y v),
              Int.mul_assoc (AY s u * BY s v) (y v) (y u), Int.mul_comm (y v) (y u),
              Int.mul_comm (AY s u * BY s v) (y u * y v)]
        have hBA : finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v) =
            finSum ny (fun u => finSum ny (fun v => (y u * y v) * (AY s v * BY s u))) := by
          rw [hAB, finSum_swap_order ny ny _]
          apply finSum_congr; intro u _; apply finSum_congr; intro v _
          rw [Int.mul_comm (y v) (y u)]
        have hadd : 2 * (lam s * finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v)) =
            lam s * (finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v)) +
            lam s * (finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v)) := by
          rw [Int.mul_assoc (lam s) _ _]; omega
        rw [hadd]
        conv => lhs; arg 1; rw [hAB]
        conv => lhs; arg 2; rw [hBA]
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro u _
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro v _
        have e1 : lam s * ((y u * y v) * (AY s u * BY s v)) +
            lam s * ((y u * y v) * (AY s v * BY s u)) =
            (y u * y v) * (lam s * (AY s u * BY s v + AY s v * BY s u)) := by
          rw [Int.mul_add, Int.mul_add]
          rw [← Int.mul_assoc (lam s) (y u * y v) _, Int.mul_comm (lam s) (y u * y v),
              Int.mul_assoc (y u * y v) (lam s) _,
              ← Int.mul_assoc (lam s) (y u * y v) _, Int.mul_comm (lam s) (y u * y v),
              Int.mul_assoc (y u * y v) (lam s) _]
        exact e1
      calc
        2 * finSum q (fun s => lam s * finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v))
            = finSum q (fun s => 2 * (lam s * finSum ny (fun u => AY s u * y u) * finSum ny (fun v => BY s v * y v))) :=
              (finSum_mul_left q 2 _).symm
        _ = finSum q (fun s => finSum ny (fun u => finSum ny (fun v =>
              (y u * y v) * (lam s * (AY s u * BY s v + AY s v * BY s u))))) := by
            apply finSum_congr; intro s _; exact hterm s
        _ = finSum ny (fun u => finSum q (fun s => finSum ny (fun v =>
              (y u * y v) * (lam s * (AY s u * BY s v + AY s v * BY s u))))) :=
            finSum_swap_order q ny _
        _ = finSum ny (fun u => finSum ny (fun v => finSum q (fun s =>
              (y u * y v) * (lam s * (AY s u * BY s v + AY s v * BY s u))))) := by
            apply finSum_congr; intro u _; exact finSum_swap_order q ny _
        _ = finSum ny (fun u => finSum ny (fun v =>
              (y u * y v) * finSum q (fun s => lam s * (AY s u * BY s v + AY s v * BY s u)))) := by
            apply finSum_congr; intro u _; apply finSum_congr; intro v _; exact finSum_mul_left q _ _
    have hrhs0 : finSum ny (fun u => finSum ny (fun v =>
        (y u * y v) * finSum q (fun s => lam s * (AY s u * BY s v + AY s v * BY s u)))) = 0 := by
      apply finSum_zero; intro u hu
      apply finSum_zero; intro v hv
      rw [hYY_lam u v hu hv, Int.mul_zero]
    rw [hrhs0] at h2eq
    omega
  -- Apply quadratic-vanishing span theorem to get q spanning vectors G (q × ny)
  obtain ⟨G, Dg, cA, cB, hDg, hspA, hspB⟩ := quad_vanish_span q ny lam AY BY hlam hquadY
  -- Express Dg * T[i, u] = ∑_{k < q} H i k * G k u
  let AX : Nat → Nat → Int := fun s x => polyCoeff [x] (mulPairs.getD (idx s) ([], [])).1
  let BX : Nat → Nat → Int := fun s x => polyCoeff [x] (mulPairs.getD (idx s) ([], [])).2
  let H : Nat → Nat → Int := fun i k =>
    let pr := cert.pairs.getD i (0, 0)
    finSum q (fun s => Cact pr.1 s * (AX s pr.2 * cB s k + BX s pr.2 * cA s k))
  let GR : Nat → Nat → Int := fun k j =>
    finSum ny (fun u => G k u * (cert.rightInv.getD u []).getD j 0)
  have hDT : ∀ i u, i < r → u < ny →
      Dg * symPairCoeff (cert.pairs.getD i (0, 0)).2 (cert.yVars.getD u 0)
          (targetPolys.getD (cert.pairs.getD i (0, 0)).1 []) =
      finSum q (fun k => H i k * G k u) := by
    intro i u hi hu
    let pr := cert.pairs.getD i (0, 0)
    have hpr_mem : pr ∈ cert.pairs := getD_mem_of_lt cert.pairs i (0, 0) (by omega)
    have ho_lt : pr.1 < nOut := hp_lt pr hpr_mem
    have h1 := hC_spec pr.1 ho_lt pr.2 (cert.yVars.getD u 0)
    have h2 := hreindex pr.1 (fun t =>
      let mp := mulPairs.getD t ([], [])
      polyCoeff [pr.2] mp.1 * polyCoeff [cert.yVars.getD u 0] mp.2 +
      polyCoeff [cert.yVars.getD u 0] mp.1 * polyCoeff [pr.2] mp.2) ho_lt
    rw [h1, h2]
    calc
      Dg * finSum q (fun s => Cact pr.1 s * (AX s pr.2 * BY s u + AY s u * BX s pr.2))
          = finSum q (fun s => Cact pr.1 s * (AX s pr.2 * (Dg * BY s u) + BX s pr.2 * (Dg * AY s u))) := by
            rw [← finSum_mul_left]
            apply finSum_congr; intro s _
            rw [Int.mul_add, Int.mul_add]
            have e1 : Dg * (Cact pr.1 s * (AX s pr.2 * BY s u)) =
                Cact pr.1 s * (AX s pr.2 * (Dg * BY s u)) := by
              rw [← Int.mul_assoc Dg (Cact pr.1 s) _, Int.mul_comm Dg (Cact pr.1 s),
                  Int.mul_assoc (Cact pr.1 s) Dg _, ← Int.mul_assoc Dg (AX s pr.2) _,
                  Int.mul_comm Dg (AX s pr.2), Int.mul_assoc (AX s pr.2) Dg _]
            have e2 : Dg * (Cact pr.1 s * (AY s u * BX s pr.2)) =
                Cact pr.1 s * (BX s pr.2 * (Dg * AY s u)) := by
              rw [Int.mul_comm (AY s u) (BX s pr.2),
                  ← Int.mul_assoc Dg (Cact pr.1 s) _, Int.mul_comm Dg (Cact pr.1 s),
                  Int.mul_assoc (Cact pr.1 s) Dg _, ← Int.mul_assoc Dg (BX s pr.2) _,
                  Int.mul_comm Dg (BX s pr.2), Int.mul_assoc (BX s pr.2) Dg _]
            rw [Int.mul_add, e1, e2]
      _ = finSum q (fun s => finSum q (fun k =>
            (Cact pr.1 s * (AX s pr.2 * cB s k + BX s pr.2 * cA s k)) * G k u)) := by
            apply finSum_congr; intro s hs
            rw [hspB s u hs hu, hspA s u hs hu, ← finSum_mul_left, ← finSum_mul_left,
                ← finSum_add, ← finSum_mul_left]
            apply finSum_congr; intro k _
            rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = finSum q (fun k => finSum q (fun s =>
            (Cact pr.1 s * (AX s pr.2 * cB s k + BX s pr.2 * cA s k)) * G k u)) :=
            finSum_swap_order q q _
      _ = finSum q (fun k => H i k * G k u) := by
            apply finSum_congr; intro k _; exact finSum_mul_right q (G k u) _
  have hHGR : ∀ i j, i < r → j < r →
      finSum q (fun k => H i k * GR k j) = if i = j then Dg * cert.detScale else 0 := by
    intro i j hi hj
    calc
      finSum q (fun k => H i k * GR k j)
          = finSum q (fun k => finSum ny (fun u => H i k * (G k u * (cert.rightInv.getD u []).getD j 0))) := by
            apply finSum_congr; intro k _; exact (finSum_mul_left ny (H i k) _).symm
      _ = finSum ny (fun u => finSum q (fun k => (H i k * G k u) * (cert.rightInv.getD u []).getD j 0)) := by
            rw [finSum_swap_order q ny _]
            apply finSum_congr; intro u _; apply finSum_congr; intro k _; rw [Int.mul_assoc]
      _ = finSum ny (fun u => finSum q (fun k => H i k * G k u) * (cert.rightInv.getD u []).getD j 0) := by
            apply finSum_congr; intro u _; exact finSum_mul_right q _ _
      _ = finSum ny (fun u => (Dg * symPairCoeff (cert.pairs.getD i (0, 0)).2 (cert.yVars.getD u 0)
            (targetPolys.getD (cert.pairs.getD i (0, 0)).1 [])) * (cert.rightInv.getD u []).getD j 0) := by
            apply finSum_congr; intro u hu; rw [← hDT i u hi hu]
      _ = Dg * finSum ny (fun u => symPairCoeff (cert.pairs.getD i (0, 0)).2 (cert.yVars.getD u 0)
            (targetPolys.getD (cert.pairs.getD i (0, 0)).1 []) * (cert.rightInv.getD u []).getD j 0) := by
            rw [← finSum_mul_left]; apply finSum_congr; intro u _; rw [Int.mul_assoc]
      _ = Dg * (if i = j then cert.detScale else 0) := by
            rw [hTR i hi j hj]
      _ = if i = j then Dg * cert.detScale else 0 := by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  have hr_le_q := int_matrix_rank_le r q H GR (Dg * cert.detScale) (int_mul_ne_zero hDg hDcert) hHGR
  omega

/-- **Master Soundness Theorem (`checkBilinearFlatteningLB_sound`)**:
    Over the **FULL unrestricted `ArithDAG` space**, if `checkBilinearFlatteningLB`
    passes at rank `r`, NO `ArithDAG` computing `targetPolys` can use strictly fewer
    than `r` `.mul` instructions! -/
theorem checkBilinearFlatteningLB_sound
    (numInputs r : Nat)
    (targetPolys : List Poly)
    (cert : BilinearFlatteningCert)
    (hcert : checkBilinearFlatteningLB targetPolys cert r = true) :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
        targetPolys p expectedMuls expectedAddSubs = true →
      r ≤ arithMulCount p.ops ∧ r ≤ expectedMuls := by
  intro maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs p hchk
  simp only [checkArithDAG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hexpMuls⟩, _⟩, _⟩, houtlen⟩, _⟩, _⟩, hmatch⟩
  cases hsym : symEvalArithOps (initPolyBasis numInputs) p.ops with
  | none => rw [hsym] at hmatch; cases hmatch
  | some spolys =>
    rw [hsym] at hmatch
    have hout := zip_all_outputs_mem p.out targetPolys spolys houtlen hmatch
    have hlb := bilinearFlatteningLB_of_symEval numInputs r targetPolys cert p spolys hcert hsym hout
    exact ⟨hlb, by omega⟩

private theorem symEvalArithOps_of_witness (witness : List Poly) (ops : List ArithOp) (k : Nat)
    (hacyc : arithOpsAcyclic k ops = true)
    (hwit : checkArithWitnessOps witness k ops = true) :
    symEvalArithOps (witness.take k) ops = some (witness.take (k + ops.length)) := by
  induction ops generalizing k with
  | nil => simp [symEvalArithOps]
  | cons op rest ih =>
    simp only [checkArithWitnessOps] at hwit
    cases hsym : symEvalArithOp witness op with
    | none => rw [hsym] at hwit; cases hwit
    | some p =>
      rw [hsym] at hwit
      cases hwk : witness[k]? with
      | none => rw [hwk] at hwit; cases hwit
      | some w =>
        rw [hwk, Bool.and_eq_true] at hwit
        have hpw : p = w := eq_of_beq hwit.1
        subst hpw
        have hget_lt : ∀ i, i < k → (witness.take k)[i]? = witness[i]? := by
          intro i hi; simp [List.getElem?_take, hi]
        have htake_succ : witness.take (k + 1) = witness.take k ++ [p] := by
          have aux : ∀ (l : List Poly) (idx : Nat) (v : Poly), l[idx]? = some v → l.take (idx + 1) = l.take idx ++ [v] := by
            intro l; induction l with
            | nil => intro _ _ h; simp at h
            | cons hd tl ih' =>
              intro idx v h; cases idx with
              | zero => simp at h; subst h; simp
              | succ j =>
                simp only [List.getElem?_cons_succ] at h
                simp only [List.take_succ_cons, List.cons_append]
                exact congrArg (hd :: ·) (ih' j v h)
          exact aux witness k p hwk
        have hstep : symEvalArithOp (witness.take k) op = some p := by
          cases op with
          | add l r =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp, hget_lt l hacyc.1.1, hget_lt r hacyc.1.2]
            exact hsym
          | sub l r =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp, hget_lt l hacyc.1.1, hget_lt r hacyc.1.2]
            exact hsym
          | neg s =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp, hget_lt s hacyc.1]
            exact hsym
          | mul l r =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp, hget_lt l hacyc.1.1, hget_lt r hacyc.1.2]
            exact hsym
          | scale c s =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp, hget_lt s hacyc.1]
            exact hsym
        have hacyc_rest : arithOpsAcyclic (k + 1) rest = true := by
          cases op <;> simp only [arithOpsAcyclic, Bool.and_eq_true] at hacyc <;> exact hacyc.2
        simp only [symEvalArithOps, hstep, ← htake_succ]
        have hrec := ih (k + 1) hacyc_rest hwit.2
        have hlen : (k + 1) + rest.length = k + (op :: rest).length := by
          simp only [List.length_cons]; omega
        rw [hlen] at hrec
        exact hrec

/-- Identical full-space lower-bound guarantee for witness-checked `ArithDAG`s
    (`checkArithDAGWitness`). -/
theorem checkBilinearFlatteningLB_witness_sound
    (numInputs r : Nat)
    (targetPolys : List Poly)
    (cert : BilinearFlatteningCert)
    (hcert : checkBilinearFlatteningLB targetPolys cert r = true) :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat)
      (p : ArithDAG) (witness : List Poly),
      checkArithDAGWitness numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
        targetPolys p witness expectedMuls expectedAddSubs = true →
      r ≤ arithMulCount p.ops ∧ r ≤ expectedMuls := by
  intro maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs p witness hchk
  simp only [checkArithDAGWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hexpMuls⟩, _⟩, _⟩, houtlen⟩, hacyc⟩, _⟩, hwlen⟩, hinitw⟩, hwit⟩, hmatch⟩
  have hsym := symEvalArithOps_of_witness witness p.ops numInputs hacyc hwit
  rw [hinitw, ← hwlen, List.take_length] at hsym
  have hout := zip_all_outputs_mem p.out targetPolys witness houtlen hmatch
  have hlb := bilinearFlatteningLB_of_symEval numInputs r targetPolys cert p witness hcert hsym hout
  exact ⟨hlb, by omega⟩

end RaceToZero.Families.ArithmeticLowerBound
