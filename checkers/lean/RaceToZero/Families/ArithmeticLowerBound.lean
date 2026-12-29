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

end RaceToZero.Families.ArithmeticLowerBound
