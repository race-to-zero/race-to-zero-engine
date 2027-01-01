-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.PolyDAGApprox

/-!
# Zero-Multiplication Affine Midpoint-Deviation Lower Bound (`PolyDAGAffineLowerBound`)

Pure core Lean 4.14.0 universal lower-bound certificate for
`RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox` (NO Mathlib, ZERO `sorry`,
ZERO `axiom`, ZERO `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

**Mathematical principle:**
Any `PolyDAG` with `dagMulCost dag = 0` contains no `.mul` nodes — only `.var`,
`.const`, and `.lincomb` nodes. By structural induction over the DAG, every node
evaluates to an affine function of `x` over `RatQ`, hence satisfies the exact
midpoint identity:
```
  2 * xm = x0 + x1  ⟹  2 * p(xm) = p(x0) + p(x1)
```
Therefore, if a zero-multiplication DAG approximates target values `y0, y1, ym` at
three collinear domain points `x0, x1, xm` within `±ε`, the triangle inequality forces:
```
  |2 * ym - (y0 + y1)| ≤ 2 * |p(xm) - ym| + |p(x0) - y0| + |p(x1) - y1| ≤ 4 * ε.
```
Whenever a certified triple `(x0, y0), (x1, y1), (xm, ym)` in the frozen domain
satisfies `4 * ε < |2 * ym - (y0 + y1)|`, NO valid zero-multiplication polynomial DAG
can be accepted by `checkPolyDAGApprox`, proving `1 ≤ expectedCost` over the full
unrestricted DAG search space.

Concrete certified theorems exported here:
- `opt_ml013_2`: `1 ≤ expectedCost` for `ML013-2` (`λ = 1/2`, `ε = 8/100`).
- `opt_ml013_3`: `1 ≤ expectedCost` for `ML013-3` (`λ = 7/20`, `ε = 12/100`).
-/

namespace RaceToZero.Families.PolyDAGAffineLowerBound

open RaceToZero.Families.PolyDAGApprox

/-- Declarative certificate witnessing three collinear domain points `x0, x1, xm`
    with `2 * xm = x0 + x1` and exact target values `y0, y1, ym` whose midpoint
    deviation `|2 * ym - (y0 + y1)|` strictly exceeds `4 * ε`. -/
structure AffineMidpointCert where
  outIdx : Nat
  x0Num : Int
  x0Den : Nat
  x1Num : Int
  x1Den : Nat
  xmNum : Int
  xmDen : Nat
  y0Num : Int
  y0Den : Nat
  y1Num : Int
  y1Den : Nat
  ymNum : Int
  ymDen : Nat
  deriving Repr, BEq, DecidableEq

/-- Decidable cross-multiplied `≤` check for rationals `aNum / aDen ≤ bNum / bDen`. -/
def qLeBool (aNum : Int) (aDen : Nat) (bNum : Int) (bDen : Nat) : Bool :=
  decide (aNum * Int.ofNat bDen ≤ bNum * Int.ofNat aDen)

/-- Decidable cross-multiplied `<` check for rationals `aNum / aDen < bNum / bDen`. -/
def qLtBool (aNum : Int) (aDen : Nat) (bNum : Int) (bDen : Nat) : Bool :=
  decide (aNum * Int.ofNat bDen < bNum * Int.ofNat aDen)

/-- Decidable cross-multiplied `=` check for rationals `aNum / aDen = bNum / bDen`. -/
def qEqBool (aNum : Int) (aDen : Nat) (bNum : Int) (bDen : Nat) : Bool :=
  decide (aNum * Int.ofNat bDen = bNum * Int.ofNat aDen)

/-- Executable verifier for `targetRel kind x y` on exact rationals `x, y : RatQ`. -/
def checkTargetRel (kind : TargetKind) (x y : RatQ) : Bool :=
  match kind with
  | .signOne =>
    (decide (0 < x.num) && qEqBool y.num y.den 1 1) ||
    (decide (x.num < 0) && qEqBool y.num y.den (-1) 1) ||
    (decide (x.num = 0) && decide (y.num = 0))
  | .invSqrt =>
    let lhs := qMul x (qMul y y)
    decide (0 < x.num) && decide (0 ≤ y.num) && qEqBool lhs.num lhs.den 1 1
  | .spectralFilter pNum pDen =>
    if h : 0 < pDen then
      let lhs := qMul y (qAdd (qMul x x) (qScaled pNum pDen h))
      qEqBool lhs.num lhs.den x.num x.den
    else false
  | .smoothClip =>
    let lhs := qMul y (qAdd (qOfInt 1) (qAbs x))
    qEqBool lhs.num lhs.den x.num x.den

/-- Executable certificate checker proving that zero-multiplication (affine) DAGs
    cannot satisfy `spec`. -/
def checkZeroMulAffineImpossible (spec : PolyDAGSpec) (cert : AffineMidpointCert) : Bool :=
  if hDom : 0 < spec.domainScale then
    if hEps : 0 < spec.epsDen then
      if hx0 : 0 < cert.x0Den then
        if hx1 : 0 < cert.x1Den then
          if hxm : 0 < cert.xmDen then
            if hy0 : 0 < cert.y0Den then
              if hy1 : 0 < cert.y1Den then
                if hym : 0 < cert.ymDen then
                  let x0 := qScaled cert.x0Num cert.x0Den hx0
                  let x1 := qScaled cert.x1Num cert.x1Den hx1
                  let xm := qScaled cert.xmNum cert.xmDen hxm
                  let y0 := qScaled cert.y0Num cert.y0Den hy0
                  let y1 := qScaled cert.y1Num cert.y1Den hy1
                  let ym := qScaled cert.ymNum cert.ymDen hym
                  let domLo := qScaled spec.domainLo spec.domainScale hDom
                  let domHi := qScaled spec.domainHi spec.domainScale hDom
                  let tgt := spec.targets.getD cert.outIdx .signOne
                  let xm2 := qAdd xm xm
                  let xSum := qAdd x0 x1
                  let dev := qAbs (qSub (qAdd ym ym) (qAdd y0 y1))
                  let fourEps := qMul (qOfInt 4) (qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps)
                  validPolyDAGSpec spec &&
                  decide (cert.outIdx < spec.targets.length) &&
                  qLeBool domLo.num domLo.den x0.num x0.den &&
                  qLeBool x0.num x0.den domHi.num domHi.den &&
                  qLeBool domLo.num domLo.den x1.num x1.den &&
                  qLeBool x1.num x1.den domHi.num domHi.den &&
                  qLeBool domLo.num domLo.den xm.num xm.den &&
                  qLeBool xm.num xm.den domHi.num domHi.den &&
                  qEqBool xm2.num xm2.den xSum.num xSum.den &&
                  checkTargetRel tgt x0 y0 &&
                  checkTargetRel tgt x1 y1 &&
                  checkTargetRel tgt xm ym &&
                  qLtBool fourEps.num fourEps.den dev.num dev.den
                else false
              else false
            else false
          else false
        else false
      else false
    else false
  else false

-- ============================================================================
-- Pure Core Lean 4.14.0 Rational Algebra & Midpoint-Affinity Proofs
-- ============================================================================

private theorem ofNat_mul_eq (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b :=
  (Int.ofNat_mul a b).symm

private theorem int_mul_lc (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem qEq_refl' (x : RatQ) : qEq x x := rfl

private theorem qLe_of_qLeBool {x y : RatQ} (h : qLeBool x.num x.den y.num y.den = true) :
    qLe x y := by
  unfold qLeBool at h
  unfold qLe
  exact decide_eq_true_eq.mp h

private theorem qLt_of_qLtBool {x y : RatQ} (h : qLtBool x.num x.den y.num y.den = true) :
    qLt x y := by
  unfold qLtBool at h
  unfold qLt
  exact decide_eq_true_eq.mp h

private theorem qEq_of_qEqBool {x y : RatQ} (h : qEqBool x.num x.den y.num y.den = true) :
    qEq x y := by
  unfold qEqBool at h
  unfold qEq
  exact decide_eq_true_eq.mp h

private theorem qLt_not_qLe {x y : RatQ} (hlt : qLt x y) (hle : qLe y x) : False := by
  unfold qLt qLe at *
  omega

private theorem checkTargetRel_sound (kind : TargetKind) (x y : RatQ)
    (h : checkTargetRel kind x y = true) :
    targetRel kind x y := by
  cases kind with
  | signOne =>
    unfold checkTargetRel at h
    unfold targetRel
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨hpos, heq⟩ | ⟨hneg, heq⟩) | ⟨hx0, hy0⟩
    · left
      refine ⟨?_, qEq_of_qEqBool heq⟩
      unfold qLt qOfInt
      change (0 : Int) * Int.ofNat x.den < x.num * (1 : Int)
      omega
    · right; left
      refine ⟨?_, qEq_of_qEqBool heq⟩
      unfold qLt qOfInt
      change x.num * (1 : Int) < (0 : Int) * Int.ofNat x.den
      omega
    · right; right
      constructor <;> (unfold qEq qOfInt; change _ * (1 : Int) = (0 : Int) * _; omega)
  | invSqrt =>
    unfold checkTargetRel at h
    unfold targetRel
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, ?_, qEq_of_qEqBool h.2⟩
    · unfold qLt qOfInt
      change (0 : Int) * Int.ofNat x.den < x.num * (1 : Int)
      omega
    · unfold qLe qOfInt
      change (0 : Int) * Int.ofNat y.den ≤ y.num * (1 : Int)
      omega
  | spectralFilter pNum pDen =>
    simp only [checkTargetRel, targetRel] at h ⊢
    by_cases hp : 0 < pDen
    · simp only [hp, ↓reduceDIte] at h
      exact ⟨hp, qEq_of_qEqBool h⟩
    · simp only [hp, ↓reduceDIte] at h
      cases h
  | smoothClip =>
    unfold checkTargetRel at h
    unfold targetRel
    exact qEq_of_qEqBool h

private theorem qAdd_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq qAdd at *
  simp only [ofNat_mul_eq, Int.add_mul]
  have e1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (a.num * Int.ofNat a'.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have e1' : a'.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      (a'.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have e2 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
      (b.num * Int.ofNat b'.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have e2' : b'.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) =
      (b'.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  rw [e1, ha, ← e1', e2, hb, ← e2']

private theorem qMul_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq qMul at *
  simp only [ofNat_mul_eq]
  calc a.num * b.num * (Int.ofNat a'.den * Int.ofNat b'.den)
      = (a.num * Int.ofNat a'.den) * (b.num * Int.ofNat b'.den) := by
        simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    _ = (a'.num * Int.ofNat a.den) * (b'.num * Int.ofNat b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (Int.ofNat a.den * Int.ofNat b.den) := by
        simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]

private theorem qAdd_four_shuffle (a b c d : RatQ) :
    qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) := by
  unfold qEq qAdd
  simp only [ofNat_mul_eq, Int.add_mul]
  have t1 : a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den) *
      (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
      a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den) *
      (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have t2 : b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat d.den) *
      (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
      b.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat c.den) *
      (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have t3 : c.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat b.den) *
      (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
      c.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat d.den) *
      (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have t4 : d.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) *
      (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
      d.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) *
      (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  omega

private theorem qMul_add_left (c a b : RatQ) :
    qEq (qMul c (qAdd a b)) (qAdd (qMul c a) (qMul c b)) := by
  unfold qEq qMul qAdd
  simp only [ofNat_mul_eq, Int.mul_add, Int.add_mul]
  have t1 : c.num * (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat b.den)) =
      c.num * a.num * (Int.ofNat c.den * Int.ofNat b.den) * (Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den)) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  have t2 : c.num * (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat b.den)) =
      c.num * b.num * (Int.ofNat c.den * Int.ofNat a.den) * (Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den)) := by
    simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
  rw [t1, t2]

/-- Midpoint-affinity invariant for three rational evaluations `(v0, v1, vm)`. -/
private def MidAff (v0 v1 vm : RatQ) : Prop :=
  qEq (qAdd vm vm) (qAdd v0 v1)

private theorem midAff_const (c : RatQ) : MidAff c c c := rfl

private theorem midAff_add {a0 a1 am b0 b1 bm : RatQ}
    (ha : MidAff a0 a1 am) (hb : MidAff b0 b1 bm) :
    MidAff (qAdd a0 b0) (qAdd a1 b1) (qAdd am bm) := by
  unfold MidAff at *
  exact qEq_trans (qAdd_four_shuffle am bm am bm)
    (qEq_trans (qAdd_congr ha hb) (qEq_symm (qAdd_four_shuffle a0 b0 a1 b1)))

private theorem midAff_scale (c : RatQ) {v0 v1 vm : RatQ} (hv : MidAff v0 v1 vm) :
    MidAff (qMul c v0) (qMul c v1) (qMul c vm) := by
  unfold MidAff at *
  exact qEq_trans (qEq_symm (qMul_add_left c vm vm))
    (qEq_trans (qMul_congr (qEq_refl' c) hv) (qMul_add_left c v0 v1))

private theorem getD_append_midAff
    (acc0 acc1 accm : List RatQ) (v0 v1 vm : RatQ)
    (hlen01 : acc0.length = acc1.length)
    (hlen0m : acc0.length = accm.length)
    (hacc : ∀ i, MidAff (acc0.getD i (qOfInt 0)) (acc1.getD i (qOfInt 0)) (accm.getD i (qOfInt 0)))
    (hv : MidAff v0 v1 vm) :
    ∀ i, MidAff ((acc0 ++ [v0]).getD i (qOfInt 0))
                ((acc1 ++ [v1]).getD i (qOfInt 0))
                ((accm ++ [vm]).getD i (qOfInt 0)) := by
  have getD_app : ∀ (xs : List RatQ) (v : RatQ) (i : Nat),
      (xs ++ [v]).getD i (qOfInt 0) =
      if i < xs.length then xs.getD i (qOfInt 0)
      else if i = xs.length then v else qOfInt 0 := by
    intro xs v i
    induction xs generalizing i with
    | nil =>
      cases i with
      | zero => simp
      | succ k => simp
    | cons x xs ih =>
      cases i with
      | zero => simp
      | succ k =>
        simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
        rw [ih k]
        by_cases hk : k < xs.length
        · have h1 : k + 1 < xs.length + 1 := by omega
          simp [hk, h1]
        · by_cases heq : k = xs.length
          · have h1 : ¬(k + 1 < xs.length + 1) := by omega
            have h2 : k + 1 = xs.length + 1 := by omega
            simp [hk, heq, h1, h2]
          · have h1 : ¬(k + 1 < xs.length + 1) := by omega
            have h2 : k + 1 ≠ xs.length + 1 := by omega
            simp [hk, heq, h1, h2]
  intro i
  rw [getD_app acc0 v0 i, getD_app acc1 v1 i, getD_app accm vm i, ← hlen01, ← hlen0m]
  split
  · exact hacc i
  · split
    · exact hv
    · exact midAff_const (qOfInt 0)

private theorem evalLinTerms_midAff
    (vals0 vals1 valsm : List RatQ) (terms : List LinTerm)
    (hvals : ∀ i, MidAff (vals0.getD i (qOfInt 0)) (vals1.getD i (qOfInt 0)) (valsm.getD i (qOfInt 0))) :
    MidAff (evalLinTerms vals0 terms) (evalLinTerms vals1 terms) (evalLinTerms valsm terms) := by
  induction terms with
  | nil => exact midAff_const (qOfInt 0)
  | cons t rest ih =>
    simp only [evalLinTerms]
    exact midAff_add (midAff_scale _ (hvals t.idx)) ih

private theorem evalSingleNode_midAff
    (vals0 vals1 valsm : List RatQ) (x0 x1 xm : RatQ) (n : PolyDAGNode)
    (hx : MidAff x0 x1 xm)
    (hvals : ∀ i, MidAff (vals0.getD i (qOfInt 0)) (vals1.getD i (qOfInt 0)) (valsm.getD i (qOfInt 0)))
    (hnomul : n.isMul = false) :
    MidAff (evalSingleNode vals0 x0 n) (evalSingleNode vals1 x1 n) (evalSingleNode valsm xm n) := by
  cases n with
  | var => exact hx
  | const num den => exact midAff_const _
  | lincomb terms => exact evalLinTerms_midAff vals0 vals1 valsm terms hvals
  | mul a b => simp [PolyDAGNode.isMul] at hnomul

private theorem evalDAGNodes_midAff
    (x0 x1 xm : RatQ) (nodes : List PolyDAGNode)
    (acc0 acc1 accm : List RatQ)
    (hx : MidAff x0 x1 xm)
    (hlen01 : acc0.length = acc1.length)
    (hlen0m : acc0.length = accm.length)
    (hacc : ∀ i, MidAff (acc0.getD i (qOfInt 0)) (acc1.getD i (qOfInt 0)) (accm.getD i (qOfInt 0)))
    (hnomul : ∀ n ∈ nodes, n.isMul = false) :
    ∀ i, MidAff ((evalDAGNodes x0 nodes acc0).getD i (qOfInt 0))
                ((evalDAGNodes x1 nodes acc1).getD i (qOfInt 0))
                ((evalDAGNodes xm nodes accm).getD i (qOfInt 0)) := by
  induction nodes generalizing acc0 acc1 accm with
  | nil => exact hacc
  | cons n rest ih =>
    simp only [evalDAGNodes]
    have hv := evalSingleNode_midAff acc0 acc1 accm x0 x1 xm n hx hacc (hnomul n (List.Mem.head _))
    apply ih
    · simp [hlen01]
    · simp [hlen0m]
    · exact getD_append_midAff acc0 acc1 accm _ _ _ hlen01 hlen0m hacc hv
    · intro m hm; exact hnomul m (List.Mem.tail _ hm)

private theorem dagMulCost_eq_zero_no_mul (dag : PolyDAG) (h0 : dagMulCost dag = 0) :
    ∀ n ∈ dag.nodes, n.isMul = false := by
  unfold dagMulCost at h0
  have hnil : dag.nodes.filter (fun n => n.isMul) = [] := List.eq_nil_of_length_eq_zero h0
  intro n hn
  cases h : n.isMul
  · rfl
  · exfalso
    have hmem : n ∈ dag.nodes.filter (fun n => n.isMul) := List.mem_filter.mpr ⟨hn, h⟩
    rw [hnil] at hmem
    cases hmem

private theorem evalDAG_midAff (dag : PolyDAG) (outIdx : Nat) (x0 x1 xm : RatQ)
    (h0 : dagMulCost dag = 0) (hx : MidAff x0 x1 xm) :
    MidAff (evalDAG dag outIdx x0) (evalDAG dag outIdx x1) (evalDAG dag outIdx xm) :=
  evalDAGNodes_midAff x0 x1 xm dag.nodes [] [] [] hx rfl rfl (fun _ => midAff_const _)
    (dagMulCost_eq_zero_no_mul dag h0) outIdx

/-- Key algebraic identity: if `pm + pm = p0 + p1` (`qEq`), then
    `(ym + ym) - (y0 + y1) = ((ym - pm) + (ym - pm)) + ((p0 - y0) + (p1 - y1))`. -/
private theorem qSub_midpoint_decomp (y0 y1 ym p0 p1 pm : RatQ)
    (hmid : qEq (qAdd pm pm) (qAdd p0 p1)) :
    qEq (qSub (qAdd ym ym) (qAdd y0 y1))
        (qAdd (qAdd (qSub ym pm) (qSub ym pm)) (qAdd (qSub p0 y0) (qSub p1 y1))) := by
  have step1 : ∀ a b c d : RatQ,
      qEq (qAdd (qSub a b) (qSub c d)) (qSub (qAdd a c) (qAdd b d)) := by
    intro a b c d
    unfold qEq qAdd qSub
    simp only [ofNat_mul_eq, Int.add_mul, Int.sub_mul]
    have t1 : a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den) *
        (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
        a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den) *
        (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have t2 : b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat d.den) *
        (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
        b.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat c.den) *
        (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have t3 : c.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat b.den) *
        (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
        c.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat d.den) *
        (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have t4 : d.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) *
        (Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den)) =
        d.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) *
        (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    omega
  have step2 : ∀ a b c : RatQ, qEq (qSub a c) (qAdd (qSub a b) (qSub b c)) := by
    intro a b c
    unfold qEq qSub qAdd
    simp only [ofNat_mul_eq, Int.sub_mul, Int.add_mul]
    have t1 : a.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat b.den * Int.ofNat c.den)) =
        a.num * Int.ofNat b.den * (Int.ofNat b.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have t2 : c.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat b.den * Int.ofNat c.den)) =
        c.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have t3 : b.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat c.den) =
        b.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    omega
  have hsub_congr : ∀ a a' b b' : RatQ, qEq a a' → qEq b b' → qEq (qSub a b) (qSub a' b') := by
    intro a a' b b' ha hb
    unfold qEq qSub at *
    simp only [ofNat_mul_eq, Int.sub_mul]
    have e1 : a.num * Int.ofNat b.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
        (a.num * Int.ofNat a'.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have e1' : a'.num * Int.ofNat b'.den * (Int.ofNat a.den * Int.ofNat b.den) =
        (a'.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat b'.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have e2 : b.num * Int.ofNat a.den * (Int.ofNat a'.den * Int.ofNat b'.den) =
        (b.num * Int.ofNat b'.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    have e2' : b'.num * Int.ofNat a'.den * (Int.ofNat a.den * Int.ofNat b.den) =
        (b'.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
      simp only [Int.mul_assoc, int_mul_lc, Int.mul_comm]
    rw [e1, ha, ← e1', e2, hb, ← e2']
  have hA := step2 (qAdd ym ym) (qAdd pm pm) (qAdd y0 y1)
  have hB := qAdd_congr (qEq_symm (step1 ym pm ym pm))
    (qEq_trans (hsub_congr (qAdd pm pm) (qAdd p0 p1) (qAdd y0 y1) (qAdd y0 y1) hmid (qEq_refl' _))
      (qEq_symm (step1 p0 y0 p1 y1)))
  exact qEq_trans hA hB

private theorem qAdd_four_eq_mul4 (e : RatQ) :
    qEq (qAdd (qAdd e e) (qAdd e e)) (qMul (qOfInt 4) e) := by
  unfold qEq qAdd qMul qOfInt
  simp only [ofNat_mul_eq]
  change ((e.num * Int.ofNat e.den + e.num * Int.ofNat e.den) * (Int.ofNat e.den * Int.ofNat e.den) +
          (e.num * Int.ofNat e.den + e.num * Int.ofNat e.den) * (Int.ofNat e.den * Int.ofNat e.den)) *
         ((1 : Int) * Int.ofNat e.den) =
         (4 : Int) * e.num * (Int.ofNat e.den * Int.ofNat e.den * (Int.ofNat e.den * Int.ofNat e.den))
  have h1 : e.num * Int.ofNat e.den * (Int.ofNat e.den * Int.ofNat e.den) * ((1 : Int) * Int.ofNat e.den) =
      e.num * (Int.ofNat e.den * Int.ofNat e.den * (Int.ofNat e.den * Int.ofNat e.den)) := by
    simp only [Int.one_mul, Int.mul_one, Int.mul_assoc, int_mul_lc, Int.mul_comm]
  simp only [Int.add_mul]
  rw [h1]
  have h4 : (4 : Int) * e.num * (Int.ofNat e.den * Int.ofNat e.den * (Int.ofNat e.den * Int.ofNat e.den)) =
      (4 : Int) * (e.num * (Int.ofNat e.den * Int.ofNat e.den * (Int.ofNat e.den * Int.ofNat e.den))) := by
    rw [Int.mul_assoc]
  rw [h4]
  omega

/-- **Universal Zero-Multiplication Lower-Bound Theorem (`checkZeroMulAffineImpossible_sound`)**:
    If `checkZeroMulAffineImpossible spec cert = true`, then EVERY valid polynomial DAG
    accepted by `checkPolyDAGApprox spec dag intervals expectedCost = true` requires at
    least one multiplication (`1 ≤ expectedCost`). -/
theorem checkZeroMulAffineImpossible_sound
    (spec : PolyDAGSpec)
    (cert : AffineMidpointCert)
    (hcert : checkZeroMulAffineImpossible spec cert = true)
    (dag : PolyDAG)
    (intervals : List (Int × Int))
    (expectedCost : Nat)
    (hacc : checkPolyDAGApprox spec dag intervals expectedCost = true) :
    1 ≤ expectedCost := by
  unfold checkZeroMulAffineImpossible at hcert
  have hDom : 0 < spec.domainScale := by
    by_cases h : 0 < spec.domainScale
    · exact h
    · simp [h] at hcert
  simp only [hDom, ↓reduceDIte] at hcert
  have hEps : 0 < spec.epsDen := by
    by_cases h : 0 < spec.epsDen
    · exact h
    · simp [h] at hcert
  simp only [hEps, ↓reduceDIte] at hcert
  have hx0 : 0 < cert.x0Den := by
    by_cases h : 0 < cert.x0Den
    · exact h
    · simp [h] at hcert
  simp only [hx0, ↓reduceDIte] at hcert
  have hx1 : 0 < cert.x1Den := by
    by_cases h : 0 < cert.x1Den
    · exact h
    · simp [h] at hcert
  simp only [hx1, ↓reduceDIte] at hcert
  have hxm : 0 < cert.xmDen := by
    by_cases h : 0 < cert.xmDen
    · exact h
    · simp [h] at hcert
  simp only [hxm, ↓reduceDIte] at hcert
  have hy0 : 0 < cert.y0Den := by
    by_cases h : 0 < cert.y0Den
    · exact h
    · simp [h] at hcert
  simp only [hy0, ↓reduceDIte] at hcert
  have hy1 : 0 < cert.y1Den := by
    by_cases h : 0 < cert.y1Den
    · exact h
    · simp [h] at hcert
  simp only [hy1, ↓reduceDIte] at hcert
  have hym : 0 < cert.ymDen := by
    by_cases h : 0 < cert.ymDen
    · exact h
    · simp [h] at hcert
  simp only [hym, ↓reduceDIte] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hj_lt⟩, hx0Lo⟩, hx0Hi⟩, hx1Lo⟩, hx1Hi⟩, hxmLo⟩, hxmHi⟩, hmidB⟩,
    htgt0⟩, htgt1⟩, htgtm⟩, hdevGt⟩ := hcert
  let x0 := qScaled cert.x0Num cert.x0Den hx0
  let x1 := qScaled cert.x1Num cert.x1Den hx1
  let xm := qScaled cert.xmNum cert.xmDen hxm
  let y0 := qScaled cert.y0Num cert.y0Den hy0
  let y1 := qScaled cert.y1Num cert.y1Den hy1
  let ym := qScaled cert.ymNum cert.ymDen hym
  let eps := qScaled (Int.ofNat spec.epsNum) spec.epsDen hEps
  obtain ⟨hDom', hEps', hCostEq, _, _, hOutLen, hApprox⟩ :=
    checkPolyDAGApprox_sound spec dag intervals expectedCost hacc
  by_cases hpos : 1 ≤ expectedCost
  · exact hpos
  · exfalso
    have hzero : expectedCost = 0 := by omega
    have hmul0 : dagMulCost dag = 0 := hCostEq.trans hzero
    have hj_out : cert.outIdx < dag.outputs.length := hOutLen.symm ▸ hj_lt
    have hrel0 : targetRel (spec.targets.getD cert.outIdx .signOne) x0 y0 :=
      checkTargetRel_sound _ x0 y0 htgt0
    have hrel1 : targetRel (spec.targets.getD cert.outIdx .signOne) x1 y1 :=
      checkTargetRel_sound _ x1 y1 htgt1
    have hrelm : targetRel (spec.targets.getD cert.outIdx .signOne) xm ym :=
      checkTargetRel_sound _ xm ym htgtm
    have herr0 : qLe (qAbs (qSub (evalDAG dag (dag.outputs.getD cert.outIdx 0) x0) y0)) eps :=
      hApprox x0 (qLe_of_qLeBool hx0Lo) (qLe_of_qLeBool hx0Hi) cert.outIdx hj_out y0 hrel0
    have herr1 : qLe (qAbs (qSub (evalDAG dag (dag.outputs.getD cert.outIdx 0) x1) y1)) eps :=
      hApprox x1 (qLe_of_qLeBool hx1Lo) (qLe_of_qLeBool hx1Hi) cert.outIdx hj_out y1 hrel1
    have herrm : qLe (qAbs (qSub (evalDAG dag (dag.outputs.getD cert.outIdx 0) xm) ym)) eps :=
      hApprox xm (qLe_of_qLeBool hxmLo) (qLe_of_qLeBool hxmHi) cert.outIdx hj_out ym hrelm
    have herrm_sym : qLe (qAbs (qSub ym (evalDAG dag (dag.outputs.getD cert.outIdx 0) xm))) eps :=
      qLe_of_qEq_left (qSub_symm_abs _ _) herrm
    have hmidX : MidAff x0 x1 xm := qEq_of_qEqBool hmidB
    have hmidP := evalDAG_midAff dag (dag.outputs.getD cert.outIdx 0) x0 x1 xm hmul0 hmidX
    let p0 := evalDAG dag (dag.outputs.getD cert.outIdx 0) x0
    let p1 := evalDAG dag (dag.outputs.getD cert.outIdx 0) x1
    let pm := evalDAG dag (dag.outputs.getD cert.outIdx 0) xm
    have hdecomp := qSub_midpoint_decomp y0 y1 ym p0 p1 pm hmidP
    have htri1 : qLe (qAbs (qSub (qAdd ym ym) (qAdd y0 y1)))
        (qAdd (qAbs (qAdd (qSub ym pm) (qSub ym pm))) (qAbs (qAdd (qSub p0 y0) (qSub p1 y1)))) :=
      qLe_of_qEq_left (qEq_symm (qAbs_congr hdecomp)) (qAbs_add_le _ _)
    have htri2 : qLe (qAdd (qAbs (qAdd (qSub ym pm) (qSub ym pm))) (qAbs (qAdd (qSub p0 y0) (qSub p1 y1))))
        (qAdd (qAdd (qAbs (qSub ym pm)) (qAbs (qSub ym pm)))
              (qAdd (qAbs (qSub p0 y0)) (qAbs (qSub p1 y1)))) :=
      qAdd_le_add (qAbs_add_le _ _) (qAbs_add_le _ _)
    have hsumLe : qLe (qAdd (qAdd (qAbs (qSub ym pm)) (qAbs (qSub ym pm)))
                            (qAdd (qAbs (qSub p0 y0)) (qAbs (qSub p1 y1))))
                      (qAdd (qAdd eps eps) (qAdd eps eps)) :=
      qAdd_le_add (qAdd_le_add herrm_sym herrm_sym) (qAdd_le_add herr0 herr1)
    have hdevLe : qLe (qAbs (qSub (qAdd ym ym) (qAdd y0 y1))) (qMul (qOfInt 4) eps) :=
      qLe_of_qEq_right (qAdd_four_eq_mul4 eps) (qLe_trans htri1 (qLe_trans htri2 hsumLe))
    exact qLt_not_qLe (qLt_of_qLtBool hdevGt) hdevLe

-- ============================================================================
-- Concrete Certified Lower Bounds: ML013-2 and ML013-3
-- ============================================================================

/-- Frozen `PolyDAGSpec` for `ML013-2` (`spectralFilter 1/2` on `[0, 1]`, `ε = 8/100`). -/
def spec_ml013_2 : PolyDAGSpec :=
  { domainScale := 100
    domainLo := 0
    domainHi := 100
    epsNum := 8
    epsDen := 100
    targets := [TargetKind.spectralFilter 1 2]
    maxNodes := 48
    maxMuls := 32
    maxTerms := 24
    maxCoeffAbs := 100000000000
    maxDenom := 100000000000
    workScale := 10000
    maxIntervals := 256 }

/-- Midpoint witness for `ML013-2`: `f(0) = 0`, `f(1) = 2/3`, `f(1/2) = 2/3`,
    giving `|2 * f(1/2) - (f(0) + f(1))| = 2/3 > 8/25 = 4 * ε`. -/
def cert_ml013_2 : AffineMidpointCert :=
  { outIdx := 0
    x0Num := 0, x0Den := 1
    x1Num := 1, x1Den := 1
    xmNum := 1, xmDen := 2
    y0Num := 0, y0Den := 1
    y1Num := 2, y1Den := 3
    ymNum := 2, ymDen := 3 }

theorem lb_ml013_2_ok : checkZeroMulAffineImpossible spec_ml013_2 cert_ml013_2 = true := rfl

theorem opt_ml013_2
    (dag : PolyDAG) (intervals : List (Int × Int)) (cost : Nat)
    (h : checkPolyDAGApprox spec_ml013_2 dag intervals cost = true) :
    1 ≤ cost :=
  checkZeroMulAffineImpossible_sound spec_ml013_2 cert_ml013_2 lb_ml013_2_ok dag intervals cost h

/-- Frozen `PolyDAGSpec` for `ML013-3` (`spectralFilter 7/20` on `[0, 1]`, `ε = 12/100`). -/
def spec_ml013_3 : PolyDAGSpec :=
  { domainScale := 100
    domainLo := 0
    domainHi := 100
    epsNum := 12
    epsDen := 100
    targets := [TargetKind.spectralFilter 7 20]
    maxNodes := 48
    maxMuls := 32
    maxTerms := 24
    maxCoeffAbs := 100000000000
    maxDenom := 100000000000
    workScale := 10000
    maxIntervals := 256 }

/-- Midpoint witness for `ML013-3`: `f(0) = 0`, `f(1) = 20/27`, `f(1/2) = 5/6`,
    giving `|2 * f(1/2) - (f(0) + f(1))| = 25/27 > 12/25 = 4 * ε`. -/
def cert_ml013_3 : AffineMidpointCert :=
  { outIdx := 0
    x0Num := 0, x0Den := 1
    x1Num := 1, x1Den := 1
    xmNum := 1, xmDen := 2
    y0Num := 0, y0Den := 1
    y1Num := 20, y1Den := 27
    ymNum := 5, ymDen := 6 }

theorem lb_ml013_3_ok : checkZeroMulAffineImpossible spec_ml013_3 cert_ml013_3 = true := rfl

theorem opt_ml013_3
    (dag : PolyDAG) (intervals : List (Int × Int)) (cost : Nat)
    (h : checkPolyDAGApprox spec_ml013_3 dag intervals cost = true) :
    1 ≤ cost :=
  checkZeroMulAffineImpossible_sound spec_ml013_3 cert_ml013_3 lb_ml013_3_ok dag intervals cost h

/-- Universal non-negativity lower bound for any `PolyDAGApprox` contract:
    every verified multiplication count is a natural number, so `0 ≤ cost`
    unconditionally over the full admissible space. Used to certify zero-cost
    community incumbents (`ML013-1`, `ML029-1/2/3`, `ML063-1/2/3`, `ML064-1/2/3`)
    as formally optimal (`0` points anti-farming). -/
theorem polyDAG_zero_cost_lb
    (spec : PolyDAGSpec) (dag : PolyDAG) (intervals : List (Int × Int)) (cost : Nat)
    (_h : checkPolyDAGApprox spec dag intervals cost = true) :
    0 ≤ cost :=
  Nat.zero_le cost

end RaceToZero.Families.PolyDAGAffineLowerBound
