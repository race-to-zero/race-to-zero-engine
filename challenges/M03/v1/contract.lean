-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.M03

/-!
# M03 v1 — Authoritative Formal Mathematical Contract

Specifies the mathematical obligation of challenge `M03 v1` (fixed 16×32 ternary
matrix-vector product, `y = W x`) completely independently of any candidate
program's internal structure, register order, or shared partial sums.

Reuses `RaceToZero.M03` directly (zero duplicated matrix definitions, zero
`sorry`, zero `native_decide`, zero custom axioms; pinned `leanprover/lean4:v4.14.0`).

Key boundary notes:
- **Exact domain:** Arbitrary-precision integer vectors `x : List Int` with
  `x.length = 32` (`validInput x`), producing `y : List Int` of length `16`.
- **Cost metric:** `binary_add_sub_ops` (`p.ops.length`), counting binary `+`/`-`
  instructions in a straight-line acyclic DAG (max `96` ops).
- **Finite-width `i32` caveat:** Every row of `weights` has L1 norm `≤ 6`
  (`weights_row_l1_le_6`), so for inputs in `[-2^28, 2^28]` every exact output
  entry lies strictly inside signed 32-bit range `(-2^31, 2^31)`
  (`output_in_i32_when_input_bounded`). Outside `|x_j| ≤ 2^28`, signed `i32`
  overflow IS possible — AND intermediate register overflow in an arbitrary
  candidate program is NOT ruled out by unbounded `Int` semantics alone.
- **No GPU/latency claim:** Satisfying `satisfiesM03V1` proves mathematical
  equivalence and exact op count only, never runtime speedup.
-/

namespace RaceToZero.Challenges.M03V1

/-- Frozen input vector length (registers `0..31`). -/
def inputLen : Nat := RaceToZero.M03.numInputs

/-- Frozen output vector length. -/
def outputLen : Nat := RaceToZero.M03.numOutputs

/-- Maximum permitted binary add/sub operations per submission. -/
def maxOps : Nat := RaceToZero.M03.maxOps

/-- Declared frozen work metric identifier. -/
def costMetricName : String := "binary_add_sub_ops"

/-- Frozen 16×32 ternary weight matrix `W` (reused verbatim from `RaceToZero.M03`). -/
def weights : List (List Int) := RaceToZero.M03.m03W

/-- Mathematical input domain: exact-length integer vectors of dimension 32. -/
def validInput (x : List Int) : Prop :=
  x.length = inputLen

/-- Extensional target function `y = W x` over arbitrary-precision integers. -/
def specOutput (x : List Int) : List Int :=
  RaceToZero.M03.matVec weights x

/-- Declared cost of a straight-line add/sub program: exact binary op count. -/
def costOf (p : RaceToZero.M03.Prog) : Nat :=
  p.ops.length

/-- Strict work-metric improvement required to earn a record over an incumbent. -/
def strictImprovement (candidate incumbent : RaceToZero.M03.Prog) : Prop :=
  costOf candidate < costOf incumbent

/-- Full extensional M03 v1 mathematical contract.
    Completely independent of implementation structure: any acyclic program of
    at most `96` binary `+`/`-` ops with `16` outputs that evaluates to
    `some (W x)` on EVERY integer vector `x` of length `32` satisfies it. -/
def satisfiesM03V1 (p : RaceToZero.M03.Prog) : Prop :=
  p.ops.length ≤ maxOps ∧
  p.out.length = outputLen ∧
  RaceToZero.M03.opsAcyclic inputLen p.ops = true ∧
  ∀ x : List Int, validInput x → RaceToZero.M03.evalProg p x = some (specOutput x)

/-- Input range guaranteeing every exact output entry fits in signed `i32`. -/
def inputBoundedI28 (x : List Int) : Prop :=
  ∀ v ∈ x, -(268435456 : Int) ≤ v ∧ v ≤ (268435456 : Int)

/-- L1 norm of an integer row vector. -/
def rowL1 : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs + rowL1 as

/-- Kernel-checked structural fact: `weights` has 16 rows, each of length 32. -/
theorem weights_shape :
    weights.length = outputLen ∧ weights.all (fun r => r.length == inputLen) = true := by
  decide

/-- Kernel-checked fact: every row of `weights` has L1 norm at most `6`. -/
theorem weights_row_l1_le_6 :
    weights.all (fun r => Nat.ble (rowL1 r) 6) = true := by
  decide

private theorem dot_natAbs_le (row x : List Int) (bound : Nat)
    (hx : ∀ v ∈ x, v.natAbs ≤ bound) :
    (RaceToZero.M03.dot row x).natAbs ≤ rowL1 row * bound := by
  induction row generalizing x with
  | nil => simp [RaceToZero.M03.dot, rowL1]
  | cons a as ih =>
    cases x with
    | nil => simp [RaceToZero.M03.dot, rowL1]
    | cons v vs =>
      simp only [RaceToZero.M03.dot, rowL1]
      have hv : v.natAbs ≤ bound := hx v (List.mem_cons_self _ _)
      have hvs : ∀ w ∈ vs, w.natAbs ≤ bound := fun w hw => hx w (List.mem_cons_of_mem _ hw)
      have hih := ih vs hvs
      have htri : (a * v + RaceToZero.M03.dot as vs).natAbs ≤
          (a * v).natAbs + (RaceToZero.M03.dot as vs).natAbs := Int.natAbs_add_le _ _
      have hmul : (a * v).natAbs = a.natAbs * v.natAbs := Int.natAbs_mul a v
      have hle1 : a.natAbs * v.natAbs ≤ a.natAbs * bound := Nat.mul_le_mul_left a.natAbs hv
      have hdist : (a.natAbs + rowL1 as) * bound = a.natAbs * bound + rowL1 as * bound :=
        Nat.add_mul a.natAbs (rowL1 as) bound
      omega

/-- Signed `i32` output safety theorem: when every input satisfies `|x_j| ≤ 2^28`,
    every exact output entry of `W x` lies strictly inside `(-2^31, 2^31)`.
    (Intermediate registers in candidate programs remain separate obligations.) -/
theorem output_in_i32_when_input_bounded (x : List Int) (hxb : inputBoundedI28 x) :
    ∀ y ∈ specOutput x, -(2147483648 : Int) < y ∧ y < (2147483648 : Int) := by
  intro y hy
  simp only [specOutput, RaceToZero.M03.matVec, List.mem_map] at hy
  obtain ⟨row, hrow_mem, rfl⟩ := hy
  have hrow_l1 : rowL1 row ≤ 6 := by
    have hall := weights_row_l1_le_6
    simp only [List.all_eq_true, Nat.ble_eq] at hall
    exact hall row hrow_mem
  have hx_abs : ∀ v ∈ x, v.natAbs ≤ 268435456 := by
    intro v hv
    have ⟨hl, hr⟩ := hxb v hv
    omega
  have hdot := dot_natAbs_le row x 268435456 hx_abs
  have hle : rowL1 row * 268435456 ≤ 6 * 268435456 :=
    Nat.mul_le_mul_right 268435456 hrow_l1
  have hbound : (RaceToZero.M03.dot row x).natAbs ≤ 1610612736 := by omega
  omega

end RaceToZero.Challenges.M03V1
