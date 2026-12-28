-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.M03
import challenges.M03.v1.contract

/-!
# M03 v1 — Independent Formal Checker & Equivalence Proofs

Links `RaceToZero.M03.checkM03` directly to the authoritative extensional
specification `RaceToZero.Challenges.M03V1.satisfiesM03V1` for ANY candidate
program regardless of structural similarity to the reference implementation.

Reuses `RaceToZero.M03` and `challenges/M03/v1/contract.lean` with ZERO
duplicated definitions, ZERO `sorry`, ZERO `native_decide`, and ZERO custom
axioms (`leanprover/lean4:v4.14.0`).
-/

namespace RaceToZero.Challenges.M03V1

/-- Frozen reference M03 v1 program (`80` ops, reused from `RaceToZero.M03`). -/
def referenceProg : RaceToZero.M03.Prog := RaceToZero.M03.m03Baseline

/-- Frozen baseline M03 v1 program (`80` ops, reused from `RaceToZero.M03`). -/
def baselineProg : RaceToZero.M03.Prog := RaceToZero.M03.m03Baseline

/-- Verified candidate M03 v1 program (`48` ops, reused from `RaceToZero.M03`). -/
def candidate48Prog : RaceToZero.M03.Prog := RaceToZero.M03.m03Example

/-- Main checker soundness theorem: for ANY straight-line program `p` and cost
    `cost`, acceptance by `RaceToZero.M03.checkM03 p cost = true` implies full
    extensional equivalence to `specOutput` on EVERY integer input vector `x`
    of length `32`, plus exact cost `costOf p = cost`. -/
theorem checker_implies_m03v1_contract (p : RaceToZero.M03.Prog) (cost : Nat)
    (hcheck : RaceToZero.M03.checkM03 p cost = true) :
    satisfiesM03V1 p ∧ costOf p = cost := by
  have h0 := RaceToZero.M03.checkM03_sound p cost
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (h0 (List.replicate inputLen 0) (by simp [inputLen]) hcheck).1
    · exact (h0 (List.replicate inputLen 0) (by simp [inputLen]) hcheck).2.1
    · exact (h0 (List.replicate inputLen 0) (by simp [inputLen]) hcheck).2.2.2.1
    · intro x hx
      exact (h0 x hx hcheck).2.2.2.2
  · exact (h0 (List.replicate inputLen 0) (by simp [inputLen]) hcheck).2.2.1

/-- Reference program (`80` ops) satisfies the M03 v1 mathematical contract. -/
theorem reference_satisfies_contract_80 :
    satisfiesM03V1 referenceProg ∧ costOf referenceProg = 80 :=
  checker_implies_m03v1_contract referenceProg 80 RaceToZero.M03.m03_baseline

/-- Frozen baseline program (`80` ops) satisfies the M03 v1 mathematical contract. -/
theorem baseline_satisfies_contract_80 :
    satisfiesM03V1 baselineProg ∧ costOf baselineProg = 80 :=
  checker_implies_m03v1_contract baselineProg 80 RaceToZero.M03.m03_baseline

/-- Candidate `48`-op program satisfies the M03 v1 mathematical contract. -/
theorem candidate48_satisfies_contract_48 :
    satisfiesM03V1 candidate48Prog ∧ costOf candidate48Prog = 48 :=
  checker_implies_m03v1_contract candidate48Prog 48 RaceToZero.M03.m03_example

/-- Candidate `48`-op program strictly reduces the frozen work metric (`48 < 80`). -/
theorem candidate48_strict_improvement_over_baseline :
    satisfiesM03V1 candidate48Prog ∧
    satisfiesM03V1 baselineProg ∧
    strictImprovement candidate48Prog baselineProg := by
  have ⟨hc_sat, hc_cost⟩ := candidate48_satisfies_contract_48
  have ⟨hb_sat, hb_cost⟩ := baseline_satisfies_contract_80
  refine ⟨hc_sat, hb_sat, ?_⟩
  unfold strictImprovement
  omega

/-- Extensional equivalence: `candidate48Prog` agrees with `referenceProg` on
    every arbitrary-precision integer vector `x` of length `32`, independent of
    internal program structure. -/
theorem candidate48_extensional_equiv_reference (x : List Int) (hx : validInput x) :
    RaceToZero.M03.evalProg candidate48Prog x = RaceToZero.M03.evalProg referenceProg x := by
  have hc := candidate48_satisfies_contract_48.1.2.2.2 x hx
  have hr := reference_satisfies_contract_80.1.2.2.2 x hx
  rw [hc, hr]

/-- Negative check: corrupting output 0 is rejected by `checkM03`. -/
theorem invalid_bad_out0_rejected :
    RaceToZero.M03.checkM03 { candidate48Prog with out := 0 :: candidate48Prog.out.tail } 48 = false :=
  RaceToZero.M03.m03_reject_bad_out0

end RaceToZero.Challenges.M03V1
