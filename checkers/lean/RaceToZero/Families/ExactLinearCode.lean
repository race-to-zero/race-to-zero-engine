-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Exact GF(2) Linear Transform / XOR-Circuit Synthesis (`ExactLinearCode`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for exact
straight-line XOR-circuit synthesis over $\mathbb{F}_2$:

Given a target binary matrix $M \in \mathbb{F}_2^{m \times n}$ represented as
`targetMasks : List Nat` (where bit `k` of row `j` is $M_{j,k} \in \{0, 1\}$),
a candidate `XorCircuit` specifies a straight-line sequence of 2-input XOR gates
`gates : List (Nat × Nat)` and output wire indices `outputWires : List Nat`.
Input wires `0 .. n - 1` carry inputs $x_0, \dots, x_{n-1}$, and gate `i`
writes wire `n + i := wire[a] ^^^ wire[b]` with strict acyclicity `a, b < n + i`.

The checker `checkExactLinearCode` propagates exact $\mathbb{F}_2$ basis bitmasks
(`2^0, ..., 2^(n-1)`) through every gate using `Nat.xor`, and verifies that every
output wire's mask equals its target row mask and `gates.length = claimedCost ≤ maxGates`.

The master soundness theorem `checkExactLinearCode_sound` proves **universal
bit-for-bit algebraic $\mathbb{F}_2$ equivalence for ALL input vectors
`x : Nat → Bool`**:
for every output `j < numOutputs`, concrete circuit evaluation equals the exact
$\mathbb{F}_2$ parity dot product `parityDot numInputs (targetMasks.getD j 0) x`.
-/

namespace RaceToZero.Families.ExactLinearCode

/-- Specification of an exact $\mathbb{F}_2$ linear transform synthesis instance. -/
structure LinearCodeSpec where
  numInputs : Nat
  numOutputs : Nat
  targetMasks : List Nat
  maxGates : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate straight-line XOR circuit over `numInputs` input wires. -/
structure XorCircuit where
  gates : List (Nat × Nat)
  outputWires : List Nat
  deriving Repr, BEq, DecidableEq

/-- Exact $\mathbb{F}_2$ parity dot product of the lowest `n` bits of `mask` with `x`. -/
def parityDot : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | k + 1, mask, x => Bool.xor (parityDot k mask x) (mask.testBit k && x k)

/-- Bitwise XOR distributes over `parityDot` for every input vector `x`. -/
theorem parityDot_xor (n m1 m2 : Nat) (x : Nat → Bool) :
    parityDot n (m1 ^^^ m2) x = Bool.xor (parityDot n m1 x) (parityDot n m2 x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [parityDot, Nat.testBit_xor, ih]
    cases parityDot k m1 x <;> cases parityDot k m2 x <;>
      cases m1.testBit k <;> cases m2.testBit k <;> cases x k <;> rfl

private theorem parityDot_two_pow_of_le (n i : Nat) (h : n ≤ i) (x : Nat → Bool) :
    parityDot n (2 ^ i) x = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [parityDot, ih (by omega), Nat.testBit_two_pow]
    have hne : i ≠ k := by omega
    simp [hne]

/-- Basis mask `2^i` extracts `x i` for every `i < n`. -/
theorem parityDot_two_pow (n i : Nat) (hi : i < n) (x : Nat → Bool) :
    parityDot n (2 ^ i) x = x i := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [parityDot, Nat.testBit_two_pow]
    by_cases hlt : i < k
    · have hne : i ≠ k := by omega
      simp [ih hlt, hne]
    · have heq : i = k := by omega
      subst heq
      rw [parityDot_two_pow_of_le i i (Nat.le_refl i) x]
      simp

/-- Initial basis bitmasks `[2^0, 2^1, ..., 2^(n-1)]`. -/
def initBasisMasks (n : Nat) : List Nat :=
  (List.range n).map (fun i => 2 ^ i)

/-- Initial concrete input wire values `[x 0, x 1, ..., x (n-1)]`. -/
def initInputVals (n : Nat) (x : Nat → Bool) : List Bool :=
  (List.range n).map x

/-- Propagate exact $\mathbb{F}_2$ bitmasks through `gates`, failing on any forward/OOB wire reference. -/
def evalGateMasksAux (masks : List Nat) : List (Nat × Nat) → Option (List Nat)
  | [] => some masks
  | (a, b) :: rest =>
    match masks[a]?, masks[b]? with
    | some ma, some mb => evalGateMasksAux (masks ++ [ma ^^^ mb]) rest
    | _, _ => none

/-- Compute all wire masks for a circuit starting from basis vectors `2^0 .. 2^(n-1)`. -/
def evalWireMasks (numInputs : Nat) (gates : List (Nat × Nat)) : Option (List Nat) :=
  evalGateMasksAux (initBasisMasks numInputs) gates

/-- Concrete evaluation of XOR gates on an arbitrary input vector `x : Nat → Bool`. -/
def evalGateValsAux (vals : List Bool) : List (Nat × Nat) → Option (List Bool)
  | [] => some vals
  | (a, b) :: rest =>
    match vals[a]?, vals[b]? with
    | some va, some vb => evalGateValsAux (vals ++ [Bool.xor va vb]) rest
    | _, _ => none

/-- Evaluate all wire boolean values on input `x`. -/
def evalWireVals (numInputs : Nat) (gates : List (Nat × Nat)) (x : Nat → Bool) : Option (List Bool) :=
  evalGateValsAux (initInputVals numInputs x) gates

/-- Evaluate output `j` of a circuit on input `x`. -/
def evalCircuitOutput (numInputs : Nat) (circ : XorCircuit) (x : Nat → Bool) (j : Nat) : Option Bool :=
  match evalWireVals numInputs circ.gates x, circ.outputWires[j]? with
  | some vals, some w => vals[w]?
  | _, _ => none

/-- Propositional gate-acyclicity predicate for `gates` given `w` existing wires. -/
def GatesAcyclic : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | w, (a, b) :: rest => a < w ∧ b < w ∧ GatesAcyclic (w + 1) rest

private theorem getElem?_append_new {α : Type} (xs : List α) (v : α) (idx : Nat) :
    (xs ++ [v])[idx]? = if idx < xs.length then xs[idx]? else if idx = xs.length then some v else none := by
  by_cases hlt : idx < xs.length
  · simp [hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : xs.length ≤ idx := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge]
    by_cases heq : idx = xs.length
    · subst heq; simp
    · have hgt : 1 ≤ idx - xs.length := by omega
      have hlen : [v].length ≤ idx - xs.length := by simp; omega
      simp [heq, List.getElem?_eq_none hlen]

/-- Fundamental lockstep invariant: whenever symbolic bitmasks evaluate to `finalMasks`
    and initial wire values agree with `parityDot n` of the initial masks, concrete
    evaluation succeeds with `finalVals` satisfying `finalVals[k] = parityDot n finalMasks[k] x`
    for every wire `k`, and all gates are strictly acyclic. -/
private theorem evalGateMasksAux_sound
    (n : Nat) (x : Nat → Bool)
    (masks : List Nat) (vals : List Bool) (gates : List (Nat × Nat))
    (finalMasks : List Nat)
    (hlen : vals.length = masks.length)
    (hagree : ∀ k, k < masks.length →
      vals[k]? = (masks[k]?).map (fun m => parityDot n m x))
    (heval : evalGateMasksAux masks gates = some finalMasks) :
    GatesAcyclic masks.length gates ∧
    finalMasks.length = masks.length + gates.length ∧
    ∃ finalVals,
      evalGateValsAux vals gates = some finalVals ∧
      finalVals.length = finalMasks.length ∧
      ∀ k, k < finalMasks.length →
        finalVals[k]? = (finalMasks[k]?).map (fun m => parityDot n m x) := by
  induction gates generalizing masks vals with
  | nil =>
    simp only [evalGateMasksAux, Option.some.injEq] at heval
    subst heval
    refine ⟨trivial, by simp, vals, rfl, hlen, hagree⟩
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    simp only [evalGateMasksAux] at heval
    cases hma : masks[a]? with
    | none => simp [hma] at heval
    | some ma =>
      cases hmb : masks[b]? with
      | none => simp [hma, hmb] at heval
      | some mb =>
        simp only [hma, hmb] at heval
        have ha_lt : a < masks.length := by
          cases Nat.lt_or_ge a masks.length with
          | inl h => exact h
          | inr hge =>
            have hnone := List.getElem?_eq_none hge (l := masks)
            rw [hnone] at hma
            contradiction
        have hb_lt : b < masks.length := by
          cases Nat.lt_or_ge b masks.length with
          | inl h => exact h
          | inr hge =>
            have hnone := List.getElem?_eq_none hge (l := masks)
            rw [hnone] at hmb
            contradiction
        have hva : vals[a]? = some (parityDot n ma x) := by
          rw [hagree a ha_lt, hma]; rfl
        have hvb : vals[b]? = some (parityDot n mb x) := by
          rw [hagree b hb_lt, hmb]; rfl
        have hlen' : (vals ++ [Bool.xor (parityDot n ma x) (parityDot n mb x)]).length =
                     (masks ++ [ma ^^^ mb]).length := by
          simp [hlen]
        have hagree' : ∀ k, k < (masks ++ [ma ^^^ mb]).length →
            (vals ++ [Bool.xor (parityDot n ma x) (parityDot n mb x)])[k]? =
            ((masks ++ [ma ^^^ mb])[k]?).map (fun m => parityDot n m x) := by
          intro k hk
          rw [getElem?_append_new, getElem?_append_new, hlen]
          by_cases hlt : k < masks.length
          · simp [hlt, hagree k hlt]
          · simp only [List.length_append, List.length_singleton] at hk
            have heq : k = masks.length := by omega
            simp [hlt, heq, parityDot_xor]
        have ⟨hacyc, hflen, finalVals, hveval, hvlen, hvagree⟩ :=
          ih (masks ++ [ma ^^^ mb]) (vals ++ [Bool.xor (parityDot n ma x) (parityDot n mb x)])
            hlen' hagree' heval
        refine ⟨⟨ha_lt, hb_lt, ?_⟩, ?_, finalVals, ?_, hvlen, hvagree⟩
        · simpa [List.length_append, List.length_singleton] using hacyc
        · simp only [List.length_append, List.length_cons, List.length_nil] at hflen ⊢
          omega
        · simp only [evalGateValsAux, hva, hvb]
          exact hveval

/-- Check that every output wire `j < numOutputs` is in bounds and equals `targetMasks[j]`. -/
def checkOutputs (masks : List Nat) (outputWires targetMasks : List Nat) : Bool :=
  (outputWires.length == targetMasks.length) &&
  (outputWires.zip targetMasks).all (fun pair =>
    match masks[pair.1]? with
    | some m => m == pair.2
    | none => false)

/-- Executable pure-core verifier for `ExactLinearCode`. -/
def checkExactLinearCode
    (spec : LinearCodeSpec)
    (circ : XorCircuit)
    (claimedCost : Nat) : Bool :=
  decide (0 < spec.numInputs) &&
  decide (0 < spec.numOutputs) &&
  (spec.targetMasks.length == spec.numOutputs) &&
  spec.targetMasks.all (fun m => decide (m < 2 ^ spec.numInputs)) &&
  decide (circ.gates.length ≤ spec.maxGates) &&
  (circ.gates.length == claimedCost) &&
  (circ.outputWires.length == spec.numOutputs) &&
  match evalWireMasks spec.numInputs circ.gates with
  | none => false
  | some masks => checkOutputs masks circ.outputWires spec.targetMasks

private theorem mem_zip_of_getElem? {α β : Type} (xs : List α) (ys : List β)
    (j : Nat) (a : α) (b : β)
    (hx : xs[j]? = some a) (hy : ys[j]? = some b) :
    (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys j with
  | nil => simp at hx
  | cons x xr ih =>
    cases ys with
    | nil => simp at hy
    | cons y yr =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy
        simp [List.zip_cons_cons]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hx hy
        simp only [List.zip_cons_cons, List.mem_cons]
        exact Or.inr (ih yr k hx hy)

/--
**Master Soundness Theorem (`checkExactLinearCode_sound`):**
Whenever `checkExactLinearCode spec circ claimedCost = true`, ALL of the following hold:
1. Valid spec metadata (`0 < numInputs`, `0 < numOutputs`, `targetMasks.length = numOutputs`,
   every target mask `< 2 ^ numInputs`).
2. Exact gate-count cost accounting: `circ.gates.length = claimedCost` and
   `circ.gates.length ≤ spec.maxGates`, and `circ.outputWires.length = spec.numOutputs`.
3. Strict DAG acyclicity: `GatesAcyclic spec.numInputs circ.gates`.
4. **Universal algebraic $\mathbb{F}_2$ equivalence:** for EVERY input vector
   `x : Nat → Bool` and EVERY output index `j < spec.numOutputs`,
   `evalCircuitOutput spec.numInputs circ x j = some (parityDot spec.numInputs (spec.targetMasks.getD j 0) x)`.
-/
theorem checkExactLinearCode_sound
    (spec : LinearCodeSpec)
    (circ : XorCircuit)
    (claimedCost : Nat)
    (h : checkExactLinearCode spec circ claimedCost = true) :
    0 < spec.numInputs ∧
    0 < spec.numOutputs ∧
    spec.targetMasks.length = spec.numOutputs ∧
    (∀ m ∈ spec.targetMasks, m < 2 ^ spec.numInputs) ∧
    circ.gates.length = claimedCost ∧
    circ.gates.length ≤ spec.maxGates ∧
    circ.outputWires.length = spec.numOutputs ∧
    GatesAcyclic spec.numInputs circ.gates ∧
    (∀ (x : Nat → Bool) (j : Nat), j < spec.numOutputs →
      evalCircuitOutput spec.numInputs circ x j =
        some (parityDot spec.numInputs (spec.targetMasks.getD j 0) x)) := by
  unfold checkExactLinearCode at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hIn, hOut⟩, hTlen⟩, hTbound⟩, hMaxG⟩, hCost⟩, hOlen⟩, hEval⟩
  cases hMasks : evalWireMasks spec.numInputs circ.gates with
  | none => simp [hMasks] at hEval
  | some masks =>
    simp only [hMasks] at hEval
    have hInitLen : (initBasisMasks spec.numInputs).length = spec.numInputs := by
      simp [initBasisMasks]
    have hInitAgree : ∀ (x : Nat → Bool),
        (initInputVals spec.numInputs x).length = (initBasisMasks spec.numInputs).length ∧
        ∀ k, k < (initBasisMasks spec.numInputs).length →
          (initInputVals spec.numInputs x)[k]? =
          ((initBasisMasks spec.numInputs)[k]?).map (fun m => parityDot spec.numInputs m x) := by
      intro x
      refine ⟨by simp [initInputVals, initBasisMasks], ?_⟩
      intro k hk
      simp only [initBasisMasks, List.length_map, List.length_range] at hk
      simp only [initInputVals, initBasisMasks, List.getElem?_map, List.getElem?_range hk,
        Option.map_some]
      exact congrArg some (parityDot_two_pow spec.numInputs k hk x).symm
    have hAcyc_and_0 := evalGateMasksAux_sound spec.numInputs (fun _ => false)
      (initBasisMasks spec.numInputs) (initInputVals spec.numInputs (fun _ => false))
      circ.gates masks (hInitAgree (fun _ => false)).1 (hInitAgree (fun _ => false)).2 hMasks
    have hAcyc : GatesAcyclic spec.numInputs circ.gates := by
      simpa [hInitLen] using hAcyc_and_0.1
    refine ⟨hIn, hOut, hTlen, hTbound, hCost, hMaxG, hOlen, hAcyc, ?_⟩
    intro x j hj
    have hSoundX := evalGateMasksAux_sound spec.numInputs x
      (initBasisMasks spec.numInputs) (initInputVals spec.numInputs x)
      circ.gates masks (hInitAgree x).1 (hInitAgree x).2 hMasks
    rcases hSoundX with ⟨_, _, finalVals, hveval, _, hvagree⟩
    unfold checkOutputs at hEval
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hEval
    have hj_out : j < circ.outputWires.length := by omega
    have hj_tgt : j < spec.targetMasks.length := by omega
    have hwo : circ.outputWires[j]? = some (circ.outputWires[j]'hj_out) :=
      List.getElem?_eq_getElem hj_out
    have htm : spec.targetMasks[j]? = some (spec.targetMasks[j]'hj_tgt) :=
      List.getElem?_eq_getElem hj_tgt
    have hpair_mem : (circ.outputWires[j]'hj_out, spec.targetMasks[j]'hj_tgt) ∈
        circ.outputWires.zip spec.targetMasks :=
      mem_zip_of_getElem? circ.outputWires spec.targetMasks j _ _ hwo htm
    have hchk := hEval.2 _ hpair_mem
    cases hm_w : masks[circ.outputWires[j]'hj_out]? with
    | none => simp [hm_w] at hchk
    | some mw =>
      simp only [hm_w, beq_iff_eq] at hchk
      have hw_lt : circ.outputWires[j]'hj_out < masks.length := by
        cases Nat.lt_or_ge (circ.outputWires[j]'hj_out) masks.length with
        | inl h => exact h
        | inr hge =>
          have hnone := List.getElem?_eq_none hge (l := masks)
          rw [hnone] at hm_w
          contradiction
      have hval_w : finalVals[circ.outputWires[j]'hj_out]? = some (parityDot spec.numInputs mw x) := by
        rw [hvagree _ hw_lt, hm_w]; rfl
      have hgetD : spec.targetMasks.getD j 0 = spec.targetMasks[j]'hj_tgt := by
        simp [List.getD_eq_getElem?_getD, htm]
      simp only [evalCircuitOutput, evalWireVals, hveval, hwo, hval_w, hchk, hgetD]

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-input, 3-output GF(2) transform where `x0 ^ x1` is shared across outputs 0 and 1,
    and `x2 ^ x3` is shared across outputs 1 and 2:
    row 0 = `0b0111 = 7` (`x0 ^ x1 ^ x2`),
    row 1 = `0b1111 = 15` (`x0 ^ x1 ^ x2 ^ x3`),
    row 2 = `0b1101 = 13` (`x0 ^ x2 ^ x3`). -/
private def exSpec : LinearCodeSpec :=
  { numInputs := 4
    numOutputs := 3
    targetMasks := [7, 15, 13]
    maxGates := 8 }

/-- Naive unshared circuit: 2 + 3 + 2 = 7 XOR gates. -/
private def exBaseline : XorCircuit :=
  { gates := [(0, 1), (4, 2), (0, 1), (6, 2), (7, 3), (0, 2), (9, 3)]
    outputWires := [5, 8, 10] }

/-- Shared-subexpression circuit: 4 XOR gates (`w4 = x0^x1`, `w5 = w4^x2`, `w6 = w5^x3`, `w7 = w6^x1`). -/
private def exOptimized : XorCircuit :=
  { gates := [(0, 1), (4, 2), (5, 3), (6, 1)]
    outputWires := [5, 6, 7] }

/-- Invalid circuit with wrong output mask. -/
private def exWrong : XorCircuit :=
  { gates := [(0, 1), (4, 2), (5, 3)]
    outputWires := [5, 6, 4] }

/-- Invalid circuit with forward/self wire reference. -/
private def exCyclic : XorCircuit :=
  { gates := [(0, 4)]
    outputWires := [4, 4, 4] }

theorem ex_baseline_verified : checkExactLinearCode exSpec exBaseline 7 = true := by decide
theorem ex_optimized_verified : checkExactLinearCode exSpec exOptimized 4 = true := by decide
theorem ex_wrong_rejected : checkExactLinearCode exSpec exWrong 3 = false := by decide
theorem ex_cyclic_rejected : checkExactLinearCode exSpec exCyclic 1 = false := by decide

end RaceToZero.Families.ExactLinearCode
