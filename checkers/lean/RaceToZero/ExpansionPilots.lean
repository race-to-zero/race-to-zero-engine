-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# ML Integration Pilot Soundness Obligations (`ML01`/`ML02`, `ML28`, `ML39`)

General-purpose formal checker soundness theorems for the ML integration pilots
in pure core Lean `4.14.0` (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).

Covered obligations:
- **ML01 / ML02 (SVM optimality gap certificate over `Int`):** weak-duality
  optimality gap soundness, dual box-feasibility checking (membership and
  indexed lookup), and equality-constraint checking with explicit rejection of
  nonzero signed imbalance.
- **ML28 (Decoder causal mask & saved-state memory budget):** causal mask
  blocks strictly future keys and allows past/self keys; saved-state byte
  budget soundness and fused-vs-unfused saving guarantee.
- **ML39 (MoE capacity-bounded routing):** routed-plus-dropped token
  conservation law, expert capacity bound soundness, and empty-expert validity.

Explicitly UNPROVED here (separate future modules / trust boundaries):
- IEEE-754 floating-point (FP64/FP32/BF16/FP16) rounding and cancellation error
  bounds (certificates here are proved over exact mathematical `Int`/`Nat`).
- Continuous calculus / autograd correctness for full training backpropagation.
- Softmax numerical stability, KKT stationarity / strong duality derivation,
  and Bean lowering / CUDA / GPU hardware execution trust boundaries.
-/

namespace RaceToZero.ExpansionPilots

-- ============================================================================
-- ML01 / ML02 — SVM optimality gap & dual feasibility certificates over `Int`
-- ============================================================================

/-- Weak-duality optimality gap soundness: if `dual ≤ opt ≤ primal` and the
    certified duality gap satisfies `primal - dual ≤ eps`, then the primal
    suboptimality gap satisfies `0 ≤ primal - opt ≤ eps`. -/
theorem svm_weak_duality_gap_sound (dual opt primal eps : Int)
    (hdual : dual ≤ opt) (hprimal : opt ≤ primal) (hgap : primal - dual ≤ eps) :
    primal - opt ≤ eps ∧ 0 ≤ primal - opt := by
  constructor <;> omega

/-- Boolean checker verifying every dual variable lies in `[0, C]`. -/
def checkDualBoxFeasible (alphas : List Int) (C : Int) : Bool :=
  alphas.all (fun α => decide (0 ≤ α ∧ α ≤ C))

private theorem mem_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.Mem.head xs
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      exact List.Mem.tail x (ih h)

private theorem checkDualBoxFeasible_mem (alphas : List Int) (C : Int)
    (h : checkDualBoxFeasible alphas C = true) :
    ∀ α ∈ alphas, 0 ≤ α ∧ α ≤ C := by
  induction alphas with
  | nil =>
    intro α hmem
    cases hmem
  | cons a rest ih =>
    simp only [checkDualBoxFeasible, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at h
    intro α hmem
    cases hmem with
    | head => exact h.1
    | tail _ htail => exact ih h.2 α htail

/-- Dual box-feasibility soundness: acceptance implies both membership and
    indexed elements satisfy `0 ≤ α ≤ C`. -/
theorem svm_dual_box_feasible_sound (alphas : List Int) (C : Int)
    (h : checkDualBoxFeasible alphas C = true) :
    (∀ α ∈ alphas, 0 ≤ α ∧ α ≤ C) ∧
    (∀ (i : Nat) (α : Int), alphas[i]? = some α → 0 ≤ α ∧ α ≤ C) := by
  have hmem := checkDualBoxFeasible_mem alphas C h
  exact ⟨hmem, fun _ α hi => hmem α (mem_of_getElem?_some hi)⟩

/-- Exact signed inner product `Σ_i y_i * α_i` over integer lists. -/
def signedSum : List Int → List Int → Int
  | y :: ys, α :: αs => y * α + signedSum ys αs
  | _, _ => 0

/-- Boolean checker for the SVM dual equality constraint `Σ_i y_i * α_i = 0`
    with matching label and multiplier list lengths. -/
def checkSvmEquality (ys alphas : List Int) : Bool :=
  decide (ys.length = alphas.length ∧ signedSum ys alphas = 0)

/-- Equality check soundness and completeness over exact integers. -/
theorem svm_equality_check_sound (ys alphas : List Int) :
    checkSvmEquality ys alphas = true ↔
      (ys.length = alphas.length ∧ signedSum ys alphas = 0) := by
  simp [checkSvmEquality]

/-- Nonzero signed imbalance is always rejected by `checkSvmEquality`. -/
theorem svm_equality_rejects_nonzero (ys alphas : List Int)
    (hne : signedSum ys alphas ≠ 0) :
    checkSvmEquality ys alphas = false := by
  cases h : checkSvmEquality ys alphas with
  | false => rfl
  | true =>
    have ⟨_, hzero⟩ := (svm_equality_check_sound ys alphas).mp h
    exact False.elim (hne hzero)

-- ============================================================================
-- ML28 — Decoder causal mask & saved-state memory budget soundness
-- ============================================================================

/-- Causal attention visibility predicate: query position `q` may attend to
    key position `k` iff `k ≤ q`. -/
def causalMaskAllowed (q k : Nat) : Bool :=
  decide (k ≤ q)

/-- Causal mask strictly blocks future key positions (`q < k`). -/
theorem ml28_causal_mask_blocks_future (q k : Nat) (h : q < k) :
    causalMaskAllowed q k = false := by
  simp only [causalMaskAllowed, decide_eq_false_iff_not]
  omega

/-- Causal mask allows all past and self key positions (`k ≤ q`). -/
theorem ml28_causal_mask_allows_past_and_self (q k : Nat) (h : k ≤ q) :
    causalMaskAllowed q k = true := by
  simp only [causalMaskAllowed, decide_eq_true_eq]
  exact h

/-- Total saved-state footprint (in bytes) across a list of tensor sizes. -/
def savedStateBytes : List Nat → Nat
  | [] => 0
  | n :: rest => n + savedStateBytes rest

/-- Boolean checker enforcing `savedStateBytes tensors ≤ budget`. -/
def checkMemoryBudget (tensors : List Nat) (budget : Nat) : Bool :=
  decide (savedStateBytes tensors ≤ budget)

/-- Memory budget soundness: acceptance guarantees total saved bytes fit
    within `budget`. -/
theorem ml28_memory_budget_sound (tensors : List Nat) (budget : Nat)
    (h : checkMemoryBudget tensors budget = true) :
    savedStateBytes tensors ≤ budget := by
  simp only [checkMemoryBudget, decide_eq_true_eq] at h
  exact h

/-- If a fused saved-state layout uses no more bytes than an unfused layout
    that fits within `budget`, then the fused layout is also accepted and
    saves exactly `savedStateBytes unfused - savedStateBytes fused` bytes. -/
theorem ml28_fused_reduces_saved_state (fused unfused : List Nat) (budget : Nat)
    (hle : savedStateBytes fused ≤ savedStateBytes unfused)
    (hunf : checkMemoryBudget unfused budget = true) :
    checkMemoryBudget fused budget = true ∧
    savedStateBytes fused + (savedStateBytes unfused - savedStateBytes fused) =
      savedStateBytes unfused := by
  have hub : savedStateBytes unfused ≤ budget :=
    ml28_memory_budget_sound unfused budget hunf
  constructor
  · simp only [checkMemoryBudget, decide_eq_true_eq]
    omega
  · omega

-- ============================================================================
-- ML39 — MoE capacity-bounded routing & dropped-token conservation law
-- ============================================================================

/-- Number of routed (`true`) tokens in a routing decision trace. -/
def routedCount : List Bool → Nat
  | [] => 0
  | true :: ds => 1 + routedCount ds
  | false :: ds => routedCount ds

/-- Number of dropped (`false`) tokens in a routing decision trace. -/
def droppedCount : List Bool → Nat
  | [] => 0
  | true :: ds => droppedCount ds
  | false :: ds => 1 + droppedCount ds

/-- Token conservation law: every token decision is accounted for as either
    routed or dropped. -/
theorem ml39_token_conservation (ds : List Bool) :
    routedCount ds + droppedCount ds = ds.length := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    cases d <;> simp only [routedCount, droppedCount, List.length_cons] <;> omega

/-- Boolean checker verifying every expert assignment count is within `cap`. -/
def checkExpertCapacity (counts : List Nat) (cap : Nat) : Bool :=
  counts.all (fun c => decide (c ≤ cap))

/-- Expert capacity soundness: acceptance implies every expert count is `≤ cap`. -/
theorem ml39_expert_capacity_sound (counts : List Nat) (cap : Nat)
    (h : checkExpertCapacity counts cap = true) :
    ∀ c ∈ counts, c ≤ cap := by
  induction counts with
  | nil =>
    intro c hmem
    cases hmem
  | cons x rest ih =>
    simp only [checkExpertCapacity, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at h
    intro c hmem
    cases hmem with
    | head => exact h.1
    | tail _ htail => exact ih h.2 c htail

/-- An empty expert (count `0`) always satisfies any capacity bound `cap : Nat`. -/
theorem ml39_empty_expert_valid (cap : Nat) :
    checkExpertCapacity [0] cap = true ∧ 0 ≤ cap := by
  simp [checkExpertCapacity]

end RaceToZero.ExpansionPilots
