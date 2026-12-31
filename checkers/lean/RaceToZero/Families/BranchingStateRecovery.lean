-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Branching Recurrent-State Recovery (`BranchingStateRecovery`)

Models V3 branching recurrent-state trees supporting:
- **G4-03** speculative decoding tree state recovery, and
- **G4-05** shared-prefix recurrent training trees.

Each tree node carries `(nodeId, parentId, opToken)` where transitions are
affine modular integer maps:
  `s' = (a * s + b) mod M`
with an explicit inverse witness `aInv` satisfying `(a * aInv) mod M = 1`.
Non-invertible transitions are permitted ONLY along forward/checkpoint-replay
paths — any `rollback` step checks `isInvertibleMod M op = true` explicitly
and NEVER assumes invertibility without proof.

Soundness theorem `checkBranchingState_sound` guarantees:
1. Well-formed acyclic tree rooted at node `0` (`parentId = some p` implies `p < nodeId`),
   so every node has a unique ancestor path from the root.
2. Every node's claimed state and visited trace state equal the exact reference
   state computed from the root along its unique ancestor path (zero cross-branch
   leakage!).
3. The accepted path is a valid root-to-`commitNode` path and the committed final
   state matches the exact reference final state (and the trace's ending state).
4. Peak live-state slots `1 + checkpoints.length ≤ spec.maxStateSlots` holds at
   every step of the trace (`peakSlots ≤ spec.maxStateSlots`).
5. Every `rollback` step satisfies `(op.a * op.aInv) % M = 1` with `M > 1`,
   `op.a < M`, and `op.aInv < M`.

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).
-/

namespace RaceToZero.Families.BranchingStateRecovery

/-- Affine modular transition `s' = (a * s + b) mod M` with explicit inverse witness `aInv`. -/
structure AffineOp where
  a : Nat
  b : Nat
  aInv : Nat
  deriving Repr, BEq, DecidableEq

/-- Check that `op` is a certified invertible transition modulo `M`. -/
def isInvertibleMod (M : Nat) (op : AffineOp) : Bool :=
  (1 < M) && (op.a < M) && (op.aInv < M) && ((op.a * op.aInv) % M == 1)

/-- Forward affine step modulo `M`. -/
def stepAffine (M : Nat) (op : AffineOp) (s : Nat) : Nat :=
  (op.a * s + op.b) % M

/-- Reverse affine step modulo `M` using explicit witness `op.aInv`. -/
def unstepAffine (M : Nat) (op : AffineOp) (s' : Nat) : Nat :=
  (op.aInv * ((s' + M - op.b % M) % M)) % M

/-- Exact modular cancellation lemma: `(s' + M - r) % M = (x) % M` when `s' = (x + b) % M`
    and `r = b % M < M`. -/
private theorem sub_add_mod_eq (M x b : Nat) (hM : 0 < M) :
    (((x + b) % M) + M - b % M) % M = x % M := by
  have hrb : b % M < M := Nat.mod_lt b hM
  have h1 : (x + b) % M = (x % M + b % M) % M := Nat.add_mod x b M
  rw [h1]
  have hxm : x % M < M := Nat.mod_lt x hM
  by_cases hlt : x % M + b % M < M
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : x % M + b % M + M - b % M = x % M + M := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_mod]
  · have hge : M ≤ x % M + b % M := by omega
    have hlt2 : x % M + b % M - M < M := by omega
    have hsub : (x % M + b % M) % M = x % M + b % M - M := by
      have hsplit : x % M + b % M = (x % M + b % M - M) + M := by omega
      calc
        (x % M + b % M) % M = ((x % M + b % M - M) + M) % M := by rw [← hsplit]
        _ = (x % M + b % M - M) % M := Nat.add_mod_right _ M
        _ = x % M + b % M - M := Nat.mod_eq_of_lt hlt2
    rw [hsub]
    have heq : x % M + b % M - M + M - b % M = x % M := by omega
    rw [heq, Nat.mod_eq_of_lt hxm]

/-- Mathematical proof that a certified inverse witness `op.aInv` with
    `(op.a * op.aInv) % M = 1` recovers the exact prior state `s < M`. -/
theorem unstepAffine_stepAffine
    (M : Nat) (op : AffineOp) (s : Nat)
    (hs : s < M)
    (hinv : isInvertibleMod M op = true) :
    unstepAffine M op (stepAffine M op s) = s := by
  simp only [isInvertibleMod, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hinv
  rcases hinv with ⟨⟨⟨hM1, _⟩, _⟩, hmul⟩
  have hM : 0 < M := by omega
  unfold unstepAffine stepAffine
  rw [sub_add_mod_eq M (op.a * s) op.b hM]
  calc
    (op.aInv * ((op.a * s) % M)) % M
        = (op.aInv * (op.a * s)) % M := by
            rw [Nat.mul_mod op.aInv ((op.a * s) % M) M, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((op.a * op.aInv) * s) % M := by
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm op.aInv op.a]
    _ = (((op.a * op.aInv) % M) * s) % M := by
            rw [Nat.mul_mod (op.a * op.aInv) s M,
              Nat.mul_mod ((op.a * op.aInv) % M) s M, Nat.mod_mod]
    _ = (1 * s) % M := by rw [hmul]
    _ = s % M := by rw [Nat.one_mul]
    _ = s := Nat.mod_eq_of_lt hs

/-- Typed bounded branching-tree node.
    Node `0` is the root (`parentId = none`); every non-root node `i > 0` has
    `parentId = some p` with `p < i`. -/
structure BranchNode where
  nodeId : Nat
  parentId : Option Nat
  opToken : Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a V3 branching recurrent-state tree instance. -/
structure BranchTreeSpec where
  modulus : Nat
  initState : Nat
  maxStateSlots : Nat
  maxTraceLen : Nat
  ops : List AffineOp
  nodes : List BranchNode
  acceptedPath : List Nat
  commitNode : Nat
  deriving Repr, BEq, DecidableEq

/-- Executable recovery trace actions over a branching state tree. -/
inductive RecoveryAction where
  | apply (nodeId : Nat)
  | rollback (nodeId : Nat)
  | checkpoint (nodeId : Nat)
  | evict (nodeId : Nat)
  | restore (nodeId : Nat)
  deriving Repr, BEq, DecidableEq

/-- Submitted plan containing recovery trace, per-node claimed states, and
    committed final state. -/
structure BranchPlan where
  trace : List RecoveryAction
  claimedStates : List (Nat × Nat)
  claimedFinalState : Nat
  deriving Repr, BEq, DecidableEq

/-- Validate a single node's structural tree well-formedness. -/
def validNodeAt (numOps : Nat) (idx : Nat) (n : BranchNode) : Bool :=
  (n.nodeId == idx) &&
  if idx == 0 then
    n.parentId == none
  else
    match n.parentId with
    | some p => decide (p < idx) && decide (n.opToken < numOps)
    | none => false

/-- Validate structural well-formedness of the entire branching tree:
    non-empty, `modulus > 1`, `maxStateSlots >= 1`, root at `0`, every non-root
    node has `parentId = some p` with `p < nodeId` and valid `opToken`. -/
def validTree (spec : BranchTreeSpec) : Bool :=
  decide (1 < spec.modulus) &&
  decide (0 < spec.maxStateSlots) &&
  decide (0 < spec.nodes.length) &&
  ((List.range spec.nodes.length).zip spec.nodes).all (fun pair =>
    validNodeAt spec.ops.length pair.1 pair.2)

/-- Extract unique root-to-`nodeId` ancestor path using fuel bounded by `nodeId + 1`. -/
def ancestorPathFuel (nodes : List BranchNode) : Nat → Nat → List Nat
  | 0, cur => [cur]
  | fuel + 1, cur =>
    match nodes[cur]? with
    | some n =>
      match n.parentId with
      | none => [cur]
      | some p =>
        if p < cur then
          ancestorPathFuel nodes fuel p ++ [cur]
        else
          [cur]
    | none => [cur]

/-- Unique ancestor path from root `0` to `nodeId`. -/
def ancestorPath (spec : BranchTreeSpec) (nodeId : Nat) : List Nat :=
  ancestorPathFuel spec.nodes (nodeId + 1) nodeId

/-- Apply a node's transition forward from a parent state. -/
def applyNodeTransition (spec : BranchTreeSpec) (nodeId : Nat) (parentState : Nat) : Option Nat :=
  match spec.nodes[nodeId]? with
  | none => none
  | some node =>
    match node.parentId with
    | none => none
    | some _ =>
      match spec.ops[node.opToken]? with
      | none => none
      | some op => some (stepAffine spec.modulus op parentState)

/-- Compute exact reference state for `nodeId` from root along its unique ancestor path.
    Returns `spec.initState % spec.modulus` for the root node `0`. -/
def refStateFuel (spec : BranchTreeSpec) : Nat → Nat → Option Nat
  | 0, cur =>
    if cur == 0 then some (spec.initState % spec.modulus) else none
  | fuel + 1, cur =>
    match spec.nodes[cur]? with
    | none => none
    | some node =>
      match node.parentId with
      | none =>
        if cur == 0 then some (spec.initState % spec.modulus) else none
      | some p =>
        if p < cur then
          match refStateFuel spec fuel p, spec.ops[node.opToken]? with
          | some ps, some op => some (stepAffine spec.modulus op ps)
          | _, _ => none
        else
          none

/-- Exact reference state of `nodeId`, computed strictly from the root along its
    unique ancestor path. -/
def refState (spec : BranchTreeSpec) (nodeId : Nat) : Option Nat :=
  refStateFuel spec (nodeId + 1) nodeId

/-- Fuel irrelevance: once `fuel > nodeId`, `refStateFuel` produces the exact same result. -/
private theorem refStateFuel_ge (spec : BranchTreeSpec) (nodeId : Nat) :
    ∀ f1 f2, nodeId < f1 → nodeId < f2 →
      refStateFuel spec f1 nodeId = refStateFuel spec f2 nodeId := by
  induction nodeId using Nat.strongRecOn with
  | ind cur ih =>
    intro f1 f2 h1 h2
    cases f1 with
    | zero => omega
    | succ k1 =>
      cases f2 with
      | zero => omega
      | succ k2 =>
        unfold refStateFuel
        cases hnode : spec.nodes[cur]? with
        | none => simp
        | some node =>
          simp only [hnode]
          cases hpar : node.parentId with
          | none => simp [hpar]
          | some p =>
            simp only [hpar]
            by_cases hlt : p < cur
            · simp only [hlt, ↓reduceIte]
              have hk1 : p < k1 := by omega
              have hk2 : p < k2 := by omega
              rw [ih p hlt k1 k2 hk1 hk2]
            · simp only [hlt, ↓reduceIte]

/-- Direct parent-child equation for `refState`. -/
theorem refState_child
    (spec : BranchTreeSpec) (nodeId p : Nat) (node : BranchNode) (op : AffineOp)
    (hnode : spec.nodes[nodeId]? = some node)
    (hpar : node.parentId = some p)
    (hlt : p < nodeId)
    (hop : spec.ops[node.opToken]? = some op)
    (ps : Nat)
    (hps : refState spec p = some ps) :
    refState spec nodeId = some (stepAffine spec.modulus op ps) := by
  unfold refState at *
  unfold refStateFuel
  simp only [hnode, hpar, hlt, ↓reduceIte, hop]
  have heq : refStateFuel spec nodeId p = refStateFuel spec (p + 1) p :=
    refStateFuel_ge spec p nodeId (p + 1) hlt (by omega)
  rw [heq, hps]

/-- Every returned `refState` value is strictly less than `spec.modulus` when `0 < spec.modulus`. -/
theorem refState_lt_modulus
    (spec : BranchTreeSpec) (hM : 0 < spec.modulus) (nodeId s : Nat)
    (hs : refState spec nodeId = some s) :
    s < spec.modulus := by
  unfold refState at hs
  cases h : nodeId + 1 with
  | zero => omega
  | succ fuel =>
    rw [h] at hs
    unfold refStateFuel at hs
    split at hs
    · contradiction
    · split at hs
      · split at hs
        · simp only [Option.some.injEq] at hs
          rw [← hs]
          exact Nat.mod_lt _ hM
        · contradiction
      · split at hs
        · split at hs
          · simp only [Option.some.injEq] at hs
            rw [← hs]
            exact Nat.mod_lt _ hM
          · contradiction
        · contradiction

/-- Verify `path` is a valid root-to-`target` path in `spec.nodes`. -/
def validPathSteps (nodes : List BranchNode) : List Nat → Bool
  | [] => false
  | [_] => true
  | p :: c :: rest =>
    match nodes[c]? with
    | some node => (node.parentId == some p) && validPathSteps nodes (c :: rest)
    | none => false

def validAcceptedPath (spec : BranchTreeSpec) : Bool :=
  match spec.acceptedPath with
  | [] => false
  | head :: _ =>
    (head == 0) &&
    (spec.acceptedPath.getLast? == some spec.commitNode) &&
    decide (spec.commitNode < spec.nodes.length) &&
    validPathSteps spec.nodes spec.acceptedPath

/-- Executable state during replay of a `RecoveryAction` trace. -/
structure TraceState where
  currentNode : Nat
  currentState : Nat
  checkpoints : List (Nat × Nat)
  visitedNodes : List Nat
  peakSlots : Nat
  rollbackCount : Nat
  checkpointCount : Nat
  restoreCount : Nat
  deriving Repr, BEq, DecidableEq

/-- Initial trace state sitting at root node `0` with no checkpoints. -/
def initTraceState (spec : BranchTreeSpec) : TraceState :=
  { currentNode := 0
    currentState := spec.initState % spec.modulus
    checkpoints := []
    visitedNodes := [0]
    peakSlots := 1
    rollbackCount := 0
    checkpointCount := 0
    restoreCount := 0 }

private def addUniqueNat (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

private def lookupCheckpoint (cps : List (Nat × Nat)) (nid : Nat) : Option Nat :=
  match cps.find? (fun entry => entry.1 == nid) with
  | some entry => some entry.2
  | none => none

private def hasCheckpoint (cps : List (Nat × Nat)) (nid : Nat) : Bool :=
  cps.any (fun entry => entry.1 == nid)

private def removeCheckpoint (cps : List (Nat × Nat)) (nid : Nat) : List (Nat × Nat) :=
  cps.filter (fun entry => entry.1 != nid)

/-- Execute a single recovery action.
    - `apply nodeId`: step forward from `currentNode` to child `nodeId`.
    - `rollback nodeId`: step backward from `currentNode = nodeId` to its parent,
      explicitly verifying `isInvertibleMod spec.modulus op = true`!
    - `checkpoint nodeId`: save `(currentNode, currentState)` into a checkpoint slot.
    - `evict nodeId`: free an existing checkpoint slot.
    - `restore nodeId`: restore `(nodeId, savedState)` from an existing checkpoint slot. -/
def execStep (spec : BranchTreeSpec) (st : TraceState) (act : RecoveryAction) : Option TraceState :=
  match act with
  | .apply nodeId =>
    match spec.nodes[nodeId]? with
    | none => none
    | some node =>
      if (node.parentId == some st.currentNode) && decide (st.currentNode < nodeId) then
        match spec.ops[node.opToken]? with
        | none => none
        | some op =>
          let nextVal := stepAffine spec.modulus op st.currentState
          some {
            st with
            currentNode := nodeId
            currentState := nextVal
            visitedNodes := addUniqueNat st.visitedNodes nodeId
          }
      else none
  | .rollback nodeId =>
    if st.currentNode != nodeId then none
    else
      match spec.nodes[nodeId]? with
      | none => none
      | some node =>
        match node.parentId with
        | none => none
        | some p =>
          if !(decide (p < nodeId)) then none
          else
            match spec.ops[node.opToken]? with
            | none => none
            | some op =>
              -- CRITICAL: never assume invertibility without verifying `(a * aInv) % M = 1`.
              if isInvertibleMod spec.modulus op then
                let prevVal := unstepAffine spec.modulus op st.currentState
                some {
                  st with
                  currentNode := p
                  currentState := prevVal
                  visitedNodes := addUniqueNat st.visitedNodes p
                  rollbackCount := st.rollbackCount + 1
                }
              else none
  | .checkpoint nodeId =>
    if st.currentNode != nodeId then none
    else if hasCheckpoint st.checkpoints nodeId then none
    else
      let newCps := (nodeId, st.currentState) :: st.checkpoints
      let liveSlots := 1 + newCps.length
      if decide (liveSlots ≤ spec.maxStateSlots) then
        some {
          st with
          checkpoints := newCps
          peakSlots := max st.peakSlots liveSlots
          checkpointCount := st.checkpointCount + 1
        }
      else none
  | .evict nodeId =>
    if hasCheckpoint st.checkpoints nodeId then
      some { st with checkpoints := removeCheckpoint st.checkpoints nodeId }
    else none
  | .restore nodeId =>
    match lookupCheckpoint st.checkpoints nodeId with
    | none => none
    | some saved =>
      some {
        st with
        currentNode := nodeId
        currentState := saved
        visitedNodes := addUniqueNat st.visitedNodes nodeId
        restoreCount := st.restoreCount + 1
      }

/-- Run a sequence of recovery actions. -/
def execTrace (spec : BranchTreeSpec) (st : TraceState) : List RecoveryAction → Option TraceState
  | [] => some st
  | act :: rest =>
    match execStep spec st act with
    | none => none
    | some st' => execTrace spec st' rest

/-- Invariant tying trace state to exact root-to-node reference states. -/
def TraceInv (spec : BranchTreeSpec) (st : TraceState) : Prop :=
  refState spec st.currentNode = some st.currentState ∧
  (∀ entry ∈ st.checkpoints, refState spec entry.1 = some entry.2) ∧
  1 + st.checkpoints.length ≤ spec.maxStateSlots ∧
  st.peakSlots ≤ spec.maxStateSlots

/-- Proposition stating a single action is a certified rollback step modulo `M`. -/
def RollbackWitnessValid (spec : BranchTreeSpec) (act : RecoveryAction) : Prop :=
  match act with
  | .rollback nodeId =>
    ∃ node op,
      spec.nodes[nodeId]? = some node ∧
      spec.ops[node.opToken]? = some op ∧
      isInvertibleMod spec.modulus op = true
  | _ => True

/-- Inductive validity predicate over a full execution trace. -/
inductive ValidRecoveryTrace (spec : BranchTreeSpec) : TraceState → List RecoveryAction → TraceState → Prop where
  | nil (st : TraceState) : ValidRecoveryTrace spec st [] st
  | cons {st st' stFinal : TraceState} {act : RecoveryAction} {rest : List RecoveryAction}
      (hstep : execStep spec st act = some st')
      (hinv : TraceInv spec st')
      (hrb : RollbackWitnessValid spec act)
      (hrest : ValidRecoveryTrace spec st' rest stFinal) :
      ValidRecoveryTrace spec st (act :: rest) stFinal

private theorem mem_removeCheckpoint {cps : List (Nat × Nat)} {nid : Nat} {entry : Nat × Nat}
    (h : entry ∈ removeCheckpoint cps nid) : entry ∈ cps := by
  unfold removeCheckpoint at h
  exact (List.mem_filter.mp h).1

private theorem removeCheckpoint_length_le (cps : List (Nat × Nat)) (nid : Nat) :
    (removeCheckpoint cps nid).length ≤ cps.length := by
  unfold removeCheckpoint
  exact List.length_filter_le _ _

private theorem lookupCheckpoint_mem {cps : List (Nat × Nat)} {nid saved : Nat}
    (h : lookupCheckpoint cps nid = some saved) : (nid, saved) ∈ cps := by
  unfold lookupCheckpoint at h
  cases hfind : cps.find? (fun entry => entry.1 == nid) with
  | none =>
    rw [hfind] at h
    contradiction
  | some entry =>
    rw [hfind] at h
    simp only [Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    cases entry with
    | mk a b =>
      simp only at hpred h
      rw [← hpred, ← h]
      exact hmem

/-- Single-step preservation theorem for `TraceInv` and `RollbackWitnessValid`. -/
theorem execStep_sound
    (spec : BranchTreeSpec) (st st' : TraceState) (act : RecoveryAction)
    (hM : 0 < spec.modulus)
    (hinv : TraceInv spec st)
    (hstep : execStep spec st act = some st') :
    TraceInv spec st' ∧ RollbackWitnessValid spec act := by
  rcases hinv with ⟨hcur, hcp, hslots, hpeak⟩
  cases act with
  | apply nodeId =>
    unfold execStep at hstep
    cases hnode : spec.nodes[nodeId]? with
    | none => simp [hnode] at hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hpar, hlt⟩
        cases hop : spec.ops[node.opToken]? with
        | none => simp [hop] at hstep
        | some op =>
          simp only [hop, Option.some.injEq] at hstep
          rw [← hstep]
          refine ⟨⟨?_, hcp, hslots, hpeak⟩, trivial⟩
          exact refState_child spec nodeId st.currentNode node op hnode hpar hlt hop st.currentState hcur
      · contradiction
  | rollback nodeId =>
    unfold execStep at hstep
    by_cases hcurEq : st.currentNode = nodeId
    · simp only [hcurEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hnode : spec.nodes[nodeId]? with
      | none => simp [hnode] at hstep
      | some node =>
        simp only [hnode] at hstep
        cases hpar : node.parentId with
        | none => simp [hpar] at hstep
        | some p =>
          simp only [hpar] at hstep
          by_cases hlt : p < nodeId
          · simp only [hlt, decide_eq_true_eq, ↓reduceIte] at hstep
            cases hop : spec.ops[node.opToken]? with
            | none => simp [hop] at hstep
            | some op =>
              simp only [hop] at hstep
              by_cases hinvOp : isInvertibleMod spec.modulus op = true
              · simp only [hinvOp, decide_true_eq_true, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, Option.some.injEq] at hstep
                rw [← hstep]
                refine ⟨⟨?_, hcp, hslots, hpeak⟩, ⟨node, op, hnode, hop, hinvOp⟩⟩
                -- Deduce `refState spec p = some ps` and apply `unstepAffine_stepAffine`.
                have hcurNid : refState spec nodeId = some st.currentState := hcurEq ▸ hcur
                unfold refState at hcurNid
                have hstepEq : refStateFuel spec (nodeId + 1) nodeId =
                    match refStateFuel spec nodeId p with
                    | some ps => some (stepAffine spec.modulus op ps)
                    | none => none := by
                  simp only [refStateFuel, hnode, hpar, hlt, ↓reduceIte, hop]
                  cases refStateFuel spec nodeId p <;> rfl
                rw [hstepEq] at hcurNid
                cases hpref : refStateFuel spec nodeId p with
                | none =>
                  rw [hpref] at hcurNid
                  contradiction
                | some ps =>
                  rw [hpref] at hcurNid
                  simp only [Option.some.injEq] at hcurNid
                  have hps_lt : ps < spec.modulus := by
                    have hps_ref : refState spec p = some ps := by
                      unfold refState
                      rw [refStateFuel_ge spec p (p + 1) nodeId (by omega) hlt]
                      exact hpref
                    exact refState_lt_modulus spec hM p ps hps_ref
                  have hrec : unstepAffine spec.modulus op st.currentState = ps := by
                    rw [← hcurNid]
                    exact unstepAffine_stepAffine spec.modulus op ps hps_lt hinvOp
                  rw [hrec]
                  unfold refState
                  rw [refStateFuel_ge spec p (p + 1) nodeId (by omega) hlt]
                  exact hpref
              · simp [hinvOp] at hstep
          · simp [hlt] at hstep
    · simp [hcurEq] at hstep
  | checkpoint nodeId =>
    unfold execStep at hstep
    by_cases hcurEq : st.currentNode = nodeId
    · simp only [hcurEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hhas : hasCheckpoint st.checkpoints nodeId = true
      · simp [hhas] at hstep
      · simp only [hhas, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hlive : 1 + ((nodeId, st.currentState) :: st.checkpoints).length ≤ spec.maxStateSlots
        · simp only [decide_eq_true hlive, ↓reduceIte, Option.some.injEq] at hstep
          rw [← hstep]
          refine ⟨⟨hcurEq ▸ hcur, ?_, hlive, ?_⟩, trivial⟩
          · intro entry hentry
            simp only [List.mem_cons] at hentry
            rcases hentry with rfl | hmem
            · exact hcurEq ▸ hcur
            · exact hcp entry hmem
          · exact Nat.max_le.mpr ⟨hpeak, hlive⟩
        · have hlive' : ¬ 1 + (st.checkpoints.length + 1) ≤ spec.maxStateSlots := by
            simpa [List.length_cons] using hlive
          simp [List.length_cons, hlive'] at hstep
    · simp [hcurEq] at hstep
  | evict nodeId =>
    unfold execStep at hstep
    by_cases hhas : hasCheckpoint st.checkpoints nodeId = true
    · simp only [hhas, ↓reduceIte, Option.some.injEq] at hstep
      rw [← hstep]
      refine ⟨⟨hcur, ?_, ?_, hpeak⟩, trivial⟩
      · intro entry hentry
        exact hcp entry (mem_removeCheckpoint hentry)
      · dsimp only
        have hle := removeCheckpoint_length_le st.checkpoints nodeId
        omega
    · simp [hhas] at hstep
  | restore nodeId =>
    unfold execStep at hstep
    cases hlook : lookupCheckpoint st.checkpoints nodeId with
    | none => simp [hlook] at hstep
    | some saved =>
      simp only [hlook, Option.some.injEq] at hstep
      rw [← hstep]
      have hmem := lookupCheckpoint_mem hlook
      exact ⟨⟨hcp (nodeId, saved) hmem, hcp, hslots, hpeak⟩, trivial⟩

/-- Full trace soundness induction. -/
theorem execTrace_sound
    (spec : BranchTreeSpec) (st stFinal : TraceState) (acts : List RecoveryAction)
    (hM : 0 < spec.modulus)
    (hinv : TraceInv spec st)
    (hexec : execTrace spec st acts = some stFinal) :
    ValidRecoveryTrace spec st acts stFinal ∧ TraceInv spec stFinal := by
  induction acts generalizing st with
  | nil =>
    unfold execTrace at hexec
    simp only [Option.some.injEq] at hexec
    subst hexec
    exact ⟨ValidRecoveryTrace.nil st, hinv⟩
  | cons act rest ih =>
    unfold execTrace at hexec
    cases hstep : execStep spec st act with
    | none => simp [hstep] at hexec
    | some st' =>
      simp only [hstep] at hexec
      have ⟨hinv', hrb⟩ := execStep_sound spec st st' act hM hinv hstep
      have ⟨hvalidRest, hinvFinal⟩ := ih st' hinv' hexec
      exact ⟨ValidRecoveryTrace.cons hstep hinv' hrb hvalidRest, hinvFinal⟩

/-- Check that `claimedStates` contains an exact `(nodeId, refState)` entry for
    every node `0 .. spec.nodes.length - 1` with no duplicates or mismatched values. -/
def checkClaimedStates (spec : BranchTreeSpec) (claimed : List (Nat × Nat)) : Bool :=
  (claimed.length == spec.nodes.length) &&
  (List.range spec.nodes.length).all (fun nid =>
    match claimed.find? (fun e => e.1 == nid), refState spec nid with
    | some (_, sClaim), some sRef => sClaim == sRef
    | _, _ => false)

/-- Check that every node `0 .. spec.nodes.length - 1` was visited during the trace. -/
def allNodesVisited (numNodes : Nat) (visited : List Nat) : Bool :=
  (List.range numNodes).all (fun nid => visited.contains nid)

/-- Master executable checker for branching recurrent-state recovery plans. -/
def checkBranchingState (spec : BranchTreeSpec) (plan : BranchPlan) : Bool :=
  validTree spec &&
  validAcceptedPath spec &&
  decide (plan.trace.length ≤ spec.maxTraceLen) &&
  checkClaimedStates spec plan.claimedStates &&
  match execTrace spec (initTraceState spec) plan.trace with
  | none => false
  | some finalSt =>
    allNodesVisited spec.nodes.length finalSt.visitedNodes &&
    (finalSt.currentNode == spec.commitNode) &&
    (finalSt.currentState == plan.claimedFinalState) &&
    decide (finalSt.peakSlots ≤ spec.maxStateSlots) &&
    match refState spec spec.commitNode with
    | some rFinal => plan.claimedFinalState == rFinal
    | none => false

/-- Helper: if `xs` is non-empty, `(0, xs[0])` is in `(List.range xs.length).zip xs`. -/
private theorem head_mem_range_zip {α : Type} (xs : List α) (x : α)
    (h0 : xs[0]? = some x) : (0, x) ∈ (List.range xs.length).zip xs := by
  cases xs with
  | nil => simp at h0
  | cons a rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    simp [List.length_cons, List.range_succ_eq_map]

/-- Initial trace state satisfies `TraceInv` whenever `validTree spec = true`. -/
private theorem initTraceState_inv (spec : BranchTreeSpec) (htree : validTree spec = true) :
    TraceInv spec (initTraceState spec) := by
  unfold validTree at htree
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
  rcases htree with ⟨⟨⟨_, hslots⟩, hlen⟩, hall⟩
  unfold initTraceState TraceInv
  refine ⟨?_, ?_, by simp; omega, by simp; omega⟩
  · unfold refState refStateFuel
    cases h0 : spec.nodes[0]? with
    | none =>
      have hsome : (spec.nodes[0]?).isSome = true := by
        simp [List.getElem?_eq_getElem hlen]
      simp [h0] at hsome
    | some node =>
      simp only [List.all_eq_true] at hall
      have hzip_mem : (0, node) ∈ (List.range spec.nodes.length).zip spec.nodes :=
        head_mem_range_zip spec.nodes node h0
      have hvn := hall (0, node) hzip_mem
      unfold validNodeAt at hvn
      simp only [Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at hvn
      simp [hvn.2]
  · intro _ h
    simp at h

/-- Soundness theorem for `checkBranchingState`:
    whenever the executable checker returns `true`, ALL of the following hold:
    1. Tree structure is well-formed (`validTree spec = true`).
    2. Accepted path is valid from root `0` to `commitNode` (`validAcceptedPath spec = true`).
    3. Every node's claimed state matches its exact root-to-node reference state
       (zero cross-branch leakage!).
    4. There exists a `ValidRecoveryTrace` from root to `finalSt` in which every
       step preserves `refState` on `currentNode` and all live checkpoints, keeps
       `1 + checkpoints.length ≤ maxStateSlots` and `peakSlots ≤ maxStateSlots`,
       and verifies `(op.a * op.aInv) % M = 1` on every `rollback` step.
    5. The committed final state matches `refState spec spec.commitNode` and
       `finalSt.currentState`. -/
theorem checkBranchingState_sound
    (spec : BranchTreeSpec) (plan : BranchPlan)
    (h : checkBranchingState spec plan = true) :
    validTree spec = true ∧
    validAcceptedPath spec = true ∧
    (∀ nid, nid < spec.nodes.length →
      ∃ s, plan.claimedStates.find? (fun e => e.1 == nid) = some (nid, s) ∧
           refState spec nid = some s) ∧
    (∃ finalSt,
      ValidRecoveryTrace spec (initTraceState spec) plan.trace finalSt ∧
      finalSt.peakSlots ≤ spec.maxStateSlots ∧
      finalSt.currentNode = spec.commitNode ∧
      finalSt.currentState = plan.claimedFinalState ∧
      refState spec spec.commitNode = some plan.claimedFinalState) := by
  unfold checkBranchingState at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨htree, hpath⟩, _hlen⟩, hclaimed⟩, htail⟩
  have hM : 0 < spec.modulus := by
    unfold validTree at htree
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
    omega
  refine ⟨htree, hpath, ?_, ?_⟩
  · -- Claimed states match exact reference state for every node
    intro nid hnid
    unfold checkClaimedStates at hclaimed
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hclaimed
    have hent := hclaimed.2 nid hnid
    cases hf : plan.claimedStates.find? (fun e => e.1 == nid) with
    | none => simp [hf] at hent
    | some pair =>
      cases pair with
      | mk idClaim sClaim =>
        simp only [hf] at hent
        cases href : refState spec nid with
        | none => simp [href] at hent
        | some sRef =>
          simp only [href, beq_iff_eq] at hent
          have hid : idClaim = nid := by
            have hp := List.find?_some hf
            simp only [beq_iff_eq] at hp
            exact hp
          subst hid
          subst hent
          exact ⟨sClaim, by simp only [hf], rfl⟩
  · cases hexec : execTrace spec (initTraceState spec) plan.trace with
    | none => simp [hexec] at htail
    | some finalSt =>
      simp only [hexec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htail
      rcases htail with ⟨⟨⟨⟨_hvis, hcnode⟩, hcstate⟩, hpeak⟩, hrf⟩
      have hinitInv := initTraceState_inv spec htree
      have ⟨hvalidTrace, _hfinalInv⟩ := execTrace_sound spec (initTraceState spec) finalSt plan.trace hM hinitInv hexec
      cases href : refState spec spec.commitNode with
      | none => simp [href] at hrf
      | some rFinal =>
        simp only [href, beq_iff_eq] at hrf
        exact ⟨finalSt, hvalidTrace, hpeak, hcnode, hcstate, hrf ▸ (by simp only [href])⟩

-- ============================================================================
-- Concrete sanity checks (pure kernel `decide`, ZERO `native_decide`)
-- ============================================================================

/-- Sample modulus 97 with invertible ops (`3 * 65 = 195 ≡ 1`, `5 * 39 = 195 ≡ 1`,
    `7 * 14 = 98 ≡ 1`) and one non-invertible op (`97`-independent example below). -/
def sampleOps : List AffineOp := [
  { a := 3, b := 7, aInv := 65 },
  { a := 5, b := 11, aInv := 39 },
  { a := 7, b := 2, aInv := 14 }
]

/-- 5-node speculative branching tree:
    `0 -> 1 -> 2` (branch A, accepted)
    `0 -> 3 -> 4` (branch B, rejected) -/
def sampleTreeSpec : BranchTreeSpec := {
  modulus := 97
  initState := 13
  maxStateSlots := 1   -- pure rollback needs ONLY 1 live state slot!
  maxTraceLen := 16
  ops := sampleOps
  nodes := [
    { nodeId := 0, parentId := none, opToken := 0 },
    { nodeId := 1, parentId := some 0, opToken := 0 },
    { nodeId := 2, parentId := some 1, opToken := 1 },
    { nodeId := 3, parentId := some 0, opToken := 2 },
    { nodeId := 4, parentId := some 3, opToken := 1 }
  ]
  acceptedPath := [0, 1, 2]
  commitNode := 2
}

-- Reference values:
-- node 0: 13
-- node 1: (3*13 + 7) % 97 = 46
-- node 2: (5*46 + 11) % 97 = 241 % 97 = 47
-- node 3: (7*13 + 2) % 97 = 93
-- node 4: (5*93 + 11) % 97 = 476 % 97 = 88

/-- Pure reversible-affine rollback plan (peak live slots = 1). -/
def sampleRollbackPlan : BranchPlan := {
  trace := [
    .apply 3,
    .apply 4,
    .rollback 4,
    .rollback 3,
    .apply 1,
    .apply 2
  ]
  claimedStates := [(0, 13), (1, 46), (2, 47), (3, 93), (4, 88)]
  claimedFinalState := 47
}

theorem sample_rollback_valid : checkBranchingState sampleTreeSpec sampleRollbackPlan = true := by
  decide

/-- Cross-branch leakage attempt (claims node 3 carries branch A's state 46) is rejected. -/
def sampleLeakyPlan : BranchPlan := {
  sampleRollbackPlan with
  claimedStates := [(0, 13), (1, 46), (2, 47), (3, 46), (4, 88)]
}

theorem sample_leaky_rejected : checkBranchingState sampleTreeSpec sampleLeakyPlan = false := by
  decide

/-- Non-invertible transition (`a = 2, M = 4`, forged inverse `aInv = 1` where `2*1 % 4 = 2 ≠ 1`). -/
def nonInvertibleSpec : BranchTreeSpec := {
  modulus := 4
  initState := 1
  maxStateSlots := 2
  maxTraceLen := 16
  ops := [{ a := 2, b := 1, aInv := 1 }]
  nodes := [
    { nodeId := 0, parentId := none, opToken := 0 },
    { nodeId := 1, parentId := some 0, opToken := 0 },
    { nodeId := 2, parentId := some 0, opToken := 0 }
  ]
  acceptedPath := [0, 2]
  commitNode := 2
}

-- Reference values mod 4:
-- node 0: 1
-- node 1: (2*1 + 1) % 4 = 3
-- node 2: (2*1 + 1) % 4 = 3

def nonInvertibleRollbackPlan : BranchPlan := {
  trace := [.apply 1, .rollback 1, .apply 2]
  claimedStates := [(0, 1), (1, 3), (2, 3)]
  claimedFinalState := 3
}

/-- Rollback using unverified/non-invertible `aInv` is REJECTED. -/
theorem non_invertible_rollback_rejected :
    checkBranchingState nonInvertibleSpec nonInvertibleRollbackPlan = false := by
  decide

def nonInvertibleCheckpointPlan : BranchPlan := {
  trace := [.checkpoint 0, .apply 1, .restore 0, .apply 2]
  claimedStates := [(0, 1), (1, 3), (2, 3)]
  claimedFinalState := 3
}

/-- Non-invertible op handled via checkpoint-and-replay (max 2 live slots) is ACCEPTED. -/
theorem non_invertible_checkpoint_accepted :
    checkBranchingState nonInvertibleSpec nonInvertibleCheckpointPlan = true := by
  decide

/-- Exceeding `maxStateSlots = 1` with a checkpoint is REJECTED. -/
theorem slot_overflow_rejected :
    checkBranchingState { nonInvertibleSpec with maxStateSlots := 1 } nonInvertibleCheckpointPlan = false := by
  decide

/-- Wrong committed final state is REJECTED. -/
theorem wrong_commit_rejected :
    checkBranchingState sampleTreeSpec { sampleRollbackPlan with claimedFinalState := 88 } = false := by
  decide

end RaceToZero.Families.BranchingStateRecovery
