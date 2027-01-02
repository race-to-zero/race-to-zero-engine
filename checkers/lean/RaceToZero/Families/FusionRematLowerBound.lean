-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.FusionRematDAG

/-!
# Formal Mandatory Transitive IO Lower Bound (`FusionRematLowerBound`)

Pure core Lean 4.14.0 universal lower-bound theorem matching
`RaceToZero.Families.FusionRematDAG.checkFusionRematDAG`:

Proves that EVERY valid execution trace accepted by `checkFusionRematDAG`
(for ANY SRAM capacity, ANY `allowRecompute` flag, and ANY `maxInstrs`):
1. Stores every output node (`isOutput = true`), so
   `storedBytes ≥ sum(outputSizes)`.
2. Loads every input node (`isInput = true`) in the transitive dependency
   closure of the outputs (stopping traversal at input nodes, since input nodes
   start in slow memory and need not compute their own `deps`), so
   `loadedBytes ≥ sum(requiredInputSizes)`.
3. Therefore:
   `spec.loadUnitCost * sumSizes spec reqInputs + spec.storeUnitCost * sumSizes spec reqOutputs ≤ expectedCost`.

Scope classification: **`full_contract`** (covers ALL valid schedules over the
full admissible `FusionRematDAG` space, including arbitrary rematerialization
when `allowRecompute = true`).

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO
`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace RaceToZero.Families.FusionRematLowerBound

open RaceToZero.Families.FusionRematDAG

/-- Check whether node `id` is marked `isInput = true`. -/
def isInputNode (spec : FusionDAGSpec) (id : Nat) : Bool :=
  match spec.nodes[id]? with
  | some n => n.isInput
  | none => false

/-- Check whether node `id` is marked `isOutput = true`. -/
def isOutputNode (spec : FusionDAGSpec) (id : Nat) : Bool :=
  match spec.nodes[id]? with
  | some n => n.isOutput
  | none => false

/-- Sum of `nodeSize spec` over a list of node IDs. -/
def sumSizes (spec : FusionDAGSpec) : List Nat → Nat
  | [] => 0
  | x :: xs => nodeSize spec x + sumSizes spec xs

/-- Inductive transitive dependency closure from output nodes, stopping at
    input nodes (which start in slow memory). -/
inductive TransReq (spec : FusionDAGSpec) : Nat → Prop where
  | out {o : Nat} {node : FusionNodeSpec} :
      spec.nodes[o]? = some node →
      node.id = o →
      node.isOutput = true →
      TransReq spec o
  | dep {u d : Nat} {node : FusionNodeSpec} :
      TransReq spec u →
      spec.nodes[u]? = some node →
      node.id = u →
      node.isInput = false →
      d ∈ node.deps →
      TransReq spec d

private def addUnique (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

/-- Decidable check that `d` is an input node and is either itself an output
    or transitively required by some non-input node in `reqClosure`. -/
def requiredInputsFromOutputs (spec : FusionDAGSpec) : List Nat :=
  let step (cur : List Nat) : List Nat :=
    spec.nodes.foldl (fun acc n =>
      if cur.contains n.id && !n.isInput then
        n.deps.foldl addUnique acc
      else acc) cur
  let init := (spec.nodes.filter (fun n => n.isOutput)).map (fun n => n.id)
  let rec loop (fuel : Nat) (cur : List Nat) : List Nat :=
    match fuel with
    | 0 => cur
    | k + 1 => loop k (step cur)
  let closure := loop spec.numNodes init
  closure.filter (fun id => isInputNode spec id)

/-- Decidable list of output node IDs in `spec`. -/
def outputNodeIds (spec : FusionDAGSpec) : List Nat :=
  (spec.nodes.filter (fun n => n.isOutput)).map (fun n => n.id)

/-- Mandatory HBM IO lower bound from `reqInputs` and `reqOutputs`. -/
def mandatoryIOCost (spec : FusionDAGSpec) (reqInputs reqOutputs : List Nat) : Nat :=
  spec.loadUnitCost * sumSizes spec reqInputs +
  spec.storeUnitCost * sumSizes spec reqOutputs

/-- **History Invariant** along a `ValidFusionTrace`:
    `seen` tracks every node ever resident in SRAM, `loaded` tracks every
    distinct node ever loaded from slow memory, and `stored` tracks every
    distinct node ever stored to slow memory. -/
private structure TraceInv (spec : FusionDAGSpec) (st : FusionState)
    (seen loaded stored : List Nat) : Prop where
  loadedNodup : loaded.Nodup
  storedNodup : stored.Nodup
  resSubSeen : ∀ x ∈ st.resident, x ∈ seen
  compSubSeen : ∀ x ∈ st.computed, x ∈ seen
  outSubStored : ∀ x ∈ st.storedOutputs, x ∈ stored
  storedSubSeen : ∀ x ∈ stored, x ∈ seen
  slowRule : ∀ x ∈ st.inSlowMem, isInputNode spec x = true ∨ x ∈ stored
  inputSeenLoaded : ∀ x ∈ seen, isInputNode spec x = true → x ∈ loaded
  nonInputDepsSeen : ∀ x ∈ seen, ∀ node,
    spec.nodes[x]? = some node → node.id = x → node.isInput = false →
    ∀ d ∈ node.deps, d ∈ seen
  loadedBound : sumSizes spec loaded ≤ st.loadedBytes
  storedBound : sumSizes spec stored ≤ st.storedBytes

private theorem contains_iff_mem (xs : List Nat) (a : Nat) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (a == x)
    · have hne : a ≠ x := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [hne, false_or]
      exact ih
    · have heq : a = x := eq_of_beq h
      simp [heq]

private theorem mem_addUnique {xs : List Nat} {x y : Nat} :
    y ∈ addUnique xs x ↔ y = x ∨ y ∈ xs := by
  unfold addUnique
  cases hc : xs.contains x
  · simp [List.mem_cons]
  · have hx : x ∈ xs := (contains_iff_mem xs x).mp hc
    constructor
    · intro hy; exact Or.inr hy
    · intro h; rcases h with rfl | hy <;> assumption

private theorem addUnique_nodup {xs : List Nat} {x : Nat} (hnd : xs.Nodup) :
    (addUnique xs x).Nodup := by
  unfold addUnique
  cases hc : xs.contains x
  · have hnot : x ∉ xs := fun hin => by
      have := (contains_iff_mem xs x).mpr hin
      rw [this] at hc; cases hc
    exact List.nodup_cons.mpr ⟨hnot, hnd⟩
  · exact hnd

private theorem sumSizes_addUnique_le (spec : FusionDAGSpec) (xs : List Nat) (x : Nat) :
    sumSizes spec (addUnique xs x) ≤ sumSizes spec xs + nodeSize spec x := by
  unfold addUnique
  cases hc : xs.contains x
  · simp only [Bool.false_eq_true, ↓reduceIte, sumSizes]
    omega
  · simp only [↓reduceIte]
    omega

private theorem sumSizes_erase_add (spec : FusionDAGSpec) (xs : List Nat) (x : Nat)
    (hmem : x ∈ xs) :
    sumSizes spec xs = nodeSize spec x + sumSizes spec (xs.erase x) := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.erase_cons]
    by_cases heq : a = x
    · subst heq
      simp [sumSizes]
    · have hbeq : (a == x) = false := by
        cases h : (a == x)
        · rfl
        · exact absurd (eq_of_beq h) heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sumSizes]
      have hmem' : x ∈ rest := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      rw [ih hmem']
      omega

private theorem sumSizes_subset_le (spec : FusionDAGSpec) (sub sup : List Nat)
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x ∈ sup) :
    sumSizes spec sub ≤ sumSizes spec sup := by
  induction sub generalizing sup with
  | nil => simp [sumSizes]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ sup := hsub x (List.mem_cons_self _ _)
    have hrest_sub : ∀ y ∈ rest, y ∈ sup.erase x := by
      intro y hy
      have hy_sup : y ∈ sup := hsub y (List.mem_cons_of_mem _ hy)
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      have hmem_erase : ∀ (l : List Nat), y ∈ l → y ≠ x → y ∈ l.erase x := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons a as ihl =>
          intro hyl hne'
          simp only [List.erase_cons]
          by_cases ha : a = x
          · subst ha
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [List.mem_cons] at hyl
            rcases hyl with rfl | htl
            · exact absurd rfl hne'
            · exact htl
          · have hbeq : (a == x) = false := by
              cases h : (a == x)
              · rfl
              · exact absurd (eq_of_beq h) ha
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hyl ⊢
            rcases hyl with rfl | htl
            · exact Or.inl rfl
            · exact Or.inr (ihl htl hne')
      exact hmem_erase sup hy_sup hne
    have hih := ih (sup.erase x) hnd.2 hrest_sub
    have hsplit := sumSizes_erase_add spec sup x hx
    simp only [sumSizes]
    omega

private theorem init_TraceInv (spec : FusionDAGSpec)
    (hvspec : validFusionSpec spec = true) :
    TraceInv spec (initFusionState spec) [] [] [] := by
  simp only [validFusionSpec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hvspec
  rcases hvspec with ⟨⟨⟨_, _⟩, hlen⟩, hnodes⟩
  refine {
    loadedNodup := List.nodup_nil
    storedNodup := List.nodup_nil
    resSubSeen := fun _ h => by cases h
    compSubSeen := fun _ h => by cases h
    outSubStored := fun _ h => by cases h
    storedSubSeen := fun _ h => by cases h
    slowRule := ?_
    inputSeenLoaded := fun _ h => by cases h
    nonInputDepsSeen := fun _ h => by cases h
    loadedBound := Nat.le_refl 0
    storedBound := Nat.le_refl 0
  }
  intro x hx
  left
  simp only [initFusionState, initSlowMem, List.mem_map, List.mem_filter] at hx
  rcases hx with ⟨node, ⟨hmem, hisIn⟩, rfl⟩
  -- Find index of `node` in `spec.nodes` to establish `spec.nodes[node.id]? = some node`.
  have hgetIdx : ∀ (l : List FusionNodeSpec) (a : FusionNodeSpec),
      a ∈ l → ∃ idx, idx < l.length ∧ l[idx]? = some a := by
    intro l a hm
    induction l with
    | nil => cases hm
    | cons hd tl ih =>
      simp only [List.mem_cons] at hm
      rcases hm with rfl | htl
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨i, hi, hg⟩ := ih htl
        exact ⟨i + 1, by simp; omega, by simpa using hg⟩
  obtain ⟨idx, hidx, hget⟩ := hgetIdx spec.nodes node hmem
  have hchk := hnodes idx (by omega)
  rw [hget] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have hnid : node.id = idx := hchk.1.1
  unfold isInputNode
  rw [hnid, hget]
  exact hisIn

private theorem step_TraceInv (spec : FusionDAGSpec)
    {st st' : FusionState} {instr : FusionInstr}
    {seen loaded stored : List Nat}
    (hinv : TraceInv spec st seen loaded stored)
    (hstep : ValidFusionStep spec st instr st') :
    ∃ seen' loaded' stored', TraceInv spec st' seen' loaded' stored' := by
  cases hstep with
  | @load id node hnode hnid hslow _ _ =>
    refine ⟨addUnique seen id, addUnique loaded id, stored, ?_⟩
    have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
    have hslow_disj := hinv.slowRule id hslow
    refine {
      loadedNodup := addUnique_nodup hinv.loadedNodup
      storedNodup := hinv.storedNodup
      resSubSeen := ?_
      compSubSeen := fun x hx => (mem_addUnique.mpr (Or.inr (hinv.compSubSeen x hx)))
      outSubStored := hinv.outSubStored
      storedSubSeen := fun x hx => (mem_addUnique.mpr (Or.inr (hinv.storedSubSeen x hx)))
      slowRule := hinv.slowRule
      inputSeenLoaded := ?_
      nonInputDepsSeen := ?_
      loadedBound := ?_
      storedBound := hinv.storedBound
    }
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact mem_addUnique.mpr (Or.inl rfl)
      · exact mem_addUnique.mpr (Or.inr (hinv.resSubSeen x hrest))
    · intro x hx hin
      rcases mem_addUnique.mp hx with rfl | hx_seen
      · exact mem_addUnique.mpr (Or.inl rfl)
      · exact mem_addUnique.mpr (Or.inr (hinv.inputSeenLoaded x hx_seen hin))
    · intro x hx nd hnd hndid hnotIn d hd
      rcases mem_addUnique.mp hx with rfl | hx_seen
      · rcases hslow_disj with hin | hst
        · unfold isInputNode at hin
          rw [hnd] at hin
          dsimp only at hin
          rw [hnotIn] at hin
          cases hin
        · have hx_seen' := hinv.storedSubSeen x hst
          exact mem_addUnique.mpr (Or.inr (hinv.nonInputDepsSeen x hx_seen' nd hnd hndid hnotIn d hd))
      · exact mem_addUnique.mpr (Or.inr (hinv.nonInputDepsSeen x hx_seen nd hnd hndid hnotIn d hd))
    · have hle := sumSizes_addUnique_le spec loaded id
      have hlb := hinv.loadedBound
      rw [hns] at hle
      dsimp only
      omega
  | @compute id node hnode hnid hnotIn _ _ hdeps _ =>
    refine ⟨addUnique seen id, loaded, stored, ?_⟩
    refine {
      loadedNodup := hinv.loadedNodup
      storedNodup := hinv.storedNodup
      resSubSeen := ?_
      compSubSeen := ?_
      outSubStored := hinv.outSubStored
      storedSubSeen := fun x hx => mem_addUnique.mpr (Or.inr (hinv.storedSubSeen x hx))
      slowRule := hinv.slowRule
      inputSeenLoaded := ?_
      nonInputDepsSeen := ?_
      loadedBound := hinv.loadedBound
      storedBound := hinv.storedBound
    }
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact mem_addUnique.mpr (Or.inl rfl)
      · exact mem_addUnique.mpr (Or.inr (hinv.resSubSeen x hrest))
    · intro x hx
      rcases mem_addUnique.mp hx with rfl | hrest
      · exact mem_addUnique.mpr (Or.inl rfl)
      · exact mem_addUnique.mpr (Or.inr (hinv.compSubSeen x hrest))
    · intro x hx hin
      rcases mem_addUnique.mp hx with rfl | hx_seen
      · unfold isInputNode at hin
        rw [hnode] at hin
        dsimp only at hin
        rw [hnotIn] at hin
        cases hin
      · exact hinv.inputSeenLoaded x hx_seen hin
    · intro x hx nd hnd hndid hnotIn' d hd
      rcases mem_addUnique.mp hx with rfl | hx_seen
      · rw [hnode] at hnd
        simp only [Option.some.injEq] at hnd
        subst hnd
        exact mem_addUnique.mpr (Or.inr (hinv.resSubSeen d (hdeps d hd)))
      · exact mem_addUnique.mpr (Or.inr (hinv.nonInputDepsSeen x hx_seen nd hnd hndid hnotIn' d hd))
  | @store id node hnode hnid hres =>
    refine ⟨seen, loaded, addUnique stored id, ?_⟩
    have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
    refine {
      loadedNodup := hinv.loadedNodup
      storedNodup := addUnique_nodup hinv.storedNodup
      resSubSeen := hinv.resSubSeen
      compSubSeen := hinv.compSubSeen
      outSubStored := ?_
      storedSubSeen := ?_
      slowRule := ?_
      inputSeenLoaded := hinv.inputSeenLoaded
      nonInputDepsSeen := hinv.nonInputDepsSeen
      loadedBound := hinv.loadedBound
      storedBound := ?_
    }
    · intro x hx
      rcases mem_addUnique.mp hx with rfl | hrest
      · exact mem_addUnique.mpr (Or.inl rfl)
      · exact mem_addUnique.mpr (Or.inr (hinv.outSubStored x hrest))
    · intro x hx
      rcases mem_addUnique.mp hx with rfl | hrest
      · exact hinv.resSubSeen x hres
      · exact hinv.storedSubSeen x hrest
    · intro x hx
      rcases mem_addUnique.mp hx with rfl | hrest
      · exact Or.inr (mem_addUnique.mpr (Or.inl rfl))
      · rcases hinv.slowRule x hrest with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (mem_addUnique.mpr (Or.inr h2))
    · have hle := sumSizes_addUnique_le spec stored id
      have hsb := hinv.storedBound
      rw [hns] at hle
      dsimp only
      omega
  | evict _ _ =>
    rename_i id
    refine ⟨seen, loaded, stored, ?_⟩
    refine {
      loadedNodup := hinv.loadedNodup
      storedNodup := hinv.storedNodup
      resSubSeen := fun x hx => hinv.resSubSeen x (List.mem_of_mem_erase hx)
      compSubSeen := hinv.compSubSeen
      outSubStored := hinv.outSubStored
      storedSubSeen := hinv.storedSubSeen
      slowRule := hinv.slowRule
      inputSeenLoaded := hinv.inputSeenLoaded
      nonInputDepsSeen := hinv.nonInputDepsSeen
      loadedBound := hinv.loadedBound
      storedBound := hinv.storedBound
    }

private theorem trace_TraceInv (spec : FusionDAGSpec)
    {st finalSt : FusionState} {instrs : List FusionInstr}
    (htrace : ValidFusionTrace spec st instrs finalSt) :
    ∀ seen loaded stored, TraceInv spec st seen loaded stored →
      ∃ seen' loaded' stored', TraceInv spec finalSt seen' loaded' stored' := by
  induction htrace with
  | nil _ _ =>
    intro seen loaded stored hinv
    exact ⟨seen, loaded, stored, hinv⟩
  | cons _ _ hstep _ ih =>
    intro seen loaded stored hinv
    obtain ⟨s1, l1, t1, hinv1⟩ := step_TraceInv spec hinv hstep
    exact ih s1 l1 t1 hinv1

private theorem transReq_in_seen (spec : FusionDAGSpec)
    {finalSt : FusionState} {seen loaded stored : List Nat}
    (hinv : TraceInv spec finalSt seen loaded stored)
    (houts : ∀ node ∈ spec.nodes, node.isOutput = true → node.id ∈ finalSt.storedOutputs)
    {u : Nat} (hreq : TransReq spec u) : u ∈ seen := by
  induction hreq with
  | out hnode hnid hisOut =>
    rename_i o node
    have hmem : node ∈ spec.nodes := by
      have : ∀ (l : List FusionNodeSpec) (i : Nat) (a : FusionNodeSpec), l[i]? = some a → a ∈ l := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      exact this spec.nodes o node hnode
    have hst : o ∈ finalSt.storedOutputs := by simpa [hnid] using houts node hmem hisOut
    exact hinv.storedSubSeen o (hinv.outSubStored o hst)
  | @dep u d node _ hnode hnid hnotIn hd ih =>
    exact hinv.nonInputDepsSeen u ih node hnode hnid hnotIn d hd

-- ============================================================================
-- Master Mandatory Transitive IO Lower Bound Theorem
-- ============================================================================

/-- **Mandatory Transitive IO Lower Bound (`fusionRemat_cost_ge_mandatoryIO`)**:
    For ANY valid `FusionRematDAG` schedule accepted by `checkFusionRematDAG`:
    - `reqInputs` is any duplicate-free list of input nodes in `TransReq spec`
      (the transitive dependency closure of output nodes, stopping at inputs),
    - `reqOutputs` is any duplicate-free list of output nodes (`isOutput = true`),
    then:
    `spec.loadUnitCost * sumSizes spec reqInputs + spec.storeUnitCost * sumSizes spec reqOutputs ≤ expectedCost`
    (certifying `ML031`, `ML051`, `ML053`, `ML065`, `ML066` — 15 cases). -/
theorem fusionRemat_cost_ge_mandatoryIO
    (spec : FusionDAGSpec)
    (instrs : List FusionInstr)
    (expectedCost : Nat)
    (reqInputs reqOutputs : List Nat)
    (hndIn : reqInputs.Nodup)
    (hndOut : reqOutputs.Nodup)
    (hreqIn : ∀ d ∈ reqInputs, isInputNode spec d = true ∧ TransReq spec d)
    (hreqOut : ∀ o ∈ reqOutputs, ∃ node, spec.nodes[o]? = some node ∧ node.id = o ∧ node.isOutput = true)
    (h : checkFusionRematDAG spec instrs expectedCost = true) :
    mandatoryIOCost spec reqInputs reqOutputs ≤ expectedCost := by
  obtain ⟨hvspec, _, _, finalSt, htrace, _, houts, hcost⟩ :=
    checkFusionRematDAG_sound spec instrs expectedCost h
  have hinv0 := init_TraceInv spec hvspec
  obtain ⟨seen, loaded, stored, hinvF⟩ := trace_TraceInv spec htrace [] [] [] hinv0
  have hInSub : ∀ d ∈ reqInputs, d ∈ loaded := by
    intro d hd
    obtain ⟨hisIn, htreq⟩ := hreqIn d hd
    exact hinvF.inputSeenLoaded d (transReq_in_seen spec hinvF houts htreq) hisIn
  have hOutSub : ∀ o ∈ reqOutputs, o ∈ stored := by
    intro o ho
    obtain ⟨node, hnode, hnid, hisOut⟩ := hreqOut o ho
    have hmem : node ∈ spec.nodes := by
      have : ∀ (l : List FusionNodeSpec) (i : Nat) (a : FusionNodeSpec), l[i]? = some a → a ∈ l := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      exact this spec.nodes o node hnode
    have hst : o ∈ finalSt.storedOutputs := by simpa [hnid] using houts node hmem hisOut
    exact hinvF.outSubStored o hst
  have hload_le : sumSizes spec reqInputs ≤ finalSt.loadedBytes :=
    Nat.le_trans (sumSizes_subset_le spec reqInputs loaded hndIn hInSub) hinvF.loadedBound
  have hstore_le : sumSizes spec reqOutputs ≤ finalSt.storedBytes :=
    Nat.le_trans (sumSizes_subset_le spec reqOutputs stored hndOut hOutSub) hinvF.storedBound
  unfold mandatoryIOCost
  rw [← hcost]
  unfold fusionTotalCost
  have hm1 := Nat.mul_le_mul_left spec.loadUnitCost hload_le
  have hm2 := Nat.mul_le_mul_left spec.storeUnitCost hstore_le
  omega

/-- Decidable certificate check verifying that `reqInputs` are indeed input
    nodes inside the transitive dependency closure of outputs (each witness
    backed by a finite path of non-input nodes to an output), and `reqOutputs`
    are distinct output nodes. -/
def isDepChainToOutput (spec : FusionDAGSpec) (start : Nat) : List Nat → Bool
  | [] =>
    match spec.nodes[start]? with
    | some n => (n.id == start) && n.isOutput
    | none => false
  | next :: rest =>
    match spec.nodes[next]? with
    | some n =>
      (n.id == next) && !n.isInput && n.deps.contains start && isDepChainToOutput spec next rest
    | none => false

private theorem isDepChainToOutput_sound (spec : FusionDAGSpec) (start : Nat) (chain : List Nat)
    (h : isDepChainToOutput spec start chain = true) : TransReq spec start := by
  induction chain generalizing start with
  | nil =>
    simp only [isDepChainToOutput] at h
    cases hn : spec.nodes[start]? with
    | none => rw [hn] at h; cases h
    | some node =>
      rw [hn, Bool.and_eq_true, beq_iff_eq] at h
      exact TransReq.out hn h.1 h.2
  | cons next rest ih =>
    simp only [isDepChainToOutput] at h
    cases hn : spec.nodes[next]? with
    | none => rw [hn] at h; cases h
    | some node =>
      rw [hn, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨hnid, hnotIn⟩, hdep_b⟩, hrest⟩
      have hnext_req := ih next hrest
      have hdep : start ∈ node.deps := (contains_iff_mem _ _).mp hdep_b
      exact TransReq.dep hnext_req hn hnid hnotIn hdep

private def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private theorem nodupBool_sound {xs : List Nat} (h : nodupBool xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hin => by
      have := (contains_iff_mem xs x).mpr hin
      rw [this] at h; cases h.1
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

/-- Decidable certificate checker for witness-based transitive IO lower bounds:
    each `(inputId, chain)` in `inputWitnesses` proves `inputId` is an input node
    reaching an output via non-input nodes along `chain`. -/
def checkMandatoryIOCert
    (spec : FusionDAGSpec)
    (inputWitnesses : List (Nat × List Nat))
    (reqOutputs : List Nat)
    (expectedLB : Nat) : Bool :=
  let reqInputs := inputWitnesses.map Prod.fst
  nodupBool reqInputs &&
  nodupBool reqOutputs &&
  inputWitnesses.all (fun w => isInputNode spec w.1 && isDepChainToOutput spec w.1 w.2) &&
  reqOutputs.all (fun o =>
    match spec.nodes[o]? with
    | some n => (n.id == o) && n.isOutput
    | none => false) &&
  decide (expectedLB ≤ mandatoryIOCost spec reqInputs reqOutputs)

/-- **Decidable Certificate Soundness Theorem (`checkMandatoryIOCert_sound`)**:
    Any valid witness certificate proves `expectedLB ≤ expectedCost` across ALL
    valid schedules accepted by `checkFusionRematDAG`. -/
theorem checkMandatoryIOCert_sound
    (spec : FusionDAGSpec)
    (inputWitnesses : List (Nat × List Nat))
    (reqOutputs : List Nat)
    (expectedLB : Nat)
    (hcert : checkMandatoryIOCert spec inputWitnesses reqOutputs expectedLB = true) :
    ∀ (instrs : List FusionInstr) (expectedCost : Nat),
      checkFusionRematDAG spec instrs expectedCost = true →
      expectedLB ≤ expectedCost := by
  simp only [checkMandatoryIOCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hndIn_b, hndOut_b⟩, hwits⟩, houts⟩, hlb⟩
  have hndIn := nodupBool_sound hndIn_b
  have hndOut := nodupBool_sound hndOut_b
  intro instrs expectedCost hrun
  have hbound := fusionRemat_cost_ge_mandatoryIO spec instrs expectedCost
    (inputWitnesses.map Prod.fst) reqOutputs hndIn hndOut
    (by
      intro d hd
      rw [List.mem_map] at hd
      rcases hd with ⟨w, hw_mem, rfl⟩
      have hw := hwits w hw_mem
      exact ⟨hw.1, isDepChainToOutput_sound spec w.1 w.2 hw.2⟩)
    (by
      intro o ho
      have hc := houts o ho
      cases hn : spec.nodes[o]? with
      | none => rw [hn] at hc; cases hc
      | some node =>
        simp only [hn, Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨node, rfl, hc.1, hc.2⟩)
    hrun
  omega

-- ============================================================================
-- Part B: Exact Weighted Capacity-Spill & Multi-Cut Knapsack Lower Bounds
-- (`checkFusionCapacitySpillCert` & `checkFusionMultiCutCert`)
-- ============================================================================

/-- Lookup `recomputeCost` of node `id` (0 if out of bounds). -/
def nodeRecomputeCost (spec : FusionDAGSpec) (id : Nat) : Nat :=
  match spec.nodes[id]? with
  | some n => n.recomputeCost
  | none => 0

/-- Exact per-node extra-cost penalty incurred whenever node `id` is evicted
    while still needed later:
    - Input node: must be reloaded at cost `loadUnitCost * size`.
    - Non-input output node: must either be reloaded (`loadUnitCost * size`) or
      recomputed (`recomputeCost`, if `allowRecompute = true`).
    - Non-input non-output intermediate: must either be stored + reloaded
      (`(loadUnitCost + storeUnitCost) * size`) or recomputed (`recomputeCost`,
      if `allowRecompute = true`). -/
def evictPenalty (spec : FusionDAGSpec) (id : Nat) : Nat :=
  match spec.nodes[id]? with
  | none => 0
  | some n =>
    if n.isInput then
      spec.loadUnitCost * n.size
    else
      let spillCost :=
        if n.isOutput then spec.loadUnitCost * n.size
        else (spec.loadUnitCost + spec.storeUnitCost) * n.size
      if spec.allowRecompute then Nat.min spillCost n.recomputeCost
      else spillCost

/-- Sum of `evictPenalty spec` over a list of node IDs. -/
def sumPenalties (spec : FusionDAGSpec) : List Nat → Nat
  | [] => 0
  | x :: xs => evictPenalty spec x + sumPenalties spec xs

/-- Deduplicate a `List Nat` preserving last occurrence. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.contains x then rest else x :: rest

private theorem mem_dedupNat {xs : List Nat} {a : Nat} : a ∈ dedupNat xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [dedupNat]
  | cons x rest ih =>
    simp only [dedupNat]
    cases hc : (dedupNat rest).contains x with
    | true =>
      have hx : x ∈ rest := (@ih x).mp ((contains_iff_mem _ _).mp hc)
      simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | hr; exact hx; exact hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem dedupNat_nodup (xs : List Nat) : (dedupNat xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [dedupNat]
    cases hc : (dedupNat rest).contains x with
    | true => simp [ih]
    | false =>
      have hnot : x ∉ dedupNat rest := fun h => by
        have := (contains_iff_mem _ _).mpr h; rw [this] at hc; cases hc
      exact List.nodup_cons.mpr ⟨hnot, ih⟩

-- ============================================================================
-- Exact 0/1 Minimum-Penalty Knapsack DP (`knapMinPenalty`)
-- ============================================================================

def minOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

def addOpt (p : Nat) : Option Nat → Option Nat
  | none => none
  | some a => some (p + a)

def knapInit (E : Nat) : List (Option Nat) :=
  (List.range (E + 1)).map (fun e => if e == 0 then some 0 else none)

def knapAddItem (E sz pen : Nat) (dp : List (Option Nat)) : List (Option Nat) :=
  (List.range (E + 1)).map (fun e =>
    minOpt (dp.getD e none) (addOpt pen (dp.getD (e - sz) none)))

def knapRun (spec : FusionDAGSpec) (E : Nat) : List Nat → List (Option Nat)
  | [] => knapInit E
  | v :: rest => knapAddItem E (nodeSize spec v) (evictPenalty spec v) (knapRun spec E rest)

/-- Exact minimum total `evictPenalty` over all duplicate-free subsets `S ⊆ xs`
    with `sumSizes spec S ≥ E` (`none` if impossible). -/
def knapMinPenalty (spec : FusionDAGSpec) (xs : List Nat) (E : Nat) : Option Nat :=
  (knapRun spec E xs).getD E none

private def optLe (a : Option Nat) (b : Nat) : Prop :=
  match a with
  | none => False
  | some k => k ≤ b

private theorem optLe_minOpt_left {a b : Option Nat} {m : Nat} (h : optLe a m) :
    optLe (minOpt a b) m := by
  cases a with
  | none => cases h
  | some ka =>
    cases b with
    | none => exact h
    | some kb =>
      simp only [minOpt, optLe] at h ⊢
      exact Nat.le_trans (Nat.min_le_left ka kb) h

private theorem optLe_minOpt_right {a b : Option Nat} {m : Nat} (h : optLe b m) :
    optLe (minOpt a b) m := by
  cases a with
  | none => simp only [minOpt]; exact h
  | some ka =>
    cases b with
    | none => cases h
    | some kb =>
      simp only [minOpt, optLe] at h ⊢
      exact Nat.le_trans (Nat.min_le_right ka kb) h

private theorem optLe_addOpt {a : Option Nat} {p m : Nat} (h : optLe a m) :
    optLe (addOpt p a) (p + m) := by
  cases a with
  | none => cases h
  | some ka =>
    simp only [addOpt, optLe] at h ⊢
    omega

private theorem map_range_getD {α : Type} (n i : Nat) (f : Nat → α) (dflt : α) (hi : i < n) :
    ((List.range n).map f).getD i dflt = f i := by
  have h1 : ∀ (l : List Nat) (k : Nat), k < l.length →
      (l.map f).getD k dflt = f (l.getD k 0) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons hd tl ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ m =>
        simp only [List.length_cons] at hk
        simpa [List.getD] using ih m (by omega)
  have h2 : ∀ (m k : Nat), k < m → (List.range m).getD k 0 = k := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ l ih =>
      intro k hk
      have hrm : List.range (l + 1) = List.range l ++ [l] := List.range_succ l
      rw [hrm]
      have hgetApp : ∀ (a b : List Nat) (idx : Nat),
          (a ++ b).getD idx 0 = if idx < a.length then a.getD idx 0 else b.getD (idx - a.length) 0 := by
        intro a
        induction a with
        | nil => intro b idx; simp [List.getD]
        | cons x xs iha =>
          intro b idx
          cases idx with
          | zero => simp [List.getD]
          | succ j =>
            simp only [List.cons_append, List.length_cons, List.getD]
            have hstep := iha b j
            by_cases hj : j < xs.length
            · have hj1 : j + 1 < xs.length + 1 := by omega
              simp only [hj, hj1, ↓reduceIte] at hstep ⊢
              exact hstep
            · have hj1 : ¬ (j + 1 < xs.length + 1) := by omega
              have hsub : j + 1 - (xs.length + 1) = j - xs.length := by omega
              simp only [hj, hj1, ↓reduceIte, hsub] at hstep ⊢
              exact hstep
      rw [hgetApp, List.length_range]
      by_cases hkl : k < l
      · simp only [hkl, ↓reduceIte]
        exact ih k hkl
      · have hke : k = l := by omega
        subst hke
        simp [List.getD]
  rw [h1 (List.range n) i (by rw [List.length_range]; exact hi), h2 n i hi]

private theorem sumPenalties_erase_add (spec : FusionDAGSpec) (xs : List Nat) (x : Nat)
    (hmem : x ∈ xs) :
    sumPenalties spec xs = evictPenalty spec x + sumPenalties spec (xs.erase x) := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.erase_cons]
    by_cases heq : a = x
    · subst heq; simp [sumPenalties]
    · have hbeq : (a == x) = false := by
        cases h : (a == x) with
        | false => rfl
        | true => exact absurd (eq_of_beq h) heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sumPenalties]
      have hmem' : x ∈ rest := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      rw [ih hmem']; omega

private theorem nodup_erase {xs : List Nat} {x : Nat} (hnd : xs.Nodup) : (xs.erase x).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons]
    cases h : (a == x) with
    | true => exact hnd.2
    | false =>
      exact List.nodup_cons.mpr ⟨fun hin => hnd.1 (List.mem_of_mem_erase hin), ih hnd.2⟩

private theorem mem_erase_ne {xs : List Nat} {x y : Nat} (hy : y ∈ xs.erase x) (hnd : xs.Nodup) :
    y ≠ x ∧ y ∈ xs := by
  refine ⟨?_, List.mem_of_mem_erase hy⟩
  induction xs with
  | nil => cases hy
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons] at hy
    cases h : (a == x) with
    | true =>
      have hax : a = x := eq_of_beq h
      subst hax
      simp only [beq_self_eq_true, ↓reduceIte] at hy
      intro heq; subst heq; exact hnd.1 hy
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
      rcases hy with rfl | htl
      · intro heq; subst heq; rw [beq_self_eq_true] at h; cases h
      · exact ih htl hnd.2

/-- **Exact 0/1 Knapsack DP Soundness (`knapRun_sound`)**:
    For ANY duplicate-free subset `S ⊆ xs` with `e ≤ E` and `e ≤ sumSizes spec S`,
    `(knapRun spec E xs).getD e none` is `some k` with `k ≤ sumPenalties spec S`. -/
private theorem knapRun_sound (spec : FusionDAGSpec) (E : Nat) (xs : List Nat) :
    ∀ (S : List Nat) (e : Nat),
      e ≤ E → S.Nodup → (∀ v ∈ S, v ∈ xs) → e ≤ sumSizes spec S →
      optLe ((knapRun spec E xs).getD e none) (sumPenalties spec S) := by
  induction xs with
  | nil =>
    intro S e he _ hsub hsz
    cases S with
    | nil =>
      simp only [sumSizes] at hsz
      have he0 : e = 0 := by omega
      subst he0
      simp only [knapRun, knapInit]
      rw [map_range_getD (E + 1) 0 _ none (by omega)]
      simp [optLe, sumPenalties]
    | cons v _ =>
      exact absurd (hsub v (List.mem_cons_self _ _)) (List.not_mem_nil _)
  | cons v rest ih =>
    intro S e he hnd hsub hsz
    simp only [knapRun, knapAddItem]
    rw [map_range_getD (E + 1) e _ none (by omega)]
    by_cases hv : v ∈ S
    · apply optLe_minOpt_right
      let S' := S.erase v
      have hnd' : S'.Nodup := nodup_erase hnd
      have hsub' : ∀ w ∈ S', w ∈ rest := by
        intro w hw
        obtain ⟨hne, hmemS⟩ := mem_erase_ne hw hnd
        have hmem := hsub w hmemS
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hr
        · exact absurd rfl hne
        · exact hr
      have hsz_eq := sumSizes_erase_add spec S v hv
      have hpen_eq := sumPenalties_erase_add spec S v hv
      have hS'sz : sumSizes spec S' = sumSizes spec (S.erase v) := rfl
      have hih := ih S' (e - nodeSize spec v) (by omega) hnd' hsub' (by omega)
      rw [hpen_eq]
      exact optLe_addOpt hih
    · apply optLe_minOpt_left
      have hsub' : ∀ w ∈ S, w ∈ rest := by
        intro w hw
        have hmem := hsub w hw
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hr
        · exact absurd hw hv
        · exact hr
      exact ih S e he hnd hsub' hsz

-- ============================================================================
-- Strict Non-Input Ancestor Relation (`AncOf`) & Per-Node Trace Accounting
-- ============================================================================

/-- Strict non-input dependency ancestor relation: `AncOf spec a v` holds when
    there is a directed dependency path `a → ... → v` of length ≥ 1 whose
    intermediate and target nodes are all non-input nodes. -/
inductive AncOf (spec : FusionDAGSpec) : Nat → Nat → Prop where
  | edge {a v : Nat} {node : FusionNodeSpec} :
      spec.nodes[v]? = some node →
      node.id = v →
      node.isInput = false →
      a ∈ node.deps →
      AncOf spec a v
  | step {a w v : Nat} {node : FusionNodeSpec} :
      AncOf spec a w →
      spec.nodes[v]? = some node →
      node.id = v →
      node.isInput = false →
      w ∈ node.deps →
      AncOf spec a v

/-- Decidable path checker certifying `AncOf spec start target` via non-input
    dependency edges `start → c_0 → ... → target` (must be non-empty and end at `target`). -/
def isStrictDepChain (spec : FusionDAGSpec) (start target : Nat) : List Nat → Bool
  | [] => false
  | [u] =>
    (u == target) &&
    match spec.nodes[u]? with
    | some n => (n.id == u) && !n.isInput && n.deps.contains start
    | none => false
  | next :: rest =>
    match spec.nodes[next]? with
    | some n =>
      (n.id == next) && !n.isInput && n.deps.contains start &&
      isStrictDepChain spec next target rest
    | none => false

private theorem ancOf_trans {spec : FusionDAGSpec} {a b c : Nat}
    (h1 : AncOf spec a b) (h2 : AncOf spec b c) : AncOf spec a c := by
  induction h2 with
  | edge hnode hnid hnotIn hdep =>
    exact AncOf.step h1 hnode hnid hnotIn hdep
  | step _ hnode hnid hnotIn hdep ih =>
    exact AncOf.step ih hnode hnid hnotIn hdep

private theorem isStrictDepChain_sound (spec : FusionDAGSpec) (start target : Nat) (chain : List Nat)
    (h : isStrictDepChain spec start target chain = true) : AncOf spec start target := by
  induction chain generalizing start with
  | nil => simp [isStrictDepChain] at h
  | cons next rest ih =>
    cases rest with
    | nil =>
      simp only [isStrictDepChain, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hnd⟩
      cases hn : spec.nodes[next]? with
      | none => rw [hn] at hnd; cases hnd
      | some node =>
        simp only [hn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnd
        exact AncOf.edge hn hnd.1.1 hnd.1.2 ((contains_iff_mem _ _).mp hnd.2)
    | cons next2 rest2 =>
      simp only [isStrictDepChain] at h
      cases hn : spec.nodes[next]? with
      | none => rw [hn] at h; cases h
      | some node =>
        simp only [hn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        have hedge : AncOf spec start next :=
          AncOf.edge hn h.1.1.1 h.1.1.2 ((contains_iff_mem _ _).mp h.1.2)
        have hrest : AncOf spec next target := ih next h.2
        exact ancOf_trans hedge hrest

private theorem ancOf_lt (spec : FusionDAGSpec) (hvspec : validFusionSpec spec = true)
    {a v : Nat} (hanc : AncOf spec a v) : a < v := by
  simp only [validFusionSpec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hvspec
  rcases hvspec with ⟨⟨⟨_, _⟩, hlen⟩, hnodes⟩
  have hedge_lt : ∀ {x y : Nat} {node : FusionNodeSpec},
      spec.nodes[y]? = some node → node.id = y → x ∈ node.deps → x < y := by
    intro x y node hget _ hdep
    have hylt : y < spec.numNodes := by
      have : ∀ (l : List FusionNodeSpec) (i : Nat) (a : FusionNodeSpec), l[i]? = some a → i < l.length := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons _ tl ih =>
          intro i a h; cases i with
          | zero => simp
          | succ m => simp; exact ih m a (by simpa using h)
      have := this spec.nodes y node hget
      omega
    have hc := hnodes y hylt
    rw [hget] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.2 x hdep
  induction hanc with
  | edge hget hnid _ hdep => exact hedge_lt hget hnid hdep
  | step _ hget hnid _ hdep ih => exact Nat.lt_trans ih (hedge_lt hget hnid hdep)

/-- Finite Nat sum `∑_{v=0}^{n-1} f v`. -/
private def natFinSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natFinSum k f + f k

private theorem natFinSum_zero (n : Nat) : natFinSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [natFinSum, ih]

private theorem natFinSum_add (n : Nat) (f g : Nat → Nat) :
    natFinSum n (fun v => f v + g v) = natFinSum n f + natFinSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natFinSum, ih]; omega

private theorem natFinSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natFinSum n (fun v => c * f v) = c * natFinSum n f := by
  induction n with
  | zero => simp [natFinSum]
  | succ m ih => simp only [natFinSum, ih, Nat.mul_add]

private theorem natFinSum_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ v, v < n → f v = g v) : natFinSum n f = natFinSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natFinSum]
    rw [ih (fun v hv => h v (by omega)), h m (by omega)]

private theorem natFinSum_inc (n id delta : Nat) (hid : id < n) (f : Nat → Nat) :
    natFinSum n (fun v => if v = id then f v + delta else f v) = natFinSum n f + delta := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [natFinSum]
    by_cases hmeq : m = id
    · subst hmeq
      have hleft : natFinSum m (fun v => if v = m then f v + delta else f v) = natFinSum m f := by
        apply natFinSum_congr; intro v hv
        have hne : ¬ (v = m) := by omega
        simp [hne]
      rw [hleft]; simp; omega
    · simp only [hmeq, ↓reduceIte]
      rw [ih (by omega)]; omega

private def incFn (f : Nat → Nat) (id : Nat) : Nat → Nat :=
  fun v => if v = id then f v + 1 else f v

private theorem sumList_le_natFinSum (n : Nat) (xs : List Nat) (f : Nat → Nat)
    (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < n) :
    (xs.map f).foldl (· + ·) 0 ≤ natFinSum n f := by
  have hfold_cons : ∀ (l : List Nat) (a init : Nat),
      (a :: l).foldl (· + ·) init = a + l.foldl (· + ·) init := by
    have h3 : ∀ (l' : List Nat) (x y : Nat), l'.foldl (· + ·) (x + y) = x + l'.foldl (· + ·) y := by
      intro l'
      induction l' with
      | nil => intro x y; simp
      | cons c cs ihc =>
        intro x y
        simp only [List.foldl_cons]
        have : x + y + c = x + (y + c) := by omega
        rw [this, ihc x (y + c)]
    intro l a init
    simp only [List.foldl_cons]
    have hcomm : init + a = a + init := by omega
    rw [hcomm, h3 l a init]
  -- Direct induction on `xs` subtracting elements from `f`:
  induction xs generalizing f with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hxlt : x < n := hlt x (List.mem_cons_self _ _)
    let f' : Nat → Nat := fun v => if v = x then 0 else f v
    have hrest_eq : rest.map f = rest.map f' := by
      have hmap : ∀ (l : List Nat), x ∉ l → l.map f = l.map f' := by
        intro l hn
        induction l with
        | nil => rfl
        | cons a as iha =>
          have hax : a ≠ x := fun h => hn (h ▸ List.mem_cons_self _ _)
          have hnas : x ∉ as := fun h => hn (List.mem_cons_of_mem _ h)
          simp only [List.map_cons, f', hax, ↓reduceIte, iha hnas]
      exact hmap rest hnd.1
    have hsum_split : natFinSum n f = natFinSum n f' + f x := by
      have h1 := natFinSum_inc n x (f x) hxlt f'
      have h2 : natFinSum n (fun v => if v = x then f' v + f x else f' v) = natFinSum n f := by
        apply natFinSum_congr; intro v _
        by_cases hvx : v = x
        · subst hvx; simp [f']
        · simp [f', hvx]
      rw [← h2, h1]
    have hih := ih f' hnd.2 (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons]
    rw [hfold_cons (rest.map f) (f x) 0, hrest_eq, hsum_split]
    omega

/-- Exact per-node accounting invariant along any `ValidFusionTrace`. -/
private structure TraceAcct (spec : FusionDAGSpec) (st : FusionState)
    (loads stores comps recomps : Nat → Nat) : Prop where
  resNodup : st.resident.Nodup
  resCap : residentBytes spec st.resident ≤ spec.capacity
  loadedEq : st.loadedBytes = natFinSum spec.numNodes (fun v => loads v * nodeSize spec v)
  storedEq : st.storedBytes = natFinSum spec.numNodes (fun v => stores v * nodeSize spec v)
  recompEq : st.recomputeCostSum = natFinSum spec.numNodes (fun v => recomps v * nodeRecomputeCost spec v)
  compIff : ∀ v, v ∈ st.computed ↔ 1 ≤ comps v
  outImpl : ∀ v, v ∈ st.storedOutputs → 1 ≤ stores v
  slowRule : ∀ v, v ∈ st.inSlowMem → isInputNode spec v = true ∨ 1 ≤ stores v
  storeNeedsComp : ∀ v, isInputNode spec v = false → 1 ≤ stores v → 1 ≤ comps v
  inputStoreNeedsLoad : ∀ v, isInputNode spec v = true → 1 ≤ stores v → 1 ≤ loads v
  nonInputLoadNeedsStore : ∀ v, isInputNode spec v = false → 1 ≤ loads v → 1 ≤ stores v
  resRule : ∀ v, v ∈ st.resident →
    (isInputNode spec v = true ∧ 1 ≤ loads v) ∨ (isInputNode spec v = false ∧ 1 ≤ comps v)
  ancRule : ∀ v, 1 ≤ comps v → ∀ a, AncOf spec a v →
    (isInputNode spec a = true ∧ 1 ≤ loads a) ∨ (isInputNode spec a = false ∧ 1 ≤ comps a)

private theorem idx_lt_of_get?_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons _ tl ih =>
    cases i with
    | zero => simp
    | succ m => simp; exact ih (by simpa using h)

private theorem init_TraceAcct (spec : FusionDAGSpec) (hvspec : validFusionSpec spec = true) :
    TraceAcct spec (initFusionState spec) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  simp only [validFusionSpec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hvspec
  rcases hvspec with ⟨⟨⟨_, _⟩, hlen⟩, hnodes⟩
  refine {
    resNodup := List.nodup_nil
    resCap := Nat.zero_le _
    loadedEq := by simp [initFusionState, natFinSum_zero]
    storedEq := by simp [initFusionState, natFinSum_zero]
    recompEq := by simp [initFusionState, natFinSum_zero]
    compIff := by intro v; simp [initFusionState]
    outImpl := by intro v h; cases h
    slowRule := ?_
    storeNeedsComp := by intro _ _ h; omega
    inputStoreNeedsLoad := by intro _ _ h; omega
    nonInputLoadNeedsStore := by intro _ _ h; omega
    resRule := by intro v h; cases h
    ancRule := by intro _ h; omega
  }
  intro x hx
  left
  simp only [initFusionState, initSlowMem, List.mem_map, List.mem_filter] at hx
  rcases hx with ⟨node, ⟨hmem, hisIn⟩, rfl⟩
  have hgetIdx : ∀ (l : List FusionNodeSpec) (a : FusionNodeSpec),
      a ∈ l → ∃ idx, idx < l.length ∧ l[idx]? = some a := by
    intro l a hm
    induction l with
    | nil => cases hm
    | cons hd tl ih =>
      simp only [List.mem_cons] at hm
      rcases hm with rfl | htl
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨i, hi, hg⟩ := ih htl
        exact ⟨i + 1, by simp; omega, by simpa using hg⟩
  obtain ⟨idx, hidx, hget⟩ := hgetIdx spec.nodes node hmem
  have hchk := hnodes idx (by omega)
  rw [hget] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  unfold isInputNode
  rw [hchk.1.1, hget]
  exact hisIn

/-- Deterministic per-node execution counter update matching `ValidFusionStep`. -/
private def stepCounts (compSet : List Nat) (instr : FusionInstr)
    (l s c r : Nat → Nat) : (Nat → Nat) × (Nat → Nat) × (Nat → Nat) × (Nat → Nat) :=
  match instr with
  | .load id => (incFn l id, s, c, r)
  | .compute id => (l, s, incFn c id, if compSet.contains id then incFn r id else r)
  | .store id => (l, incFn s id, c, r)
  | .evict _ => (l, s, c, r)

private def stepCompSet (compSet : List Nat) : FusionInstr → List Nat
  | .compute id => addUnique compSet id
  | _ => compSet

private def traceCounts (compSet : List Nat) (l s c r : Nat → Nat) :
    List FusionInstr → (Nat → Nat) × (Nat → Nat) × (Nat → Nat) × (Nat → Nat)
  | [] => (l, s, c, r)
  | instr :: rest =>
    let (l1, s1, c1, r1) := stepCounts compSet instr l s c r
    traceCounts (stepCompSet compSet instr) l1 s1 c1 r1 rest

private theorem stepCounts_sound (spec : FusionDAGSpec)
    (hvspec : validFusionSpec spec = true)
    {st st' : FusionState} {instr : FusionInstr}
    {l s c r : Nat → Nat}
    (hinv : TraceAcct spec st l s c r)
    (hstep : ValidFusionStep spec st instr st') :
    let (l', s', c', r') := stepCounts st.computed instr l s c r
    st'.computed = stepCompSet st.computed instr ∧
    TraceAcct spec st' l' s' c' r' ∧
    (∀ v, l v ≤ l' v) ∧ (∀ v, s v ≤ s' v) ∧ (∀ v, c v ≤ c' v) ∧ (∀ v, r v ≤ r' v) := by
  have hlen : spec.nodes.length = spec.numNodes := by
    simp only [validFusionSpec, Bool.and_eq_true, beq_iff_eq] at hvspec
    exact hvspec.1.2
  cases hstep with
  | @load id node hnode hnid hslow hnotRes hcap =>
    have hidLt : id < spec.numNodes := by rw [← hlen]; exact idx_lt_of_get?_some hnode
    have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
    simp only [stepCounts, stepCompSet]
    refine ⟨trivial, ?_, fun v => by unfold incFn; split <;> omega, fun _ => Nat.le_refl _,
            fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    exact {
      resNodup := List.nodup_cons.mpr ⟨hnotRes, hinv.resNodup⟩
      resCap := by simp only [residentBytes, hns]; omega
      loadedEq := by
        dsimp only
        rw [hinv.loadedEq, ← hns]
        have hinc := natFinSum_inc spec.numNodes id (nodeSize spec id) hidLt
          (fun v => l v * nodeSize spec v)
        rw [← hinc]
        apply natFinSum_congr; intro v _
        by_cases hv : v = id
        · subst hv; simp [incFn, Nat.add_mul]
        · simp [incFn, hv]
      storedEq := hinv.storedEq
      recompEq := hinv.recompEq
      compIff := hinv.compIff
      outImpl := hinv.outImpl
      slowRule := hinv.slowRule
      storeNeedsComp := hinv.storeNeedsComp
      inputStoreNeedsLoad := by
        intro v hin hst
        have h := hinv.inputStoreNeedsLoad v hin hst
        unfold incFn; split <;> omega
      nonInputLoadNeedsStore := by
        intro v hnotIn hlv
        by_cases hv : v = id
        · subst hv
          rcases hinv.slowRule v hslow with hin | hst
          · rw [hnotIn] at hin; cases hin
          · exact hst
        · simp only [incFn, hv, ↓reduceIte] at hlv
          exact hinv.nonInputLoadNeedsStore v hnotIn hlv
      resRule := by
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hrest
        · cases hin : isInputNode spec v with
          | true => left; exact ⟨rfl, by simp [incFn]⟩
          | false =>
            right
            rcases hinv.slowRule v hslow with h1 | hst
            · rw [hin] at h1; cases h1
            · exact ⟨rfl, hinv.storeNeedsComp v hin hst⟩
        · rcases hinv.resRule v hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨h1, ?_⟩; unfold incFn; split <;> omega
          · right; exact ⟨h1, h2⟩
      ancRule := by
        intro v hcv a hanc
        rcases hinv.ancRule v hcv a hanc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨h1, ?_⟩; unfold incFn; split <;> omega
        · right; exact ⟨h1, h2⟩
    }
  | @compute id node hnode hnid hnotIn hnotRes hcap hdeps hremat =>
    have hidLt : id < spec.numNodes := by rw [← hlen]; exact idx_lt_of_get?_some hnode
    have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
    have hrc : nodeRecomputeCost spec id = node.recomputeCost := by simp [nodeRecomputeCost, hnode]
    have hisInF : isInputNode spec id = false := by simp [isInputNode, hnode, hnotIn]
    simp only [stepCounts, stepCompSet]
    refine ⟨rfl, ?_, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
            fun v => by unfold incFn; split <;> omega,
            fun v => by
              split
              · unfold incFn; split <;> omega
              · exact Nat.le_refl _⟩
    exact {
      resNodup := List.nodup_cons.mpr ⟨hnotRes, hinv.resNodup⟩
      resCap := by simp only [residentBytes, hns]; omega
      loadedEq := hinv.loadedEq
      storedEq := hinv.storedEq
      recompEq := by
        dsimp only
        cases hcont : st.computed.contains id with
        | false =>
          simp only [hcont, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hinv.recompEq
        | true =>
          simp only [hcont, ↓reduceIte]
          rw [hinv.recompEq, ← hrc]
          have hinc := natFinSum_inc spec.numNodes id (nodeRecomputeCost spec id) hidLt
            (fun v => r v * nodeRecomputeCost spec v)
          rw [← hinc]
          apply natFinSum_congr; intro v _
          by_cases hv : v = id
          · subst hv; simp [incFn, Nat.add_mul]
          · simp [incFn, hv]
      compIff := by
        intro v
        change v ∈ addUnique st.computed id ↔ _
        simp only [mem_addUnique, hinv.compIff]
        by_cases hv : v = id
        · subst hv; simp [incFn]
        · simp only [incFn, hv, ↓reduceIte, false_or]
      outImpl := hinv.outImpl
      slowRule := hinv.slowRule
      storeNeedsComp := by
        intro v hni hst
        have h := hinv.storeNeedsComp v hni hst
        unfold incFn; split <;> omega
      inputStoreNeedsLoad := hinv.inputStoreNeedsLoad
      nonInputLoadNeedsStore := hinv.nonInputLoadNeedsStore
      resRule := by
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hrest
        · right; exact ⟨hisInF, by simp [incFn]⟩
        · rcases hinv.resRule v hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1, h2⟩
          · right; refine ⟨h1, ?_⟩; unfold incFn; split <;> omega
      ancRule := by
        intro v hcv a hanc
        by_cases hv : v = id
        · subst hv
          cases hanc with
          | edge hnd _ _ hdep =>
            rw [hnode] at hnd; cases hnd
            rcases hinv.resRule a (hdeps a hdep) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨h1, h2⟩
            · right; refine ⟨h1, ?_⟩; unfold incFn; split <;> omega
          | step hancW hnd _ _ hdep =>
            rw [hnode] at hnd; cases hnd
            have hmid : ∀ {x : Nat}, AncOf spec a x → x ∈ node.deps →
                (isInputNode spec a = true ∧ 1 ≤ l a) ∨
                (isInputNode spec a = false ∧ 1 ≤ incFn c v a) := by
              intro x hx hxd
              have hx_notIn : isInputNode spec x = false := by
                cases hx with
                | edge hnw _ hni _ => simp [isInputNode, hnw, hni]
                | step _ hnw _ hni _ => simp [isInputNode, hnw, hni]
              rcases hinv.resRule x (hdeps x hxd) with ⟨h1, _⟩ | ⟨_, hcx⟩
              · rw [hx_notIn] at h1; cases h1
              · rcases hinv.ancRule x hcx a hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact ⟨h1, h2⟩
                · right; refine ⟨h1, ?_⟩; unfold incFn; split <;> omega
            exact hmid hancW hdep
        · simp only [incFn, hv, ↓reduceIte] at hcv
          rcases hinv.ancRule v hcv a hanc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1, h2⟩
          · right; refine ⟨h1, ?_⟩; unfold incFn; split <;> omega
    }
  | @store id node hnode hnid hres =>
    have hidLt : id < spec.numNodes := by rw [← hlen]; exact idx_lt_of_get?_some hnode
    have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
    simp only [stepCounts, stepCompSet]
    refine ⟨trivial, ?_, fun _ => Nat.le_refl _, fun v => by unfold incFn; split <;> omega,
            fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    exact {
      resNodup := hinv.resNodup
      resCap := hinv.resCap
      loadedEq := hinv.loadedEq
      storedEq := by
        dsimp only
        rw [hinv.storedEq, ← hns]
        have hinc := natFinSum_inc spec.numNodes id (nodeSize spec id) hidLt
          (fun v => s v * nodeSize spec v)
        rw [← hinc]
        apply natFinSum_congr; intro v _
        by_cases hv : v = id
        · subst hv; simp [incFn, Nat.add_mul]
        · simp [incFn, hv]
      recompEq := hinv.recompEq
      compIff := hinv.compIff
      outImpl := by
        intro v hv
        rcases mem_addUnique.mp hv with rfl | hrest
        · simp [incFn]
        · have h := hinv.outImpl v hrest; unfold incFn; split <;> omega
      slowRule := by
        intro v hv
        rcases mem_addUnique.mp hv with rfl | hrest
        · right; simp [incFn]
        · rcases hinv.slowRule v hrest with h1 | h2
          · left; exact h1
          · right; unfold incFn; split <;> omega
      storeNeedsComp := by
        intro v hni hst
        by_cases hv : v = id
        · subst hv
          rcases hinv.resRule v hres with ⟨h1, _⟩ | ⟨_, hc⟩
          · rw [hni] at h1; cases h1
          · exact hc
        · simp only [incFn, hv, ↓reduceIte] at hst
          exact hinv.storeNeedsComp v hni hst
      inputStoreNeedsLoad := by
        intro v hin hst
        by_cases hv : v = id
        · subst hv
          rcases hinv.resRule v hres with ⟨_, hl⟩ | ⟨hni, _⟩
          · exact hl
          · rw [hin] at hni; cases hni
        · simp only [incFn, hv, ↓reduceIte] at hst
          exact hinv.inputStoreNeedsLoad v hin hst
      nonInputLoadNeedsStore := by
        intro v hni hlv
        have h := hinv.nonInputLoadNeedsStore v hni hlv
        unfold incFn; split <;> omega
      resRule := hinv.resRule
      ancRule := hinv.ancRule
    }
  | @evict id hidLt hres =>
    simp only [stepCounts, stepCompSet]
    refine ⟨trivial, ?_, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
            fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    exact {
      resNodup := nodup_erase hinv.resNodup
      resCap := by
        have hle : residentBytes spec (st.resident.erase id) ≤ residentBytes spec st.resident := by
          have heq : ∀ l : List Nat, id ∈ l → residentBytes spec l = nodeSize spec id + residentBytes spec (l.erase id) := by
            intro l hm
            induction l with
            | nil => cases hm
            | cons a rest ih =>
              simp only [List.erase_cons]
              by_cases hax : a = id
              · subst hax; simp [residentBytes]
              · have hbf : (a == id) = false := by
                  cases h : (a == id) with
                  | false => rfl
                  | true => exact absurd (eq_of_beq h) hax
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, residentBytes]
                have hm' : id ∈ rest := by
                  simp only [List.mem_cons] at hm
                  rcases hm with rfl | hr; exact absurd rfl hax; exact hr
                rw [ih hm']; omega
          have := heq st.resident hres
          omega
        exact Nat.le_trans hle hinv.resCap
      loadedEq := hinv.loadedEq
      storedEq := hinv.storedEq
      recompEq := hinv.recompEq
      compIff := hinv.compIff
      outImpl := hinv.outImpl
      slowRule := hinv.slowRule
      storeNeedsComp := hinv.storeNeedsComp
      inputStoreNeedsLoad := hinv.inputStoreNeedsLoad
      nonInputLoadNeedsStore := hinv.nonInputLoadNeedsStore
      resRule := fun v hv => hinv.resRule v (List.mem_of_mem_erase hv)
      ancRule := hinv.ancRule
    }

private theorem traceCounts_sound (spec : FusionDAGSpec) (hvspec : validFusionSpec spec = true)
    {st st' : FusionState} {instrs : List FusionInstr}
    (htrace : ValidFusionTrace spec st instrs st') :
    ∀ l s c r, TraceAcct spec st l s c r →
      TraceAcct spec st' (traceCounts st.computed l s c r instrs).1
        (traceCounts st.computed l s c r instrs).2.1
        (traceCounts st.computed l s c r instrs).2.2.1
        (traceCounts st.computed l s c r instrs).2.2.2 ∧
      (∀ v, l v ≤ (traceCounts st.computed l s c r instrs).1 v) ∧
      (∀ v, s v ≤ (traceCounts st.computed l s c r instrs).2.1 v) ∧
      (∀ v, c v ≤ (traceCounts st.computed l s c r instrs).2.2.1 v) ∧
      (∀ v, r v ≤ (traceCounts st.computed l s c r instrs).2.2.2 v) := by
  induction htrace with
  | nil _ _ =>
    intro l s c r hinv
    exact ⟨hinv, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
           fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | cons instr _ hstep rest ih =>
    intro l s c r hinv
    have hs := stepCounts_sound spec hvspec hinv hstep
    rcases hs with ⟨hcompEq, hinv1, hl1, hs1, hc1, hr1⟩
    have hrest := ih _ _ _ _ hinv1
    rcases hrest with ⟨hinv2, hl2, hs2, hc2, hr2⟩
    simp only [traceCounts]
    rw [← hcompEq]
    refine ⟨hinv2,
           fun v => Nat.le_trans (hl1 v) (hl2 v),
           fun v => Nat.le_trans (hs1 v) (hs2 v),
           fun v => Nat.le_trans (hc1 v) (hc2 v),
           fun v => Nat.le_trans (hr1 v) (hr2 v)⟩

/-- Along any suffix `htrace : stA →* stB` where `v ∉ stA.resident`, `u ∉ stA.computed`,
    and `u ∈ stB.computed` (with `v ∈ u.deps`, `u` non-input), `v` MUST re-enter SRAM:
    either loaded (`lB v ≥ lA v + 1`) or recomputed (`1 ≤ cA v → rB v ≥ rA v + 1` and
    `spec.allowRecompute = true`). -/
private theorem suffix_must_reenter (spec : FusionDAGSpec)
    (hvspec : validFusionSpec spec = true)
    (v u : Nat) (unode : FusionNodeSpec)
    (hunode : spec.nodes[u]? = some unode)
    (huid : unode.id = u)
    (_hunotIn : unode.isInput = false)
    (hvdep : v ∈ unode.deps)
    {stA stB : FusionState} {instrs : List FusionInstr}
    (htrace : ValidFusionTrace spec stA instrs stB) :
    ∀ lA sA cA rA,
      TraceAcct spec stA lA sA cA rA →
      v ∉ stA.resident →
      u ∉ stA.computed →
      u ∈ stB.computed →
      let res := traceCounts stA.computed lA sA cA rA instrs
      (lA v + 1 ≤ res.1 v) ∨ (isInputNode spec v = false ∧ (1 ≤ cA v → spec.allowRecompute = true ∧ rA v + 1 ≤ res.2.2.2 v)) := by
  induction htrace with
  | nil _ _ =>
    intro _ _ _ _ _ _ huNot huIn
    exact absurd huIn huNot
  | @cons stCur _ _ instr _ _ _ hstep rest ih =>
    intro lA sA cA rA hinv hvNot huNot huIn
    have hst := stepCounts_sound spec hvspec hinv hstep
    have hrc := traceCounts_sound spec hvspec rest _ _ _ _ hst.2.1
    cases hstep with
    | @load id node hnode _ _ _ _ =>
      by_cases hvid : id = v
      · subst hvid
        left
        have h1 : lA id + 1 ≤ (stepCounts stCur.computed (.load id) lA sA cA rA).1 id := by simp [stepCounts, incFn]
        exact Nat.le_trans h1 (hrc.2.1 id)
      · have hvNot' : v ∉ id :: stCur.resident := by
          simp only [List.mem_cons, not_or]; exact ⟨fun h => hvid h.symm, hvNot⟩
        have hih := ih _ _ _ _ hst.2.1 hvNot' huNot huIn
        rcases hih with hl | ⟨hni, hrm⟩
        · left; exact Nat.le_trans (by simp [stepCounts, incFn, Ne.symm hvid]) hl
        · right; exact ⟨hni, fun hc1 => hrm hc1⟩
    | @compute id node hnode hnid hnotIn _ _ hdeps hremat =>
      by_cases huid' : id = u
      · subst huid'
        rw [hunode] at hnode; cases hnode
        exact absurd (hdeps v hvdep) hvNot
      · by_cases hvid : id = v
        · subst hvid
          right
          refine ⟨by simp [isInputNode, hnode, hnotIn], fun hc1 => ?_⟩
          have hmem : id ∈ stCur.computed := (hinv.compIff id).mpr hc1
          have har : spec.allowRecompute = true := by
            cases har' : spec.allowRecompute with
            | true => rfl
            | false => exact absurd hmem (hremat har')
          have hcont : stCur.computed.contains id = true := (contains_iff_mem _ _).mpr hmem
          have hr1 : rA id + 1 ≤ (stepCounts stCur.computed (.compute id) lA sA cA rA).2.2.2 id := by
            simp only [stepCounts, hcont, ↓reduceIte, incFn]
            exact Nat.le_refl _
          exact ⟨har, Nat.le_trans hr1 (hrc.2.2.2.2 id)⟩
        · have hvNot' : v ∉ id :: stCur.resident := by
            simp only [List.mem_cons, not_or]; exact ⟨fun h => hvid h.symm, hvNot⟩
          have huNot' : u ∉ addUnique stCur.computed id := by
            intro hm; rcases mem_addUnique.mp hm with rfl | hr
            · exact huid' rfl
            · exact huNot hr
          have hih := ih _ _ _ _ hst.2.1 hvNot' huNot' huIn
          rcases hih with hl | ⟨hni, hrm⟩
          · left; exact hl
          · right
            refine ⟨hni, fun hc1 => ?_⟩
            have hc1' : 1 ≤ (stepCounts stCur.computed (.compute id) lA sA cA rA).2.2.1 v := by
              have hmono := hst.2.2.2.2.1 v
              dsimp only [stepCounts] at hmono ⊢
              omega
            obtain ⟨har, hrle⟩ := hrm hc1'
            have hrmono : rA v ≤ (stepCounts stCur.computed (.compute id) lA sA cA rA).2.2.2 v := hst.2.2.2.2.2 v
            exact ⟨har, Nat.le_trans (Nat.add_le_add_right hrmono 1) hrle⟩
    | @store id _ _ _ _ =>
      have hih := ih _ _ _ _ hst.2.1 hvNot huNot huIn
      rcases hih with hl | ⟨hni, hrm⟩
      · left; exact hl
      · right; exact ⟨hni, hrm⟩
    | @evict id _ _ =>
      have hvNot' : v ∉ stCur.resident.erase id := fun hm => hvNot (List.mem_of_mem_erase hm)
      have hih := ih _ _ _ _ hst.2.1 hvNot' huNot huIn
      rcases hih with hl | ⟨hni, hrm⟩
      · left; exact hl
      · right; exact ⟨hni, hrm⟩

/-- Split a `ValidFusionTrace` at the FIRST `.compute target` step (when `target ∉ st0.computed`
    and `target ∈ finalSt.computed`), preserving exact `traceCounts`! -/
private theorem split_first_compute (spec : FusionDAGSpec)
    (hvspec : validFusionSpec spec = true)
    (target : Nat)
    {st0 finalSt : FusionState} {instrs : List FusionInstr}
    (htrace : ValidFusionTrace spec st0 instrs finalSt) :
    ∀ l0 s0 c0 r0,
      TraceAcct spec st0 l0 s0 c0 r0 →
      target ∉ st0.computed →
      target ∈ finalSt.computed →
      ∃ (st1 st2 : FusionState) (node : FusionNodeSpec)
        (l1 s1 c1 r1 l2 s2 c2 r2 : Nat → Nat) (restInstrs : List FusionInstr),
        ValidFusionTrace spec st2 restInstrs finalSt ∧
        spec.nodes[target]? = some node ∧
        node.id = target ∧
        node.isInput = false ∧
        target ∉ st1.computed ∧
        TraceAcct spec st1 l1 s1 c1 r1 ∧
        TraceAcct spec st2 l2 s2 c2 r2 ∧
        (∀ v, l1 v = l2 v) ∧
        (∀ v, c1 v ≤ c2 v) ∧
        (∀ u, u ≠ target → u ∈ st2.computed → u ∈ st1.computed) ∧
        (target ∈ st2.resident ∧ ∀ d ∈ node.deps, d ∈ st2.resident) ∧
        traceCounts st0.computed l0 s0 c0 r0 instrs = traceCounts st2.computed l2 s2 c2 r2 restInstrs := by
  induction htrace with
  | nil _ _ =>
    intro _ _ _ _ _ hnot hin
    exact absurd hin hnot
  | @cons stCur _ _ instr _ _ _ hstep rest ih =>
    intro l0 s0 c0 r0 hinv hnot hin
    have hst := stepCounts_sound spec hvspec hinv hstep
    cases hstep with
    | @compute id node hnode hnid hnotIn hnotRes hcap hdeps hremat =>
      by_cases heq : id = target
      · subst heq
        let cnt2 := stepCounts stCur.computed (.compute id) l0 s0 c0 r0
        refine ⟨stCur, _, node, l0, s0, c0, r0, cnt2.1, cnt2.2.1, cnt2.2.2.1, cnt2.2.2.2,
                _, rest, hnode, hnid, hnotIn, hnot, hinv, hst.2.1,
                fun _ => rfl, hst.2.2.2.2.1, ?_, ?_, rfl⟩
        · intro u hne hum
          rcases mem_addUnique.mp hum with rfl | hr
          · exact absurd rfl hne
          · exact hr
        · exact ⟨List.mem_cons_self _ _, fun d hd => List.mem_cons_of_mem _ (hdeps d hd)⟩
      · have hnot' : target ∉ addUnique stCur.computed id := by
          intro hm; rcases mem_addUnique.mp hm with rfl | hr
          · exact heq rfl
          · exact hnot hr
        obtain ⟨st1, st2, nd, l1, s1, c1, r1, l2, s2, c2, r2, ri, hr,
                h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ih _ _ _ _ hst.2.1 hnot' hin
        exact ⟨st1, st2, nd, l1, s1, c1, r1, l2, s2, c2, r2, ri, hr,
               h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    | load _ _ _ _ _ =>
      exact ih _ _ _ _ hst.2.1 hnot hin
    | store _ _ _ =>
      exact ih _ _ _ _ hst.2.1 hnot hin
    | evict _ _ =>
      exact ih _ _ _ _ hst.2.1 hnot hin

/-- Witness for one conflict node `id` inside a `CapacityCut` around `target`:
    - `toTarget`: strict non-input chain `id → ... → target` (proving `id` was already
      loaded/computed before the first `.compute target`),
    - `consumer`: mandatory non-input consumer with `id ∈ consumer.deps`,
    - `targetToConsumer`: strict non-input chain `target → ... → consumer` (proving
      `consumer` cannot be computed before the first `.compute target`),
    - `consumerToOut`: chain `consumer → ... → output` (proving `TransReq spec consumer`). -/
structure ConflictNodeWit where
  id : Nat
  toTarget : List Nat
  consumer : Nat
  targetToConsumer : List Nat
  consumerToOut : List Nat
  deriving Repr, BEq, DecidableEq

/-- One capacity-bottleneck cut centered at a mandatory non-input node `target`. -/
structure CapacityCut where
  target : Nat
  targetToOut : List Nat
  conflictWits : List ConflictNodeWit
  deriving Repr, BEq, DecidableEq

/-- Node IDs in the conflict set of a `CapacityCut`. -/
def cutConflictIds (cut : CapacityCut) : List Nat :=
  cut.conflictWits.map (fun w => w.id)

/-- Mandatory resident set immediately after `.compute cut.target`: `dedupNat (target :: target.deps)`. -/
def targetResidentSet (spec : FusionDAGSpec) (target : Nat) : List Nat :=
  match spec.nodes[target]? with
  | some n => dedupNat (target :: n.deps)
  | none => []

/-- Verify a single `CapacityCut` and return its exact certified 0/1 knapsack extra-cost
    lower bound `some k` (`none` if invalid or non-overflowing). -/
def checkCapacityCut (spec : FusionDAGSpec) (cut : CapacityCut) : Option Nat :=
  match spec.nodes[cut.target]? with
  | none => none
  | some tnode =>
    let rSet := targetResidentSet spec cut.target
    let cIds := cutConflictIds cut
    let okMeta :=
      (tnode.id == cut.target) &&
      !tnode.isInput &&
      isDepChainToOutput spec cut.target cut.targetToOut &&
      nodupBool cIds &&
      cIds.all (fun v => !(rSet.contains v) && decide (v < spec.numNodes)) &&
      cut.conflictWits.all (fun w =>
        isStrictDepChain spec w.id cut.target w.toTarget &&
        isStrictDepChain spec cut.target w.consumer w.targetToConsumer &&
        isDepChainToOutput spec w.consumer w.consumerToOut &&
        match spec.nodes[w.consumer]? with
        | some cnode => (cnode.id == w.consumer) && !cnode.isInput && cnode.deps.contains w.id
        | none => false)
    if !okMeta then none
    else
      let totalBytes := sumSizes spec rSet + sumSizes spec cIds
      if totalBytes ≤ spec.capacity then none
      else
        let excess := totalBytes - spec.capacity
        knapMinPenalty spec cIds excess

/-- Sum certified knapsack lower bounds over a list of `CapacityCut`s (`none` if any cut fails). -/
def sumCapacityCuts (spec : FusionDAGSpec) : List CapacityCut → Option Nat
  | [] => some 0
  | cut :: rest =>
    match checkCapacityCut spec cut, sumCapacityCuts spec rest with
    | some k1, some k2 => some (k1 + k2)
    | _, _ => none

/-- Flatten all conflict node IDs across a list of cuts (used to check pairwise disjointness). -/
def allCutsConflictIds : List CapacityCut → List Nat
  | [] => []
  | cut :: rest => cutConflictIds cut ++ allCutsConflictIds rest

/-- **Decidable Multi-Cut Capacity-Spill Certificate Checker (`checkFusionMultiCutCert`)**:
    Verifies:
    1. `inputWitnesses` & `reqOutputs` (for `mandatoryIOCost`),
    2. every `cut ∈ cuts` passes `checkCapacityCut spec cut = some k_i`,
    3. all conflict sets `cutConflictIds cut` across `cuts` are **pairwise disjoint**
       (`nodupBool (allCutsConflictIds cuts) = true`), and
    4. `expectedLB ≤ mandatoryIOCost spec reqInputs reqOutputs + ∑_i k_i`. -/
def checkFusionMultiCutCert
    (spec : FusionDAGSpec)
    (inputWitnesses : List (Nat × List Nat))
    (reqOutputs : List Nat)
    (cuts : List CapacityCut)
    (expectedLB : Nat) : Bool :=
  let reqInputs := inputWitnesses.map Prod.fst
  nodupBool reqInputs &&
  nodupBool reqOutputs &&
  inputWitnesses.all (fun w => isInputNode spec w.1 && isDepChainToOutput spec w.1 w.2) &&
  reqOutputs.all (fun o =>
    match spec.nodes[o]? with
    | some n => (n.id == o) && n.isOutput
    | none => false) &&
  nodupBool (allCutsConflictIds cuts) &&
  match sumCapacityCuts spec cuts with
  | none => false
  | some extraLB => decide (expectedLB ≤ mandatoryIOCost spec reqInputs reqOutputs + extraLB)

/-- **Decidable Single-Cut Capacity-Spill Certificate Checker (`checkFusionCapacitySpillCert`)**:
    Specializes `checkFusionMultiCutCert` to a single `CapacityCut` (for cleaner one-cut certificates). -/
def checkFusionCapacitySpillCert
    (spec : FusionDAGSpec)
    (inputWitnesses : List (Nat × List Nat))
    (reqOutputs : List Nat)
    (cut : CapacityCut)
    (expectedLB : Nat) : Bool :=
  checkFusionMultiCutCert spec inputWitnesses reqOutputs [cut] expectedLB

/-- Per-node extra cost over and above mandatory IO (`reqInputs`, `reqOutputs`). -/
private def nodeExtraCost (spec : FusionDAGSpec) (reqInputs reqOutputs : List Nat)
    (l s r : Nat → Nat) (v : Nat) : Nat :=
  let exL := l v - (if reqInputs.contains v then 1 else 0)
  let exS := s v - (if reqOutputs.contains v then 1 else 0)
  spec.loadUnitCost * (exL * nodeSize spec v) +
  spec.storeUnitCost * (exS * nodeSize spec v) +
  r v * nodeRecomputeCost spec v

private theorem transReq_comp_or_load (spec : FusionDAGSpec)
    {finalSt : FusionState} {l s c r : Nat → Nat}
    (hinv : TraceAcct spec finalSt l s c r)
    (houts : ∀ node ∈ spec.nodes, node.isOutput = true → node.id ∈ finalSt.storedOutputs)
    {u : Nat} (hreq : TransReq spec u) :
    (isInputNode spec u = true ∧ 1 ≤ l u) ∨ (isInputNode spec u = false ∧ 1 ≤ c u) := by
  induction hreq with
  | @out o node hnode hnid hisOut =>
    have hmem : node ∈ spec.nodes := by
      have : ∀ (xs : List FusionNodeSpec) (i : Nat) (a : FusionNodeSpec), xs[i]? = some a → a ∈ xs := by
        intro xs; induction xs with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      exact this spec.nodes o node hnode
    have hstOut : o ∈ finalSt.storedOutputs := by simpa [hnid] using houts node hmem hisOut
    have hs1 : 1 ≤ s o := hinv.outImpl o hstOut
    cases hin : isInputNode spec o with
    | false => right; exact ⟨rfl, hinv.storeNeedsComp o hin hs1⟩
    | true => left; exact ⟨rfl, hinv.inputStoreNeedsLoad o hin hs1⟩
  | @dep u d node _ hnode hnid hnotIn hd ih =>
    have hu_ni : isInputNode spec u = false := by simp [isInputNode, hnode, hnotIn]
    rcases ih with ⟨h1, _⟩ | ⟨_, hcu⟩
    · rw [hu_ni] at h1; cases h1
    · exact hinv.ancRule u hcu d (AncOf.edge hnode hnid hnotIn hd)

private theorem sumSizes_filter_split (spec : FusionDAGSpec) (xs : List Nat) (P : Nat → Bool) :
    sumSizes spec (xs.filter P) + sumSizes spec (xs.filter (fun x => !(P x))) = sumSizes spec xs := by
  induction xs with
  | nil => simp [sumSizes]
  | cons x rest ih =>
    cases h : P x <;> simp only [List.filter, h, Bool.not_true, Bool.not_false, sumSizes] <;> omega

private theorem filter_nodup {xs : List Nat} {P : Nat → Bool} (hnd : xs.Nodup) :
    (xs.filter P).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter]
    cases P x with
    | false => exact ih hnd.2
    | true =>
      exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩

private theorem sumSizes_eq_residentBytes (spec : FusionDAGSpec) (xs : List Nat) :
    sumSizes spec xs = residentBytes spec xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sumSizes, residentBytes, ih]

private theorem sumSizes_append (spec : FusionDAGSpec) (a b : List Nat) :
    sumSizes spec (a ++ b) = sumSizes spec a + sumSizes spec b := by
  induction a with
  | nil => simp [sumSizes]
  | cons x xs ih => simp [sumSizes, ih]; omega

private theorem nodup_append_of_disjoint {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup) (hdisj : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    rw [List.nodup_cons] at ha
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ih ha.2 (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ha.1 h1
    · exact hdisj x (List.mem_cons_self _ _) h2

private theorem sumPenalties_le_listSum (spec : FusionDAGSpec) (xs : List Nat) (f : Nat → Nat)
    (hle : ∀ v ∈ xs, evictPenalty spec v ≤ f v) :
    sumPenalties spec xs ≤ (xs.map f).foldl (· + ·) 0 := by
  have hfold_cons : ∀ (l : List Nat) (a : Nat),
      (a :: l).foldl (· + ·) 0 = a + l.foldl (· + ·) 0 := by
    intro l a
    have h3 : ∀ (l' : List Nat) (x y : Nat), l'.foldl (· + ·) (x + y) = x + l'.foldl (· + ·) y := by
      intro l'
      induction l' with
      | nil => intro x y; simp
      | cons c cs ihc =>
        intro x y; simp only [List.foldl_cons]
        have : x + y + c = x + (y + c) := by omega
        rw [this, ihc x (y + c)]
    simp only [List.foldl_cons, Nat.zero_add]
    simpa using h3 l a 0
  induction xs with
  | nil => simp [sumPenalties]
  | cons x rest ih =>
    simp only [sumPenalties, List.map_cons]
    rw [hfold_cons (rest.map f) (f x)]
    have hx := hle x (List.mem_cons_self _ _)
    have hrest := ih (fun v hv => hle v (List.mem_cons_of_mem _ hv))
    omega

private theorem listSum_filter_le (xs : List Nat) (P : Nat → Bool) (f : Nat → Nat) :
    ((xs.filter P).map f).foldl (· + ·) 0 ≤ (xs.map f).foldl (· + ·) 0 := by
  have hfold_cons : ∀ (l : List Nat) (a : Nat),
      (a :: l).foldl (· + ·) 0 = a + l.foldl (· + ·) 0 := by
    intro l a
    have h3 : ∀ (l' : List Nat) (x y : Nat), l'.foldl (· + ·) (x + y) = x + l'.foldl (· + ·) y := by
      intro l'
      induction l' with
      | nil => intro x y; simp
      | cons c cs ihc =>
        intro x y; simp only [List.foldl_cons]
        have : x + y + c = x + (y + c) := by omega
        rw [this, ihc x (y + c)]
    simp only [List.foldl_cons, Nat.zero_add]
    simpa using h3 l a 0
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter, List.map_cons]
    rw [hfold_cons (rest.map f) (f x)]
    cases hPx : P x with
    | false => simp only [hPx]; omega
    | true =>
      simp only [hPx, List.map_cons]
      rw [hfold_cons ((rest.filter P).map f) (f x)]
      omega

private theorem listSum_append (a b : List Nat) (f : Nat → Nat) :
    ((a ++ b).map f).foldl (· + ·) 0 =
    (a.map f).foldl (· + ·) 0 + (b.map f).foldl (· + ·) 0 := by
  have h3 : ∀ (l' : List Nat) (x y : Nat), l'.foldl (· + ·) (x + y) = x + l'.foldl (· + ·) y := by
    intro l'
    induction l' with
    | nil => intro x y; simp
    | cons c cs ihc =>
      intro x y; simp only [List.foldl_cons]
      have : x + y + c = x + (y + c) := by omega
      rw [this, ihc x (y + c)]
  rw [List.map_append, List.foldl_append]
  have := h3 (b.map f) ((a.map f).foldl (· + ·) 0) 0
  simpa using this

/-- **Single-Cut Lower Bound on `nodeExtraCost` (`checkCapacityCut_sound`)**:
    For any verified `CapacityCut` with `checkCapacityCut spec cut = some k`,
    the sum of `nodeExtraCost` over `cutConflictIds cut` in ANY valid trace is `≥ k`! -/
private theorem checkCapacityCut_sound
    (spec : FusionDAGSpec)
    (hvspec : validFusionSpec spec = true)
    (reqInputs reqOutputs : List Nat)
    (hInAll : ∀ d ∈ reqInputs, isInputNode spec d = true)
    (hOutAll : ∀ o ∈ reqOutputs, isOutputNode spec o = true)
    {instrs : List FusionInstr} {finalSt : FusionState}
    (htrace : ValidFusionTrace spec (initFusionState spec) instrs finalSt)
    (houts : ∀ node ∈ spec.nodes, node.isOutput = true → node.id ∈ finalSt.storedOutputs)
    (cut : CapacityCut) (k : Nat)
    (hcut : checkCapacityCut spec cut = some k) :
    let res := traceCounts (initFusionState spec).computed (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) instrs
    k ≤ ((cutConflictIds cut).map (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2)).foldl (· + ·) 0 ∧
    (∀ v ∈ cutConflictIds cut, v < spec.numNodes) := by
  have hinv0 := init_TraceAcct spec hvspec
  have htot := traceCounts_sound spec hvspec htrace _ _ _ _ hinv0
  let res := traceCounts (initFusionState spec).computed (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) instrs
  unfold checkCapacityCut at hcut
  cases htn : spec.nodes[cut.target]? with
  | none => rw [htn] at hcut; cases hcut
  | some tnode =>
    rw [htn] at hcut
    dsimp only at hcut
    split at hcut
    · cases hcut
    · rename_i hok_not_false
      have hok : ((tnode.id == cut.target) && !tnode.isInput &&
          isDepChainToOutput spec cut.target cut.targetToOut &&
          nodupBool (cutConflictIds cut) &&
          (cutConflictIds cut).all (fun v => !(targetResidentSet spec cut.target).contains v && decide (v < spec.numNodes)) &&
          cut.conflictWits.all (fun w =>
            isStrictDepChain spec w.id cut.target w.toTarget &&
            isStrictDepChain spec cut.target w.consumer w.targetToConsumer &&
            isDepChainToOutput spec w.consumer w.consumerToOut &&
            match spec.nodes[w.consumer]? with
            | some cnode => (cnode.id == w.consumer) && !cnode.isInput && cnode.deps.contains w.id
            | none => false)) = true := by
        cases h : ((tnode.id == cut.target) && !tnode.isInput &&
          isDepChainToOutput spec cut.target cut.targetToOut &&
          nodupBool (cutConflictIds cut) &&
          (cutConflictIds cut).all (fun v => !(targetResidentSet spec cut.target).contains v && decide (v < spec.numNodes)) &&
          cut.conflictWits.all (fun w =>
            isStrictDepChain spec w.id cut.target w.toTarget &&
            isStrictDepChain spec cut.target w.consumer w.targetToConsumer &&
            isDepChainToOutput spec w.consumer w.consumerToOut &&
            match spec.nodes[w.consumer]? with
            | some cnode => (cnode.id == w.consumer) && !cnode.isInput && cnode.deps.contains w.id
            | none => false)) with
        | true => rfl
        | false => rw [h] at hok_not_false; simp at hok_not_false
      split at hcut
      · cases hcut
      · rename_i hcapGt
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
          decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨⟨⟨htid, htnotIn⟩, htChain⟩, hndC_b⟩, hCmeta⟩, hWits⟩
        have hndC : (cutConflictIds cut).Nodup := nodupBool_sound hndC_b
        have hCLt : ∀ v ∈ cutConflictIds cut, v < spec.numNodes := fun v hv => (hCmeta v hv).2
        refine ⟨?_, hCLt⟩
        -- `cut.target` is mandatory and non-input -> computed in `finalSt`!
        have htReq : TransReq spec cut.target := isDepChainToOutput_sound spec cut.target cut.targetToOut htChain
        have htInF : cut.target ∈ finalSt.computed := by
          have ht_ni : isInputNode spec cut.target = false := by simp [isInputNode, htn, htnotIn]
          rcases transReq_comp_or_load spec htot.1 houts htReq with ⟨h1, _⟩ | ⟨_, hct⟩
          · rw [ht_ni] at h1; cases h1
          · exact (htot.1.compIff cut.target).mpr hct
        have htNot0 : cut.target ∉ (initFusionState spec).computed := by simp [initFusionState]
        obtain ⟨st1, st2, nd, l1, s1, c1, r1, l2, s2, c2, r2, restInstrs, hrest,
                hnd_eq, hnd_id, hnd_ni, htNot1, hinv1, hinv2, hl12, hc12, hcomp12, hres2, hcntEq⟩ :=
          split_first_compute spec hvspec cut.target htrace _ _ _ _ hinv0 htNot0 htInF
        rw [htn] at hnd_eq; cases hnd_eq
        have hrestCnt := traceCounts_sound spec hvspec hrest l2 s2 c2 r2 hinv2
        have hres_eq : res = traceCounts st2.computed l2 s2 c2 r2 restInstrs := hcntEq
        -- Partition `cIds := cutConflictIds cut` into resident `C_res` and evicted `S` at `st2`:
        let cIds := cutConflictIds cut
        let rSet := targetResidentSet spec cut.target
        let P_res : Nat → Bool := fun v => st2.resident.contains v
        let C_res := cIds.filter P_res
        let S := cIds.filter (fun v => !(P_res v))
        -- Show `rSet ++ C_res` is Nodup and a subset of `st2.resident` -> `sumSizes(rSet) + sumSizes(C_res) ≤ cap`!
        have hrSet_nd : rSet.Nodup := by simp only [rSet, targetResidentSet, htn]; exact dedupNat_nodup _
        have hrSet_sub : ∀ x ∈ rSet, x ∈ st2.resident := by
          intro x hx
          simp only [rSet, targetResidentSet, htn, mem_dedupNat, List.mem_cons] at hx
          rcases hx with rfl | hdep
          · exact hres2.1
          · exact hres2.2 x hdep
        have hCres_nd : C_res.Nodup := filter_nodup hndC
        have hdisj : ∀ x ∈ rSet, x ∉ C_res := by
          intro x hx hmem
          have hxC : x ∈ cIds := (List.mem_filter.mp hmem).1
          have hnotR := (hCmeta x hxC).1
          have hc := (contains_iff_mem rSet x).mpr hx
          rw [hc] at hnotR; cases hnotR
        have hRC_nd : (rSet ++ C_res).Nodup := nodup_append_of_disjoint hrSet_nd hCres_nd hdisj
        have hRC_sub : ∀ x ∈ rSet ++ C_res, x ∈ st2.resident := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hrSet_sub x h1
          · exact (contains_iff_mem _ _).mp (List.mem_filter.mp h2).2
        have hcap_le : sumSizes spec rSet + sumSizes spec C_res ≤ spec.capacity := by
          rw [← sumSizes_append]
          have h1 := sumSizes_subset_le spec (rSet ++ C_res) st2.resident hRC_nd hRC_sub
          rw [sumSizes_eq_residentBytes spec st2.resident] at h1
          exact Nat.le_trans h1 hinv2.resCap
        have hsplitC : sumSizes spec C_res + sumSizes spec S = sumSizes spec cIds :=
          sumSizes_filter_split spec cIds P_res
        have hS_ge_excess : sumSizes spec rSet + sumSizes spec cIds - spec.capacity ≤ sumSizes spec S := by omega
        -- Apply `knapRun_sound` to `S`:
        have hknap := knapRun_sound spec (sumSizes spec rSet + sumSizes spec cIds - spec.capacity) cIds S
          (sumSizes spec rSet + sumSizes spec cIds - spec.capacity) (Nat.le_refl _)
          (filter_nodup hndC) (fun v hv => (List.mem_filter.mp hv).1) hS_ge_excess
        unfold knapMinPenalty at hcut
        rw [hcut] at hknap
        simp only [optLe] at hknap
        -- Now prove: for EVERY `v ∈ S`, `evictPenalty spec v ≤ nodeExtraCost ... v`!
        have hpen_le : ∀ v ∈ S,
            evictPenalty spec v ≤ nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2 v := by
          intro v hvS
          have hvC : v ∈ cIds := (List.mem_filter.mp hvS).1
          have hvNotRes2 : v ∉ st2.resident := by
            have hf := (List.mem_filter.mp hvS).2
            simp only [P_res, Bool.not_eq_true'] at hf
            intro hm; have := (contains_iff_mem _ _).mpr hm; rw [this] at hf; cases hf
          -- Recover witness `w ∈ cut.conflictWits` with `w.id = v`:
          have hmap : ∃ w ∈ cut.conflictWits, w.id = v := by
            simpa [cIds, cutConflictIds, List.mem_map] using hvC
          obtain ⟨w, hwMem, hwId⟩ := hmap
          subst hwId
          have hwOk := hWits w hwMem
          simp only [Bool.and_eq_true] at hwOk
          rcases hwOk with ⟨⟨⟨hToT, hTtoU⟩, hUtoOut⟩, hUmeta⟩
          cases hun : spec.nodes[w.consumer]? with
          | none => rw [hun] at hUmeta; cases hUmeta
          | some unode =>
            rw [hun] at hUmeta
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hUmeta
            rcases hUmeta with ⟨⟨huid, huni⟩, hvdep_b⟩
            have hvdep : w.id ∈ unode.deps := (contains_iff_mem _ _).mp hvdep_b
            have hAncToT : AncOf spec w.id cut.target := isStrictDepChain_sound spec w.id cut.target w.toTarget hToT
            have hAncTtoU : AncOf spec cut.target w.consumer := isStrictDepChain_sound spec cut.target w.consumer w.targetToConsumer hTtoU
            have hUReq : TransReq spec w.consumer := isDepChainToOutput_sound spec w.consumer w.consumerToOut hUtoOut
            -- (1) `w.id` was already loaded/computed by `st2` (since `cut.target` is computed in `st2` and `w.id ->* cut.target`):
            have htComp2 : 1 ≤ c2 cut.target := (hinv2.compIff cut.target).mp (by
              -- `cut.target ∈ st2.computed` since `cut.target ∈ st2.resident` and `cut.target` is non-input!
              have hni : isInputNode spec cut.target = false := by simp [isInputNode, htn, htnotIn]
              rcases hinv2.resRule cut.target hres2.1 with ⟨h1, _⟩ | ⟨_, hc⟩
              · rw [hni] at h1; cases h1
              · exact (hinv2.compIff cut.target).mpr hc)
            have hwPrev := hinv2.ancRule cut.target htComp2 w.id hAncToT
            -- (2) `w.consumer` is NOT in `st2.computed` (since `cut.target < w.consumer` and `cut.target ∉ st1.computed`):
            have hUnot2 : w.consumer ∉ st2.computed := by
              intro hUm
              have ht_lt_u : cut.target < w.consumer := ancOf_lt spec hvspec hAncTtoU
              have hUm1 : w.consumer ∈ st1.computed := hcomp12 w.consumer (by omega) hUm
              have hU_c1 : 1 ≤ c1 w.consumer := (hinv1.compIff w.consumer).mp hUm1
              have ht_ni : isInputNode spec cut.target = false := by simp [isInputNode, htn, htnotIn]
              rcases hinv1.ancRule w.consumer hU_c1 cut.target hAncTtoU with ⟨h1, _⟩ | ⟨_, hct1⟩
              · rw [ht_ni] at h1; cases h1
              · exact htNot1 ((hinv1.compIff cut.target).mpr hct1)
            -- (3) `w.consumer ∈ finalSt.computed`:
            have hUinF : w.consumer ∈ finalSt.computed := by
              have hu_ni : isInputNode spec w.consumer = false := by simp [isInputNode, hun, huni]
              rcases transReq_comp_or_load spec htot.1 houts hUReq with ⟨h1, _⟩ | ⟨_, hcu⟩
              · rw [hu_ni] at h1; cases h1
              · exact (htot.1.compIff w.consumer).mpr hcu
            -- (4) Apply `suffix_must_reenter` on `hrest`:
            have hre := suffix_must_reenter spec hvspec w.id w.consumer unode hun huid huni hvdep
              hrest l2 s2 c2 r2 hinv2 hvNotRes2 hUnot2 hUinF
            rw [← hres_eq] at hre
            -- Case on `spec.nodes[w.id]?`:
            unfold evictPenalty nodeExtraCost
            cases hvn : spec.nodes[w.id]? with
            | none => simp
            | some vnode =>
              have hvSz : nodeSize spec w.id = vnode.size := by simp [nodeSize, hvn]
              have hvRc : nodeRecomputeCost spec w.id = vnode.recomputeCost := by simp [nodeRecomputeCost, hvn]
              have hvIn_eq : isInputNode spec w.id = vnode.isInput := by simp [isInputNode, hvn]
              have hvOut_eq : isOutputNode spec w.id = vnode.isOutput := by simp [isOutputNode, hvn]
              dsimp only
              cases hvin : vnode.isInput with
              | true =>
                simp only [↓reduceIte]
                have hlv2 : 1 ≤ l2 w.id := by
                  rcases hwPrev with ⟨_, hl⟩ | ⟨hni, _⟩
                  · exact hl
                  · rw [hvIn_eq, hvin] at hni; cases hni
                rcases hre with hload | ⟨hni, _⟩
                · have hexL : 1 ≤ res.1 w.id - (if reqInputs.contains w.id then 1 else 0) := by split <;> omega
                  rw [hvSz]
                  have hm := Nat.mul_le_mul_left spec.loadUnitCost (Nat.mul_le_mul_right vnode.size hexL)
                  simp only [Nat.one_mul] at hm
                  omega
                · rw [hvIn_eq, hvin] at hni; cases hni
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hcv2 : 1 ≤ c2 w.id := by
                  rcases hwPrev with ⟨hin, _⟩ | ⟨_, hc⟩
                  · rw [hvIn_eq, hvin] at hin; cases hin
                  · exact hc
                have hnotReqIn : reqInputs.contains w.id = false := by
                  cases hc : reqInputs.contains w.id with
                  | false => rfl
                  | true =>
                    have hin := hInAll w.id ((contains_iff_mem _ _).mp hc)
                    rw [hvIn_eq, hvin] at hin; cases hin
                rcases hre with hload | ⟨_, hrm⟩
                · -- Loaded in suffix -> `res.1 w.id ≥ 1` and `res.2.1 w.id ≥ 1`!
                  have hlF : 1 ≤ res.1 w.id := by omega
                  have hsF : 1 ≤ res.2.1 w.id := by
                    have hinvF := htot.1
                    exact hinvF.nonInputLoadNeedsStore w.id (by rw [hvIn_eq, hvin]) hlF
                  rw [hnotReqIn, hvSz]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
                  cases hvout : vnode.isOutput with
                  | true =>
                    simp only [↓reduceIte]
                    have hm1 := Nat.mul_le_mul_left spec.loadUnitCost (Nat.mul_le_mul_right vnode.size hlF)
                    simp only [Nat.one_mul] at hm1
                    cases spec.allowRecompute <;> simp only [↓reduceIte, Bool.false_eq_true]
                    · omega
                    · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hnotReqOut : reqOutputs.contains w.id = false := by
                      cases hc : reqOutputs.contains w.id with
                      | false => rfl
                      | true =>
                        have hout := hOutAll w.id ((contains_iff_mem _ _).mp hc)
                        rw [hvOut_eq, hvout] at hout; cases hout
                    rw [hnotReqOut]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
                    have hm1 := Nat.mul_le_mul_left spec.loadUnitCost (Nat.mul_le_mul_right vnode.size hlF)
                    have hm2 := Nat.mul_le_mul_left spec.storeUnitCost (Nat.mul_le_mul_right vnode.size hsF)
                    simp only [Nat.one_mul] at hm1 hm2
                    have hsum : (spec.loadUnitCost + spec.storeUnitCost) * vnode.size ≤
                        spec.loadUnitCost * (res.1 w.id * vnode.size) +
                        spec.storeUnitCost * (res.2.1 w.id * vnode.size) := by
                      rw [Nat.add_mul]; omega
                    cases spec.allowRecompute <;> simp only [↓reduceIte, Bool.false_eq_true]
                    · omega
                    · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
                · -- Recomputed in suffix -> `allowRecompute = true` and `res.2.2.2 w.id ≥ 1`!
                  obtain ⟨har, hrF⟩ := hrm hcv2
                  rw [har, hvRc]
                  simp only [↓reduceIte]
                  have hm := Nat.mul_le_mul_right vnode.recomputeCost (show 1 ≤ res.2.2.2 w.id by omega)
                  simp only [Nat.one_mul] at hm
                  exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
        have h1 := sumPenalties_le_listSum spec S (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2) hpen_le
        have h2 := listSum_filter_le cIds (fun v => !(P_res v)) (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2)
        exact Nat.le_trans hknap (Nat.le_trans h1 h2)

/-- **Master Soundness Theorem (`checkFusionMultiCutCert_sound`)**:
    Any valid multi-cut certificate proves `expectedLB ≤ expectedCost` across ALL
    valid `FusionRematDAG` schedules accepted by `checkFusionRematDAG`, including
    arbitrary rematerialization schedules when `allowRecompute = true`. -/
theorem checkFusionMultiCutCert_sound
    (spec : FusionDAGSpec)
    (inputWitnesses : List (Nat × List Nat))
    (reqOutputs : List Nat)
    (cuts : List CapacityCut)
    (expectedLB : Nat)
    (hcert : checkFusionMultiCutCert spec inputWitnesses reqOutputs cuts expectedLB = true) :
    ∀ (instrs : List FusionInstr) (expectedCost : Nat),
      checkFusionRematDAG spec instrs expectedCost = true →
      expectedLB ≤ expectedCost := by
  unfold checkFusionMultiCutCert at hcert
  cases hsum : sumCapacityCuts spec cuts with
  | none => rw [hsum] at hcert; simp at hcert
  | some extraLB =>
    rw [hsum] at hcert
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨hndIn_b, hndOut_b⟩, hwits⟩, houts_b⟩, hndAllC_b⟩, hlb⟩
    let reqInputs := inputWitnesses.map Prod.fst
    have hndIn : reqInputs.Nodup := nodupBool_sound hndIn_b
    have hndOut : reqOutputs.Nodup := nodupBool_sound hndOut_b
    have hndAllC : (allCutsConflictIds cuts).Nodup := nodupBool_sound hndAllC_b
    have hInAll : ∀ d ∈ reqInputs, isInputNode spec d = true := by
      intro d hd
      rw [List.mem_map] at hd
      rcases hd with ⟨w, hw, rfl⟩
      exact (hwits w hw).1
    have hOutAll : ∀ o ∈ reqOutputs, isOutputNode spec o = true := by
      intro o ho
      have hc := houts_b o ho
      unfold isOutputNode
      cases hn : spec.nodes[o]? with
      | none => rw [hn] at hc; cases hc
      | some nd => simp only [hn, Bool.and_eq_true] at hc; exact hc.2
    intro instrs expectedCost hrun
    obtain ⟨hvspec, _, _, finalSt, htrace, _, houts, hcost⟩ :=
      checkFusionRematDAG_sound spec instrs expectedCost hrun
    have hinv0 := init_TraceAcct spec hvspec
    have htot := traceCounts_sound spec hvspec htrace _ _ _ _ hinv0
    let res := traceCounts (initFusionState spec).computed (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) instrs
    -- 1. Show `fusionTotalCost spec finalSt = mandatoryIOCost + ∑_{v < numNodes} nodeExtraCost v`!
    have hInLoad1 : ∀ d ∈ reqInputs, 1 ≤ res.1 d ∧ d < spec.numNodes := by
      intro d hd
      rw [List.mem_map] at hd
      rcases hd with ⟨w, hw, rfl⟩
      have htreq := isDepChainToOutput_sound spec w.1 w.2 (hwits w hw).2
      have hlen : spec.nodes.length = spec.numNodes := by
        simp only [validFusionSpec, Bool.and_eq_true, beq_iff_eq] at hvspec; exact hvspec.1.2
      have hwLt : w.1 < spec.numNodes := by
        have hin := (hwits w hw).1
        unfold isInputNode at hin
        cases hn : spec.nodes[w.1]? with
        | none => rw [hn] at hin; cases hin
        | some nd => rw [← hlen]; exact idx_lt_of_get?_some hn
      rcases transReq_comp_or_load spec htot.1 houts htreq with ⟨_, hl⟩ | ⟨hni, _⟩
      · exact ⟨hl, hwLt⟩
      · have hin := (hwits w hw).1; rw [hin] at hni; cases hni
    have hOutStore1 : ∀ o ∈ reqOutputs, 1 ≤ res.2.1 o ∧ o < spec.numNodes := by
      intro o ho
      have hc := houts_b o ho
      cases hn : spec.nodes[o]? with
      | none => rw [hn] at hc; cases hc
      | some nd =>
        simp only [hn, Bool.and_eq_true, beq_iff_eq] at hc
        have hlen : spec.nodes.length = spec.numNodes := by
          simp only [validFusionSpec, Bool.and_eq_true, beq_iff_eq] at hvspec; exact hvspec.1.2
        have hoLt : o < spec.numNodes := by rw [← hlen]; exact idx_lt_of_get?_some hn
        have hmem : nd ∈ spec.nodes := by
          have : ∀ (xs : List FusionNodeSpec) (i : Nat) (a : FusionNodeSpec), xs[i]? = some a → a ∈ xs := by
            intro xs; induction xs with
            | nil => intro _ _ h; simp at h
            | cons hd tl ih =>
              intro i a h; cases i with
              | zero => simp at h; subst h; exact List.mem_cons_self _ _
              | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
          exact this spec.nodes o nd hn
        have hstOut : o ∈ finalSt.storedOutputs := by simpa [hc.1] using houts nd hmem hc.2
        exact ⟨htot.1.outImpl o hstOut, hoLt⟩
    -- Exact indicator sum identity: `sumSizes spec xs = natFinSum numNodes (fun v => (if xs.contains v then 1 else 0) * nodeSize spec v)`
    have hIndSum : ∀ (xs : List Nat), xs.Nodup → (∀ v ∈ xs, v < spec.numNodes) →
        sumSizes spec xs = natFinSum spec.numNodes (fun v => (if xs.contains v then 1 else 0) * nodeSize spec v) := by
      intro xs hnd hlt
      induction xs with
      | nil => simp [sumSizes, List.contains, natFinSum_zero]
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        have hxLt : x < spec.numNodes := hlt x (List.mem_cons_self _ _)
        have hih := ih hnd.2 (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
        simp only [sumSizes]
        rw [hih]
        have hinc := natFinSum_inc spec.numNodes x (nodeSize spec x) hxLt
          (fun v => (if rest.contains v then 1 else 0) * nodeSize spec v)
        rw [Nat.add_comm, ← hinc]
        apply natFinSum_congr; intro v _
        by_cases hvx : v = x
        · subst hvx
          have hnotR : rest.contains v = false := by
            cases hc : rest.contains v with
            | false => rfl
            | true => exact absurd ((contains_iff_mem _ _).mp hc) hnd.1
          have hcont : (v :: rest).contains v = true := (contains_iff_mem _ _).mpr (List.mem_cons_self _ _)
          simp only [hnotR, hcont, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
        · have hceq : (x :: rest).contains v = rest.contains v := by
            cases h1 : (x :: rest).contains v <;> cases h2 : rest.contains v
            · rfl
            · exfalso
              have hm := (contains_iff_mem _ _).mp h2
              have := (contains_iff_mem (x :: rest) v).mpr (List.mem_cons_of_mem _ hm)
              rw [this] at h1; cases h1
            · exfalso
              have hm := (contains_iff_mem _ _).mp h1
              simp only [List.mem_cons] at hm
              rcases hm with rfl | hr
              · exact hvx rfl
              · have := (contains_iff_mem rest v).mpr hr; rw [this] at h2; cases h2
            · rfl
          simp [hvx, hceq]
    have hLoadDecomp :
        finalSt.loadedBytes =
        sumSizes spec reqInputs +
        natFinSum spec.numNodes (fun v => (res.1 v - (if reqInputs.contains v then 1 else 0)) * nodeSize spec v) := by
      rw [htot.1.loadedEq, hIndSum reqInputs hndIn (fun d hd => (hInLoad1 d hd).2), ← natFinSum_add]
      apply natFinSum_congr; intro v _
      cases hc : reqInputs.contains v with
      | false => simp
      | true =>
        have hl1 := (hInLoad1 v ((contains_iff_mem _ _).mp hc)).1
        simp only [↓reduceIte]
        rw [← Nat.add_mul]
        have : 1 + (res.1 v - 1) = res.1 v := by omega
        rw [this]
    have hStoreDecomp :
        finalSt.storedBytes =
        sumSizes spec reqOutputs +
        natFinSum spec.numNodes (fun v => (res.2.1 v - (if reqOutputs.contains v then 1 else 0)) * nodeSize spec v) := by
      rw [htot.1.storedEq, hIndSum reqOutputs hndOut (fun o ho => (hOutStore1 o ho).2), ← natFinSum_add]
      apply natFinSum_congr; intro v _
      cases hc : reqOutputs.contains v with
      | false => simp
      | true =>
        have hs1 := (hOutStore1 v ((contains_iff_mem _ _).mp hc)).1
        simp only [↓reduceIte]
        rw [← Nat.add_mul]
        have : 1 + (res.2.1 v - 1) = res.2.1 v := by omega
        rw [this]
    have hCostDecomp :
        fusionTotalCost spec finalSt =
        mandatoryIOCost spec reqInputs reqOutputs +
        natFinSum spec.numNodes (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2) := by
      unfold fusionTotalCost mandatoryIOCost
      rw [hLoadDecomp, hStoreDecomp, htot.1.recompEq, Nat.mul_add, Nat.mul_add]
      rw [← natFinSum_mul_left, ← natFinSum_mul_left]
      have hsum3 :
          natFinSum spec.numNodes (fun v => spec.loadUnitCost * ((res.1 v - if reqInputs.contains v then 1 else 0) * nodeSize spec v)) +
          natFinSum spec.numNodes (fun v => spec.storeUnitCost * ((res.2.1 v - if reqOutputs.contains v then 1 else 0) * nodeSize spec v)) +
          natFinSum spec.numNodes (fun v => res.2.2.2 v * nodeRecomputeCost spec v) =
          natFinSum spec.numNodes (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2) := by
        rw [← natFinSum_add, ← natFinSum_add]
        rfl
      have hrearr :
          spec.loadUnitCost * sumSizes spec reqInputs +
            natFinSum spec.numNodes (fun v => spec.loadUnitCost * ((res.1 v - if reqInputs.contains v then 1 else 0) * nodeSize spec v)) +
          (spec.storeUnitCost * sumSizes spec reqOutputs +
            natFinSum spec.numNodes (fun v => spec.storeUnitCost * ((res.2.1 v - if reqOutputs.contains v then 1 else 0) * nodeSize spec v))) +
          natFinSum spec.numNodes (fun v => res.2.2.2 v * nodeRecomputeCost spec v) =
          (spec.loadUnitCost * sumSizes spec reqInputs + spec.storeUnitCost * sumSizes spec reqOutputs) +
          (natFinSum spec.numNodes (fun v => spec.loadUnitCost * ((res.1 v - if reqInputs.contains v then 1 else 0) * nodeSize spec v)) +
           natFinSum spec.numNodes (fun v => spec.storeUnitCost * ((res.2.1 v - if reqOutputs.contains v then 1 else 0) * nodeSize spec v)) +
           natFinSum spec.numNodes (fun v => res.2.2.2 v * nodeRecomputeCost spec v)) := by omega
      rw [hrearr, hsum3]
    -- 2. Sum `checkCapacityCut_sound` across `cuts`:
    have hCutsSum : ∀ (cs : List CapacityCut) (tot : Nat),
        sumCapacityCuts spec cs = some tot →
        tot ≤ ((allCutsConflictIds cs).map (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2)).foldl (· + ·) 0 ∧
        (∀ v ∈ allCutsConflictIds cs, v < spec.numNodes) := by
      intro cs
      induction cs with
      | nil =>
        intro tot h
        simp only [sumCapacityCuts, Option.some.injEq] at h
        subst h; exact ⟨Nat.zero_le _, fun _ hm => by cases hm⟩
      | cons c rest ih =>
        intro tot h
        simp only [sumCapacityCuts] at h
        cases hc1 : checkCapacityCut spec c with
        | none => rw [hc1] at h; cases h
        | some k1 =>
          rw [hc1] at h
          cases hc2 : sumCapacityCuts spec rest with
          | none => rw [hc2] at h; cases h
          | some k2 =>
            rw [hc2] at h
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hle1, hlt1⟩ := checkCapacityCut_sound spec hvspec reqInputs reqOutputs
              hInAll hOutAll htrace houts c k1 hc1
            obtain ⟨hle2, hlt2⟩ := ih k2 hc2
            simp only [allCutsConflictIds]
            rw [listSum_append]
            change k1 ≤ _ at hle1
            refine ⟨Nat.add_le_add hle1 hle2, fun v hv => ?_⟩
            rcases List.mem_append.mp hv with h1 | h2
            · exact hlt1 v h1
            · exact hlt2 v h2
    obtain ⟨hExtraLe, hAllLt⟩ := hCutsSum cuts extraLB hsum
    have hAllLe := sumList_le_natFinSum spec.numNodes (allCutsConflictIds cuts)
      (nodeExtraCost spec reqInputs reqOutputs res.1 res.2.1 res.2.2.2) hndAllC hAllLt
    change expectedLB ≤ mandatoryIOCost spec reqInputs reqOutputs + extraLB at hlb
    rw [← hcost, hCostDecomp]
    omega

/-- **Single-Cut Capacity-Spill Soundness Theorem (`checkFusionCapacitySpillCert_sound`)**:
    Specializes `checkFusionMultiCutCert_sound` to a single capacity-bottleneck cut. -/
theorem checkFusionCapacitySpillCert_sound
    (spec : FusionDAGSpec)
    (inputWitnesses : List (Nat × List Nat))
    (reqOutputs : List Nat)
    (cut : CapacityCut)
    (expectedLB : Nat)
    (hcert : checkFusionCapacitySpillCert spec inputWitnesses reqOutputs cut expectedLB = true) :
    ∀ (instrs : List FusionInstr) (expectedCost : Nat),
      checkFusionRematDAG spec instrs expectedCost = true →
      expectedLB ≤ expectedCost :=
  checkFusionMultiCutCert_sound spec inputWitnesses reqOutputs [cut] expectedLB hcert

end RaceToZero.Families.FusionRematLowerBound
