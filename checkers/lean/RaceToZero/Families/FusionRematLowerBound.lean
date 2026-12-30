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

end RaceToZero.Families.FusionRematLowerBound
