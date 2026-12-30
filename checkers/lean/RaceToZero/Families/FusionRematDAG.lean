-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 15: Heterogeneous Tensor Fusion & Rematerialization DAGs (`FusionRematDAG`)

General formal checker for weighted SRAM-capacity tensor fusion, operator
checkpointing, and rematerialization DAG schedules (`fusion_remat_dag`) in pure
core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only).

Strictly generalizes unit-slot `MemorySchedule` with:
- heterogeneous per-node tensor sizes (`node.size ≥ 1` bytes/tiles),
- weighted SRAM byte/tile capacity (`residentBytes spec resident ≤ spec.capacity`)
  enforced at every execution step alongside uniqueness (`resident.Nodup`),
- per-node rematerialization cost (`node.recomputeCost`) charged on duplicate
  recomputation, and
- byte-weighted HBM load/store costs (`loadUnitCost * loadedBytes + storeUnitCost * storedBytes + recomputeCostSum`).

Formal obligations proved here (`checkFusionRematDAG_sound`):
1. Valid acyclic spec with `1 ≤ capacity ≤ 256`, `nodes.length = numNodes`,
   `node.id = i`, `1 ≤ node.size`, and `∀ d ∈ node.deps, d < i`.
2. `ValidFusionTrace spec (initFusionState spec) instrs finalSt` enforces
   `resident.Nodup ∧ residentBytes spec resident ≤ spec.capacity` at EVERY step,
   dependency residency on every `compute`, slow-memory residency on every `load`,
   and zero recomputation when `allowRecompute = false`.
3. Every node marked `isOutput = true` is stored in slow memory by completion.
4. Exact weighted transfer + rematerialization cost equals `expectedCost`.
-/

namespace RaceToZero.Families.FusionRematDAG

inductive FusionInstr where
  | load (id : Nat)
  | compute (id : Nat)
  | store (id : Nat)
  | evict (id : Nat)
  deriving Repr, BEq, DecidableEq

structure FusionNodeSpec where
  id : Nat
  deps : List Nat
  size : Nat
  recomputeCost : Nat
  isInput : Bool
  isOutput : Bool
  deriving Repr, BEq, DecidableEq

structure FusionDAGSpec where
  numNodes : Nat
  capacity : Nat
  allowRecompute : Bool
  maxInstrs : Nat
  loadUnitCost : Nat
  storeUnitCost : Nat
  nodes : List FusionNodeSpec
  deriving Repr, BEq, DecidableEq

structure FusionState where
  resident : List Nat
  inSlowMem : List Nat
  computed : List Nat
  storedOutputs : List Nat
  loadedBytes : Nat
  storedBytes : Nat
  recomputeCostSum : Nat
  deriving Repr, BEq, DecidableEq

/-- Lookup tensor size (bytes/tiles) of node `id` (0 if out of bounds). -/
def nodeSize (spec : FusionDAGSpec) (id : Nat) : Nat :=
  match spec.nodes[id]? with
  | some n => n.size
  | none => 0

/-- Total SRAM bytes/tiles occupied by a list of resident node IDs. -/
def residentBytes (spec : FusionDAGSpec) : List Nat → Nat
  | [] => 0
  | x :: xs => nodeSize spec x + residentBytes spec xs

/-- Initial slow memory contains every input node ID. -/
def initSlowMem (nodes : List FusionNodeSpec) : List Nat :=
  (nodes.filter (fun n => n.isInput)).map (fun n => n.id)

/-- Initial execution state: empty SRAM, inputs in HBM/slow memory, zero traffic. -/
def initFusionState (spec : FusionDAGSpec) : FusionState :=
  { resident := []
    inSlowMem := initSlowMem spec.nodes
    computed := []
    storedOutputs := []
    loadedBytes := 0
    storedBytes := 0
    recomputeCostSum := 0 }

/-- Deterministic byte-weighted HBM IO + rematerialization cost. -/
def fusionTotalCost (spec : FusionDAGSpec) (st : FusionState) : Nat :=
  spec.loadUnitCost * st.loadedBytes + spec.storeUnitCost * st.storedBytes + st.recomputeCostSum

private def addUnique (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

/-- Single-step executable transition for `fusion_remat_dag`. -/
def fusionStep (spec : FusionDAGSpec) (st : FusionState) (instr : FusionInstr) : Option FusionState :=
  match instr with
  | .load id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) &&
         st.inSlowMem.contains id &&
         !(st.resident.contains id) &&
         decide (residentBytes spec st.resident + node.size ≤ spec.capacity) then
        some {
          st with
          resident := id :: st.resident
          loadedBytes := st.loadedBytes + node.size
        }
      else none
  | .compute id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      let alreadyComputed := st.computed.contains id
      if (node.id == id) &&
         !node.isInput &&
         !(st.resident.contains id) &&
         decide (residentBytes spec st.resident + node.size ≤ spec.capacity) &&
         node.deps.all (fun d => st.resident.contains d) &&
         (!alreadyComputed || spec.allowRecompute) then
        some {
          st with
          resident := id :: st.resident
          computed := addUnique st.computed id
          recomputeCostSum := st.recomputeCostSum + (if alreadyComputed then node.recomputeCost else 0)
        }
      else none
  | .store id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) && st.resident.contains id then
        some {
          st with
          inSlowMem := addUnique st.inSlowMem id
          storedOutputs := addUnique st.storedOutputs id
          storedBytes := st.storedBytes + node.size
        }
      else none
  | .evict id =>
    if decide (id < spec.numNodes) && st.resident.contains id then
      some { st with resident := st.resident.erase id }
    else none

/-- Execute a full instruction list sequentially. -/
def runFusionSchedule (spec : FusionDAGSpec) (st : FusionState) : List FusionInstr → Option FusionState
  | [] => some st
  | instr :: rest =>
    match fusionStep spec st instr with
    | none => none
    | some st' => runFusionSchedule spec st' rest

/-- Well-formed acyclic heterogeneous DAG specification check. -/
def validFusionSpec (spec : FusionDAGSpec) : Bool :=
  decide (1 ≤ spec.capacity) &&
  decide (spec.capacity ≤ 256) &&
  (spec.nodes.length == spec.numNodes) &&
  (List.range spec.numNodes).all (fun i =>
    match spec.nodes[i]? with
    | none => false
    | some node =>
      (node.id == i) &&
      decide (1 ≤ node.size) &&
      node.deps.all (fun d => decide (d < i)))

/-- O(N) recursive validation of DAG node ordering and bounds. -/
private def validFusionNodes (idx : Nat) : List FusionNodeSpec → Bool
  | [] => true
  | node :: rest =>
    (node.id == idx) &&
    decide (1 ≤ node.size) &&
    node.deps.all (fun d => decide (d < idx)) &&
    validFusionNodes (idx + 1) rest

/-- O(N) fast acyclic heterogeneous DAG specification check. -/
private def validFusionSpecFast (spec : FusionDAGSpec) : Bool :=
  decide (1 ≤ spec.capacity) &&
  decide (spec.capacity ≤ 256) &&
  (spec.nodes.length == spec.numNodes) &&
  validFusionNodes 0 spec.nodes

/-- O(1)-overhead single-step transition carrying `curBytes = residentBytes spec st.resident`. -/
private def fusionStepFast
    (spec : FusionDAGSpec)
    (st : FusionState)
    (curBytes : Nat)
    (instr : FusionInstr) : Option (FusionState × Nat) :=
  match instr with
  | .load id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) &&
         st.inSlowMem.contains id &&
         !(st.resident.contains id) &&
         decide (curBytes + node.size ≤ spec.capacity) then
        some ({
          st with
          resident := id :: st.resident
          loadedBytes := st.loadedBytes + node.size
        }, curBytes + node.size)
      else none
  | .compute id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      let alreadyComputed := st.computed.contains id
      if (node.id == id) &&
         !node.isInput &&
         !(st.resident.contains id) &&
         decide (curBytes + node.size ≤ spec.capacity) &&
         node.deps.all (fun d => st.resident.contains d) &&
         (!alreadyComputed || spec.allowRecompute) then
        some ({
          st with
          resident := id :: st.resident
          computed := addUnique st.computed id
          recomputeCostSum := st.recomputeCostSum + (if alreadyComputed then node.recomputeCost else 0)
        }, curBytes + node.size)
      else none
  | .store id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) && st.resident.contains id then
        some ({
          st with
          inSlowMem := addUnique st.inSlowMem id
          storedOutputs := addUnique st.storedOutputs id
          storedBytes := st.storedBytes + node.size
        }, curBytes)
      else none
  | .evict id =>
    if decide (id < spec.numNodes) && st.resident.contains id then
      some ({ st with resident := st.resident.erase id }, curBytes - nodeSize spec id)
    else none

/-- Execute a full instruction list sequentially with incremental SRAM byte accounting. -/
private def runFusionScheduleFast
    (spec : FusionDAGSpec)
    (st : FusionState)
    (curBytes : Nat) : List FusionInstr → Option FusionState
  | [] => some st
  | instr :: rest =>
    match fusionStepFast spec st curBytes instr with
    | none => none
    | some (st', curBytes') => runFusionScheduleFast spec st' curBytes' rest

/-- Executable checker for `fusion_remat_dag` (O(N + |instrs|) via `validFusionSpecFast`
    and incremental SRAM byte accounting; proved sound for the full inductive trace spec). -/
def checkFusionRematDAG
    (spec : FusionDAGSpec)
    (instrs : List FusionInstr)
    (expectedCost : Nat) : Bool :=
  validFusionSpecFast spec &&
  decide (1 ≤ instrs.length) &&
  decide (instrs.length ≤ spec.maxInstrs) &&
  match runFusionScheduleFast spec (initFusionState spec) 0 instrs with
  | none => false
  | some finalSt =>
    spec.nodes.all (fun node =>
      if node.isOutput then finalSt.storedOutputs.contains node.id else true) &&
    (fusionTotalCost spec finalSt == expectedCost)

-- ============================================================================
-- Inductive Trace Specification & Master Soundness Theorem
-- ============================================================================

/-- Single verified instruction step preserving weighted SRAM capacity,
    uniqueness, DAG dependency residency, slow-memory availability, and
    recomputation discipline. -/
inductive ValidFusionStep (spec : FusionDAGSpec) : FusionState → FusionInstr → FusionState → Prop where
  | load {st : FusionState} {id : Nat} {node : FusionNodeSpec} :
      spec.nodes[id]? = some node →
      node.id = id →
      id ∈ st.inSlowMem →
      id ∉ st.resident →
      residentBytes spec st.resident + node.size ≤ spec.capacity →
      ValidFusionStep spec st (.load id) {
        st with
        resident := id :: st.resident
        loadedBytes := st.loadedBytes + node.size
      }
  | compute {st : FusionState} {id : Nat} {node : FusionNodeSpec} :
      spec.nodes[id]? = some node →
      node.id = id →
      node.isInput = false →
      id ∉ st.resident →
      residentBytes spec st.resident + node.size ≤ spec.capacity →
      (∀ d ∈ node.deps, d ∈ st.resident) →
      (spec.allowRecompute = false → id ∉ st.computed) →
      ValidFusionStep spec st (.compute id) {
        st with
        resident := id :: st.resident
        computed := addUnique st.computed id
        recomputeCostSum := st.recomputeCostSum + (if st.computed.contains id then node.recomputeCost else 0)
      }
  | store {st : FusionState} {id : Nat} {node : FusionNodeSpec} :
      spec.nodes[id]? = some node →
      node.id = id →
      id ∈ st.resident →
      ValidFusionStep spec st (.store id) {
        st with
        inSlowMem := addUnique st.inSlowMem id
        storedOutputs := addUnique st.storedOutputs id
        storedBytes := st.storedBytes + node.size
      }
  | evict {st : FusionState} {id : Nat} :
      id < spec.numNodes →
      id ∈ st.resident →
      ValidFusionStep spec st (.evict id) { st with resident := st.resident.erase id }

/-- Complete verified execution trace enforcing `resident.Nodup` and
    `residentBytes spec resident ≤ spec.capacity` at EVERY intermediate step. -/
inductive ValidFusionTrace (spec : FusionDAGSpec) : FusionState → List FusionInstr → FusionState → Prop where
  | nil {st : FusionState} :
      st.resident.Nodup →
      residentBytes spec st.resident ≤ spec.capacity →
      ValidFusionTrace spec st [] st
  | cons {st st' stFinal : FusionState} {instr : FusionInstr} {rest : List FusionInstr} :
      st.resident.Nodup →
      residentBytes spec st.resident ≤ spec.capacity →
      ValidFusionStep spec st instr st' →
      ValidFusionTrace spec st' rest stFinal →
      ValidFusionTrace spec st (instr :: rest) stFinal

private theorem contains_iff_mem_nat (xs : List Nat) (a : Nat) :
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

private theorem residentBytes_erase_le (spec : FusionDAGSpec) (xs : List Nat) (id : Nat) :
    residentBytes spec (xs.erase id) ≤ residentBytes spec xs := by
  induction xs with
  | nil => simp [residentBytes]
  | cons x xs ih =>
    simp only [List.erase_cons]
    split
    · simp only [residentBytes]
      omega
    · simp only [residentBytes]
      omega

private theorem fusionStep_sound (spec : FusionDAGSpec) (st st' : FusionState) (instr : FusionInstr)
    (hnd : st.resident.Nodup) (hcap : residentBytes spec st.resident ≤ spec.capacity)
    (hstep : fusionStep spec st instr = some st') :
    ValidFusionStep spec st instr st' ∧
    st'.resident.Nodup ∧
    residentBytes spec st'.resident ≤ spec.capacity ∧
    (spec.allowRecompute = false → st'.recomputeCostSum = st.recomputeCostSum) := by
  cases instr with
  | load id =>
    simp only [fusionStep] at hstep
    cases hnode : spec.nodes[id]? with
    | none => rw [hnode] at hstep; cases hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep
        subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hnid, hslow⟩, hnotres⟩, hbytes⟩
        have hslow' : id ∈ st.inSlowMem := (contains_iff_mem_nat _ _).mp hslow
        have hnotres' : id ∉ st.resident := by
          intro hin
          have := (contains_iff_mem_nat _ _).mpr hin
          rw [this] at hnotres; cases hnotres
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
        have hbytes' : residentBytes spec (id :: st.resident) ≤ spec.capacity := by
          simp only [residentBytes, hns]
          omega
        exact ⟨ValidFusionStep.load hnode hnid hslow' hnotres' hbytes,
          List.nodup_cons.mpr ⟨hnotres', hnd⟩, hbytes', fun _ => rfl⟩
      · cases hstep
  | compute id =>
    simp only [fusionStep] at hstep
    cases hnode : spec.nodes[id]? with
    | none => rw [hnode] at hstep; cases hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep
        subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hnid, hnotIn⟩, hnotres⟩, hbytes⟩, hdeps⟩, hrecomp⟩
        have hnotres' : id ∉ st.resident := by
          intro hin
          have := (contains_iff_mem_nat _ _).mpr hin
          rw [this] at hnotres; cases hnotres
        have hdeps' : ∀ d ∈ node.deps, d ∈ st.resident :=
          fun d hd => (contains_iff_mem_nat _ _).mp (hdeps d hd)
        have hnorec : spec.allowRecompute = false → id ∉ st.computed := by
          intro hno hin
          have hc : st.computed.contains id = true := (contains_iff_mem_nat _ _).mpr hin
          rcases hrecomp with h1 | h2
          · rw [hc] at h1; cases h1
          · rw [hno] at h2; cases h2
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
        have hbytes' : residentBytes spec (id :: st.resident) ≤ spec.capacity := by
          simp only [residentBytes, hns]
          omega
        refine ⟨ValidFusionStep.compute hnode hnid hnotIn hnotres' hbytes hdeps' hnorec,
          List.nodup_cons.mpr ⟨hnotres', hnd⟩, hbytes', ?_⟩
        intro hno
        have hnotc : st.computed.contains id = false := by
          cases hc : st.computed.contains id
          · rfl
          · exact absurd ((contains_iff_mem_nat _ _).mp hc) (hnorec hno)
        simp only [hnotc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · cases hstep
  | store id =>
    simp only [fusionStep] at hstep
    cases hnode : spec.nodes[id]? with
    | none => rw [hnode] at hstep; cases hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep
        subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hres : id ∈ st.resident := (contains_iff_mem_nat _ _).mp hcond.2
        exact ⟨ValidFusionStep.store hnode hcond.1 hres, hnd, hcap, fun _ => rfl⟩
      · cases hstep
  | evict id =>
    simp only [fusionStep] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hres : id ∈ st.resident := (contains_iff_mem_nat _ _).mp hcond.2
      have hle : residentBytes spec (st.resident.erase id) ≤ spec.capacity :=
        Nat.le_trans (residentBytes_erase_le spec st.resident id) hcap
      exact ⟨ValidFusionStep.evict hcond.1 hres, hnd.erase id, hle, fun _ => rfl⟩
    · cases hstep

private theorem runFusionSchedule_sound (spec : FusionDAGSpec) (instrs : List FusionInstr)
    (st : FusionState) (hnd : st.resident.Nodup) (hcap : residentBytes spec st.resident ≤ spec.capacity) :
    ∀ finalSt, runFusionSchedule spec st instrs = some finalSt →
      ValidFusionTrace spec st instrs finalSt ∧
      (spec.allowRecompute = false → finalSt.recomputeCostSum = st.recomputeCostSum) := by
  induction instrs generalizing st with
  | nil =>
    intro finalSt hrun
    simp only [runFusionSchedule, Option.some.injEq] at hrun
    subst hrun
    exact ⟨ValidFusionTrace.nil hnd hcap, fun _ => rfl⟩
  | cons instr rest ih =>
    intro finalSt hrun
    simp only [runFusionSchedule] at hrun
    cases hst' : fusionStep spec st instr with
    | none => rw [hst'] at hrun; cases hrun
    | some st' =>
      rw [hst'] at hrun
      obtain ⟨hstep, hnd', hcap', hrec1⟩ := fusionStep_sound spec st st' instr hnd hcap hst'
      obtain ⟨htrace, hrec2⟩ := ih st' hnd' hcap' finalSt hrun
      refine ⟨ValidFusionTrace.cons hnd hcap hstep htrace, ?_⟩
      intro hno
      rw [hrec2 hno, hrec1 hno]

private theorem validFusionNodes_getElem_sound (nodes : List FusionNodeSpec) (idx : Nat)
    (hv : validFusionNodes idx nodes = true) :
    ∀ k, k < nodes.length →
      match nodes[k]? with
      | none => False
      | some node =>
        ((node.id == idx + k) &&
          decide (1 ≤ node.size) &&
          node.deps.all (fun d => decide (d < idx + k))) = true := by
  induction nodes generalizing idx with
  | nil =>
    intro k hk
    cases hk
  | cons head tail ih =>
    intro k hk
    simp only [validFusionNodes, Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨hid, hsz⟩, hdeps⟩, hrest⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.add_zero, Bool.and_eq_true]
      exact ⟨⟨hid, hsz⟩, hdeps⟩
    | succ k' =>
      have hk' : k' < tail.length := Nat.lt_of_succ_lt_succ hk
      have hsub := ih (idx + 1) hrest k' hk'
      have hadd : idx + 1 + k' = idx + (k' + 1) := by omega
      simp only [List.getElem?_cons_succ]
      rw [hadd] at hsub
      exact hsub

private theorem validFusionSpecFast_sound (spec : FusionDAGSpec)
    (hv : validFusionSpecFast spec = true) :
    validFusionSpec spec = true := by
  simp only [validFusionSpecFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hcap1, hcap2⟩, hlen⟩, hnodes⟩
  simp only [validFusionSpec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hcap1, hcap2⟩, hlen⟩, ?_⟩
  intro i hi
  have hi_len : i < spec.nodes.length := by omega
  have hcheck := validFusionNodes_getElem_sound spec.nodes 0 hnodes i hi_len
  simp only [Nat.zero_add] at hcheck
  cases hget : spec.nodes[i]? with
  | none => rw [hget] at hcheck; exact False.elim hcheck
  | some node => rw [hget] at hcheck; exact hcheck

private theorem residentBytes_erase_add (spec : FusionDAGSpec) (xs : List Nat) (id : Nat)
    (hmem : id ∈ xs) :
    nodeSize spec id + residentBytes spec (xs.erase id) = residentBytes spec xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.erase_cons]
    split
    · rename_i heq
      have hxb : x = id := eq_of_beq heq
      subst hxb
      simp only [residentBytes]
    · rename_i hne
      have hneq : id ≠ x := by
        intro h
        subst h
        exact absurd (beq_self_eq_true id) hne
      have hmem' : id ∈ xs := (List.mem_cons.mp hmem).resolve_left hneq
      simp only [residentBytes]
      have hsub := ih hmem'
      omega

private theorem fusionStepFast_sound (spec : FusionDAGSpec) (st st' : FusionState)
    (curBytes curBytes' : Nat) (instr : FusionInstr)
    (hnd : st.resident.Nodup) (hcb : curBytes = residentBytes spec st.resident)
    (hcap : curBytes ≤ spec.capacity)
    (hstep : fusionStepFast spec st curBytes instr = some (st', curBytes')) :
    ValidFusionStep spec st instr st' ∧
    st'.resident.Nodup ∧
    curBytes' = residentBytes spec st'.resident ∧
    curBytes' ≤ spec.capacity ∧
    (spec.allowRecompute = false → st'.recomputeCostSum = st.recomputeCostSum) := by
  subst hcb
  cases instr with
  | load id =>
    simp only [fusionStepFast] at hstep
    cases hnode : spec.nodes[id]? with
    | none => rw [hnode] at hstep; cases hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hnid, hslow⟩, hnotres⟩, hbytes⟩
        have hslow' : id ∈ st.inSlowMem := (contains_iff_mem_nat _ _).mp hslow
        have hnotres' : id ∉ st.resident := by
          intro hin
          have := (contains_iff_mem_nat _ _).mpr hin
          rw [this] at hnotres; cases hnotres
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
        have hcb' : residentBytes spec st.resident + node.size = residentBytes spec (id :: st.resident) := by
          simp only [residentBytes, hns]; omega
        exact ⟨ValidFusionStep.load hnode hnid hslow' hnotres' hbytes,
          List.nodup_cons.mpr ⟨hnotres', hnd⟩, hcb', hbytes, fun _ => rfl⟩
      · cases hstep
  | compute id =>
    simp only [fusionStepFast] at hstep
    cases hnode : spec.nodes[id]? with
    | none => rw [hnode] at hstep; cases hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hnid, hnotIn⟩, hnotres⟩, hbytes⟩, hdeps⟩, hrecomp⟩
        have hnotres' : id ∉ st.resident := by
          intro hin
          have := (contains_iff_mem_nat _ _).mpr hin
          rw [this] at hnotres; cases hnotres
        have hdeps' : ∀ d ∈ node.deps, d ∈ st.resident :=
          fun d hd => (contains_iff_mem_nat _ _).mp (hdeps d hd)
        have hnorec : spec.allowRecompute = false → id ∉ st.computed := by
          intro hno hin
          have hc : st.computed.contains id = true := (contains_iff_mem_nat _ _).mpr hin
          rcases hrecomp with h1 | h2
          · rw [hc] at h1; cases h1
          · rw [hno] at h2; cases h2
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hnode]
        have hcb' : residentBytes spec st.resident + node.size = residentBytes spec (id :: st.resident) := by
          simp only [residentBytes, hns]; omega
        refine ⟨ValidFusionStep.compute hnode hnid hnotIn hnotres' hbytes hdeps' hnorec,
          List.nodup_cons.mpr ⟨hnotres', hnd⟩, hcb', hbytes, ?_⟩
        intro hno
        have hnotc : st.computed.contains id = false := by
          cases hc : st.computed.contains id
          · rfl
          · exact absurd ((contains_iff_mem_nat _ _).mp hc) (hnorec hno)
        simp only [hnotc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · cases hstep
  | store id =>
    simp only [fusionStepFast] at hstep
    cases hnode : spec.nodes[id]? with
    | none => rw [hnode] at hstep; cases hstep
    | some node =>
      simp only [hnode] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hres : id ∈ st.resident := (contains_iff_mem_nat _ _).mp hcond.2
        exact ⟨ValidFusionStep.store hnode hcond.1 hres, hnd, rfl, hcap, fun _ => rfl⟩
      · cases hstep
  | evict id =>
    simp only [fusionStepFast] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hres : id ∈ st.resident := (contains_iff_mem_nat _ _).mp hcond.2
      have hadd := residentBytes_erase_add spec st.resident id hres
      have hcb' : residentBytes spec st.resident - nodeSize spec id = residentBytes spec (st.resident.erase id) := by
        omega
      have hle : residentBytes spec (st.resident.erase id) ≤ spec.capacity := by omega
      have hle' : residentBytes spec st.resident - nodeSize spec id ≤ spec.capacity := by omega
      exact ⟨ValidFusionStep.evict hcond.1 hres, hnd.erase id, hcb', hle', fun _ => rfl⟩
    · cases hstep

private theorem runFusionScheduleFast_sound (spec : FusionDAGSpec) (instrs : List FusionInstr)
    (st : FusionState) (curBytes : Nat)
    (hnd : st.resident.Nodup) (hcb : curBytes = residentBytes spec st.resident)
    (hcap : curBytes ≤ spec.capacity) :
    ∀ finalSt, runFusionScheduleFast spec st curBytes instrs = some finalSt →
      ValidFusionTrace spec st instrs finalSt ∧
      (spec.allowRecompute = false → finalSt.recomputeCostSum = st.recomputeCostSum) := by
  induction instrs generalizing st curBytes with
  | nil =>
    intro finalSt hrun
    simp only [runFusionScheduleFast, Option.some.injEq] at hrun
    subst hrun
    have hcap' : residentBytes spec st.resident ≤ spec.capacity := hcb ▸ hcap
    exact ⟨ValidFusionTrace.nil hnd hcap', fun _ => rfl⟩
  | cons instr rest ih =>
    intro finalSt hrun
    simp only [runFusionScheduleFast] at hrun
    cases hst' : fusionStepFast spec st curBytes instr with
    | none => rw [hst'] at hrun; cases hrun
    | some p =>
      rcases p with ⟨st', curBytes'⟩
      rw [hst'] at hrun
      obtain ⟨hstep, hnd', hcb', hcap', hrec1⟩ :=
        fusionStepFast_sound spec st st' curBytes curBytes' instr hnd hcb hcap hst'
      obtain ⟨htrace, hrec2⟩ := ih st' curBytes' hnd' hcb' hcap' finalSt hrun
      have hcap0 : residentBytes spec st.resident ≤ spec.capacity := hcb ▸ hcap
      refine ⟨ValidFusionTrace.cons hnd hcap0 hstep htrace, ?_⟩
      intro hno
      rw [hrec2 hno, hrec1 hno]

/-- **Master Soundness Theorem (`checkFusionRematDAG_sound`)**:
    Acceptance proves:
    1. Valid acyclic heterogeneous spec (`1 ≤ capacity ≤ 256`, `1 ≤ node.size`, `1 ≤ instrs.length ≤ maxInstrs`).
    2. Complete verified trace `ValidFusionTrace spec (initFusionState spec) instrs finalSt`
       enforcing `resident.Nodup ∧ residentBytes spec resident ≤ spec.capacity` at EVERY step,
       dependency residency on EVERY `compute`, slow-memory residency on EVERY `load`,
       and zero recomputation cost when `allowRecompute = false`.
    3. Every output node (`node.isOutput = true`) is stored by schedule completion.
    4. Exact weighted HBM IO + rematerialization cost equals `expectedCost`. -/
theorem checkFusionRematDAG_sound
    (spec : FusionDAGSpec)
    (instrs : List FusionInstr)
    (expectedCost : Nat)
    (h : checkFusionRematDAG spec instrs expectedCost = true) :
    validFusionSpec spec = true ∧
    1 ≤ instrs.length ∧
    instrs.length ≤ spec.maxInstrs ∧
    (∃ finalSt,
      ValidFusionTrace spec (initFusionState spec) instrs finalSt ∧
      (spec.allowRecompute = false → finalSt.recomputeCostSum = 0) ∧
      (∀ node ∈ spec.nodes, node.isOutput = true → node.id ∈ finalSt.storedOutputs) ∧
      fusionTotalCost spec finalSt = expectedCost) := by
  simp only [checkFusionRematDAG, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hvspecFast, hlen1⟩, hlenMax⟩, hmatch⟩
  have hvspec : validFusionSpec spec = true := validFusionSpecFast_sound spec hvspecFast
  cases hrun : runFusionScheduleFast spec (initFusionState spec) 0 instrs with
  | none => rw [hrun] at hmatch; cases hmatch
  | some finalSt =>
    rw [hrun] at hmatch
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨houts, hcost⟩
    have hinit_nd : (initFusionState spec).resident.Nodup := List.nodup_nil
    have hinit_cb : 0 = residentBytes spec (initFusionState spec).resident := rfl
    have hinit_cap : 0 ≤ spec.capacity := Nat.zero_le _
    obtain ⟨htrace, hnorec⟩ := runFusionScheduleFast_sound spec instrs (initFusionState spec) 0
      hinit_nd hinit_cb hinit_cap finalSt hrun
    refine ⟨hvspec, hlen1, hlenMax, finalSt, htrace, ?_, ?_, hcost⟩
    · intro hno; simpa [initFusionState] using hnorec hno
    · intro node hmem hisOut
      have hchk := houts node hmem
      simp only [hisOut, ↓reduceIte] at hchk
      exact (contains_iff_mem_nat _ _).mp hchk

end RaceToZero.Families.FusionRematDAG
