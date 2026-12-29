-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 9: Fast-Memory & Rematerialization Schedules (`MemorySchedule`)

General formal checker for DAG memory-hierarchy / pebbling / checkpointing
schedules (`memsched`) in pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).

Formal obligations proved here (`checkMemSchedule_sound`):
1. **Capacity invariant at EVERY step**: `resident.Nodup ∧ resident.length ≤ capacity`
   holds throughout the entire execution trace (`ValidMemTrace`).
2. **DAG dependency & fast-memory residency**: every `compute(id)` verifies that
   `id` is a non-input node whose EVERY dependency `d ∈ node.deps` is currently
   resident in fast memory; every `store(id)` and `evict(id)` verifies `id` is
   resident in fast memory; every `load(id)` verifies `id` is available in slow
   memory (input or previously stored).
3. **Recomputation discipline**: when `allowRecompute = false`, duplicate
   `compute(id)` is rejected and `finalSt.extraComputes = 0`.
4. **Output completeness**: every node marked `isOutput = true` is stored in slow
   memory by schedule completion.
5. **Exact deterministic transfer/recompute cost**:
   `loadCost * loads + storeCost * stores + recomputeCost * extraComputes = expectedCost`.
-/

namespace RaceToZero.Families.MemorySchedule

inductive MemInstr where
  | load (id : Nat)
  | compute (id : Nat)
  | store (id : Nat)
  | evict (id : Nat)
  deriving Repr, BEq, DecidableEq

structure MemNodeSpec where
  id : Nat
  deps : List Nat
  isInput : Bool
  isOutput : Bool
  deriving Repr, BEq, DecidableEq

structure MemScheduleSpec where
  numNodes : Nat
  capacity : Nat
  allowRecompute : Bool
  maxInstrs : Nat
  loadCost : Nat
  storeCost : Nat
  recomputeCost : Nat
  nodes : List MemNodeSpec
  deriving Repr, BEq, DecidableEq

structure MemState where
  resident : List Nat
  inSlowMem : List Nat
  computed : List Nat
  storedOutputs : List Nat
  loads : Nat
  stores : Nat
  extraComputes : Nat
  deriving Repr, BEq, DecidableEq

/-- Initial slow memory contains every input node ID. -/
def initSlowMem (nodes : List MemNodeSpec) : List Nat :=
  (nodes.filter (fun n => n.isInput)).map (fun n => n.id)

/-- Initial execution state: empty fast memory, input nodes in slow memory, zero costs. -/
def initMemState (spec : MemScheduleSpec) : MemState :=
  { resident := []
    inSlowMem := initSlowMem spec.nodes
    computed := []
    storedOutputs := []
    loads := 0
    stores := 0
    extraComputes := 0 }

/-- Deterministic transfer + recompute cost. -/
def memTotalCost (spec : MemScheduleSpec) (st : MemState) : Nat :=
  spec.loadCost * st.loads + spec.storeCost * st.stores + spec.recomputeCost * st.extraComputes

private def addUnique (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

/-- Single-step executable state transition for `memsched`. -/
def memStep (spec : MemScheduleSpec) (st : MemState) (instr : MemInstr) : Option MemState :=
  match instr with
  | .load id =>
    if decide (id < spec.numNodes) &&
       st.inSlowMem.contains id &&
       !(st.resident.contains id) &&
       decide (st.resident.length + 1 ≤ spec.capacity) then
      some { st with resident := id :: st.resident, loads := st.loads + 1 }
    else none
  | .compute id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      let alreadyComputed := st.computed.contains id
      if (node.id == id) &&
         !node.isInput &&
         !(st.resident.contains id) &&
         decide (st.resident.length + 1 ≤ spec.capacity) &&
         node.deps.all (fun d => st.resident.contains d) &&
         (!alreadyComputed || spec.allowRecompute) then
        some {
          st with
          resident := id :: st.resident
          computed := addUnique st.computed id
          extraComputes := st.extraComputes + (if alreadyComputed then 1 else 0)
        }
      else none
  | .store id =>
    if decide (id < spec.numNodes) && st.resident.contains id then
      some {
        st with
        inSlowMem := addUnique st.inSlowMem id
        storedOutputs := addUnique st.storedOutputs id
        stores := st.stores + 1
      }
    else none
  | .evict id =>
    if decide (id < spec.numNodes) && st.resident.contains id then
      some { st with resident := st.resident.erase id }
    else none

/-- Execute a full instruction list sequentially. -/
def runMemSchedule (spec : MemScheduleSpec) (st : MemState) : List MemInstr → Option MemState
  | [] => some st
  | instr :: rest =>
    match memStep spec st instr with
    | none => none
    | some st' => runMemSchedule spec st' rest

/-- Well-formed acyclic node table check: `nodes[i].id == i` and every `d ∈ deps` satisfies `d < i`. -/
def validMemSpec (spec : MemScheduleSpec) : Bool :=
  decide (1 ≤ spec.capacity) &&
  decide (spec.capacity ≤ 64) &&
  (spec.nodes.length == spec.numNodes) &&
  (List.range spec.numNodes).all (fun i =>
    match spec.nodes[i]? with
    | none => false
    | some node =>
      (node.id == i) &&
      node.deps.all (fun d => decide (d < i)))

/-- Executable checker for `memsched` (`MemorySchedule`). -/
def checkMemSchedule
    (spec : MemScheduleSpec)
    (instrs : List MemInstr)
    (expectedCost : Nat) : Bool :=
  validMemSpec spec &&
  decide (1 ≤ instrs.length) &&
  decide (instrs.length ≤ spec.maxInstrs) &&
  match runMemSchedule spec (initMemState spec) instrs with
  | none => false
  | some finalSt =>
    spec.nodes.all (fun node =>
      if node.isOutput then finalSt.storedOutputs.contains node.id else true) &&
    (memTotalCost spec finalSt == expectedCost)

-- ============================================================================
-- Inductive Trace Specification & Master Soundness Theorem
-- ============================================================================

/-- Single verified instruction step preserving fast-memory uniqueness, capacity,
    DAG dependency residency, slow-memory availability, and recompute rules. -/
inductive ValidMemStep (spec : MemScheduleSpec) : MemState → MemInstr → MemState → Prop where
  | load {st : MemState} {id : Nat} :
      id < spec.numNodes →
      id ∈ st.inSlowMem →
      id ∉ st.resident →
      st.resident.length + 1 ≤ spec.capacity →
      ValidMemStep spec st (.load id) { st with resident := id :: st.resident, loads := st.loads + 1 }
  | compute {st : MemState} {id : Nat} {node : MemNodeSpec} :
      spec.nodes[id]? = some node →
      node.id = id →
      node.isInput = false →
      id ∉ st.resident →
      st.resident.length + 1 ≤ spec.capacity →
      (∀ d ∈ node.deps, d ∈ st.resident) →
      (spec.allowRecompute = false → id ∉ st.computed) →
      ValidMemStep spec st (.compute id) {
        st with
        resident := id :: st.resident
        computed := addUnique st.computed id
        extraComputes := st.extraComputes + (if st.computed.contains id then 1 else 0)
      }
  | store {st : MemState} {id : Nat} :
      id < spec.numNodes →
      id ∈ st.resident →
      ValidMemStep spec st (.store id) {
        st with
        inSlowMem := addUnique st.inSlowMem id
        storedOutputs := addUnique st.storedOutputs id
        stores := st.stores + 1
      }
  | evict {st : MemState} {id : Nat} :
      id < spec.numNodes →
      id ∈ st.resident →
      ValidMemStep spec st (.evict id) { st with resident := st.resident.erase id }

/-- Complete verified execution trace with explicit capacity + uniqueness invariant
    at EVERY intermediate state! -/
inductive ValidMemTrace (spec : MemScheduleSpec) : MemState → List MemInstr → MemState → Prop where
  | nil {st : MemState} :
      st.resident.Nodup →
      st.resident.length ≤ spec.capacity →
      ValidMemTrace spec st [] st
  | cons {st st' stFinal : MemState} {instr : MemInstr} {rest : List MemInstr} :
      st.resident.Nodup →
      st.resident.length ≤ spec.capacity →
      ValidMemStep spec st instr st' →
      ValidMemTrace spec st' rest stFinal →
      ValidMemTrace spec st (instr :: rest) stFinal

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

private theorem memStep_sound (spec : MemScheduleSpec) (st st' : MemState) (instr : MemInstr)
    (hnd : st.resident.Nodup) (hcap : st.resident.length ≤ spec.capacity)
    (hstep : memStep spec st instr = some st') :
    ValidMemStep spec st instr st' ∧
    st'.resident.Nodup ∧
    st'.resident.length ≤ spec.capacity ∧
    (spec.allowRecompute = false → st'.extraComputes = st.extraComputes) := by
  cases instr with
  | load id =>
    simp only [memStep] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨hid, hslow⟩, hnotres⟩, hlen⟩
      have hslow' : id ∈ st.inSlowMem := (contains_iff_mem_nat _ _).mp hslow
      have hnotres' : id ∉ st.resident := by
        intro hin
        have := (contains_iff_mem_nat _ _).mpr hin
        rw [this] at hnotres; cases hnotres
      refine ⟨ValidMemStep.load hid hslow' hnotres' hlen,
        List.nodup_cons.mpr ⟨hnotres', hnd⟩, by simp; omega, fun _ => rfl⟩
    · cases hstep
  | compute id =>
    simp only [memStep] at hstep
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
        rcases hcond with ⟨⟨⟨⟨⟨hnid, hnotIn⟩, hnotres⟩, hlen⟩, hdeps⟩, hrecomp⟩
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
        refine ⟨ValidMemStep.compute hnode hnid hnotIn hnotres' hlen hdeps' hnorec,
          List.nodup_cons.mpr ⟨hnotres', hnd⟩, by simp; omega, ?_⟩
        intro hno
        have hnotc : st.computed.contains id = false := by
          cases hc : st.computed.contains id
          · rfl
          · exact absurd ((contains_iff_mem_nat _ _).mp hc) (hnorec hno)
        simp only [hnotc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · cases hstep
  | store id =>
    simp only [memStep] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hres : id ∈ st.resident := (contains_iff_mem_nat _ _).mp hcond.2
      exact ⟨ValidMemStep.store hcond.1 hres, hnd, hcap, fun _ => rfl⟩
    · cases hstep
  | evict id =>
    simp only [memStep] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hres : id ∈ st.resident := (contains_iff_mem_nat _ _).mp hcond.2
      have her : (st.resident.erase id).length = st.resident.length - 1 :=
        List.length_erase_of_mem hres
      exact ⟨ValidMemStep.evict hcond.1 hres, hnd.erase id, by change (st.resident.erase id).length ≤ spec.capacity; omega, fun _ => rfl⟩
    · cases hstep

private theorem runMemSchedule_sound (spec : MemScheduleSpec) (instrs : List MemInstr)
    (st : MemState) (hnd : st.resident.Nodup) (hcap : st.resident.length ≤ spec.capacity) :
    ∀ finalSt, runMemSchedule spec st instrs = some finalSt →
      ValidMemTrace spec st instrs finalSt ∧
      (spec.allowRecompute = false → finalSt.extraComputes = st.extraComputes) := by
  induction instrs generalizing st with
  | nil =>
    intro finalSt hrun
    simp only [runMemSchedule, Option.some.injEq] at hrun
    subst hrun
    exact ⟨ValidMemTrace.nil hnd hcap, fun _ => rfl⟩
  | cons instr rest ih =>
    intro finalSt hrun
    simp only [runMemSchedule] at hrun
    cases hst' : memStep spec st instr with
    | none => rw [hst'] at hrun; cases hrun
    | some st' =>
      rw [hst'] at hrun
      obtain ⟨hstep, hnd', hcap', hrec1⟩ := memStep_sound spec st st' instr hnd hcap hst'
      obtain ⟨htrace, hrec2⟩ := ih st' hnd' hcap' finalSt hrun
      refine ⟨ValidMemTrace.cons hnd hcap hstep htrace, ?_⟩
      intro hno
      rw [hrec2 hno, hrec1 hno]

/-- **Master Soundness Theorem (`checkMemSchedule_sound`)**:
    Acceptance proves:
    1. Valid acyclic spec with `1 ≤ capacity ≤ 64` and `1 ≤ instrs.length ≤ maxInstrs`.
    2. Complete verified trace `ValidMemTrace spec (initMemState spec) instrs finalSt`
       enforcing `resident.Nodup ∧ resident.length ≤ capacity` at EVERY step,
       fast-memory dependency residency on EVERY `compute`/`store`, slow-memory
       availability on EVERY `load`, and no duplicate computes when
       `allowRecompute = false` (`finalSt.extraComputes = 0`).
    3. Every output node (`node.isOutput = true`) is stored by schedule completion.
    4. Exact transfer/recompute cost `memTotalCost spec finalSt = expectedCost`. -/
theorem checkMemSchedule_sound
    (spec : MemScheduleSpec)
    (instrs : List MemInstr)
    (expectedCost : Nat)
    (h : checkMemSchedule spec instrs expectedCost = true) :
    validMemSpec spec = true ∧
    1 ≤ instrs.length ∧
    instrs.length ≤ spec.maxInstrs ∧
    (∃ finalSt,
      ValidMemTrace spec (initMemState spec) instrs finalSt ∧
      (spec.allowRecompute = false → finalSt.extraComputes = 0) ∧
      (∀ node ∈ spec.nodes, node.isOutput = true → node.id ∈ finalSt.storedOutputs) ∧
      memTotalCost spec finalSt = expectedCost) := by
  simp only [checkMemSchedule, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hvspec, hlen1⟩, hlenMax⟩, hmatch⟩
  cases hrun : runMemSchedule spec (initMemState spec) instrs with
  | none => rw [hrun] at hmatch; cases hmatch
  | some finalSt =>
    rw [hrun] at hmatch
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨houts, hcost⟩
    have hinit_nd : (initMemState spec).resident.Nodup := List.nodup_nil
    have hinit_cap : (initMemState spec).resident.length ≤ spec.capacity := Nat.zero_le _
    obtain ⟨htrace, hnorec⟩ := runMemSchedule_sound spec instrs (initMemState spec)
      hinit_nd hinit_cap finalSt hrun
    refine ⟨hvspec, hlen1, hlenMax, finalSt, htrace, ?_, ?_, hcost⟩
    · intro hno; simpa [initMemState] using hnorec hno
    · intro node hmem hisOut
      have hchk := houts node hmem
      simp only [hisOut, ↓reduceIte] at hchk
      exact (contains_iff_mem_nat _ _).mp hchk

end RaceToZero.Families.MemorySchedule
