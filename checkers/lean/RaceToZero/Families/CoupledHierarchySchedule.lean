-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 18: Coupled 3-Tier Memory Hierarchy Scheduling (`CoupledHierarchySchedule`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `axiom`,
ZERO `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
for coupled 3-tier memory hierarchy schedules (`HBM <-> SRAM <-> Registers`) over
an arbitrary frozen multi-output DAG with strict `regCapacity` and `sramCapacity`
byte/tile limits.

Supported instructions (`HierInstr`):
- `hbm_load id`   : HBM  → SRAM (requires `id ∈ inHbm`, `id ∉ inSram`, fits `sramCapacity`)
- `hbm_store id`  : SRAM → HBM  (requires `id ∈ inSram`; records output completion)
- `sram_load id`  : SRAM → Reg  (requires `id ∈ inSram`, `id ∉ inReg`, fits `regCapacity`)
- `sram_store id` : Reg  → SRAM (requires `id ∈ inReg`, `id ∉ inSram`, fits `sramCapacity`)
- `compute id`    : deps in Reg → `id` in Reg (first computation only, `id ∉ computed`)
- `recompute id`  : deps in Reg → `id` in Reg (requires `allowRecompute = true` and `id ∈ computed`)
- `free_reg id`   : release `id` from Registers
- `free_sram id`  : release `id` from SRAM

Frozen integer unit cost model:
```
  hierTotalCost spec st =
    spec.wHbm * st.hbmBytes + spec.wSram * st.sramBytes + spec.wRemat * st.recomputeOps
```
where `recomputeOps` accumulates `node.recomputeCost` on every `recompute` instruction
(set `node.recomputeCost = 1` for unit-op recompute accounting).

Master soundness theorem (`checkHierSchedule_sound`) proves:
1. Valid acyclic multi-output DAG specification (`1 ≤ regCapacity ≤ sramCapacity ≤ 4096`).
2. `ValidHierTrace` enforcing `inReg.Nodup ∧ tierBytes inReg ≤ regCapacity` AND
   `inSram.Nodup ∧ tierBytes inSram ≤ sramCapacity` at EVERY intermediate step,
   tier availability on every transfer, dependency residency in Registers on every
   `compute` and `recompute`, and zero recomputation when `allowRecompute = false`.
3. Every node marked `isOutput = true` is stored in HBM by completion.
4. Exact weighted cost equals `expectedCost`.
-/

namespace RaceToZero.Families.CoupledHierarchySchedule

inductive HierInstr where
  | hbm_load (id : Nat)
  | hbm_store (id : Nat)
  | sram_load (id : Nat)
  | sram_store (id : Nat)
  | compute (id : Nat)
  | recompute (id : Nat)
  | free_reg (id : Nat)
  | free_sram (id : Nat)
  deriving Repr, BEq, DecidableEq

structure HierNodeSpec where
  id : Nat
  deps : List Nat
  size : Nat
  recomputeCost : Nat
  isInput : Bool
  isOutput : Bool
  deriving Repr, BEq, DecidableEq

structure HierDAGSpec where
  numNodes : Nat
  regCapacity : Nat
  sramCapacity : Nat
  allowRecompute : Bool
  maxInstrs : Nat
  wHbm : Nat
  wSram : Nat
  wRemat : Nat
  nodes : List HierNodeSpec
  deriving Repr, BEq, DecidableEq

structure HierState where
  inHbm : List Nat
  inSram : List Nat
  inReg : List Nat
  computed : List Nat
  storedOutputs : List Nat
  hbmBytes : Nat
  sramBytes : Nat
  recomputeOps : Nat
  deriving Repr, BEq, DecidableEq

/-- Lookup tensor size (bytes/tiles) of node `id` (0 if out of bounds). -/
def nodeSize (spec : HierDAGSpec) (id : Nat) : Nat :=
  match spec.nodes[id]? with
  | some n => n.size
  | none => 0

/-- Total bytes/tiles occupied by a list of resident node IDs. -/
def tierBytes (spec : HierDAGSpec) : List Nat → Nat
  | [] => 0
  | x :: xs => nodeSize spec x + tierBytes spec xs

/-- Initial HBM contains every input node ID. -/
def initHbm (nodes : List HierNodeSpec) : List Nat :=
  (nodes.filter (fun n => n.isInput)).map (fun n => n.id)

/-- Initial execution state: inputs in HBM, empty SRAM & Registers, zero cost. -/
def initHierState (spec : HierDAGSpec) : HierState :=
  { inHbm := initHbm spec.nodes
    inSram := []
    inReg := []
    computed := []
    storedOutputs := []
    hbmBytes := 0
    sramBytes := 0
    recomputeOps := 0 }

/-- Frozen integer unit cost across all three hierarchy tiers + recomputation. -/
def hierTotalCost (spec : HierDAGSpec) (st : HierState) : Nat :=
  spec.wHbm * st.hbmBytes + spec.wSram * st.sramBytes + spec.wRemat * st.recomputeOps

private def addUnique (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

/-- Single-step executable transition for `hier_schedule`. -/
def hierStep (spec : HierDAGSpec) (st : HierState) (instr : HierInstr) : Option HierState :=
  match instr with
  | .hbm_load id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) &&
         st.inHbm.contains id &&
         !(st.inSram.contains id) &&
         decide (tierBytes spec st.inSram + node.size ≤ spec.sramCapacity) then
        some {
          st with
          inSram := id :: st.inSram
          hbmBytes := st.hbmBytes + node.size
        }
      else none
  | .hbm_store id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) && st.inSram.contains id then
        some {
          st with
          inHbm := addUnique st.inHbm id
          storedOutputs := addUnique st.storedOutputs id
          hbmBytes := st.hbmBytes + node.size
        }
      else none
  | .sram_load id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) &&
         st.inSram.contains id &&
         !(st.inReg.contains id) &&
         decide (tierBytes spec st.inReg + node.size ≤ spec.regCapacity) then
        some {
          st with
          inReg := id :: st.inReg
          sramBytes := st.sramBytes + node.size
        }
      else none
  | .sram_store id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) &&
         st.inReg.contains id &&
         !(st.inSram.contains id) &&
         decide (tierBytes spec st.inSram + node.size ≤ spec.sramCapacity) then
        some {
          st with
          inSram := id :: st.inSram
          sramBytes := st.sramBytes + node.size
        }
      else none
  | .compute id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if (node.id == id) &&
         !node.isInput &&
         !(st.computed.contains id) &&
         !(st.inReg.contains id) &&
         decide (tierBytes spec st.inReg + node.size ≤ spec.regCapacity) &&
         node.deps.all (fun d => st.inReg.contains d) then
        some {
          st with
          inReg := id :: st.inReg
          computed := id :: st.computed
        }
      else none
  | .recompute id =>
    match spec.nodes[id]? with
    | none => none
    | some node =>
      if spec.allowRecompute &&
         (node.id == id) &&
         !node.isInput &&
         st.computed.contains id &&
         !(st.inReg.contains id) &&
         decide (tierBytes spec st.inReg + node.size ≤ spec.regCapacity) &&
         node.deps.all (fun d => st.inReg.contains d) then
        some {
          st with
          inReg := id :: st.inReg
          recomputeOps := st.recomputeOps + node.recomputeCost
        }
      else none
  | .free_reg id =>
    if decide (id < spec.numNodes) && st.inReg.contains id then
      some { st with inReg := st.inReg.erase id }
    else none
  | .free_sram id =>
    if decide (id < spec.numNodes) && st.inSram.contains id then
      some { st with inSram := st.inSram.erase id }
    else none

/-- Execute a full 3-tier hierarchy instruction trace. -/
def runHierSchedule (spec : HierDAGSpec) (st : HierState) : List HierInstr → Option HierState
  | [] => some st
  | instr :: rest =>
    match hierStep spec st instr with
    | none => none
    | some st' => runHierSchedule spec st' rest

/-- Well-formed acyclic 3-tier DAG specification check. -/
def validHierSpec (spec : HierDAGSpec) : Bool :=
  decide (1 ≤ spec.regCapacity) &&
  decide (spec.regCapacity ≤ spec.sramCapacity) &&
  decide (spec.sramCapacity ≤ 4096) &&
  (spec.nodes.length == spec.numNodes) &&
  (List.range spec.numNodes).all (fun i =>
    match spec.nodes[i]? with
    | none => false
    | some node =>
      (node.id == i) &&
      decide (1 ≤ node.size) &&
      decide (node.size ≤ spec.sramCapacity) &&
      node.deps.all (fun d => decide (d < i)))

/-- Master executable verifier for `CoupledHierarchySchedule`. -/
def checkHierSchedule
    (spec : HierDAGSpec)
    (instrs : List HierInstr)
    (expectedCost : Nat) : Bool :=
  validHierSpec spec &&
  decide (1 ≤ instrs.length) &&
  decide (instrs.length ≤ spec.maxInstrs) &&
  match runHierSchedule spec (initHierState spec) instrs with
  | none => false
  | some finalSt =>
    spec.nodes.all (fun node =>
      if node.isOutput then finalSt.storedOutputs.contains node.id else true) &&
    (hierTotalCost spec finalSt == expectedCost)

-- ============================================================================
-- Inductive Trace Specification & Master Soundness Theorem
-- ============================================================================

inductive ValidHierStep (spec : HierDAGSpec) : HierState → HierInstr → HierState → Prop where
  | hbm_load {st : HierState} {id : Nat} {node : HierNodeSpec} :
      spec.nodes[id]? = some node → node.id = id →
      id ∈ st.inHbm → id ∉ st.inSram →
      tierBytes spec st.inSram + node.size ≤ spec.sramCapacity →
      ValidHierStep spec st (.hbm_load id) {
        st with inSram := id :: st.inSram, hbmBytes := st.hbmBytes + node.size
      }
  | hbm_store {st : HierState} {id : Nat} {node : HierNodeSpec} :
      spec.nodes[id]? = some node → node.id = id →
      id ∈ st.inSram →
      ValidHierStep spec st (.hbm_store id) {
        st with
        inHbm := addUnique st.inHbm id
        storedOutputs := addUnique st.storedOutputs id
        hbmBytes := st.hbmBytes + node.size
      }
  | sram_load {st : HierState} {id : Nat} {node : HierNodeSpec} :
      spec.nodes[id]? = some node → node.id = id →
      id ∈ st.inSram → id ∉ st.inReg →
      tierBytes spec st.inReg + node.size ≤ spec.regCapacity →
      ValidHierStep spec st (.sram_load id) {
        st with inReg := id :: st.inReg, sramBytes := st.sramBytes + node.size
      }
  | sram_store {st : HierState} {id : Nat} {node : HierNodeSpec} :
      spec.nodes[id]? = some node → node.id = id →
      id ∈ st.inReg → id ∉ st.inSram →
      tierBytes spec st.inSram + node.size ≤ spec.sramCapacity →
      ValidHierStep spec st (.sram_store id) {
        st with inSram := id :: st.inSram, sramBytes := st.sramBytes + node.size
      }
  | compute {st : HierState} {id : Nat} {node : HierNodeSpec} :
      spec.nodes[id]? = some node → node.id = id →
      node.isInput = false → id ∉ st.computed → id ∉ st.inReg →
      tierBytes spec st.inReg + node.size ≤ spec.regCapacity →
      (∀ d ∈ node.deps, d ∈ st.inReg) →
      ValidHierStep spec st (.compute id) {
        st with inReg := id :: st.inReg, computed := id :: st.computed
      }
  | recompute {st : HierState} {id : Nat} {node : HierNodeSpec} :
      spec.allowRecompute = true →
      spec.nodes[id]? = some node → node.id = id →
      node.isInput = false → id ∈ st.computed → id ∉ st.inReg →
      tierBytes spec st.inReg + node.size ≤ spec.regCapacity →
      (∀ d ∈ node.deps, d ∈ st.inReg) →
      ValidHierStep spec st (.recompute id) {
        st with inReg := id :: st.inReg, recomputeOps := st.recomputeOps + node.recomputeCost
      }
  | free_reg {st : HierState} {id : Nat} :
      id < spec.numNodes → id ∈ st.inReg →
      ValidHierStep spec st (.free_reg id) { st with inReg := st.inReg.erase id }
  | free_sram {st : HierState} {id : Nat} :
      id < spec.numNodes → id ∈ st.inSram →
      ValidHierStep spec st (.free_sram id) { st with inSram := st.inSram.erase id }

/-- Complete verified 3-tier execution trace enforcing Register & SRAM uniqueness
    and byte-capacity limits at EVERY intermediate step, plus `storedOutputs ⊆ inHbm`. -/
inductive ValidHierTrace (spec : HierDAGSpec) : HierState → List HierInstr → HierState → Prop where
  | nil {st : HierState} :
      st.inReg.Nodup →
      tierBytes spec st.inReg ≤ spec.regCapacity →
      st.inSram.Nodup →
      tierBytes spec st.inSram ≤ spec.sramCapacity →
      ValidHierTrace spec st [] st
  | cons {st st' stFinal : HierState} {instr : HierInstr} {rest : List HierInstr} :
      st.inReg.Nodup →
      tierBytes spec st.inReg ≤ spec.regCapacity →
      st.inSram.Nodup →
      tierBytes spec st.inSram ≤ spec.sramCapacity →
      ValidHierStep spec st instr st' →
      ValidHierTrace spec st' rest stFinal →
      ValidHierTrace spec st (instr :: rest) stFinal

private theorem contains_iff_mem_nat (xs : List Nat) (a : Nat) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (a == x)
    · have hne : a ≠ x := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [hne, false_or]; exact ih
    · have heq : a = x := eq_of_beq h
      simp [heq]

private theorem mem_addUnique_iff (xs : List Nat) (x a : Nat) :
    a ∈ addUnique xs x ↔ a = x ∨ a ∈ xs := by
  unfold addUnique
  split
  · rename_i hc
    have hx : x ∈ xs := (contains_iff_mem_nat xs x).mp hc
    constructor
    · intro ha; exact Or.inr ha
    · intro h; rcases h with rfl | ha <;> assumption
  · simp [List.mem_cons]

private theorem tierBytes_erase_le (spec : HierDAGSpec) (xs : List Nat) (id : Nat) :
    tierBytes spec (xs.erase id) ≤ tierBytes spec xs := by
  induction xs with
  | nil => simp [tierBytes]
  | cons x xs ih =>
    simp only [List.erase_cons]
    split
    · simp only [tierBytes]; omega
    · simp only [tierBytes]; omega

private theorem hierStep_sound (spec : HierDAGSpec) (st st' : HierState) (instr : HierInstr)
    (hndR : st.inReg.Nodup) (hcapR : tierBytes spec st.inReg ≤ spec.regCapacity)
    (hndS : st.inSram.Nodup) (hcapS : tierBytes spec st.inSram ≤ spec.sramCapacity)
    (hSub : ∀ x ∈ st.storedOutputs, x ∈ st.inHbm)
    (hstep : hierStep spec st instr = some st') :
    ValidHierStep spec st instr st' ∧
    st'.inReg.Nodup ∧
    tierBytes spec st'.inReg ≤ spec.regCapacity ∧
    st'.inSram.Nodup ∧
    tierBytes spec st'.inSram ≤ spec.sramCapacity ∧
    (∀ x ∈ st'.storedOutputs, x ∈ st'.inHbm) ∧
    (spec.allowRecompute = false → st'.recomputeOps = st.recomputeOps) := by
  cases instr with
  | hbm_load id =>
    simp only [hierStep] at hstep
    cases hn : spec.nodes[id]? with
    | none => rw [hn] at hstep; cases hstep
    | some node =>
      simp only [hn] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hnid, hinh⟩, hnotS⟩, hbytes⟩
        have hnotS' : id ∉ st.inSram := fun hin => by
          have := (contains_iff_mem_nat _ _).mpr hin; rw [this] at hnotS; cases hnotS
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hn]
        have hcapS' : tierBytes spec (id :: st.inSram) ≤ spec.sramCapacity := by
          simp only [tierBytes, hns]; omega
        exact ⟨ValidHierStep.hbm_load hn hnid ((contains_iff_mem_nat _ _).mp hinh) hnotS' hbytes,
          hndR, hcapR, List.nodup_cons.mpr ⟨hnotS', hndS⟩, hcapS', hSub, fun _ => rfl⟩
      · cases hstep
  | hbm_store id =>
    simp only [hierStep] at hstep
    cases hn : spec.nodes[id]? with
    | none => rw [hn] at hstep; cases hstep
    | some node =>
      simp only [hn] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hinS : id ∈ st.inSram := (contains_iff_mem_nat _ _).mp hcond.2
        have hSub' : ∀ x ∈ addUnique st.storedOutputs id, x ∈ addUnique st.inHbm id := by
          intro x hx
          rw [mem_addUnique_iff] at hx ⊢
          rcases hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (hSub x hx')
        exact ⟨ValidHierStep.hbm_store hn hcond.1 hinS, hndR, hcapR, hndS, hcapS, hSub', fun _ => rfl⟩
      · cases hstep
  | sram_load id =>
    simp only [hierStep] at hstep
    cases hn : spec.nodes[id]? with
    | none => rw [hn] at hstep; cases hstep
    | some node =>
      simp only [hn] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hnid, hinS⟩, hnotR⟩, hbytes⟩
        have hnotR' : id ∉ st.inReg := fun hin => by
          have := (contains_iff_mem_nat _ _).mpr hin; rw [this] at hnotR; cases hnotR
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hn]
        have hcapR' : tierBytes spec (id :: st.inReg) ≤ spec.regCapacity := by
          simp only [tierBytes, hns]; omega
        exact ⟨ValidHierStep.sram_load hn hnid ((contains_iff_mem_nat _ _).mp hinS) hnotR' hbytes,
          List.nodup_cons.mpr ⟨hnotR', hndR⟩, hcapR', hndS, hcapS, hSub, fun _ => rfl⟩
      · cases hstep
  | sram_store id =>
    simp only [hierStep] at hstep
    cases hn : spec.nodes[id]? with
    | none => rw [hn] at hstep; cases hstep
    | some node =>
      simp only [hn] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hnid, hinR⟩, hnotS⟩, hbytes⟩
        have hnotS' : id ∉ st.inSram := fun hin => by
          have := (contains_iff_mem_nat _ _).mpr hin; rw [this] at hnotS; cases hnotS
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hn]
        have hcapS' : tierBytes spec (id :: st.inSram) ≤ spec.sramCapacity := by
          simp only [tierBytes, hns]; omega
        exact ⟨ValidHierStep.sram_store hn hnid ((contains_iff_mem_nat _ _).mp hinR) hnotS' hbytes,
          hndR, hcapR, List.nodup_cons.mpr ⟨hnotS', hndS⟩, hcapS', hSub, fun _ => rfl⟩
      · cases hstep
  | compute id =>
    simp only [hierStep] at hstep
    cases hn : spec.nodes[id]? with
    | none => rw [hn] at hstep; cases hstep
    | some node =>
      simp only [hn] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
          List.all_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hnid, hnotIn⟩, hnotC⟩, hnotR⟩, hbytes⟩, hdeps⟩
        have hnotC' : id ∉ st.computed := fun hin => by
          have := (contains_iff_mem_nat _ _).mpr hin; rw [this] at hnotC; cases hnotC
        have hnotR' : id ∉ st.inReg := fun hin => by
          have := (contains_iff_mem_nat _ _).mpr hin; rw [this] at hnotR; cases hnotR
        have hdeps' : ∀ d ∈ node.deps, d ∈ st.inReg :=
          fun d hd => (contains_iff_mem_nat _ _).mp (hdeps d hd)
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hn]
        have hcapR' : tierBytes spec (id :: st.inReg) ≤ spec.regCapacity := by
          simp only [tierBytes, hns]; omega
        exact ⟨ValidHierStep.compute hn hnid hnotIn hnotC' hnotR' hbytes hdeps',
          List.nodup_cons.mpr ⟨hnotR', hndR⟩, hcapR', hndS, hcapS, hSub, fun _ => rfl⟩
      · cases hstep
  | recompute id =>
    simp only [hierStep] at hstep
    cases hn : spec.nodes[id]? with
    | none => rw [hn] at hstep; cases hstep
    | some node =>
      simp only [hn] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
          List.all_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hallow, hnid⟩, hnotIn⟩, hcomp⟩, hnotR⟩, hbytes⟩, hdeps⟩
        have hnotR' : id ∉ st.inReg := fun hin => by
          have := (contains_iff_mem_nat _ _).mpr hin; rw [this] at hnotR; cases hnotR
        have hdeps' : ∀ d ∈ node.deps, d ∈ st.inReg :=
          fun d hd => (contains_iff_mem_nat _ _).mp (hdeps d hd)
        have hns : nodeSize spec id = node.size := by simp [nodeSize, hn]
        have hcapR' : tierBytes spec (id :: st.inReg) ≤ spec.regCapacity := by
          simp only [tierBytes, hns]; omega
        exact ⟨ValidHierStep.recompute hallow hn hnid hnotIn ((contains_iff_mem_nat _ _).mp hcomp) hnotR' hbytes hdeps',
          List.nodup_cons.mpr ⟨hnotR', hndR⟩, hcapR', hndS, hcapS, hSub,
          fun hno => by rw [hno] at hallow; cases hallow⟩
      · cases hstep
  | free_reg id =>
    simp only [hierStep] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ValidHierStep.free_reg hcond.1 ((contains_iff_mem_nat _ _).mp hcond.2),
        hndR.erase id, Nat.le_trans (tierBytes_erase_le spec st.inReg id) hcapR,
        hndS, hcapS, hSub, fun _ => rfl⟩
    · cases hstep
  | free_sram id =>
    simp only [hierStep] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ValidHierStep.free_sram hcond.1 ((contains_iff_mem_nat _ _).mp hcond.2),
        hndR, hcapR, hndS.erase id, Nat.le_trans (tierBytes_erase_le spec st.inSram id) hcapS,
        hSub, fun _ => rfl⟩
    · cases hstep

private theorem runHierSchedule_sound (spec : HierDAGSpec) (instrs : List HierInstr)
    (st : HierState)
    (hndR : st.inReg.Nodup) (hcapR : tierBytes spec st.inReg ≤ spec.regCapacity)
    (hndS : st.inSram.Nodup) (hcapS : tierBytes spec st.inSram ≤ spec.sramCapacity)
    (hSub : ∀ x ∈ st.storedOutputs, x ∈ st.inHbm) :
    ∀ finalSt, runHierSchedule spec st instrs = some finalSt →
      ValidHierTrace spec st instrs finalSt ∧
      (∀ x ∈ finalSt.storedOutputs, x ∈ finalSt.inHbm) ∧
      (spec.allowRecompute = false → finalSt.recomputeOps = st.recomputeOps) := by
  induction instrs generalizing st with
  | nil =>
    intro finalSt hrun
    simp only [runHierSchedule, Option.some.injEq] at hrun; subst hrun
    exact ⟨ValidHierTrace.nil hndR hcapR hndS hcapS, hSub, fun _ => rfl⟩
  | cons instr rest ih =>
    intro finalSt hrun
    simp only [runHierSchedule] at hrun
    cases hst' : hierStep spec st instr with
    | none => rw [hst'] at hrun; cases hrun
    | some st' =>
      rw [hst'] at hrun
      obtain ⟨hstep, hndR', hcapR', hndS', hcapS', hSub', hrec1⟩ :=
        hierStep_sound spec st st' instr hndR hcapR hndS hcapS hSub hst'
      obtain ⟨htrace, hSubF, hrec2⟩ := ih st' hndR' hcapR' hndS' hcapS' hSub' finalSt hrun
      exact ⟨ValidHierTrace.cons hndR hcapR hndS hcapS hstep htrace, hSubF,
        fun hno => by rw [hrec2 hno, hrec1 hno]⟩

/-- **Master Soundness Theorem (`checkHierSchedule_sound`)**:
    Acceptance proves:
    1. Valid acyclic 3-tier spec (`1 ≤ regCapacity ≤ sramCapacity ≤ 4096`, `1 ≤ instrs.length ≤ maxInstrs`).
    2. Complete verified trace `ValidHierTrace` enforcing both Register and SRAM
       uniqueness and byte-capacity limits at EVERY step, exact dependency residency
       in Registers on every `compute`/`recompute`, and zero recomputation when
       `allowRecompute = false`.
    3. Every output node (`node.isOutput = true`) is stored in HBM by completion.
    4. Exact frozen integer unit cost `wHbm * hbmBytes + wSram * sramBytes + wRemat * recomputeOps = expectedCost`. -/
theorem checkHierSchedule_sound
    (spec : HierDAGSpec)
    (instrs : List HierInstr)
    (expectedCost : Nat)
    (h : checkHierSchedule spec instrs expectedCost = true) :
    validHierSpec spec = true ∧
    1 ≤ instrs.length ∧
    instrs.length ≤ spec.maxInstrs ∧
    (∃ finalSt,
      ValidHierTrace spec (initHierState spec) instrs finalSt ∧
      (spec.allowRecompute = false → finalSt.recomputeOps = 0) ∧
      (∀ node ∈ spec.nodes, node.isOutput = true →
        node.id ∈ finalSt.storedOutputs ∧ node.id ∈ finalSt.inHbm) ∧
      hierTotalCost spec finalSt = expectedCost) := by
  simp only [checkHierSchedule, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hvspec, hlen1⟩, hlenMax⟩, hmatch⟩
  cases hrun : runHierSchedule spec (initHierState spec) instrs with
  | none => rw [hrun] at hmatch; cases hmatch
  | some finalSt =>
    rw [hrun] at hmatch
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨houts, hcost⟩
    obtain ⟨htrace, hSubF, hnorec⟩ :=
      runHierSchedule_sound spec instrs (initHierState spec)
        List.nodup_nil (Nat.zero_le _) List.nodup_nil (Nat.zero_le _)
        (fun _ hx => by simp [initHierState] at hx) finalSt hrun
    refine ⟨hvspec, hlen1, hlenMax, finalSt, htrace, ?_, ?_, hcost⟩
    · intro hno; simpa [initHierState] using hnorec hno
    · intro node hmem hisOut
      have hchk := houts node hmem
      simp only [hisOut, ↓reduceIte] at hchk
      have hst : node.id ∈ finalSt.storedOutputs := (contains_iff_mem_nat _ _).mp hchk
      exact ⟨hst, hSubF node.id hst⟩

end RaceToZero.Families.CoupledHierarchySchedule
