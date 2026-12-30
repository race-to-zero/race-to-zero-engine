-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.FusionRematDAG

/-!
# Formal Weighted Hong-Kung / Cut-Capacity Pebbling Lower Bounds (`PebblingLowerBound`)

Pure core Lean 4.14.0 declarative lower-bound certificate checker proving exact
byte-weighted HBM IO + rematerialization cost lower bounds under bounded SRAM
capacity `spec.capacity`, matching `RaceToZero.Families.FusionRematDAG`.

Four rigorously proved, composable mechanisms in `PebblingCutCert`:
1. **Compulsory Input Load Cut (`requiredInputs`)**: distinct input nodes that
   are either outputs or dependencies of required non-input outputs must each be
   loaded from slow memory at least once (`loadedBytes ≥ ∑ size`).
2. **Compulsory Output Store Cut (`requiredOutputs`)**: distinct output nodes
   must each be stored to slow memory at least once (`storedBytes ≥ ∑ size`).
3. **Weighted Hong-Kung S-Partition Epoch Dual (`epochTargets`, `boundaryInputs`,
   `edgeFlow`, `minDemandK`, `maxSupplyC`, `sMax`, `minEpochs`)**: polynomial-time
   checkable LP-dual packing certificate guaranteeing that in ANY execution epoch
   loading at most `M = spec.capacity` bytes, at most `sMax` target outputs can
   be computed (`2 * C * M < K * (sMax + 1)`). Splitting any valid trace at
   overflowing loads proves `loadedBytes ≥ (minEpochs - 1) * (M + 1)`.
4. **Disjoint Spill-Pair Eviction-Reload Barriers (`spillPairs`)**: pairwise
   distinct non-input non-output intermediate pairs `(x, y)` feeding an output
   `o` such that neither can stay resident while the other is computed
   (`bytes(dedup(x :: x.deps)) + y.size > M` and `bytes(dedup(y :: y.deps)) + x.size > M`).
   Whichever is computed first must be evicted before the second is computed and
   later either stored+loaded (cost `(loadUnitCost + storeUnitCost) * size`) OR
   recomputed (cost `recomputeCost`, impossible when `allowRecompute = false`).

Scope tag (`PebblingCertScope`):
- `full_contract`: holds over ALL valid `FusionRematDAG` traces (including
  arbitrary `allowRecompute = true` schedules).
- `restricted_no_recompute`: explicitly scoped to `spec.allowRecompute = false`
  (never generalizes to rematerializing schedules).

ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, standard
axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace RaceToZero.Families.PebblingLowerBound

open RaceToZero.Families.FusionRematDAG

/-- Explicit scope tag matching `checkers/lower_bounds.py` semantics. -/
inductive PebblingCertScope where
  | full_contract
  | restricted_no_recompute
  deriving Repr, BEq, DecidableEq

/-- Disjoint eviction-reload spill barrier pair `(x, y)` required by output `outId`. -/
structure SpillPair where
  x : Nat
  y : Nat
  outId : Nat
  deriving Repr, BEq, DecidableEq

/-- Declarative weighted Hong-Kung / cut-capacity pebbling certificate. -/
structure PebblingCutCert where
  scope : PebblingCertScope
  requiredInputs : List Nat
  requiredOutputs : List Nat
  epochTargets : List Nat
  boundaryInputs : List Nat
  /-- Triples `(targetV, boundaryInputD, flowWeight)`. -/
  edgeFlow : List (Nat × Nat × Nat)
  minDemandK : Nat
  maxSupplyC : Nat
  sMax : Nat
  minEpochs : Nat
  spillPairs : List SpillPair
  deriving Repr, BEq, DecidableEq

/-- Lookup node `recomputeCost` (0 if out of bounds). -/
def nodeRecomputeCost (spec : FusionDAGSpec) (id : Nat) : Nat :=
  match spec.nodes[id]? with
  | some n => n.recomputeCost
  | none => 0

/-- Check whether `id` is marked `isInput = true`. -/
def isInputNode (spec : FusionDAGSpec) (id : Nat) : Bool :=
  match spec.nodes[id]? with
  | some n => n.isInput
  | none => false

/-- Sum of `nodeSize spec` over a list of node IDs. -/
def sumSizes (spec : FusionDAGSpec) : List Nat → Nat
  | [] => 0
  | x :: xs => nodeSize spec x + sumSizes spec xs

/-- Deduplicate a `List Nat` preserving last occurrence. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.contains x then rest else x :: rest

/-- Boolean Nodup check on `List Nat`. -/
def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

/-- Outgoing dual flow sum from target node `v`. -/
def outFlowSum (edgeFlow : List (Nat × Nat × Nat)) (v : Nat) : Nat :=
  match edgeFlow with
  | [] => 0
  | e :: rest => (if e.1 == v then e.2.2 else 0) + outFlowSum rest v

/-- Incoming dual flow sum into boundary input `d`. -/
def inFlowSum (edgeFlow : List (Nat × Nat × Nat)) (d : Nat) : Nat :=
  match edgeFlow with
  | [] => 0
  | e :: rest => (if e.2.1 == d then e.2.2 else 0) + inFlowSum rest d

/-- Total flow weight in a list of flow edges. -/
private def totalFlowWeight (edgeFlow : List (Nat × Nat × Nat)) : Nat :=
  match edgeFlow with
  | [] => 0
  | e :: rest => e.2.2 + totalFlowWeight rest

/-- Minimum unavoidable extra cost forced by a single spill node `id`. -/
def spillNodeCost (spec : FusionDAGSpec) (id : Nat) : Nat :=
  let ioCost := (spec.loadUnitCost + spec.storeUnitCost) * nodeSize spec id
  if spec.allowRecompute then Nat.min ioCost (nodeRecomputeCost spec id) else ioCost

/-- Minimum unavoidable extra cost forced by a spill pair `(x, y)`. -/
def spillPairCost (spec : FusionDAGSpec) (p : SpillPair) : Nat :=
  Nat.min (spillNodeCost spec p.x) (spillNodeCost spec p.y)

/-- Sum of spill-pair extra costs across all declared disjoint spill pairs. -/
def totalSpillCost (spec : FusionDAGSpec) : List SpillPair → Nat
  | [] => 0
  | p :: ps => spillPairCost spec p + totalSpillCost spec ps

/-- All node IDs referenced across `spillPairs`. -/
def spillPairIds : List SpillPair → List Nat
  | [] => []
  | p :: ps => p.x :: p.y :: spillPairIds ps

/-- Check a single spill pair barrier condition. -/
def checkSpillPair (spec : FusionDAGSpec) (p : SpillPair) : Bool :=
  match spec.nodes[p.x]?, spec.nodes[p.y]?, spec.nodes[p.outId]? with
  | some nx, some ny, some no =>
    (p.x != p.y) &&
    (nx.id == p.x) && (ny.id == p.y) && (no.id == p.outId) &&
    !nx.isInput && !nx.isOutput &&
    !ny.isInput && !ny.isOutput &&
    no.isOutput && !no.isInput &&
    !(nx.deps.contains p.y) && !(ny.deps.contains p.x) &&
    no.deps.contains p.x && no.deps.contains p.y &&
    decide (sumSizes spec (dedupNat (p.x :: nx.deps)) + ny.size > spec.capacity) &&
    decide (sumSizes spec (dedupNat (p.y :: ny.deps)) + nx.size > spec.capacity)
  | _, _, _ => false

/-- Check the Hong-Kung S-partition epoch dual packing conditions. -/
def checkEpochDual (spec : FusionDAGSpec) (cert : PebblingCutCert) : Bool :=
  if cert.epochTargets.isEmpty then
    cert.minEpochs == 0
  else
    nodupBool cert.epochTargets &&
    nodupBool cert.boundaryInputs &&
    decide (1 ≤ cert.minDemandK) &&
    decide (1 ≤ cert.maxSupplyC) &&
    decide (1 ≤ cert.sMax) &&
    decide (1 ≤ cert.minEpochs) &&
    cert.epochTargets.all (fun v =>
      match spec.nodes[v]? with
      | some n => (n.id == v) && n.isOutput && !n.isInput
      | none => false) &&
    cert.boundaryInputs.all (fun d =>
      match spec.nodes[d]? with
      | some n => (n.id == d) && n.isInput
      | none => false) &&
    cert.edgeFlow.all (fun e =>
      cert.epochTargets.contains e.1 &&
      cert.boundaryInputs.contains e.2.1 &&
      match spec.nodes[e.1]? with
      | some n => n.deps.contains e.2.1
      | none => false) &&
    cert.epochTargets.all (fun v => decide (cert.minDemandK ≤ outFlowSum cert.edgeFlow v)) &&
    cert.boundaryInputs.all (fun d => decide (inFlowSum cert.edgeFlow d ≤ cert.maxSupplyC * nodeSize spec d)) &&
    decide (2 * cert.maxSupplyC * spec.capacity < cert.minDemandK * (cert.sMax + 1)) &&
    decide ((cert.minEpochs - 1) * cert.sMax < cert.epochTargets.length)

/-- Check that an input node `d` is genuinely required (either itself an output
    or a direct dependency of some non-input output node). -/
def inputRequired (spec : FusionDAGSpec) (d : Nat) : Bool :=
  match spec.nodes[d]? with
  | none => false
  | some nd =>
    (nd.id == d) && nd.isInput &&
    (nd.isOutput || spec.nodes.any (fun u => u.isOutput && !u.isInput && u.deps.contains d))

/-- Decidable lower bound implied by a verified `PebblingCutCert`. -/
def certImpliedLB (spec : FusionDAGSpec) (cert : PebblingCutCert) : Nat :=
  let compLoad := sumSizes spec cert.requiredInputs
  let compStore := sumSizes spec cert.requiredOutputs
  let spillLB := totalSpillCost spec cert.spillPairs
  let epochLoad := (cert.minEpochs - 1) * (spec.capacity + 1)
  let baseLB := spec.loadUnitCost * compLoad + spec.storeUnitCost * compStore + spillLB
  let epochLB := spec.loadUnitCost * epochLoad + spec.storeUnitCost * compStore
  Nat.max baseLB epochLB

/-- Master decidable checker for `PebblingCutCert`. -/
def checkPebblingCutCert (spec : FusionDAGSpec) (cert : PebblingCutCert) (expectedLB : Nat) : Bool :=
  validFusionSpec spec &&
  (match cert.scope with
   | .full_contract => true
   | .restricted_no_recompute => !spec.allowRecompute) &&
  nodupBool cert.requiredInputs &&
  nodupBool cert.requiredOutputs &&
  nodupBool (spillPairIds cert.spillPairs) &&
  cert.requiredInputs.all (fun d => inputRequired spec d) &&
  cert.requiredOutputs.all (fun o =>
    match spec.nodes[o]? with
    | some n => (n.id == o) && n.isOutput
    | none => false) &&
  cert.spillPairs.all (fun p => checkSpillPair spec p) &&
  checkEpochDual spec cert &&
  decide (expectedLB ≤ certImpliedLB spec cert)

-- ============================================================================
-- Helper Lemmas
-- ============================================================================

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

private theorem nodupBool_sound {xs : List Nat} (h : nodupBool xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hin => by
      have := (contains_iff_mem xs x).mpr hin
      rw [this] at h; cases h.1
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

private theorem mem_dedupNat_iff (xs : List Nat) (a : Nat) :
    a ∈ dedupNat xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split
    · rename_i hc
      have hxin : x ∈ dedupNat xs := (contains_iff_mem _ _).mp hc
      constructor
      · intro h; exact List.mem_cons_of_mem _ (ih.mp h)
      · intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact hxin
        · exact ih.mpr h'
    · simp only [List.mem_cons, ih]

private theorem nodup_dedupNat (xs : List Nat) : (dedupNat xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [dedupNat]
    split
    · exact ih
    · rename_i hc
      exact List.nodup_cons.mpr ⟨fun hin => hc ((contains_iff_mem _ _).mpr hin), ih⟩

private theorem sumSizes_dedupNat_le (spec : FusionDAGSpec) (xs : List Nat) :
    sumSizes spec (dedupNat xs) ≤ sumSizes spec xs := by
  induction xs with
  | nil => simp [dedupNat, sumSizes]
  | cons x xs ih =>
    simp only [dedupNat, sumSizes]
    split
    · omega
    · simp only [sumSizes]; omega

private theorem ne_of_mem_erase_nodup {a b : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (h : a ∈ xs.erase b) : a ≠ b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotx, hnd'⟩
    simp only [List.erase_cons] at h
    by_cases heq : x = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      exact fun hab => hnotx (hab ▸ h)
    · have hbf : (x == b) = false := by
        cases hb : (x == b) with | false => rfl | true => exact absurd (eq_of_beq hb) heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hr
      · exact heq
      · exact ih hnd' hr

private theorem sumSizes_append (spec : FusionDAGSpec) (xs ys : List Nat) :
    sumSizes spec (xs ++ ys) = sumSizes spec xs + sumSizes spec ys := by
  induction xs with
  | nil => simp [sumSizes]
  | cons x xs ih =>
    change nodeSize spec x + sumSizes spec (xs ++ ys) = (nodeSize spec x + sumSizes spec xs) + sumSizes spec ys
    rw [ih]; omega

private theorem sumSizes_eq_residentBytes (spec : FusionDAGSpec) (xs : List Nat) :
    sumSizes spec xs = residentBytes spec xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumSizes, residentBytes, ih]

private theorem sumSizes_erase_add (spec : FusionDAGSpec) (xs : List Nat) (a : Nat) (hmem : a ∈ xs) :
    nodeSize spec a + sumSizes spec (xs.erase a) = sumSizes spec xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.erase_cons]
    split
    · rename_i heq
      have hax : x = a := by simpa using heq
      subst hax
      simp [sumSizes]
    · rename_i hne
      have hax : x ≠ a := fun h => hne (by simpa using h)
      have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl hax
        · exact h'
      simp only [sumSizes]
      have hrec := ih hmem'
      omega

private theorem sumSizes_le_of_nodup_subset (spec : FusionDAGSpec) (xs ys : List Nat)
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    sumSizes spec xs ≤ sumSizes spec ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    have hxmem : x ∈ ys := hsub x (List.mem_cons_self _ _)
    have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have hax : a ≠ x := fun h => hnot (h ▸ ha)
      exact (List.mem_erase_of_ne hax).mpr (hsub a (List.mem_cons_of_mem _ ha))
    have hrec := ih (ys.erase x) hnd' hsub'
    have heq := sumSizes_erase_add spec ys x hxmem
    simp only [sumSizes]
    omega

private theorem nodup_length_le_of_subset (xs ys : List Nat)
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    have hx : x ∈ ys := hsub x (List.mem_cons_self _ _)
    have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have hax : a ≠ x := fun h => hnot (h ▸ ha)
      exact (List.mem_erase_of_ne hax).mpr (hsub a (List.mem_cons_of_mem _ ha))
    have hrec := ih (ys.erase x) hnd' hsub'
    have hlen := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem nodeSize_eq_of_getElem? (spec : FusionDAGSpec) (id : Nat) (n : FusionNodeSpec)
    (h : spec.nodes[id]? = some n) : nodeSize spec id = n.size := by
  simp [nodeSize, h]

private theorem addUnique_mem_iff (xs : List Nat) (x a : Nat) :
    a ∈ (if xs.contains x then xs else x :: xs) ↔ a = x ∨ a ∈ xs := by
  split
  · rename_i hc
    have hxin : x ∈ xs := (contains_iff_mem xs x).mp hc
    constructor
    · intro h; exact Or.inr h
    · rintro (rfl | h)
      · exact hxin
      · exact h
  · simp [List.mem_cons]

private theorem mem_initSlowMem_iff (nodes : List FusionNodeSpec) (id : Nat) :
    id ∈ initSlowMem nodes ↔ ∃ n ∈ nodes, n.isInput = true ∧ n.id = id := by
  simp only [initSlowMem, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨n, ⟨hm, hi⟩, hid⟩; exact ⟨n, hm, hi, hid⟩
  · rintro ⟨n, hm, hi, hid⟩; exact ⟨n, ⟨hm, hi⟩, hid⟩

private theorem not_mem_initSlowMem_of_noninput (spec : FusionDAGSpec) (id : Nat) (n : FusionNodeSpec)
    (hv : validFusionSpec spec = true) (hnode : spec.nodes[id]? = some n) (hni : n.isInput = false) :
    id ∉ initSlowMem spec.nodes := by
  simp only [validFusionSpec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  rcases hv with ⟨⟨⟨_, _⟩, hlen⟩, hids⟩
  intro hm
  rw [mem_initSlowMem_iff] at hm
  rcases hm with ⟨m, hmem, hmin, hmid⟩
  obtain ⟨j, hj, hmj⟩ := List.getElem_of_mem hmem
  have hj' : j < spec.numNodes := by omega
  have hchk := hids j hj'
  have hjget : spec.nodes[j]? = some m := by
    rw [List.getElem?_eq_getElem hj, hmj]
  rw [hjget] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hjid : j = id := by omega
  subst hjid
  rw [hnode] at hjget
  cases hjget
  rw [hni] at hmin
  cases hmin

private theorem getElem?_of_mem_validSpec (spec : FusionDAGSpec) (u : FusionNodeSpec)
    (hv : validFusionSpec spec = true) (hmem : u ∈ spec.nodes) :
    spec.nodes[u.id]? = some u := by
  simp only [validFusionSpec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  rcases hv with ⟨⟨⟨_, _⟩, hlen⟩, hids⟩
  obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hmem
  have hj' : j < spec.numNodes := by omega
  have hjget : spec.nodes[j]? = some u := by rw [List.getElem?_eq_getElem hj, hju]
  have hchk := hids j hj'
  rw [hjget] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have : u.id = j := hchk.1.1
  rw [this]
  exact hjget

-- ============================================================================
-- Part 1: Compulsory Load / Store / Compute Trace Lemmas
-- ============================================================================

private theorem mem_storedOutputs_implies_store (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (id : Nat)
    (ht : ValidFusionTrace spec st0 instrs stF)
    (hnot : id ∉ st0.storedOutputs)
    (hin : id ∈ stF.storedOutputs) :
    FusionInstr.store id ∈ instrs := by
  induction ht with
  | nil _ _ => exact absurd hin hnot
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    cases hstep with
    | load _ _ _ _ _ => exact List.mem_cons_of_mem _ (ih hnot hin)
    | compute _ _ _ _ _ _ _ => exact List.mem_cons_of_mem _ (ih hnot hin)
    | evict _ _ => exact List.mem_cons_of_mem _ (ih hnot hin)
    | @store sid node hnode hnid hres =>
      by_cases heq : sid = id
      · subst heq; exact List.mem_cons_self _ _
      · have hnot' : id ∉ (if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs) := by
          intro hm; rw [addUnique_mem_iff] at hm
          rcases hm with h1 | h2
          · exact heq h1.symm
          · exact hnot h2
        exact List.mem_cons_of_mem _ (ih hnot' hin)

private theorem noninput_output_computed (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (id : Nat)
    (ht : ValidFusionTrace spec st0 instrs stF)
    (hnotRes : id ∉ st0.resident)
    (hnotSlow : id ∉ st0.inSlowMem)
    (hnotOut : id ∉ st0.storedOutputs)
    (hinOut : id ∈ stF.storedOutputs) :
    FusionInstr.compute id ∈ instrs := by
  induction ht with
  | nil _ _ => exact absurd hinOut hnotOut
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    cases hstep with
    | @load lid node hnode hnid hslow hnotres hcap =>
      by_cases heq : lid = id
      · subst heq; exact absurd hslow hnotSlow
      · have hnotRes' : id ∉ lid :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact heq h1.symm
          · exact hnotRes h2
        exact List.mem_cons_of_mem _ (ih hnotRes' hnotSlow hnotOut hinOut)
    | @compute cid node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
      by_cases heq : cid = id
      · subst heq; exact List.mem_cons_self _ _
      · have hnotRes' : id ∉ cid :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact heq h1.symm
          · exact hnotRes h2
        exact List.mem_cons_of_mem _ (ih hnotRes' hnotSlow hnotOut hinOut)
    | @store sid node hnode hnid hres =>
      by_cases heq : sid = id
      · subst heq; exact absurd hres hnotRes
      · have hnotSlow' : id ∉ (if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem) := fun hm => by
          rw [addUnique_mem_iff] at hm
          rcases hm with h1 | h2
          · exact heq h1.symm
          · exact hnotSlow h2
        have hnotOut' : id ∉ (if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs) := fun hm => by
          rw [addUnique_mem_iff] at hm
          rcases hm with h1 | h2
          · exact heq h1.symm
          · exact hnotOut h2
        exact List.mem_cons_of_mem _ (ih hnotRes hnotSlow' hnotOut' hinOut)
    | evict _ _ =>
      exact List.mem_cons_of_mem _ (ih (fun hm => hnotRes (List.mem_of_mem_erase hm)) hnotSlow hnotOut hinOut)

private theorem input_stored_implies_load (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (id : Nat)
    (ht : ValidFusionTrace spec st0 instrs stF)
    (hinp : isInputNode spec id = true)
    (hnotRes : id ∉ st0.resident)
    (hstore : FusionInstr.store id ∈ instrs) :
    FusionInstr.load id ∈ instrs := by
  induction ht with
  | nil _ _ => cases hstore
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    rcases List.mem_cons.mp hstore with heq | htail
    · cases hstep with
      | load _ _ _ _ _ => cases heq
      | compute _ _ _ _ _ _ _ => cases heq
      | evict _ _ => cases heq
      | store _ _ hres => cases heq; exact absurd hres hnotRes
    · cases hstep with
      | @load lid node hnode hnid hslow hnotres hcap =>
        by_cases heql : lid = id
        · subst heql; exact List.mem_cons_self _ _
        · have hnot' : id ∉ lid :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact heql h1.symm
            · exact hnotRes h2
          exact List.mem_cons_of_mem _ (ih hnot' htail)
      | @compute cid node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
        have hne : cid ≠ id := fun h => by subst h; simp [isInputNode, hnode, hnotIn] at hinp
        have hnot' : id ∉ cid :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hne h1.symm
          · exact hnotRes h2
        exact List.mem_cons_of_mem _ (ih hnot' htail)
      | store _ _ _ => exact List.mem_cons_of_mem _ (ih hnotRes htail)
      | evict _ _ => exact List.mem_cons_of_mem _ (ih (fun hm => hnotRes (List.mem_of_mem_erase hm)) htail)

private theorem dep_loaded_of_compute (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (u d : Nat) (nu : FusionNodeSpec)
    (ht : ValidFusionTrace spec st0 instrs stF)
    (hnu : spec.nodes[u]? = some nu)
    (hd : d ∈ nu.deps)
    (hdinp : isInputNode spec d = true)
    (hnotRes : d ∉ st0.resident)
    (hcomp : FusionInstr.compute u ∈ instrs) :
    FusionInstr.load d ∈ instrs := by
  induction ht with
  | nil _ _ => cases hcomp
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    rcases List.mem_cons.mp hcomp with heq | htail
    · cases hstep with
      | load _ _ _ _ _ => cases heq
      | store _ _ _ => cases heq
      | evict _ _ => cases heq
      | compute hnode _ _ _ _ hdeps _ =>
        cases heq; rw [hnu] at hnode; cases hnode
        exact absurd (hdeps d hd) hnotRes
    · cases hstep with
      | @load lid node hnode hnid hslow hnotres hcap =>
        by_cases heql : lid = d
        · subst heql; exact List.mem_cons_self _ _
        · have hnot' : d ∉ lid :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact heql h1.symm
            · exact hnotRes h2
          exact List.mem_cons_of_mem _ (ih hnot' htail)
      | @compute cid node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
        have hne : cid ≠ d := fun h => by subst h; simp [isInputNode, hnode, hnotIn] at hdinp
        have hnot' : d ∉ cid :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hne h1.symm
          · exact hnotRes h2
        exact List.mem_cons_of_mem _ (ih hnot' htail)
      | store _ _ _ => exact List.mem_cons_of_mem _ (ih hnotRes htail)
      | evict _ _ => exact List.mem_cons_of_mem _ (ih (fun hm => hnotRes (List.mem_of_mem_erase hm)) htail)

-- ============================================================================
-- Part 2: Per-Counter Trace Attribution & Disjoint Spill-Pair Barriers
-- ============================================================================

private theorem fusionStep_of_valid (spec : FusionDAGSpec)
    (st st' : FusionState) (instr : FusionInstr) (h : ValidFusionStep spec st instr st') :
    fusionStep spec st instr = some st' := by
  cases h with
  | @load id node hnode hnid hslow hnotres hcap =>
    have hc1 := (contains_iff_mem st.inSlowMem id).mpr hslow
    have hc2 : st.resident.contains id = false := by
      cases hh : st.resident.contains id with
      | false => rfl
      | true => exact absurd ((contains_iff_mem _ _).mp hh) hnotres
    simp [fusionStep, hnode, hnid, hc1, hc2, hcap, decide_eq_true_eq]
    exact ⟨hslow, hnotres⟩
  | @compute id node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
    have hc2 : st.resident.contains id = false := by
      cases hh : st.resident.contains id with
      | false => rfl
      | true => exact absurd ((contains_iff_mem _ _).mp hh) hnotres
    have hda : node.deps.all (fun d => st.resident.contains d) = true := by
      rw [List.all_eq_true]; intro d hd; exact (contains_iff_mem _ _).mpr (hdeps d hd)
    have hrc : (!st.computed.contains id || spec.allowRecompute) = true := by
      cases ha : spec.allowRecompute with
      | false =>
        have hnc : st.computed.contains id = false := by
          cases hc : st.computed.contains id with
          | false => rfl
          | true =>
            exfalso
            have hm : id ∈ st.computed := (contains_iff_mem st.computed id).mp hc
            exact hnorec ha hm
        simp only [hnc, Bool.not_false, Bool.true_or]
      | true => simp
    simp only [fusionStep, hnode, hnid, hnotIn, hc2, hcap, hda, hrc,
      beq_self_eq_true, Bool.not_false, Bool.and_self, decide_eq_true_eq, ↓reduceIte]
    have hcond : (true && true && true && true && decide (residentBytes spec st.resident + node.size ≤ spec.capacity) && true && true) = true := by
      simp [hcap]
    simp [hcond]
  | @store id node hnode hnid hres =>
    simp [fusionStep, hnode, hnid, (contains_iff_mem st.resident id).mpr hres]
    exact hres
  | @evict id hlt hres =>
    simp [fusionStep, hlt, (contains_iff_mem st.resident id).mpr hres, decide_eq_true_eq]
    exact hres

/-- Load bytes attributed to node predicate `pred`. -/
def traceLoadBytesBy (spec : FusionDAGSpec) (pred : Nat → Bool) : List FusionInstr → Nat
  | [] => 0
  | .load id :: rest => (if pred id then nodeSize spec id else 0) + traceLoadBytesBy spec pred rest
  | _ :: rest => traceLoadBytesBy spec pred rest

/-- Store bytes attributed to node predicate `pred`. -/
def traceStoreBytesBy (spec : FusionDAGSpec) (pred : Nat → Bool) : List FusionInstr → Nat
  | [] => 0
  | .store id :: rest => (if pred id then nodeSize spec id else 0) + traceStoreBytesBy spec pred rest
  | _ :: rest => traceStoreBytesBy spec pred rest

/-- Recompute cost attributed to node predicate `pred` across a valid trace. -/
def traceRecomputeBy (spec : FusionDAGSpec) (pred : Nat → Bool) (st0 : FusionState) : List FusionInstr → Nat
  | [] => 0
  | instr :: rest =>
    match fusionStep spec st0 instr with
    | none => 0
    | some st' =>
      (match instr with
       | .compute id => if pred id && st0.computed.contains id then nodeRecomputeCost spec id else 0
       | _ => 0) + traceRecomputeBy spec pred st' rest

private theorem traceLoadBytesAll_eq (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (ht : ValidFusionTrace spec st0 instrs stF) :
    stF.loadedBytes = st0.loadedBytes + traceLoadBytesBy spec (fun _ => true) instrs := by
  induction ht with
  | nil _ _ => simp [traceLoadBytesBy]
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    cases hstep with
    | load hnode _ _ _ _ =>
      have hsz := nodeSize_eq_of_getElem? spec _ _ hnode
      simp only [traceLoadBytesBy, ↓reduceIte, hsz] at ih ⊢; omega
    | compute _ _ _ _ _ _ _ => simpa [traceLoadBytesBy] using ih
    | store _ _ _ => simpa [traceLoadBytesBy] using ih
    | evict _ _ => simpa [traceLoadBytesBy] using ih

private theorem traceStoreBytesAll_eq (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (ht : ValidFusionTrace spec st0 instrs stF) :
    stF.storedBytes = st0.storedBytes + traceStoreBytesBy spec (fun _ => true) instrs := by
  induction ht with
  | nil _ _ => simp [traceStoreBytesBy]
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    cases hstep with
    | store hnode _ _ =>
      have hsz := nodeSize_eq_of_getElem? spec _ _ hnode
      simp only [traceStoreBytesBy, ↓reduceIte, hsz] at ih ⊢; omega
    | load _ _ _ _ _ => simpa [traceStoreBytesBy] using ih
    | compute _ _ _ _ _ _ _ => simpa [traceStoreBytesBy] using ih
    | evict _ _ => simpa [traceStoreBytesBy] using ih

private theorem traceRecomputeAll_eq (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (ht : ValidFusionTrace spec st0 instrs stF) :
    stF.recomputeCostSum = st0.recomputeCostSum + traceRecomputeBy spec (fun _ => true) st0 instrs := by
  induction ht with
  | nil _ _ => simp [traceRecomputeBy]
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    have hfstep := fusionStep_of_valid spec _ _ _ hstep
    simp only [traceRecomputeBy, hfstep]
    cases hstep with
    | load _ _ _ _ _ => simpa using ih
    | store _ _ _ => simpa using ih
    | evict _ _ => simpa using ih
    | @compute cid node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
      have hnr : nodeRecomputeCost spec cid = node.recomputeCost := by simp [nodeRecomputeCost, hnode]
      simp only [Bool.true_and, hnr] at ih ⊢
      cases hc : st.computed.contains cid with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at ih ⊢; exact ih
      | true => simp only [hc, ↓reduceIte] at ih ⊢; omega

private theorem traceLoadBytesBy_split (spec : FusionDAGSpec) (p1 p2 : Nat → Bool)
    (hdisj : ∀ id, !(p1 id && p2 id) = true) (instrs : List FusionInstr) :
    traceLoadBytesBy spec p1 instrs + traceLoadBytesBy spec p2 instrs ≤
    traceLoadBytesBy spec (fun id => p1 id || p2 id) instrs := by
  induction instrs with
  | nil => simp [traceLoadBytesBy]
  | cons instr rest ih =>
    cases instr with
    | load id =>
      have hd := hdisj id
      cases h1 : p1 id <;> cases h2 : p2 id <;> simp [traceLoadBytesBy, h1, h2] at hd ih ⊢ <;> omega
    | store _ => simpa [traceLoadBytesBy] using ih
    | compute _ => simpa [traceLoadBytesBy] using ih
    | evict _ => simpa [traceLoadBytesBy] using ih

private theorem traceStoreBytesBy_split (spec : FusionDAGSpec) (p1 p2 : Nat → Bool)
    (hdisj : ∀ id, !(p1 id && p2 id) = true) (instrs : List FusionInstr) :
    traceStoreBytesBy spec p1 instrs + traceStoreBytesBy spec p2 instrs ≤
    traceStoreBytesBy spec (fun id => p1 id || p2 id) instrs := by
  induction instrs with
  | nil => simp [traceStoreBytesBy]
  | cons instr rest ih =>
    cases instr with
    | store id =>
      have hd := hdisj id
      cases h1 : p1 id <;> cases h2 : p2 id <;> simp [traceStoreBytesBy, h1, h2] at hd ih ⊢ <;> omega
    | load _ => simpa [traceStoreBytesBy] using ih
    | compute _ => simpa [traceStoreBytesBy] using ih
    | evict _ => simpa [traceStoreBytesBy] using ih

private theorem traceRecomputeBy_split (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (ht : ValidFusionTrace spec st0 instrs stF) :
    ∀ (p1 p2 : Nat → Bool), (∀ id, !(p1 id && p2 id) = true) →
      traceRecomputeBy spec p1 st0 instrs + traceRecomputeBy spec p2 st0 instrs ≤
      traceRecomputeBy spec (fun id => p1 id || p2 id) st0 instrs := by
  induction ht with
  | nil _ _ => intro _ _ _; simp [traceRecomputeBy]
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    intro p1 p2 hdisj
    have hfstep := fusionStep_of_valid spec _ _ _ hstep
    simp only [traceRecomputeBy, hfstep]
    have hrec := ih p1 p2 hdisj
    cases hstep with
    | load _ _ _ _ _ => simp only [Nat.zero_add]; exact hrec
    | store _ _ _ => simp only [Nat.zero_add]; exact hrec
    | evict _ _ => simp only [Nat.zero_add]; exact hrec
    | @compute cid node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
      have hd := hdisj cid
      cases h1 : p1 cid <;> cases h2 : p2 cid <;> cases hc : st.computed.contains cid
      all_goals simp only [h1, h2, hc, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hd hrec ⊢
      all_goals try cases hd
      all_goals omega

private theorem traceLoadBytesBy_mono (spec : FusionDAGSpec) (p1 p2 : Nat → Bool)
    (hle : ∀ id, p1 id = true → p2 id = true) (instrs : List FusionInstr) :
    traceLoadBytesBy spec p1 instrs ≤ traceLoadBytesBy spec p2 instrs := by
  induction instrs with
  | nil => simp [traceLoadBytesBy]
  | cons instr rest ih =>
    cases instr with
    | load id =>
      cases h1 : p1 id
      · simp [traceLoadBytesBy, h1]; omega
      · simp [traceLoadBytesBy, h1, hle id h1]; omega
    | store _ => simpa [traceLoadBytesBy] using ih
    | compute _ => simpa [traceLoadBytesBy] using ih
    | evict _ => simpa [traceLoadBytesBy] using ih

private theorem traceStoreBytesBy_mono (spec : FusionDAGSpec) (p1 p2 : Nat → Bool)
    (hle : ∀ id, p1 id = true → p2 id = true) (instrs : List FusionInstr) :
    traceStoreBytesBy spec p1 instrs ≤ traceStoreBytesBy spec p2 instrs := by
  induction instrs with
  | nil => simp [traceStoreBytesBy]
  | cons instr rest ih =>
    cases instr with
    | store id =>
      cases h1 : p1 id
      · simp [traceStoreBytesBy, h1]; omega
      · simp [traceStoreBytesBy, h1, hle id h1]; omega
    | load _ => simpa [traceStoreBytesBy] using ih
    | compute _ => simpa [traceStoreBytesBy] using ih
    | evict _ => simpa [traceStoreBytesBy] using ih

private theorem traceRecomputeBy_mono (spec : FusionDAGSpec) (st0 stF : FusionState)
    (instrs : List FusionInstr) (ht : ValidFusionTrace spec st0 instrs stF)
    (p1 p2 : Nat → Bool) (hle : ∀ id, p1 id = true → p2 id = true) :
    traceRecomputeBy spec p1 st0 instrs ≤ traceRecomputeBy spec p2 st0 instrs := by
  induction ht with
  | nil _ _ => simp [traceRecomputeBy]
  | @cons st _ _ _ _ _ _ hstep _ ih =>
    have hfstep := fusionStep_of_valid spec _ _ _ hstep
    simp only [traceRecomputeBy, hfstep]
    cases hstep with
    | load _ _ _ _ _ => simp only [Nat.zero_add]; exact ih
    | store _ _ _ => simp only [Nat.zero_add]; exact ih
    | evict _ _ => simp only [Nat.zero_add]; exact ih
    | @compute cid node hnode hnid hnotIn hnotres hcap hdeps hnorec =>
      cases h1 : p1 cid with
      | false =>
        simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      | true =>
        simp only [h1, hle cid h1, Bool.true_and, ↓reduceIte]
        exact Nat.add_le_add_left ih _

private theorem traceLoadBytesBy_ge_of_loads (spec : FusionDAGSpec) (pred : Nat → Bool)
    (ids : List Nat) (instrs : List FusionInstr)
    (hnd : ids.Nodup) (hpred : ∀ id ∈ ids, pred id = true)
    (hloads : ∀ id ∈ ids, FusionInstr.load id ∈ instrs) :
    sumSizes spec ids ≤ traceLoadBytesBy spec pred instrs := by
  induction instrs generalizing ids with
  | nil =>
    cases ids with
    | nil => simp [sumSizes]
    | cons id _ => cases hloads id (List.mem_cons_self _ _)
  | cons instr rest ih =>
    cases instr with
    | load lid =>
      by_cases hmem : lid ∈ ids
      · have hpl := hpred lid hmem
        have hl' : ∀ id ∈ ids.erase lid, FusionInstr.load id ∈ rest := fun id hid => by
          rcases List.mem_cons.mp (hloads id (List.mem_of_mem_erase hid)) with heq | hr
          · cases heq; exact absurd rfl (ne_of_mem_erase_nodup hnd hid)
          · exact hr
        have hrec := ih (ids.erase lid) (hnd.erase lid)
          (fun id hid => hpred id (List.mem_of_mem_erase hid)) hl'
        have hsum := sumSizes_erase_add spec ids lid hmem
        simp only [traceLoadBytesBy, hpl, ↓reduceIte]; omega
      · have hl' : ∀ id ∈ ids, FusionInstr.load id ∈ rest := fun id hid => by
          rcases List.mem_cons.mp (hloads id hid) with heq | hr
          · cases heq; exact absurd hid hmem
          · exact hr
        have hrec := ih ids hnd hpred hl'
        simp only [traceLoadBytesBy]; omega
    | store _ =>
      have hl' : ∀ id ∈ ids, FusionInstr.load id ∈ rest := fun id hid => by
        rcases List.mem_cons.mp (hloads id hid) with heq | hr
        · cases heq
        · exact hr
      simpa [traceLoadBytesBy] using ih ids hnd hpred hl'
    | compute _ =>
      have hl' : ∀ id ∈ ids, FusionInstr.load id ∈ rest := fun id hid => by
        rcases List.mem_cons.mp (hloads id hid) with heq | hr
        · cases heq
        · exact hr
      simpa [traceLoadBytesBy] using ih ids hnd hpred hl'
    | evict _ =>
      have hl' : ∀ id ∈ ids, FusionInstr.load id ∈ rest := fun id hid => by
        rcases List.mem_cons.mp (hloads id hid) with heq | hr
        · cases heq
        · exact hr
      simpa [traceLoadBytesBy] using ih ids hnd hpred hl'

private theorem traceStoreBytesBy_ge_of_stores (spec : FusionDAGSpec) (pred : Nat → Bool)
    (ids : List Nat) (instrs : List FusionInstr)
    (hnd : ids.Nodup) (hpred : ∀ id ∈ ids, pred id = true)
    (hstores : ∀ id ∈ ids, FusionInstr.store id ∈ instrs) :
    sumSizes spec ids ≤ traceStoreBytesBy spec pred instrs := by
  induction instrs generalizing ids with
  | nil =>
    cases ids with
    | nil => simp [sumSizes]
    | cons id _ => cases hstores id (List.mem_cons_self _ _)
  | cons instr rest ih =>
    cases instr with
    | store sid =>
      by_cases hmem : sid ∈ ids
      · have hps := hpred sid hmem
        have hs' : ∀ id ∈ ids.erase sid, FusionInstr.store id ∈ rest := fun id hid => by
          rcases List.mem_cons.mp (hstores id (List.mem_of_mem_erase hid)) with heq | hr
          · cases heq; exact absurd rfl (ne_of_mem_erase_nodup hnd hid)
          · exact hr
        have hrec := ih (ids.erase sid) (hnd.erase sid)
          (fun id hid => hpred id (List.mem_of_mem_erase hid)) hs'
        have hsum := sumSizes_erase_add spec ids sid hmem
        simp only [traceStoreBytesBy, hps, ↓reduceIte]; omega
      · have hs' : ∀ id ∈ ids, FusionInstr.store id ∈ rest := fun id hid => by
          rcases List.mem_cons.mp (hstores id hid) with heq | hr
          · cases heq; exact absurd hid hmem
          · exact hr
        have hrec := ih ids hnd hpred hs'
        simp only [traceStoreBytesBy]; omega
    | load _ =>
      have hs' : ∀ id ∈ ids, FusionInstr.store id ∈ rest := fun id hid => by
        rcases List.mem_cons.mp (hstores id hid) with heq | hr
        · cases heq
        · exact hr
      simpa [traceStoreBytesBy] using ih ids hnd hpred hs'
    | compute _ =>
      have hs' : ∀ id ∈ ids, FusionInstr.store id ∈ rest := fun id hid => by
        rcases List.mem_cons.mp (hstores id hid) with heq | hr
        · cases heq
        · exact hr
      simpa [traceStoreBytesBy] using ih ids hnd hpred hs'
    | evict _ =>
      have hs' : ∀ id ∈ ids, FusionInstr.store id ∈ rest := fun id hid => by
        rcases List.mem_cons.mp (hstores id hid) with heq | hr
        · cases heq
        · exact hr
      simpa [traceStoreBytesBy] using ih ids hnd hpred hs'

/-- Remaining spill obligation for node `z` given whether `z` is already in slow memory. -/
private def spillRem (spec : FusionDAGSpec) (st : FusionState) (z : Nat) : Nat :=
  let remIO := (if st.inSlowMem.contains z then 0 else spec.storeUnitCost * nodeSize spec z) +
               spec.loadUnitCost * nodeSize spec z
  if spec.allowRecompute then Nat.min remIO (nodeRecomputeCost spec z) else remIO

private theorem spillRem_eq_spillNodeCost_of_not_slow (spec : FusionDAGSpec) (st : FusionState) (z : Nat)
    (hns : z ∉ st.inSlowMem) :
    spillRem spec st z = spillNodeCost spec z := by
  have hcf : st.inSlowMem.contains z = false := by
    cases hc : st.inSlowMem.contains z with
    | false => rfl
    | true => exact absurd ((contains_iff_mem _ _).mp hc) hns
  have hadd : spec.storeUnitCost * nodeSize spec z + spec.loadUnitCost * nodeSize spec z =
      (spec.loadUnitCost + spec.storeUnitCost) * nodeSize spec z := by
    rw [Nat.add_mul, Nat.add_comm]
  unfold spillRem spillNodeCost
  rw [hcf]; simp [hadd]

private theorem spillRem_le_of_store (spec : FusionDAGSpec) (st st' : FusionState) (z : Nat)
    (hsame : z ∈ st'.inSlowMem) :
    spillRem spec st z ≤
      (if st.inSlowMem.contains z then 0 else spec.storeUnitCost * nodeSize spec z) +
      spillRem spec st' z := by
  have hct : st'.inSlowMem.contains z = true := (contains_iff_mem _ _).mpr hsame
  unfold spillRem
  rw [hct]; simp only [↓reduceIte, Nat.zero_add]
  cases ha : spec.allowRecompute <;> cases hc : st.inSlowMem.contains z <;>
    simp only [ha, hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · omega
  · omega
  · by_cases hlr : spec.loadUnitCost * nodeSize spec z ≤ nodeRecomputeCost spec z
    · simp only [Nat.min_eq_left hlr]; exact Nat.min_le_left _ _
    · have hrl : nodeRecomputeCost spec z ≤ spec.loadUnitCost * nodeSize spec z := Nat.le_of_not_ge hlr
      exact Nat.le_trans (Nat.min_le_right _ _) (by simp only [Nat.min_eq_right hrl]; exact Nat.le_add_left _ _)
  · exact Nat.le_refl _

private theorem nonres_of_compute_overflow (spec : FusionDAGSpec)
    (z w : Nat) (nz nw : FusionNodeSpec) (st : FusionState)
    (hz : spec.nodes[z]? = some nz) (_hw : spec.nodes[w]? = some nw)
    (hne : w ≠ z) (hnotdep : z ∉ nw.deps)
    (_hnd : st.resident.Nodup)
    (hcap : residentBytes spec (w :: st.resident) ≤ spec.capacity)
    (hdeps : ∀ d ∈ nw.deps, d ∈ st.resident)
    (hover : sumSizes spec (dedupNat (w :: nw.deps)) + nz.size > spec.capacity) :
    z ∉ st.resident := by
  intro hin
  have hsub : ∀ a ∈ z :: dedupNat (w :: nw.deps), a ∈ w :: st.resident := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact List.mem_cons_of_mem _ hin
    · rw [mem_dedupNat_iff] at hrest
      rcases List.mem_cons.mp hrest with rfl | hd
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (hdeps a hd)
  have hnd_list : (z :: dedupNat (w :: nw.deps)).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => by
      rw [mem_dedupNat_iff] at hm
      rcases List.mem_cons.mp hm with rfl | hd
      · exact hne rfl
      · exact hnotdep hd, nodup_dedupNat _⟩
  have hle := sumSizes_le_of_nodup_subset spec _ _ hnd_list hsub
  have hzs := nodeSize_eq_of_getElem? spec z nz hz
  rw [sumSizes_eq_residentBytes spec (w :: st.resident)] at hle
  change nodeSize spec z + sumSizes spec (dedupNat (w :: nw.deps)) ≤ residentBytes spec (w :: st.resident) at hle
  rw [hzs] at hle
  omega

/-- Combined attributed cost for node predicate `pred` on a trace segment. -/
private def attrTotal (spec : FusionDAGSpec) (pred : Nat → Bool) (st0 : FusionState) (ins : List FusionInstr) : Nat :=
  spec.loadUnitCost * traceLoadBytesBy spec pred ins +
  spec.storeUnitCost * traceStoreBytesBy spec pred ins +
  traceRecomputeBy spec pred st0 ins

private theorem addUnique_contains_other (xs : List Nat) (s z : Nat) (hne : s ≠ z) :
    (if xs.contains s then xs else s :: xs).contains z = xs.contains z := by
  split
  · rfl
  · cases h1 : (s :: xs).contains z with
    | false =>
      cases h2 : xs.contains z with
      | false => rfl
      | true =>
        exfalso
        have hm := (contains_iff_mem (s :: xs) z).mpr (List.mem_cons_of_mem s ((contains_iff_mem xs z).mp h2))
        rw [h1] at hm; cases hm
    | true =>
      cases h2 : xs.contains z with
      | true => rfl
      | false =>
        exfalso
        rcases List.mem_cons.mp ((contains_iff_mem (s :: xs) z).mp h1) with hEq | h0
        · exact hne hEq.symm
        · have hm := (contains_iff_mem xs z).mpr h0; rw [h2] at hm; cases hm

private theorem post_evict_spillRem (spec : FusionDAGSpec) (z outId : Nat) (no : FusionNodeSpec)
    (pred : Nat → Bool) (hpz : pred z = true)
    (honode : spec.nodes[outId]? = some no) (hzo : z ∈ no.deps)
    (st0 stF : FusionState) (ins : List FusionInstr)
    (ht : ValidFusionTrace spec st0 ins stF)
    (hnotRes : z ∉ st0.resident) (hcomp : z ∈ st0.computed)
    (hcompO : FusionInstr.compute outId ∈ ins) :
    spillRem spec st0 z ≤ attrTotal spec pred st0 ins := by
  induction ht with
  | nil _ _ => cases hcompO
  | @cons st _ _ _ rest _ _ hstep _ ih =>
    have hfstep := fusionStep_of_valid spec _ _ _ hstep
    cases hstep with
    | @load lid node hnode _ hslow _ _ =>
      have hsz := nodeSize_eq_of_getElem? spec lid node hnode
      have hco' : FusionInstr.compute outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      by_cases heq : lid = z
      · subst heq
        have hct : st.inSlowMem.contains lid = true := (contains_iff_mem _ _).mpr hslow
        unfold spillRem attrTotal
        rw [hct]; simp only [↓reduceIte, Nat.zero_add, traceLoadBytesBy, hpz, traceStoreBytesBy,
          traceRecomputeBy, hfstep, hsz, Nat.mul_add]
        cases spec.allowRecompute <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        · exact Nat.le_trans (Nat.min_le_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      · have hnr' : z ∉ lid :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact heq h1.symm
          · exact hnotRes h2
        have hrec := ih hnr' hcomp hco'
        change spillRem spec st z ≤ _ at hrec
        unfold attrTotal at hrec ⊢
        simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
        have hld : spec.loadUnitCost * traceLoadBytesBy spec pred rest ≤
            spec.loadUnitCost * ((if pred lid then nodeSize spec lid else 0) + traceLoadBytesBy spec pred rest) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        omega
    | @compute cid _ hnode _ _ _ _ hdeps hnorec =>
      by_cases heq : cid = z
      · subst heq
        have har : spec.allowRecompute = true := by
          cases ha : spec.allowRecompute with
          | false => exact absurd hcomp (hnorec ha)
          | true => rfl
        have hcb : st.computed.contains cid = true := (contains_iff_mem _ _).mpr hcomp
        unfold spillRem attrTotal
        rw [har]; simp only [↓reduceIte, traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy,
          hfstep, hpz, hcb, Bool.and_self]
        exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      · have hco' : FusionInstr.compute outId ∈ rest := by
          rcases List.mem_cons.mp hcompO with he | hr
          · cases he; rw [honode] at hnode; cases hnode; exact absurd (hdeps z hzo) hnotRes
          · exact hr
        have hnr' : z ∉ cid :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact heq h1.symm
          · exact hnotRes h2
        have hc' : z ∈ (if st.computed.contains cid then st.computed else cid :: st.computed) := by
          rw [addUnique_mem_iff]; exact Or.inr hcomp
        have hrec := ih hnr' hc' hco'
        change spillRem spec st z ≤ _ at hrec
        unfold attrTotal at hrec ⊢
        simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
        exact Nat.le_trans hrec (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    | @store sid node _ _ hres =>
      have hne : sid ≠ z := fun h => hnotRes (h ▸ hres)
      have hco' : FusionInstr.compute outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hslow_same := addUnique_contains_other st.inSlowMem sid z hne
      have hrec := ih hnotRes hcomp hco'
      have hrem_eq : spillRem spec { st with
          inSlowMem := if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem
          storedOutputs := if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs
          storedBytes := st.storedBytes + node.size } z = spillRem spec st z := by
        unfold spillRem; simp only [hslow_same]
      change spillRem spec { st with
          inSlowMem := if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem
          storedOutputs := if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs
          storedBytes := st.storedBytes + node.size } z ≤ _ at hrec
      rw [hrem_eq] at hrec
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
      have hsd : spec.storeUnitCost * traceStoreBytesBy spec pred rest ≤
          spec.storeUnitCost * ((if pred sid then nodeSize spec sid else 0) + traceStoreBytesBy spec pred rest) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega
    | evict _ _ =>
      have hco' : FusionInstr.compute outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hrec := ih (fun hm => hnotRes (List.mem_of_mem_erase hm)) hcomp hco'
      change spillRem spec st z ≤ _ at hrec
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep, Nat.zero_add]
      exact hrec

private theorem one_side_spillRem (spec : FusionDAGSpec)
    (z w outId : Nat) (nz nw no : FusionNodeSpec)
    (pred : Nat → Bool) (hpz : pred z = true)
    (hz : spec.nodes[z]? = some nz) (hw : spec.nodes[w]? = some nw)
    (honode : spec.nodes[outId]? = some no)
    (hwne : w ≠ z) (hnotdep : z ∉ nw.deps)
    (hzo : z ∈ no.deps) (hwo : w ∈ no.deps)
    (hover : sumSizes spec (dedupNat (w :: nw.deps)) + nz.size > spec.capacity)
    (st0 stF : FusionState) (ins : List FusionInstr)
    (ht : ValidFusionTrace spec st0 ins stF)
    (hcz : z ∈ st0.computed) (hnrw : w ∉ st0.resident) (hnsw : w ∉ st0.inSlowMem)
    (hcompO : FusionInstr.compute outId ∈ ins) :
    spillRem spec st0 z ≤ attrTotal spec pred st0 ins := by
  induction ht with
  | nil _ _ => cases hcompO
  | @cons st _ _ _ rest hnd _ hstep hrest ih =>
    have hfstep := fusionStep_of_valid spec _ _ _ hstep
    cases hstep with
    | @load lid _ _ _ hslow _ _ =>
      have hne_lw : lid ≠ w := fun h => hnsw (h ▸ hslow)
      have hnrw' : w ∉ lid :: st.resident := fun hm => by
        rcases List.mem_cons.mp hm with h1 | h2
        · exact hne_lw h1.symm
        · exact hnrw h2
      have hco' : FusionInstr.compute outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hrec := ih hcz hnrw' hnsw hco'
      change spillRem spec st z ≤ _ at hrec
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
      have hld : spec.loadUnitCost * traceLoadBytesBy spec pred rest ≤
          spec.loadUnitCost * ((if pred lid then nodeSize spec lid else 0) + traceLoadBytesBy spec pred rest) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega
    | @compute cid _ hnode _ _ _ hbytes hdeps hnorec =>
      by_cases hcz_eq : cid = z
      · subst hcz_eq
        have har : spec.allowRecompute = true := by
          cases ha : spec.allowRecompute with
          | false => exact absurd hcz (hnorec ha)
          | true => rfl
        have hcb : st.computed.contains cid = true := (contains_iff_mem _ _).mpr hcz
        unfold spillRem attrTotal
        rw [har]; simp only [↓reduceIte, traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy,
          hfstep, hpz, hcb, Bool.and_self]
        exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      · by_cases hcw_eq : cid = w
        · subst hcw_eq
          rw [hw] at hnode; cases hnode
          have hbytes' : residentBytes spec (cid :: st.resident) ≤ spec.capacity := by
            simp only [residentBytes, nodeSize_eq_of_getElem? spec cid nw hw]; omega
          have hz_not_res := nonres_of_compute_overflow spec z cid nz nw st hz hw hwne hnotdep hnd hbytes' hdeps hover
          have hz_not_res' : z ∉ cid :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hwne h1.symm
            · exact hz_not_res h2
          have hcz' : z ∈ (if st.computed.contains cid then st.computed else cid :: st.computed) := by
            rw [addUnique_mem_iff]; exact Or.inr hcz
          have hco' : FusionInstr.compute outId ∈ rest := by
            rcases List.mem_cons.mp hcompO with he | hr
            · cases he; rw [honode] at hw; cases hw; exact absurd hzo hnotdep
            · exact hr
          have hpost := post_evict_spillRem spec z outId no pred hpz honode hzo _ _ _ hrest hz_not_res' hcz' hco'
          change spillRem spec st z ≤ _ at hpost
          unfold attrTotal at hpost ⊢
          simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
          exact Nat.le_trans hpost (Nat.add_le_add_left (Nat.le_add_left _ _) _)
        · have hco' : FusionInstr.compute outId ∈ rest := by
            rcases List.mem_cons.mp hcompO with he | hr
            · cases he; rw [honode] at hnode; cases hnode; exact absurd (hdeps w hwo) hnrw
            · exact hr
          have hnrw' : w ∉ cid :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hcw_eq h1.symm
            · exact hnrw h2
          have hcz' : z ∈ (if st.computed.contains cid then st.computed else cid :: st.computed) := by
            rw [addUnique_mem_iff]; exact Or.inr hcz
          have hrec := ih hcz' hnrw' hnsw hco'
          change spillRem spec st z ≤ _ at hrec
          unfold attrTotal at hrec ⊢
          simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
          exact Nat.le_trans hrec (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    | @store sid node _ _ hres =>
      have hne_sw : sid ≠ w := fun h => hnrw (h ▸ hres)
      have hnsw' : w ∉ (if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem) := fun hm => by
        rw [addUnique_mem_iff] at hm
        rcases hm with h1 | h2
        · exact hne_sw h1.symm
        · exact hnsw h2
      have hco' : FusionInstr.compute outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hrec := ih hcz hnrw hnsw' hco'
      by_cases hsz_eq : sid = z
      · subst hsz_eq
        have hzin : sid ∈ (if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem) := by
          rw [addUnique_mem_iff]; exact Or.inl rfl
        have hstep_drop := spillRem_le_of_store spec st
          { st with
            inSlowMem := if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem
            storedOutputs := if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs
            storedBytes := st.storedBytes + node.size } sid hzin
        change spillRem spec { st with
            inSlowMem := if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem
            storedOutputs := if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs
            storedBytes := st.storedBytes + node.size } sid ≤ _ at hrec
        unfold attrTotal at hrec ⊢
        simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep, hpz, ↓reduceIte]
        have hsd : (if st.inSlowMem.contains sid then 0 else spec.storeUnitCost * nodeSize spec sid) +
            spec.storeUnitCost * traceStoreBytesBy spec pred rest ≤
            spec.storeUnitCost * (nodeSize spec sid + traceStoreBytesBy spec pred rest) := by
          rw [Nat.mul_add]
          cases st.inSlowMem.contains sid <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega
        omega
      · have hslow_same := addUnique_contains_other st.inSlowMem sid z hsz_eq
        have hrem_eq : spillRem spec { st with
            inSlowMem := if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem
            storedOutputs := if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs
            storedBytes := st.storedBytes + node.size } z = spillRem spec st z := by
          unfold spillRem; simp only [hslow_same]
        change spillRem spec { st with
            inSlowMem := if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem
            storedOutputs := if st.storedOutputs.contains sid then st.storedOutputs else sid :: st.storedOutputs
            storedBytes := st.storedBytes + node.size } z ≤ _ at hrec
        rw [hrem_eq] at hrec
        unfold attrTotal at hrec ⊢
        simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
        have hsd : spec.storeUnitCost * traceStoreBytesBy spec pred rest ≤
            spec.storeUnitCost * ((if pred sid then nodeSize spec sid else 0) + traceStoreBytesBy spec pred rest) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        omega
    | evict _ _ =>
      have hco' : FusionInstr.compute outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hrec := ih hcz (fun hm => hnrw (List.mem_of_mem_erase hm)) hnsw hco'
      change spillRem spec st z ≤ _ at hrec
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep, Nat.zero_add]
      exact hrec

private theorem spill_pair_lower (spec : FusionDAGSpec)
    (p : SpillPair) (nx ny no : FusionNodeSpec)
    (hx : spec.nodes[p.x]? = some nx) (hy : spec.nodes[p.y]? = some ny)
    (ho : spec.nodes[p.outId]? = some no)
    (hne : p.x ≠ p.y)
    (hynotdep : p.y ∉ nx.deps) (hxnotdep : p.x ∉ ny.deps)
    (hox : p.x ∈ no.deps) (hoy : p.y ∈ no.deps)
    (hcapX : sumSizes spec (dedupNat (p.x :: nx.deps)) + ny.size > spec.capacity)
    (hcapY : sumSizes spec (dedupNat (p.y :: ny.deps)) + nx.size > spec.capacity)
    (st0 stF : FusionState) (ins : List FusionInstr)
    (ht : ValidFusionTrace spec st0 ins stF)
    (hnrx : p.x ∉ st0.resident) (hnry : p.y ∉ st0.resident)
    (hnsx : p.x ∉ st0.inSlowMem) (hnsy : p.y ∉ st0.inSlowMem)
    (hcompO : FusionInstr.compute p.outId ∈ ins) :
    spillPairCost spec p ≤ attrTotal spec (fun id => id == p.x || id == p.y) st0 ins := by
  let pred : Nat → Bool := fun id => id == p.x || id == p.y
  change spillPairCost spec p ≤ attrTotal spec pred st0 ins
  induction ht with
  | nil _ _ => cases hcompO
  | @cons st _ _ _ rest _ _ hstep hrest ih =>
    have hfstep := fusionStep_of_valid spec _ _ _ hstep
    cases hstep with
    | @load lid _ _ _ hslow _ _ =>
      have hnex : lid ≠ p.x := fun h => hnsx (h ▸ hslow)
      have hney : lid ≠ p.y := fun h => hnsy (h ▸ hslow)
      have hco' : FusionInstr.compute p.outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hnrx' : p.x ∉ lid :: st.resident := fun hm => by
        rcases List.mem_cons.mp hm with h1 | h2
        · exact hnex h1.symm
        · exact hnrx h2
      have hnry' : p.y ∉ lid :: st.resident := fun hm => by
        rcases List.mem_cons.mp hm with h1 | h2
        · exact hney h1.symm
        · exact hnry h2
      have hrec := ih hnrx' hnry' hnsx hnsy hco'
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
      have hld : spec.loadUnitCost * traceLoadBytesBy spec pred rest ≤
          spec.loadUnitCost * ((if pred lid then nodeSize spec lid else 0) + traceLoadBytesBy spec pred rest) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega
    | @store sid _ _ _ hres =>
      have hnex : sid ≠ p.x := fun h => hnrx (h ▸ hres)
      have hney : sid ≠ p.y := fun h => hnry (h ▸ hres)
      have hco' : FusionInstr.compute p.outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hnsx' : p.x ∉ (if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem) := fun hm => by
        rw [addUnique_mem_iff] at hm
        rcases hm with h1 | h2
        · exact hnex h1.symm
        · exact hnsx h2
      have hnsy' : p.y ∉ (if st.inSlowMem.contains sid then st.inSlowMem else sid :: st.inSlowMem) := fun hm => by
        rw [addUnique_mem_iff] at hm
        rcases hm with h1 | h2
        · exact hney h1.symm
        · exact hnsy h2
      have hrec := ih hnrx hnry hnsx' hnsy' hco'
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
      have hsd : spec.storeUnitCost * traceStoreBytesBy spec pred rest ≤
          spec.storeUnitCost * ((if pred sid then nodeSize spec sid else 0) + traceStoreBytesBy spec pred rest) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega
    | evict _ _ =>
      have hco' : FusionInstr.compute p.outId ∈ rest := by
        rcases List.mem_cons.mp hcompO with he | hr
        · cases he
        · exact hr
      have hrec := ih (fun hm => hnrx (List.mem_of_mem_erase hm))
        (fun hm => hnry (List.mem_of_mem_erase hm)) hnsx hnsy hco'
      unfold attrTotal at hrec ⊢
      simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep, Nat.zero_add]
      exact hrec
    | @compute cid node hnode _ _ _ _ hdeps _ =>
      by_cases hcx : cid = p.x
      · subst hcx
        have hco' : FusionInstr.compute p.outId ∈ rest := by
          rcases List.mem_cons.mp hcompO with he | hr
          · have heq : p.outId = p.x := FusionInstr.compute.inj he
            rw [heq, hx] at ho; rw [hx] at hnode; cases ho; cases hnode
            exact absurd (hdeps p.y hoy) hnry
          · exact hr
        have hcin : p.x ∈ (if st.computed.contains p.x then st.computed else p.x :: st.computed) := by
          rw [addUnique_mem_iff]; exact Or.inl rfl
        have hnry' : p.y ∉ p.x :: st.resident := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hne h1.symm
          · exact hnry h2
        have hone := one_side_spillRem spec p.x p.y p.outId nx ny no pred (by simp [pred])
          hx hy ho hne.symm hxnotdep hox hoy hcapY _ _ _ hrest hcin hnry' hnsy hco'
        let st' : FusionState :=
          { st with
            resident := p.x :: st.resident
            computed := if st.computed.contains p.x then st.computed else p.x :: st.computed
            recomputeCostSum := st.recomputeCostSum + if st.computed.contains p.x then node.recomputeCost else 0 }
        have hrem_x := spillRem_eq_spillNodeCost_of_not_slow spec st' p.x hnsx
        change spillRem spec st' p.x ≤ _ at hone
        rw [hrem_x] at hone
        have hmin : spillPairCost spec p ≤ spillNodeCost spec p.x := Nat.min_le_left _ _
        unfold attrTotal at hone ⊢
        simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
        exact Nat.le_trans hmin (Nat.le_trans hone (Nat.add_le_add_left (Nat.le_add_left _ _) _))
      · by_cases hcy : cid = p.y
        · subst hcy
          have hco' : FusionInstr.compute p.outId ∈ rest := by
            rcases List.mem_cons.mp hcompO with he | hr
            · have heq : p.outId = p.y := FusionInstr.compute.inj he
              rw [heq, hy] at ho; rw [hy] at hnode; cases ho; cases hnode
              exact absurd (hdeps p.x hox) hnrx
            · exact hr
          have hcin : p.y ∈ (if st.computed.contains p.y then st.computed else p.y :: st.computed) := by
            rw [addUnique_mem_iff]; exact Or.inl rfl
          have hnrx' : p.x ∉ p.y :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hne h1
            · exact hnrx h2
          have hone := one_side_spillRem spec p.y p.x p.outId ny nx no pred (by simp [pred])
            hy hx ho hne hynotdep hoy hox hcapX _ _ _ hrest hcin hnrx' hnsx hco'
          let st' : FusionState :=
            { st with
              resident := p.y :: st.resident
              computed := if st.computed.contains p.y then st.computed else p.y :: st.computed
              recomputeCostSum := st.recomputeCostSum + if st.computed.contains p.y then node.recomputeCost else 0 }
          have hrem_y := spillRem_eq_spillNodeCost_of_not_slow spec st' p.y hnsy
          change spillRem spec st' p.y ≤ _ at hone
          rw [hrem_y] at hone
          have hmin : spillPairCost spec p ≤ spillNodeCost spec p.y := Nat.min_le_right _ _
          unfold attrTotal at hone ⊢
          simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
          exact Nat.le_trans hmin (Nat.le_trans hone (Nat.add_le_add_left (Nat.le_add_left _ _) _))
        · have hco' : FusionInstr.compute p.outId ∈ rest := by
            rcases List.mem_cons.mp hcompO with he | hr
            · cases he; rw [ho] at hnode; cases hnode; exact absurd (hdeps p.x hox) hnrx
            · exact hr
          have hnrx' : p.x ∉ cid :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hcx h1.symm
            · exact hnrx h2
          have hnry' : p.y ∉ cid :: st.resident := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hcy h1.symm
            · exact hnry h2
          have hrec := ih hnrx' hnry' hnsx hnsy hco'
          unfold attrTotal at hrec ⊢
          simp only [traceLoadBytesBy, traceStoreBytesBy, traceRecomputeBy, hfstep]
          exact Nat.le_trans hrec (Nat.add_le_add_left (Nat.le_add_left _ _) _)

private theorem totalSpillCost_lower (spec : FusionDAGSpec)
    (hv : validFusionSpec spec = true)
    (st0 stF : FusionState) (ins : List FusionInstr)
    (ht : ValidFusionTrace spec st0 ins stF)
    (houts : ∀ node ∈ spec.nodes, node.isOutput = true → node.id ∈ stF.storedOutputs)
    (hinitRes : st0.resident = [])
    (hinitSlow : st0.inSlowMem = initSlowMem spec.nodes)
    (hinitOut : st0.storedOutputs = [])
    (pairs : List SpillPair)
    (hnd : (spillPairIds pairs).Nodup)
    (hchk : ∀ p ∈ pairs, checkSpillPair spec p = true) :
    totalSpillCost spec pairs ≤
      attrTotal spec (fun id => (spillPairIds pairs).contains id) st0 ins := by
  induction pairs with
  | nil => simp [totalSpillCost]
  | cons p rest ih =>
    simp only [spillPairIds, List.nodup_cons, List.mem_cons] at hnd
    rcases hnd with ⟨hx_not, hnd1⟩
    rcases hnd1 with ⟨hy_not, hnd_rest⟩
    have hne : p.x ≠ p.y := fun h => hx_not (Or.inl h)
    have hp := hchk p (List.mem_cons_self _ _)
    unfold checkSpillPair at hp
    cases hx : spec.nodes[p.x]? with
    | none => rw [hx] at hp; cases hp
    | some nx =>
      cases hy : spec.nodes[p.y]? with
      | none => rw [hx, hy] at hp; cases hp
      | some ny =>
        cases ho : spec.nodes[p.outId]? with
        | none => rw [hx, hy, ho] at hp; cases hp
        | some no =>
          rw [hx, hy, ho] at hp
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
            decide_eq_true_eq] at hp
          rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnxI⟩, _⟩, hnyI⟩, _⟩, hnoO⟩, hnoI⟩, hynotdep⟩, hxnotdep⟩, hox⟩, hoy⟩, hcapX⟩, hcapY⟩
          have hno_in_nodes : no ∈ spec.nodes := by
            have := List.getElem?_eq_some_iff.mp ho; rcases this with ⟨hlt, heq⟩; rw [← heq]; exact List.getElem_mem hlt
          have hno_id : no.id = p.outId := by
            have := getElem?_of_mem_validSpec spec no hv hno_in_nodes
            by_cases h : no.id = p.outId
            · exact h
            · exfalso
              have hlen : validFusionSpec spec = true := hv
              simp only [validFusionSpec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hlen
              obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp ho
              have hchk_o := hlen.2 p.outId (by omega)
              rw [ho] at hchk_o; simp only [Bool.and_eq_true, beq_iff_eq] at hchk_o
              exact h hchk_o.1.1
          have hcompO : FusionInstr.compute p.outId ∈ ins :=
            noninput_output_computed spec st0 stF ins p.outId ht
              (by simp [hinitRes])
              (by rw [hinitSlow]; exact not_mem_initSlowMem_of_noninput spec p.outId no hv ho hnoI)
              (by simp [hinitOut])
              (hno_id ▸ houts no hno_in_nodes hnoO)
          have hp_lb := spill_pair_lower spec p nx ny no hx hy ho hne
            (fun hm => by have := (contains_iff_mem _ _).mpr hm; rw [hynotdep] at this; cases this)
            (fun hm => by have := (contains_iff_mem _ _).mpr hm; rw [hxnotdep] at this; cases this)
            ((contains_iff_mem _ _).mp hox) ((contains_iff_mem _ _).mp hoy)
            hcapX hcapY st0 stF ins ht
            (by simp [hinitRes]) (by simp [hinitRes])
            (by rw [hinitSlow]; exact not_mem_initSlowMem_of_noninput spec p.x nx hv hx hnxI)
            (by rw [hinitSlow]; exact not_mem_initSlowMem_of_noninput spec p.y ny hv hy hnyI)
            hcompO
          have hrest_lb := ih hnd_rest (fun q hq => hchk q (List.mem_cons_of_mem _ hq))
          let p1 : Nat → Bool := fun id => id == p.x || id == p.y
          let p2 : Nat → Bool := fun id => (spillPairIds rest).contains id
          have hdisj : ∀ id, !(p1 id && p2 id) = true := by
            intro id
            cases h1 : p1 id <;> cases h2 : p2 id
            · rfl
            · rfl
            · rfl
            · exfalso
              have hm := (contains_iff_mem _ _).mp h2
              simp only [p1, Bool.or_eq_true, beq_iff_eq] at h1
              rcases h1 with rfl | rfl
              · exact hx_not (Or.inr hm)
              · exact hy_not hm
          have hls := traceLoadBytesBy_split spec p1 p2 hdisj ins
          have hss := traceStoreBytesBy_split spec p1 p2 hdisj ins
          have hrs := traceRecomputeBy_split spec st0 stF ins ht p1 p2 hdisj
          have hmono_eq : ∀ id, (p1 id || p2 id) = true → (spillPairIds (p :: rest)).contains id = true := by
            intro id h
            simp only [p1, p2, Bool.or_eq_true, beq_iff_eq] at h
            rw [contains_iff_mem]; simp only [spillPairIds, List.mem_cons]
            rcases h with (rfl | rfl) | hr
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ((contains_iff_mem _ _).mp hr))
          have hlm := traceLoadBytesBy_mono spec (fun id => p1 id || p2 id) _ hmono_eq ins
          have hsm := traceStoreBytesBy_mono spec (fun id => p1 id || p2 id) _ hmono_eq ins
          have hrm := traceRecomputeBy_mono spec st0 stF ins ht (fun id => p1 id || p2 id) _ hmono_eq
          have hlmul : spec.loadUnitCost * (traceLoadBytesBy spec p1 ins + traceLoadBytesBy spec p2 ins) ≤
              spec.loadUnitCost * traceLoadBytesBy spec (fun id => (spillPairIds (p :: rest)).contains id) ins :=
            Nat.mul_le_mul_left _ (Nat.le_trans hls hlm)
          have hsmul : spec.storeUnitCost * (traceStoreBytesBy spec p1 ins + traceStoreBytesBy spec p2 ins) ≤
              spec.storeUnitCost * traceStoreBytesBy spec (fun id => (spillPairIds (p :: rest)).contains id) ins :=
            Nat.mul_le_mul_left _ (Nat.le_trans hss hsm)
          rw [Nat.mul_add] at hlmul hsmul
          have h1 : spec.loadUnitCost * traceLoadBytesBy spec p1 ins + spec.loadUnitCost * traceLoadBytesBy spec p2 ins ≤
              spec.loadUnitCost * traceLoadBytesBy spec (fun id => (spillPairIds (p :: rest)).contains id) ins := hlmul
          have h2 : spec.storeUnitCost * traceStoreBytesBy spec p1 ins + spec.storeUnitCost * traceStoreBytesBy spec p2 ins ≤
              spec.storeUnitCost * traceStoreBytesBy spec (fun id => (spillPairIds (p :: rest)).contains id) ins := hsmul
          have h3 : traceRecomputeBy spec p1 st0 ins + traceRecomputeBy spec p2 st0 ins ≤
              traceRecomputeBy spec (fun id => (spillPairIds (p :: rest)).contains id) st0 ins :=
            Nat.le_trans hrs hrm
          have hsum_ineq : totalSpillCost spec (p :: rest) = spillPairCost spec p + totalSpillCost spec rest := rfl
          unfold attrTotal at hp_lb hrest_lb ⊢
          rw [hsum_ineq]
          have hsum_le :
              (spec.loadUnitCost * traceLoadBytesBy spec p1 ins + spec.storeUnitCost * traceStoreBytesBy spec p1 ins + traceRecomputeBy spec p1 st0 ins) +
              (spec.loadUnitCost * traceLoadBytesBy spec p2 ins + spec.storeUnitCost * traceStoreBytesBy spec p2 ins + traceRecomputeBy spec p2 st0 ins) ≤
              spec.loadUnitCost * traceLoadBytesBy spec (fun id => (spillPairIds (p :: rest)).contains id) ins +
              spec.storeUnitCost * traceStoreBytesBy spec (fun id => (spillPairIds (p :: rest)).contains id) ins +
              traceRecomputeBy spec (fun id => (spillPairIds (p :: rest)).contains id) st0 ins := by omega
          exact Nat.le_trans (Nat.add_le_add hp_lb hrest_lb) hsum_le

-- ============================================================================
-- Part 3: Weighted Hong-Kung S-Partition Epoch Dual Lemma
-- ============================================================================

private theorem dual_packing_card_le (spec : FusionDAGSpec)
    (targets boundary : List Nat) (edgeFlow : List (Nat × Nat × Nat))
    (K C sMax : Nat)
    (hK : 1 ≤ K)
    (hflow_sub : ∀ e ∈ edgeFlow, e.1 ∈ targets ∧ e.2.1 ∈ boundary ∧
      match spec.nodes[e.1]? with | some n => e.2.1 ∈ n.deps | none => False)
    (hdem : ∀ v ∈ targets, K ≤ outFlowSum edgeFlow v)
    (hsup : ∀ d ∈ boundary, inFlowSum edgeFlow d ≤ C * nodeSize spec d)
    (hsmax : 2 * C * spec.capacity < K * (sMax + 1))
    (done depPool : List Nat)
    (hnd_done : done.Nodup)
    (hd_sub : ∀ v ∈ done, v ∈ targets)
    (hdep_in : ∀ v ∈ done, ∀ d,
      (match spec.nodes[v]? with | some n => d ∈ n.deps | none => False) →
      d ∈ boundary → d ∈ depPool)
    (hpool_cap : sumSizes spec (dedupNat depPool) ≤ 2 * spec.capacity) :
    done.length ≤ sMax := by
  let S := (dedupNat depPool).filter (fun d => boundary.contains d)
  let F := edgeFlow.filter (fun e => done.contains e.1)
  -- Lower bound totalFlowWeight F ≥ K * done.length
  have hsum_out_eq : ∀ (fl : List (Nat × Nat × Nat)) (vs : List Nat), vs.Nodup →
      vs.foldl (fun acc v => acc + outFlowSum fl v) 0 =
      totalFlowWeight (fl.filter (fun e => vs.contains e.1)) := by
    have hfold_shift : ∀ (fl : List (Nat × Nat × Nat)) (m : List Nat) (a : Nat),
        m.foldl (fun acc v => acc + outFlowSum fl v) a =
        a + m.foldl (fun acc v => acc + outFlowSum fl v) 0 := by
      intro fl m; induction m with
      | nil => intro a; simp
      | cons y ys ihy =>
        intro a; simp only [List.foldl_cons, Nat.zero_add]
        rw [ihy (a + outFlowSum fl y), ihy (outFlowSum fl y)]; omega
    intro fl; induction fl with
    | nil =>
      intro vs _
      have hz : ∀ (l : List Nat), l.foldl (fun acc v => acc + outFlowSum [] v) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihx => simp only [List.foldl_cons, outFlowSum, Nat.add_zero]; exact ihx
      simp [hz, totalFlowWeight]
    | cons e rest ih =>
      intro vs hndv
      have hfold_step : ∀ (l : List Nat), l.Nodup →
          l.foldl (fun acc v => acc + outFlowSum (e :: rest) v) 0 =
          (if l.contains e.1 then e.2.2 else 0) +
          l.foldl (fun acc v => acc + outFlowSum rest v) 0 := by
        intro l; induction l with
        | nil => intro _; simp [List.contains]
        | cons x xs ihx =>
          intro hndx
          rcases List.nodup_cons.mp hndx with ⟨hnotx, hndxs⟩
          simp only [List.foldl_cons, Nat.zero_add]
          rw [hfold_shift (e :: rest) xs (outFlowSum (e :: rest) x), ihx hndxs]
          rw [hfold_shift rest xs (outFlowSum rest x)]
          change ((if e.1 == x then e.2.2 else 0) + outFlowSum rest x) +
              ((if xs.contains e.1 then e.2.2 else 0) + xs.foldl (fun acc v => acc + outFlowSum rest v) 0) =
            (if (x :: xs).contains e.1 then e.2.2 else 0) +
              (outFlowSum rest x + xs.foldl (fun acc v => acc + outFlowSum rest v) 0)
          by_cases heq : e.1 = x
          · subst heq
            have hcf : xs.contains e.1 = false := by
              cases hh : xs.contains e.1 with
              | false => rfl
              | true => exact absurd ((contains_iff_mem _ _).mp hh) hnotx
            have hct : (e.1 :: xs).contains e.1 = true := (contains_iff_mem _ _).mpr (List.mem_cons_self _ _)
            simp only [beq_self_eq_true, ↓reduceIte, hcf, Bool.false_eq_true, hct]; omega
          · have hbf : (e.1 == x) = false := by
              cases hh : (e.1 == x) with
              | false => rfl
              | true => exact absurd (eq_of_beq hh) heq
            have hcs : (x :: xs).contains e.1 = xs.contains e.1 := by
              cases h1 : (x :: xs).contains e.1 <;> cases h2 : xs.contains e.1
              · rfl
              · exfalso
                have := (contains_iff_mem _ _).mpr (List.mem_cons_of_mem x ((contains_iff_mem _ _).mp h2))
                rw [h1] at this; cases this
              · exfalso
                rcases List.mem_cons.mp ((contains_iff_mem _ _).mp h1) with hEq | hr
                · exact heq hEq
                · have := (contains_iff_mem _ _).mpr hr; rw [h2] at this; cases this
              · rfl
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcs]; omega
      rw [hfold_step vs hndv, ih vs hndv]
      simp only [List.filter_cons]
      cases vs.contains e.1 <;> simp [totalFlowWeight]
  have hsum_in_eq : ∀ (fl : List (Nat × Nat × Nat)) (ds : List Nat), ds.Nodup →
      ds.foldl (fun acc d => acc + inFlowSum fl d) 0 =
      totalFlowWeight (fl.filter (fun e => ds.contains e.2.1)) := by
    have hfold_shift : ∀ (fl : List (Nat × Nat × Nat)) (m : List Nat) (a : Nat),
        m.foldl (fun acc d => acc + inFlowSum fl d) a =
        a + m.foldl (fun acc d => acc + inFlowSum fl d) 0 := by
      intro fl m; induction m with
      | nil => intro a; simp
      | cons y ys ihy =>
        intro a; simp only [List.foldl_cons, Nat.zero_add]
        rw [ihy (a + inFlowSum fl y), ihy (inFlowSum fl y)]; omega
    intro fl; induction fl with
    | nil =>
      intro ds _
      have hz : ∀ (l : List Nat), l.foldl (fun acc d => acc + inFlowSum [] d) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihx => simp only [List.foldl_cons, inFlowSum, Nat.add_zero]; exact ihx
      simp [hz, totalFlowWeight]
    | cons e rest ih =>
      intro ds hndd
      have hfold_step : ∀ (l : List Nat), l.Nodup →
          l.foldl (fun acc d => acc + inFlowSum (e :: rest) d) 0 =
          (if l.contains e.2.1 then e.2.2 else 0) +
          l.foldl (fun acc d => acc + inFlowSum rest d) 0 := by
        intro l; induction l with
        | nil => intro _; simp [List.contains]
        | cons x xs ihx =>
          intro hndx
          rcases List.nodup_cons.mp hndx with ⟨hnotx, hndxs⟩
          simp only [List.foldl_cons, Nat.zero_add]
          rw [hfold_shift (e :: rest) xs (inFlowSum (e :: rest) x), ihx hndxs]
          rw [hfold_shift rest xs (inFlowSum rest x)]
          change ((if e.2.1 == x then e.2.2 else 0) + inFlowSum rest x) +
              ((if xs.contains e.2.1 then e.2.2 else 0) + xs.foldl (fun acc d => acc + inFlowSum rest d) 0) =
            (if (x :: xs).contains e.2.1 then e.2.2 else 0) +
              (inFlowSum rest x + xs.foldl (fun acc d => acc + inFlowSum rest d) 0)
          by_cases heq : e.2.1 = x
          · subst heq
            have hcf : xs.contains e.2.1 = false := by
              cases hh : xs.contains e.2.1 with
              | false => rfl
              | true => exact absurd ((contains_iff_mem _ _).mp hh) hnotx
            have hct : (e.2.1 :: xs).contains e.2.1 = true := (contains_iff_mem _ _).mpr (List.mem_cons_self _ _)
            simp only [beq_self_eq_true, ↓reduceIte, hcf, Bool.false_eq_true, hct]; omega
          · have hbf : (e.2.1 == x) = false := by
              cases hh : (e.2.1 == x) with
              | false => rfl
              | true => exact absurd (eq_of_beq hh) heq
            have hcs : (x :: xs).contains e.2.1 = xs.contains e.2.1 := by
              cases h1 : (x :: xs).contains e.2.1 <;> cases h2 : xs.contains e.2.1
              · rfl
              · exfalso
                have := (contains_iff_mem _ _).mpr (List.mem_cons_of_mem x ((contains_iff_mem _ _).mp h2))
                rw [h1] at this; cases this
              · exfalso
                rcases List.mem_cons.mp ((contains_iff_mem _ _).mp h1) with hEq | hr
                · exact heq hEq
                · have := (contains_iff_mem _ _).mpr hr; rw [h2] at this; cases this
              · rfl
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcs]; omega
      rw [hfold_step ds hndd, ih ds hndd]
      simp only [List.filter_cons]
      cases ds.contains e.2.1 <;> simp [totalFlowWeight]
  have hS_nd : S.Nodup := (nodup_dedupNat depPool).filter _
  have hlower : K * done.length ≤ totalFlowWeight F := by
    rw [← hsum_out_eq edgeFlow done hnd_done]
    have hfold_lb : ∀ (l : List Nat) (init : Nat),
        (∀ v ∈ l, v ∈ targets) →
        init + K * l.length ≤ l.foldl (fun acc v => acc + outFlowSum edgeFlow v) init := by
      intro l; induction l with
      | nil => intro init _; simp
      | cons v rest ih =>
        intro init hsub
        simp only [List.foldl_cons, List.length_cons]
        have hv := hdem v (hsub v (List.mem_cons_self _ _))
        have hr := ih (init + outFlowSum edgeFlow v) (fun u hu => hsub u (List.mem_cons_of_mem _ hu))
        rw [Nat.mul_add, Nat.mul_one]; omega
    simpa using hfold_lb done 0 hd_sub
  have hF_in_S : totalFlowWeight F ≤ totalFlowWeight (edgeFlow.filter (fun e => S.contains e.2.1)) := by
    have hsub : ∀ fl : List (Nat × Nat × Nat),
        (∀ e ∈ fl, e ∈ edgeFlow) →
        totalFlowWeight (fl.filter (fun e => done.contains e.1)) ≤
        totalFlowWeight (fl.filter (fun e => S.contains e.2.1)) := by
      intro fl; induction fl with
      | nil => intro _; simp [totalFlowWeight]
      | cons e rest ih =>
        intro hmem
        have hrec := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        simp only [List.filter_cons]
        cases h1 : done.contains e.1 with
        | false =>
          cases hs : S.contains e.2.1 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, totalFlowWeight]
          · exact hrec
          · omega
        | true =>
          have hv := (contains_iff_mem _ _).mp h1
          have ⟨_, hb, hd⟩ := hflow_sub e (hmem e (List.mem_cons_self _ _))
          have hpin : e.2.1 ∈ depPool := hdep_in e.1 hv e.2.1 hd hb
          have hsin : S.contains e.2.1 = true := by
            rw [contains_iff_mem]
            exact List.mem_filter.mpr ⟨(mem_dedupNat_iff depPool e.2.1).mpr hpin, (contains_iff_mem _ _).mpr hb⟩
          simp only [hsin, ↓reduceIte, totalFlowWeight]; omega
    exact hsub edgeFlow (fun _ h => h)
  have hupper : totalFlowWeight (edgeFlow.filter (fun e => S.contains e.2.1)) ≤ C * sumSizes spec S := by
    rw [← hsum_in_eq edgeFlow S hS_nd]
    have hfold_ub : ∀ (l : List Nat) (init : Nat),
        (∀ d ∈ l, d ∈ boundary) →
        l.foldl (fun acc d => acc + inFlowSum edgeFlow d) init ≤ init + C * sumSizes spec l := by
      intro l; induction l with
      | nil => intro init _; simp [sumSizes]
      | cons d rest ih =>
        intro init hsub
        simp only [List.foldl_cons, sumSizes]
        have hd := hsup d (hsub d (List.mem_cons_self _ _))
        have hr := ih (init + inFlowSum edgeFlow d) (fun u hu => hsub u (List.mem_cons_of_mem _ hu))
        rw [Nat.mul_add]; omega
    simpa using hfold_ub S 0 (fun d hd => (contains_iff_mem _ _).mp (List.mem_filter.mp hd).2)
  have hS_le_pool : sumSizes spec S ≤ sumSizes spec (dedupNat depPool) :=
    sumSizes_le_of_nodup_subset spec S (dedupNat depPool) hS_nd
      (fun a ha => (List.mem_filter.mp ha).1)
  have hchain : K * done.length ≤ 2 * C * spec.capacity := by
    have h1 : C * sumSizes spec S ≤ C * (2 * spec.capacity) :=
      Nat.mul_le_mul_left C (Nat.le_trans hS_le_pool hpool_cap)
    have hcomm : C * (2 * spec.capacity) = 2 * C * spec.capacity := by
      rw [← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_assoc]
    omega
  have hlt : K * done.length < K * (sMax + 1) := Nat.lt_of_le_of_lt hchain hsmax
  have hdone_lt : done.length < sMax + 1 := Nat.lt_of_mul_lt_mul_left hlt
  omega

private def computedInTargets (targets : List Nat) : List FusionInstr → List Nat
  | [] => []
  | .compute id :: rest =>
    if targets.contains id then id :: computedInTargets targets rest
    else computedInTargets targets rest
  | _ :: rest => computedInTargets targets rest

private theorem loadedBytes_mono_trace (spec : FusionDAGSpec) (st0 stF : FusionState)
    (ins : List FusionInstr) (ht : ValidFusionTrace spec st0 ins stF) :
    st0.loadedBytes ≤ stF.loadedBytes := by
  have h := traceLoadBytesAll_eq spec st0 stF ins ht
  omega

private theorem epoch_trace_split (spec : FusionDAGSpec)
    (targets boundary : List Nat) (edgeFlow : List (Nat × Nat × Nat))
    (K C sMax : Nat)
    (hK : 1 ≤ K)
    (hflow_sub : ∀ e ∈ edgeFlow, e.1 ∈ targets ∧ e.2.1 ∈ boundary ∧
      match spec.nodes[e.1]? with | some n => e.2.1 ∈ n.deps | none => False)
    (hdem : ∀ v ∈ targets, K ≤ outFlowSum edgeFlow v)
    (hsup : ∀ d ∈ boundary, inFlowSum edgeFlow d ≤ C * nodeSize spec d)
    (hsmax : 2 * C * spec.capacity < K * (sMax + 1))
    (hboundary_inp : ∀ d ∈ boundary, isInputNode spec d = true)
    (st0 stF : FusionState) (ins : List FusionInstr)
    (ht : ValidFusionTrace spec st0 ins stF) :
    ∀ (accLoaded : Nat) (accDone epochLoaded startRes : List Nat),
      accLoaded ≤ spec.capacity →
      sumSizes spec startRes ≤ spec.capacity →
      sumSizes spec (dedupNat epochLoaded) ≤ accLoaded →
      accDone.Nodup →
      (∀ v ∈ accDone, v ∈ targets) →
      (∀ v ∈ accDone, ∀ d,
        (match spec.nodes[v]? with | some n => d ∈ n.deps | none => False) →
        d ∈ boundary → d ∈ startRes ++ epochLoaded) →
      (∀ d ∈ boundary, d ∈ st0.resident → d ∈ startRes ++ epochLoaded) →
      ∃ q : Nat,
        q * (spec.capacity + 1) ≤ accLoaded + (stF.loadedBytes - st0.loadedBytes) ∧
        (dedupNat (accDone ++ computedInTargets targets ins)).length ≤ (q + 1) * sMax := by
  have hpool_cap_mk : ∀ (sr el : List Nat),
      sumSizes spec sr ≤ spec.capacity →
      sumSizes spec (dedupNat el) ≤ spec.capacity →
      sumSizes spec (dedupNat (sr ++ el)) ≤ 2 * spec.capacity := by
    intro sr el h1 h2
    have hsub : ∀ a ∈ dedupNat (sr ++ el), a ∈ dedupNat sr ++ dedupNat el := by
      intro a ha; rw [mem_dedupNat_iff, List.mem_append] at ha
      rw [List.mem_append]; rcases ha with h | h
      · exact Or.inl ((mem_dedupNat_iff _ _).mpr h)
      · exact Or.inr ((mem_dedupNat_iff _ _).mpr h)
    have hle := sumSizes_le_of_nodup_subset spec _ _ (nodup_dedupNat _) hsub
    rw [sumSizes_append] at hle
    have hsr := sumSizes_dedupNat_le spec sr
    omega
  induction ht with
  | nil _ _ =>
    intro accLoaded accDone epochLoaded startRes hacc hsr hel hnd hsub hdep _
    refine ⟨0, by simp, ?_⟩
    simp only [computedInTargets, List.append_nil, Nat.zero_add, Nat.one_mul]
    have hcard := dual_packing_card_le spec targets boundary edgeFlow K C sMax
      hK hflow_sub hdem hsup hsmax accDone (startRes ++ epochLoaded) hnd hsub hdep
      (hpool_cap_mk startRes epochLoaded hsr (Nat.le_trans hel hacc))
    have hded_le : (dedupNat accDone).length ≤ accDone.length :=
      nodup_length_le_of_subset _ _ (nodup_dedupNat _) (fun a ha => (mem_dedupNat_iff _ _).mp ha)
    omega
  | @cons st _ _ _ rest _ hcap_st hstep hrest_tr ih =>
    intro accLoaded accDone epochLoaded startRes hacc hsr hel hnd hsub hdep hres_inv
    cases hstep with
    | @load lid node hnode _ _ _ hcap_load =>
      have hsz := nodeSize_eq_of_getElem? spec lid node hnode
      have hmono_rest := loadedBytes_mono_trace spec _ _ _ hrest_tr
      dsimp only at hmono_rest
      by_cases hfit : accLoaded + node.size ≤ spec.capacity
      · have hel' : sumSizes spec (dedupNat (lid :: epochLoaded)) ≤ accLoaded + node.size := by
          simp only [dedupNat]; split
          · omega
          · change nodeSize spec lid + sumSizes spec (dedupNat epochLoaded) ≤ accLoaded + node.size
            rw [hsz]; omega
        have hdep' : ∀ v ∈ accDone, ∀ d,
            (match spec.nodes[v]? with | some n => d ∈ n.deps | none => False) →
            d ∈ boundary → d ∈ startRes ++ (lid :: epochLoaded) := by
          intro v hv d hd hb
          have := hdep v hv d hd hb
          rw [List.mem_append] at this ⊢
          rcases this with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
        have hres' : ∀ d ∈ boundary, d ∈ lid :: st.resident → d ∈ startRes ++ (lid :: epochLoaded) := by
          intro d hb hm; rw [List.mem_append]
          rcases List.mem_cons.mp hm with rfl | hr
          · exact Or.inr (List.mem_cons_self _ _)
          · rcases List.mem_append.mp (hres_inv d hb hr) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2)
        obtain ⟨q, hload_q, hcard_q⟩ := ih (accLoaded + node.size) accDone (lid :: epochLoaded)
          startRes hfit hsr hel' hnd hsub hdep' hres'
        refine ⟨q, ?_, ?_⟩
        · dsimp only at hload_q; omega
        · simpa [computedInTargets] using hcard_q
      · -- Epoch overflows: close current epoch and start a fresh one after this load!
        have hcur_card : accDone.length ≤ sMax :=
          dual_packing_card_le spec targets boundary edgeFlow K C sMax
            hK hflow_sub hdem hsup hsmax accDone (startRes ++ epochLoaded) hnd hsub hdep
            (hpool_cap_mk startRes epochLoaded hsr (Nat.le_trans hel hacc))
        have hnew_sr : sumSizes spec (lid :: st.resident) ≤ spec.capacity := by
          rw [sumSizes_eq_residentBytes]; simp only [residentBytes, hsz]
          omega
        have hres_new : ∀ d ∈ boundary, d ∈ lid :: st.resident → d ∈ (lid :: st.resident) ++ [] := by
          intro d _ hm; simpa using hm
        obtain ⟨q, hload_q, hcard_q⟩ := ih 0 [] [] (lid :: st.resident)
          (Nat.zero_le _) hnew_sr (by simp [dedupNat, sumSizes]) List.nodup_nil
          (fun _ h => by cases h) (fun _ h => by cases h) hres_new
        refine ⟨q + 1, ?_, ?_⟩
        · dsimp only at hload_q; rw [Nat.add_mul, Nat.one_mul]; omega
        · simp only [computedInTargets, List.nil_append] at hcard_q ⊢
          have hsub_u : ∀ a ∈ dedupNat (accDone ++ computedInTargets targets rest),
              a ∈ accDone ++ dedupNat (computedInTargets targets rest) := by
            intro a ha; rw [mem_dedupNat_iff, List.mem_append] at ha
            rw [List.mem_append]; rcases ha with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ((mem_dedupNat_iff _ _).mpr h2)
          have hle_u := nodup_length_le_of_subset _ _ (nodup_dedupNat _) hsub_u
          rw [List.length_append] at hle_u
          rw [Nat.add_mul, Nat.one_mul]; omega
    | @compute cid node hnode _ hnotIn _ _ hdeps _ =>
      have hres' : ∀ d ∈ boundary, d ∈ cid :: st.resident → d ∈ startRes ++ epochLoaded := by
        intro d hb hm
        rcases List.mem_cons.mp hm with rfl | hr
        · have := hboundary_inp d hb; simp [isInputNode, hnode, hnotIn] at this
        · exact hres_inv d hb hr
      by_cases htgt : targets.contains cid = true
      · have hcid_t : cid ∈ targets := (contains_iff_mem _ _).mp htgt
        let accDone' := if accDone.contains cid then accDone else cid :: accDone
        have hnd' : accDone'.Nodup := by
          simp only [accDone']; split
          · exact hnd
          · rename_i hnc; exact List.nodup_cons.mpr ⟨fun hm => hnc ((contains_iff_mem _ _).mpr hm), hnd⟩
        have hsub' : ∀ v ∈ accDone', v ∈ targets := by
          intro v hv; simp only [accDone'] at hv; split at hv
          · exact hsub v hv
          · rcases List.mem_cons.mp hv with rfl | hr
            · exact hcid_t
            · exact hsub v hr
        have hdep' : ∀ v ∈ accDone', ∀ d,
            (match spec.nodes[v]? with | some n => d ∈ n.deps | none => False) →
            d ∈ boundary → d ∈ startRes ++ epochLoaded := by
          intro v hv d hd hb; simp only [accDone'] at hv
          have hcase : v = cid ∨ v ∈ accDone := by
            split at hv
            · exact Or.inr hv
            · exact List.mem_cons.mp hv
          rcases hcase with rfl | hr
          · rw [hnode] at hd; exact hres_inv d hb (hdeps d hd)
          · exact hdep v hr d hd hb
        obtain ⟨q, hload_q, hcard_q⟩ := ih accLoaded accDone' epochLoaded startRes
          hacc hsr hel hnd' hsub' hdep' hres'
        refine ⟨q, hload_q, ?_⟩
        simp only [computedInTargets, htgt, ↓reduceIte]
        have hsame : ∀ a ∈ dedupNat (accDone ++ cid :: computedInTargets targets rest),
            a ∈ dedupNat (accDone' ++ computedInTargets targets rest) := by
          intro a ha; rw [mem_dedupNat_iff] at ha ⊢
          rw [List.mem_append] at ha ⊢
          rcases ha with h1 | h2
          · left; simp only [accDone']
            split
            · exact h1
            · exact List.mem_cons_of_mem _ h1
          · rcases List.mem_cons.mp h2 with rfl | hr
            · left; simp only [accDone']; split
              · rename_i hc; exact (contains_iff_mem _ _).mp hc
              · exact List.mem_cons_self _ _
            · exact Or.inr hr
        have hle := nodup_length_le_of_subset _ _ (nodup_dedupNat _) hsame
        omega
      · have hcf : targets.contains cid = false := by cases h : targets.contains cid <;> simp_all
        obtain ⟨q, hload_q, hcard_q⟩ := ih accLoaded accDone epochLoaded startRes
          hacc hsr hel hnd hsub hdep hres'
        refine ⟨q, hload_q, ?_⟩
        simp only [computedInTargets, hcf, Bool.false_eq_true, ↓reduceIte]
        exact hcard_q
    | store _ _ _ =>
      obtain ⟨q, hload_q, hcard_q⟩ := ih accLoaded accDone epochLoaded startRes
        hacc hsr hel hnd hsub hdep hres_inv
      exact ⟨q, hload_q, by simpa [computedInTargets] using hcard_q⟩
    | @evict eid _ _ =>
      have hres' : ∀ d ∈ boundary, d ∈ st.resident.erase eid → d ∈ startRes ++ epochLoaded :=
        fun d hb hm => hres_inv d hb (List.mem_of_mem_erase hm)
      obtain ⟨q, hload_q, hcard_q⟩ := ih accLoaded accDone epochLoaded startRes
        hacc hsr hel hnd hsub hdep hres'
      exact ⟨q, hload_q, by simpa [computedInTargets] using hcard_q⟩

private theorem mem_computedInTargets_of_compute (targets : List Nat) (ins : List FusionInstr)
    (id : Nat) (ht : id ∈ targets) (hc : FusionInstr.compute id ∈ ins) :
    id ∈ computedInTargets targets ins := by
  induction ins with
  | nil => cases hc
  | cons instr rest ih =>
    rcases List.mem_cons.mp hc with heq | hr
    · subst heq; simp only [computedInTargets, (contains_iff_mem _ _).mpr ht, ↓reduceIte, List.mem_cons, true_or]
    · cases instr with
      | compute cid =>
        simp only [computedInTargets]; split
        · exact List.mem_cons_of_mem _ (ih hr)
        · exact ih hr
      | load _ => simpa [computedInTargets] using ih hr
      | store _ => simpa [computedInTargets] using ih hr
      | evict _ => simpa [computedInTargets] using ih hr

-- ============================================================================
-- Part 4: Master Soundness Theorem (`checkPebblingCutCert_sound`)
-- ============================================================================

/-- **Master Soundness Theorem (`checkPebblingCutCert_sound`)**:
    If `checkPebblingCutCert spec cert expectedLB = true`, then for EVERY valid
    schedule `instrs` and cost `expectedCost` accepted by `checkFusionRematDAG`:
    1. When `cert.scope = .restricted_no_recompute`, `spec.allowRecompute = false`.
    2. When `cert.scope = .full_contract`, the bound holds UNCONDITIONALLY across
       all traces (including arbitrary `allowRecompute = true` schedules).
    3. `expectedLB ≤ expectedCost`! -/
theorem checkPebblingCutCert_sound
    (spec : FusionDAGSpec)
    (cert : PebblingCutCert)
    (expectedLB : Nat)
    (hcert : checkPebblingCutCert spec cert expectedLB = true) :
    (cert.scope = .restricted_no_recompute → spec.allowRecompute = false) ∧
    (∀ (instrs : List FusionInstr) (expectedCost : Nat),
      checkFusionRematDAG spec instrs expectedCost = true →
      expectedLB ≤ expectedCost) := by
  unfold checkPebblingCutCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvspec, hscope_ok⟩, hnd_in⟩, hnd_out⟩, hnd_sp⟩, hin_ok⟩, hout_ok⟩, hsp_ok⟩, hepoch_ok⟩, hlb_le⟩
  refine ⟨?_, ?_⟩
  · intro hsr; rw [hsr] at hscope_ok; simpa using hscope_ok
  · intro instrs expectedCost hdag
    obtain ⟨_, _, _, finalSt, htrace, _, houts, hcost_eq⟩ :=
      checkFusionRematDAG_sound spec instrs expectedCost hdag
    rw [← hcost_eq]
    have hload_all := traceLoadBytesAll_eq spec (initFusionState spec) finalSt instrs htrace
    have hstore_all := traceStoreBytesAll_eq spec (initFusionState spec) finalSt instrs htrace
    have hrec_all := traceRecomputeAll_eq spec (initFusionState spec) finalSt instrs htrace
    simp only [initFusionState, Nat.zero_add] at hload_all hstore_all hrec_all
    -- 1. Compulsory input loads
    have hin_loads : ∀ d ∈ cert.requiredInputs, FusionInstr.load d ∈ instrs := by
      intro d hd
      have hreq := hin_ok d hd
      unfold inputRequired at hreq
      cases hnd : spec.nodes[d]? with
      | none => rw [hnd] at hreq; cases hreq
      | some nd =>
        rw [hnd] at hreq
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true,
          Bool.not_eq_true'] at hreq
        rcases hreq with ⟨⟨hdid, hdin⟩, hwhy⟩
        have hnd_mem : nd ∈ spec.nodes := by
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hnd; rw [← heq]; exact List.getElem_mem hlt
        rcases hwhy with hdo | ⟨u, humem, ⟨huO, huI⟩, hud⟩
        · have hst := mem_storedOutputs_implies_store spec _ finalSt instrs d htrace
            (by simp [initFusionState]) (hdid ▸ houts nd hnd_mem hdo)
          exact input_stored_implies_load spec _ finalSt instrs d htrace
            (by simp [isInputNode, hnd, hdin]) (by simp [initFusionState]) hst
        · have hgu := getElem?_of_mem_validSpec spec u hvspec humem
          have hco := noninput_output_computed spec _ finalSt instrs u.id htrace
            (by simp [initFusionState])
            (by simp [initFusionState]; exact not_mem_initSlowMem_of_noninput spec u.id u hvspec hgu huI)
            (by simp [initFusionState]) (houts u humem huO)
          exact dep_loaded_of_compute spec _ finalSt instrs u.id d u htrace hgu
            ((contains_iff_mem _ _).mp hud) (by simp [isInputNode, hnd, hdin]) (by simp [initFusionState]) hco
    have hcomp_load_attr : sumSizes spec cert.requiredInputs ≤
        traceLoadBytesBy spec (fun id => cert.requiredInputs.contains id) instrs :=
      traceLoadBytesBy_ge_of_loads spec _ cert.requiredInputs instrs (nodupBool_sound hnd_in)
        (fun id hid => (contains_iff_mem _ _).mpr hid) hin_loads
    -- 2. Compulsory output stores
    have hout_stores : ∀ o ∈ cert.requiredOutputs, FusionInstr.store o ∈ instrs := by
      intro o ho
      have hc := hout_ok o ho
      cases hno : spec.nodes[o]? with
      | none => rw [hno] at hc; cases hc
      | some no =>
        rw [hno] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hno_mem : no ∈ spec.nodes := by
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hno; rw [← heq]; exact List.getElem_mem hlt
        exact mem_storedOutputs_implies_store spec _ finalSt instrs o htrace
          (by simp [initFusionState]) (hc.1 ▸ houts no hno_mem hc.2)
    have hcomp_store_attr : sumSizes spec cert.requiredOutputs ≤
        traceStoreBytesBy spec (fun id => cert.requiredOutputs.contains id) instrs :=
      traceStoreBytesBy_ge_of_stores spec _ cert.requiredOutputs instrs (nodupBool_sound hnd_out)
        (fun id hid => (contains_iff_mem _ _).mpr hid) hout_stores
    -- 3. Disjoint spill pairs
    have hspill_attr : totalSpillCost spec cert.spillPairs ≤
        attrTotal spec (fun id => (spillPairIds cert.spillPairs).contains id) (initFusionState spec) instrs :=
      totalSpillCost_lower spec hvspec (initFusionState spec) finalSt instrs htrace houts rfl rfl rfl
        cert.spillPairs (nodupBool_sound hnd_sp) hsp_ok
    -- Disjointness between spillPairIds and requiredInputs / requiredOutputs
    have hsp_nonIO : ∀ id ∈ spillPairIds cert.spillPairs,
        match spec.nodes[id]? with
        | some n => n.isInput = false ∧ n.isOutput = false
        | none => False := by
      have hgen : ∀ ps : List SpillPair, (∀ p ∈ ps, checkSpillPair spec p = true) →
          ∀ id ∈ spillPairIds ps, match spec.nodes[id]? with
          | some n => n.isInput = false ∧ n.isOutput = false | none => False := by
        intro ps; induction ps with
        | nil => intro _ _ h; cases h
        | cons p rest ih =>
          intro hall id hid
          rcases List.mem_cons.mp hid with rfl | h1
          · have hp := hall p (List.mem_cons_self _ _)
            unfold checkSpillPair at hp
            cases hx : spec.nodes[p.x]? with
            | none => rw [hx] at hp; cases hp
            | some nx =>
              cases hy : spec.nodes[p.y]? with
              | none => rw [hx, hy] at hp; cases hp
              | some ny =>
                cases ho : spec.nodes[p.outId]? with
                | none => rw [hx, hy, ho] at hp; cases hp
                | some no =>
                  rw [hx, hy, ho] at hp
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
                  exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.2⟩
          · rcases List.mem_cons.mp h1 with rfl | hr
            · have hp := hall p (List.mem_cons_self _ _)
              unfold checkSpillPair at hp
              cases hx : spec.nodes[p.x]? with
              | none => rw [hx] at hp; cases hp
              | some nx =>
                cases hy : spec.nodes[p.y]? with
                | none => rw [hx, hy] at hp; cases hp
                | some ny =>
                  cases ho : spec.nodes[p.outId]? with
                  | none => rw [hx, hy, ho] at hp; cases hp
                  | some no =>
                    rw [hx, hy, ho] at hp
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
                    exact ⟨hp.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.2⟩
            · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) id hr
      exact hgen cert.spillPairs hsp_ok
    have hdisj_in : ∀ id, !(cert.requiredInputs.contains id && (spillPairIds cert.spillPairs).contains id) = true := by
      intro id
      cases h1 : cert.requiredInputs.contains id <;> cases h2 : (spillPairIds cert.spillPairs).contains id <;> try rfl
      exfalso
      have hreq := hin_ok id ((contains_iff_mem _ _).mp h1)
      have hnio := hsp_nonIO id ((contains_iff_mem _ _).mp h2)
      unfold inputRequired at hreq
      cases hnd : spec.nodes[id]? with
      | none => rw [hnd] at hreq; cases hreq
      | some nd =>
        rw [hnd] at hreq hnio
        simp only [Bool.and_eq_true] at hreq
        rw [hnio.1] at hreq; cases hreq.1.2
    have hdisj_out : ∀ id, !(cert.requiredOutputs.contains id && (spillPairIds cert.spillPairs).contains id) = true := by
      intro id
      cases h1 : cert.requiredOutputs.contains id <;> cases h2 : (spillPairIds cert.spillPairs).contains id <;> try rfl
      exfalso
      have hc := hout_ok id ((contains_iff_mem _ _).mp h1)
      have hnio := hsp_nonIO id ((contains_iff_mem _ _).mp h2)
      cases hnd : spec.nodes[id]? with
      | none => rw [hnd] at hc; cases hc
      | some nd =>
        rw [hnd] at hc hnio
        simp only [Bool.and_eq_true] at hc
        rw [hnio.2] at hc; cases hc.2
    have hload_sum : sumSizes spec cert.requiredInputs +
        traceLoadBytesBy spec (fun id => (spillPairIds cert.spillPairs).contains id) instrs ≤ finalSt.loadedBytes := by
      have hsp := traceLoadBytesBy_split spec (fun id => cert.requiredInputs.contains id)
        (fun id => (spillPairIds cert.spillPairs).contains id) hdisj_in instrs
      have hm := traceLoadBytesBy_mono spec (fun id => cert.requiredInputs.contains id || (spillPairIds cert.spillPairs).contains id)
        (fun _ => true) (fun _ _ => rfl) instrs
      exact Nat.le_trans (Nat.add_le_add_right hcomp_load_attr _) (by rw [hload_all]; exact Nat.le_trans hsp hm)
    have hstore_sum : sumSizes spec cert.requiredOutputs +
        traceStoreBytesBy spec (fun id => (spillPairIds cert.spillPairs).contains id) instrs ≤ finalSt.storedBytes := by
      have hsp := traceStoreBytesBy_split spec (fun id => cert.requiredOutputs.contains id)
        (fun id => (spillPairIds cert.spillPairs).contains id) hdisj_out instrs
      have hm := traceStoreBytesBy_mono spec (fun id => cert.requiredOutputs.contains id || (spillPairIds cert.spillPairs).contains id)
        (fun _ => true) (fun _ _ => rfl) instrs
      exact Nat.le_trans (Nat.add_le_add_right hcomp_store_attr _) (by rw [hstore_all]; exact Nat.le_trans hsp hm)
    have hrec_sum : traceRecomputeBy spec (fun id => (spillPairIds cert.spillPairs).contains id) (initFusionState spec) instrs ≤
        finalSt.recomputeCostSum := by
      have hm := traceRecomputeBy_mono spec (initFusionState spec) finalSt instrs htrace
        (fun id => (spillPairIds cert.spillPairs).contains id) (fun _ => true) (fun _ _ => rfl)
      rw [hrec_all]
      exact hm
    have hbase_lb : spec.loadUnitCost * sumSizes spec cert.requiredInputs +
        spec.storeUnitCost * sumSizes spec cert.requiredOutputs +
        totalSpillCost spec cert.spillPairs ≤ fusionTotalCost spec finalSt := by
      have h1 := Nat.mul_le_mul_left spec.loadUnitCost hload_sum
      have h2 := Nat.mul_le_mul_left spec.storeUnitCost hstore_sum
      rw [Nat.mul_add] at h1 h2
      unfold fusionTotalCost
      unfold attrTotal at hspill_attr
      omega
    -- 4. Hong-Kung epoch load bound
    have hepoch_load_lb : (cert.minEpochs - 1) * (spec.capacity + 1) ≤ finalSt.loadedBytes := by
      unfold checkEpochDual at hepoch_ok
      split at hepoch_ok
      · simp only [beq_iff_eq] at hepoch_ok; rw [hepoch_ok]; simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hepoch_ok
        rcases hepoch_ok with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd_t, _⟩, hK⟩, _⟩, _⟩, _⟩, htgt_ok⟩, hbnd_ok⟩, hfl_ok⟩, hdem_ok⟩, hsup_ok⟩, hsmax⟩, hminE⟩
        have hfl_sub : ∀ e ∈ cert.edgeFlow, e.1 ∈ cert.epochTargets ∧ e.2.1 ∈ cert.boundaryInputs ∧
            match spec.nodes[e.1]? with | some n => e.2.1 ∈ n.deps | none => False := by
          intro e he
          have hc := hfl_ok e he
          simp only [Bool.and_eq_true] at hc
          refine ⟨(contains_iff_mem _ _).mp hc.1.1, (contains_iff_mem _ _).mp hc.1.2, ?_⟩
          cases hne : spec.nodes[e.1]? with
          | none => rw [hne] at hc; cases hc.2
          | some n => rw [hne] at hc; exact (contains_iff_mem _ _).mp hc.2
        have hbnd_inp : ∀ d ∈ cert.boundaryInputs, isInputNode spec d = true := by
          intro d hd
          have hc := hbnd_ok d hd
          cases hnd : spec.nodes[d]? with
          | none => rw [hnd] at hc; cases hc
          | some n => rw [hnd] at hc; simp only [Bool.and_eq_true] at hc; simp [isInputNode, hnd, hc.2]
        obtain ⟨q, hq_load, hq_card⟩ := epoch_trace_split spec cert.epochTargets cert.boundaryInputs
          cert.edgeFlow cert.minDemandK cert.maxSupplyC cert.sMax hK hfl_sub hdem_ok hsup_ok hsmax
          hbnd_inp (initFusionState spec) finalSt instrs htrace 0 [] [] []
          (Nat.zero_le _) (by simp [sumSizes]) (by simp [dedupNat, sumSizes]) List.nodup_nil
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by simp [initFusionState] at h)
        have htgt_in_comp : ∀ v ∈ cert.epochTargets, v ∈ dedupNat (computedInTargets cert.epochTargets instrs) := by
          intro v hv
          rw [mem_dedupNat_iff]
          have hc := htgt_ok v hv
          cases hnv : spec.nodes[v]? with
          | none => rw [hnv] at hc; cases hc
          | some nv =>
            rw [hnv] at hc
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            have hnv_mem : nv ∈ spec.nodes := by
              obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hnv; rw [← heq]; exact List.getElem_mem hlt
            have hco := noninput_output_computed spec _ finalSt instrs v htrace
              (by simp [initFusionState])
              (by simp [initFusionState]; exact not_mem_initSlowMem_of_noninput spec v nv hvspec hnv hc.2)
              (by simp [initFusionState]) (hc.1.1 ▸ houts nv hnv_mem hc.1.2)
            exact mem_computedInTargets_of_compute cert.epochTargets instrs v hv hco
        have hlen_t := nodup_length_le_of_subset cert.epochTargets _ (nodupBool_sound hnd_t) htgt_in_comp
        simp only [List.nil_append] at hq_card
        have hlt_q : (cert.minEpochs - 1) * cert.sMax < (q + 1) * cert.sMax := by omega
        have hq_ge : cert.minEpochs - 1 ≤ q := by
          by_cases hge : cert.minEpochs - 1 ≤ q
          · exact hge
          · exfalso
            have hle : q + 1 ≤ cert.minEpochs - 1 := by omega
            have := Nat.mul_le_mul_right cert.sMax hle
            omega
        have hmul := Nat.mul_le_mul_right (spec.capacity + 1) hq_ge
        simp only [initFusionState, Nat.sub_zero] at hq_load
        omega
    have hcomp_store_tot : sumSizes spec cert.requiredOutputs ≤ finalSt.storedBytes := by
      have hm := traceStoreBytesBy_mono spec (fun id => cert.requiredOutputs.contains id)
        (fun _ => true) (fun _ _ => rfl) instrs
      omega
    have hepoch_lb : spec.loadUnitCost * ((cert.minEpochs - 1) * (spec.capacity + 1)) +
        spec.storeUnitCost * sumSizes spec cert.requiredOutputs ≤ fusionTotalCost spec finalSt := by
      have h1 := Nat.mul_le_mul_left spec.loadUnitCost hepoch_load_lb
      have h2 := Nat.mul_le_mul_left spec.storeUnitCost hcomp_store_tot
      unfold fusionTotalCost
      omega
    unfold certImpliedLB at hlb_le
    have hmax_le : Nat.max
        (spec.loadUnitCost * sumSizes spec cert.requiredInputs +
         spec.storeUnitCost * sumSizes spec cert.requiredOutputs +
         totalSpillCost spec cert.spillPairs)
        (spec.loadUnitCost * ((cert.minEpochs - 1) * (spec.capacity + 1)) +
         spec.storeUnitCost * sumSizes spec cert.requiredOutputs) ≤ fusionTotalCost spec finalSt :=
      Nat.max_le.mpr ⟨hbase_lb, hepoch_lb⟩
    exact Nat.le_trans hlb_le hmax_le

end RaceToZero.Families.PebblingLowerBound
