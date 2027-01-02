-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Certified E-Graph DAG Extraction (`EGraphIRRewrite`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for certified
e-graph DAG extraction with common-subexpression sharing, cyclic e-classes,
and universal peak tensor memory liveness bounds (MLIR `eqsat` / DialEgg CGO 2025).

Given an e-graph `spec` with `numClasses` e-classes (which may contain cycles
such as associativity/commutativity/involution self-loops), `nodes : List ENodeSpec`,
`rootClass`, and tensor memory cap `memCap`, a candidate extraction plan provides
a list of unique `(eclass, enode, rank)` entries.

`checkEGraphIRRewrite_sound` proves ALL invariants:
1. Root e-class `spec.rootClass` is extracted, and no e-class appears twice
   (so shared common subexpressions are materialized and counted ONCE).
2. Every extracted entry chooses a valid e-node belonging to its declared e-class.
3. Closure & **strict acyclicity**: for every extracted entry `e` and every child
   e-class `c` of `e.enode`, `c` is extracted with a strictly smaller topological
   rank `rank(c) < rank(e)` (eliminating all cyclic e-class self-loops and multi-hop
   cycles!).
4. **Universal peak tensor memory bound for EVERY rank timestamp `t : Nat`**:
   `liveTensorMemAt spec plan.entries t ≤ spec.memCap`, proved universally over
   all `t : Nat` from the birth-rank event timestamps!
5. Exact unique shared e-node cost:
   `claimedCost = totalExtractedCost spec plan.entries` and `claimedCost ≤ spec.maxCost`.
-/

namespace RaceToZero.Families.EGraphIRRewrite

/-- One e-node belonging to an e-class, with child e-class references, integer cost,
    and materialized tensor memory footprint. -/
structure ENodeSpec where
  eclass : Nat
  children : List Nat
  cost : Nat
  memFootprint : Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a cyclic e-graph DAG extraction instance. -/
structure EGraphSpec where
  numClasses : Nat
  rootClass : Nat
  memCap : Nat
  maxCost : Nat
  nodes : List ENodeSpec
  deriving Repr, BEq, DecidableEq

/-- One extracted e-class decision with its chosen e-node and topological rank witness. -/
structure ExtractEntry where
  eclass : Nat
  enode : Nat
  rank : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate certified DAG extraction plan. -/
structure EGraphExtractPlan where
  entries : List ExtractEntry
  deriving Repr, BEq, DecidableEq

def defaultENode : ENodeSpec :=
  { eclass := 0, children := [], cost := 0, memFootprint := 0 }

/-- Find the extraction entry for e-class `c`, if present. -/
def findEntry (entries : List ExtractEntry) (c : Nat) : Option ExtractEntry :=
  entries.find? (fun e => e.eclass == c)

/-- Check that all extracted entries have pairwise distinct `eclass` values. -/
def uniqueClasses : List ExtractEntry → Bool
  | [] => true
  | e :: rest => !(rest.any (fun x => x.eclass == e.eclass)) && uniqueClasses rest

/-- Maximum rank at which e-class `e.eclass` is still needed (either its own birth rank
    or the rank of any extracted parent referencing `e.eclass` as a child). -/
def lastUseRank (spec : EGraphSpec) (entries : List ExtractEntry) (e : ExtractEntry) : Nat :=
  entries.foldl (fun acc p =>
    let pNode := spec.nodes.getD p.enode defaultENode
    if pNode.children.contains e.eclass then max acc p.rank else acc) e.rank

/-- Sum of tensor memory footprints of all extracted entries live at rank timestamp `t`
    (`e.rank ≤ t ≤ lastUseRank spec entries e`). -/
def liveMemAux (spec : EGraphSpec) (allEntries : List ExtractEntry) (t : Nat) :
    List ExtractEntry → Nat
  | [] => 0
  | e :: rest =>
    let r := liveMemAux spec allEntries t rest
    let dead := lastUseRank spec allEntries e
    if e.rank ≤ t ∧ t ≤ dead then
      r + (spec.nodes.getD e.enode defaultENode).memFootprint
    else r

/-- Live tensor memory at arbitrary timestamp `t : Nat`. -/
def liveTensorMemAt (spec : EGraphSpec) (entries : List ExtractEntry) (t : Nat) : Nat :=
  liveMemAux spec entries t entries

/-- Exact sum of unique extracted e-node costs (common subexpressions counted once!). -/
def totalExtractedCost (spec : EGraphSpec) (entries : List ExtractEntry) : Nat :=
  entries.foldl (fun acc e => acc + (spec.nodes.getD e.enode defaultENode).cost) 0

/-- Executable pure-core verifier for `EGraphIRRewrite`. -/
def checkEGraphIRRewrite
    (spec : EGraphSpec)
    (plan : EGraphExtractPlan)
    (claimedCost : Nat) : Bool :=
  decide (0 < spec.numClasses) &&
  decide (spec.rootClass < spec.numClasses) &&
  decide (0 < spec.nodes.length) &&
  spec.nodes.all (fun nd =>
    decide (nd.eclass < spec.numClasses) &&
    nd.children.all (fun c => decide (c < spec.numClasses))) &&
  uniqueClasses plan.entries &&
  (findEntry plan.entries spec.rootClass).isSome &&
  -- Every entry chooses a valid e-node of its e-class, with all children extracted at strictly smaller rank
  plan.entries.all (fun e =>
    decide (e.eclass < spec.numClasses) &&
    decide (e.enode < spec.nodes.length) &&
    let nd := spec.nodes.getD e.enode defaultENode
    (nd.eclass == e.eclass) &&
    nd.children.all (fun c =>
      match findEntry plan.entries c with
      | none => false
      | some ec => decide (ec.rank < e.rank))) &&
  -- Universal peak tensor memory check at every birth-rank event
  plan.entries.all (fun e =>
    decide (liveTensorMemAt spec plan.entries e.rank ≤ spec.memCap)) &&
  -- Exact unique shared e-node cost
  (totalExtractedCost spec plan.entries == claimedCost) &&
  decide (claimedCost ≤ spec.maxCost)

-- ============================================================================
-- Universal Peak-Memory & Acyclicity Proofs (pure Init, zero Mathlib)
-- ============================================================================

private theorem liveMemAux_mono
    (spec : EGraphSpec) (allEntries : List ExtractEntry) (t t' : Nat)
    (xs : List ExtractEntry)
    (himp : ∀ e ∈ xs,
      (e.rank ≤ t ∧ t ≤ lastUseRank spec allEntries e) →
      (e.rank ≤ t' ∧ t' ≤ lastUseRank spec allEntries e)) :
    liveMemAux spec allEntries t xs ≤ liveMemAux spec allEntries t' xs := by
  induction xs with
  | nil => simp [liveMemAux]
  | cons e rest ih =>
    simp only [liveMemAux]
    have hprev := ih (fun x hx => himp x (List.mem_cons_of_mem e hx))
    by_cases he : e.rank ≤ t ∧ t ≤ lastUseRank spec allEntries e
    · have he' := himp e (List.mem_cons_self e rest) he
      simp [he, he']; omega
    · simp only [he, ↓reduceIte]
      by_cases he' : e.rank ≤ t' ∧ t' ≤ lastUseRank spec allEntries e
      · simp [he']; omega
      · simp [he']; exact hprev

private theorem liveMemAux_exists_max_born
    (spec : EGraphSpec) (allEntries : List ExtractEntry) (t : Nat)
    (xs : List ExtractEntry) :
    (∀ e ∈ xs, ¬ (e.rank ≤ t ∧ t ≤ lastUseRank spec allEntries e)) ∨
    ∃ eStar ∈ xs,
      eStar.rank ≤ t ∧
      ∀ e ∈ xs,
        (e.rank ≤ t ∧ t ≤ lastUseRank spec allEntries e) →
        e.rank ≤ eStar.rank := by
  induction xs with
  | nil => exact Or.inl (fun _ hx => nomatch hx)
  | cons e rest ih =>
    by_cases he : e.rank ≤ t ∧ t ≤ lastUseRank spec allEntries e
    · rcases ih with hnone | ⟨eStar, hmem, hle, hmax⟩
      · right
        refine ⟨e, List.mem_cons_self e rest, he.1, ?_⟩
        intro x hx hact
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · exact False.elim (hnone x hx' hact)
      · right
        by_cases hcmp : eStar.rank ≤ e.rank
        · refine ⟨e, List.mem_cons_self e rest, he.1, ?_⟩
          intro x hx hact
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax x hx' hact) hcmp
        · refine ⟨eStar, List.mem_cons_of_mem e hmem, hle, ?_⟩
          intro x hx hact
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hmax x hx' hact
    · rcases ih with hnone | ⟨eStar, hmem, hle, hmax⟩
      · left
        intro x hx hact
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact he hact
        · exact hnone x hx' hact
      · right
        refine ⟨eStar, List.mem_cons_of_mem e hmem, hle, ?_⟩
        intro x hx hact
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact False.elim (he hact)
        · exact hmax x hx' hact

private theorem liveMemAux_zero_of_none
    (spec : EGraphSpec) (allEntries : List ExtractEntry) (t : Nat)
    (xs : List ExtractEntry)
    (hnone : ∀ e ∈ xs, ¬ (e.rank ≤ t ∧ t ≤ lastUseRank spec allEntries e)) :
    liveMemAux spec allEntries t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [liveMemAux]
    have h1 := hnone e (List.mem_cons_self e rest)
    simp only [h1, ↓reduceIte]
    exact ih (fun x hx => hnone x (List.mem_cons_of_mem e hx))

/-- Universal peak tensor memory reduction theorem:
    if `liveTensorMemAt spec entries e.rank ≤ cap` holds for every birth rank `e.rank`
    of `e ∈ entries`, then `liveTensorMemAt spec entries t ≤ cap` holds for EVERY `t : Nat`! -/
theorem liveTensorMemAt_le_of_birth_events
    (spec : EGraphSpec) (entries : List ExtractEntry) (cap : Nat)
    (hevt : ∀ e ∈ entries, liveTensorMemAt spec entries e.rank ≤ cap) :
    ∀ t : Nat, liveTensorMemAt spec entries t ≤ cap := by
  intro t
  unfold liveTensorMemAt
  rcases liveMemAux_exists_max_born spec entries t entries with
    hnone | ⟨eStar, hmem, hle, hmax⟩
  · rw [liveMemAux_zero_of_none spec entries t entries hnone]
    exact Nat.zero_le cap
  · have hmono : liveMemAux spec entries t entries ≤ liveMemAux spec entries eStar.rank entries := by
      apply liveMemAux_mono spec entries t eStar.rank entries
      intro e he hact
      exact ⟨hmax e he hact, Nat.le_trans hle hact.2⟩
    exact Nat.le_trans hmono (hevt eStar hmem)

private theorem findEntry_mem (entries : List ExtractEntry) (c : Nat) (e : ExtractEntry)
    (h : findEntry entries c = some e) :
    e ∈ entries ∧ e.eclass = c := by
  unfold findEntry at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, beq_iff_eq.mp h2⟩

private theorem uniqueClasses_sound (entries : List ExtractEntry) (h : uniqueClasses entries = true) :
    ∀ i j, i < entries.length → j < entries.length →
      (entries.getD i { eclass := 0, enode := 0, rank := 0 }).eclass =
      (entries.getD j { eclass := 0, enode := 0, rank := 0 }).eclass →
      i = j := by
  induction entries with
  | nil => intro i j hi; simp at hi
  | cons a rest ih =>
    simp only [uniqueClasses, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro i j hi hj heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.length_cons] at hj
        have hjlt : j' < rest.length := by omega
        have hmem : rest[j'] ∈ rest := List.getElem_mem hjlt
        have heq' : a.eclass = rest[j'].eclass := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt] using heq
        have hany : rest.any (fun x => x.eclass == a.eclass) = true := by
          rw [List.any_eq_true]
          exact ⟨rest[j'], hmem, beq_iff_eq.mpr heq'.symm⟩
        rw [h.1] at hany
        contradiction
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.length_cons] at hi
        have hilt : i' < rest.length := by omega
        have hmem : rest[i'] ∈ rest := List.getElem_mem hilt
        have heq' : rest[i'].eclass = a.eclass := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt] using heq
        have hany : rest.any (fun x => x.eclass == a.eclass) = true := by
          rw [List.any_eq_true]
          exact ⟨rest[i'], hmem, beq_iff_eq.mpr heq'⟩
        rw [h.1] at hany
        contradiction
      | succ j' =>
        simp only [List.length_cons] at hi hj
        have heq' :
            (rest.getD i' { eclass := 0, enode := 0, rank := 0 }).eclass =
            (rest.getD j' { eclass := 0, enode := 0, rank := 0 }).eclass := by
          simpa [List.getD_eq_getElem?_getD] using heq
        exact congrArg Nat.succ (ih h.2 i' j' (by omega) (by omega) heq')

/--
**Master Soundness Theorem (`checkEGraphIRRewrite_sound`):**
Whenever `checkEGraphIRRewrite spec plan claimedCost = true`, ALL of the following hold:
1. Valid e-graph spec (`0 < numClasses`, `rootClass < numClasses`, nonempty `nodes`).
2. Unique e-class extraction (no duplicate e-class in `plan.entries`) and `spec.rootClass`
   is extracted.
3. For every extracted entry `e ∈ plan.entries`:
   - `e.eclass < spec.numClasses` and `e.enode < spec.nodes.length`,
   - Chosen e-node belongs to `e.eclass`: `(spec.nodes.getD e.enode defaultENode).eclass = e.eclass`,
   - Closure & strict DAG acyclicity: every child e-class `c` of `e.enode` is extracted as
     some `ec ∈ plan.entries` with `ec.eclass = c` and `ec.rank < e.rank`.
4. **Universal peak tensor memory bound for EVERY timestamp `t : Nat`:**
   `liveTensorMemAt spec plan.entries t ≤ spec.memCap`.
5. Exact unique shared e-node cost:
   `claimedCost = totalExtractedCost spec plan.entries` and `claimedCost ≤ spec.maxCost`.
-/
theorem checkEGraphIRRewrite_sound
    (spec : EGraphSpec)
    (plan : EGraphExtractPlan)
    (claimedCost : Nat)
    (h : checkEGraphIRRewrite spec plan claimedCost = true) :
    0 < spec.numClasses ∧
    spec.rootClass < spec.numClasses ∧
    0 < spec.nodes.length ∧
    (∀ i j, i < plan.entries.length → j < plan.entries.length →
      (plan.entries.getD i { eclass := 0, enode := 0, rank := 0 }).eclass =
      (plan.entries.getD j { eclass := 0, enode := 0, rank := 0 }).eclass →
      i = j) ∧
    (∃ er ∈ plan.entries, er.eclass = spec.rootClass) ∧
    (∀ e ∈ plan.entries,
      e.eclass < spec.numClasses ∧
      e.enode < spec.nodes.length ∧
      (spec.nodes.getD e.enode defaultENode).eclass = e.eclass ∧
      ∀ c ∈ (spec.nodes.getD e.enode defaultENode).children,
        ∃ ec ∈ plan.entries, ec.eclass = c ∧ ec.rank < e.rank) ∧
    (∀ t : Nat, liveTensorMemAt spec plan.entries t ≤ spec.memCap) ∧
    claimedCost = totalExtractedCost spec plan.entries ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkEGraphIRRewrite at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hCls, hRoot⟩, hNodes⟩, _⟩, hUniq⟩, hRootFound⟩, hEntriesOk⟩, hMemOk⟩, hCostEq⟩, hCostMax⟩
  refine ⟨hCls, hRoot, hNodes, uniqueClasses_sound plan.entries hUniq, ?_, ?_, ?_, hCostEq.symm, hCostMax⟩
  · cases hf : findEntry plan.entries spec.rootClass with
    | none => simp [hf] at hRootFound
    | some er =>
      have ⟨hmem, hec⟩ := findEntry_mem plan.entries spec.rootClass er hf
      exact ⟨er, hmem, hec⟩
  · intro e he
    have heOk := hEntriesOk e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at heOk
    rcases heOk with ⟨⟨hEcls, hEnode⟩, ⟨hBelong, hChildren⟩⟩
    refine ⟨hEcls, hEnode, hBelong, ?_⟩
    intro c hc
    have hcOk := hChildren c hc
    cases hfc : findEntry plan.entries c with
    | none => simp [hfc] at hcOk
    | some ec =>
      simp only [hfc, decide_eq_true_eq] at hcOk
      have ⟨hmem, hec⟩ := findEntry_mem plan.entries c ec hfc
      exact ⟨ec, hmem, hec, hcOk⟩
  · apply liveTensorMemAt_le_of_birth_events spec plan.entries spec.memCap
    intro e he
    exact hMemOk e he

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- Cyclic 4-class e-graph with a self-loop on class 1 (node 2: `1 -> [1]`) and
    diamond CSE sharing on class 0 (`root=3` uses class 1 and class 2, both sharing class 0). -/
private def exEGraphSpec : EGraphSpec :=
  { numClasses := 4
    rootClass := 3
    memCap := 12
    maxCost := 50
    nodes := [
      { eclass := 0, children := [],     cost := 4,  memFootprint := 2 }, -- 0: leaf x
      { eclass := 1, children := [0],    cost := 5,  memFootprint := 3 }, -- 1: f(x)
      { eclass := 1, children := [1],    cost := 1,  memFootprint := 1 }, -- 2: CYCLIC self-loop!
      { eclass := 2, children := [0],    cost := 6,  memFootprint := 3 }, -- 3: g(x)
      { eclass := 3, children := [1, 2], cost := 3,  memFootprint := 4 }, -- 4: add(f(x), g(x)) (shared x!)
      { eclass := 3, children := [0],    cost := 20, memFootprint := 4 }  -- 5: unshared fused heavy
    ] }

/-- Naive extraction picking heavy node 5 (cost 4 + 20 = 24). -/
private def exEGSharedBase : EGraphExtractPlan :=
  { entries := [
      { eclass := 0, enode := 0, rank := 0 },
      { eclass := 3, enode := 5, rank := 1 }
    ] }

/-- Shared CSE DAG extraction picking nodes 0, 1, 3, 4 (cost 4 + 5 + 6 + 3 = 18, peak mem 2+3+3+4=12). -/
private def exEGSharedOpt : EGraphExtractPlan :=
  { entries := [
      { eclass := 0, enode := 0, rank := 0 },
      { eclass := 1, enode := 1, rank := 1 },
      { eclass := 2, enode := 3, rank := 2 },
      { eclass := 3, enode := 4, rank := 3 }
    ] }

/-- Invalid cyclic extraction attempting to pick self-loop node 2 (`eclass 1 -> [1]`). -/
private def exEGCyclic : EGraphExtractPlan :=
  { entries := [
      { eclass := 0, enode := 0, rank := 0 },
      { eclass := 1, enode := 2, rank := 1 },
      { eclass := 2, enode := 3, rank := 2 },
      { eclass := 3, enode := 4, rank := 3 }
    ] }

/-- Invalid missing child extraction (drops eclass 0). -/
private def exEGMissingChild : EGraphExtractPlan :=
  { entries := [
      { eclass := 3, enode := 5, rank := 1 }
    ] }

theorem ex_eg_base_verified : checkEGraphIRRewrite exEGraphSpec exEGSharedBase 24 = true := by decide
theorem ex_eg_opt_verified : checkEGraphIRRewrite exEGraphSpec exEGSharedOpt 18 = true := by decide
theorem ex_eg_cyclic_rejected : checkEGraphIRRewrite exEGraphSpec exEGCyclic 14 = false := by decide
theorem ex_eg_missing_rejected : checkEGraphIRRewrite exEGraphSpec exEGMissingChild 20 = false := by decide

end RaceToZero.Families.EGraphIRRewrite
