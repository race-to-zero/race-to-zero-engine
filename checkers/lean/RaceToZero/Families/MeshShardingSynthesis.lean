-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Multi-Dimensional SPMD DTensor Mesh Sharding Synthesis (`MeshShardingSynthesis`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for `D`-axis
(3D/4D/5D) SPMD DTensor sharding assignment over joint forward-backward operator
DAGs under per-device parameter and peak activation memory caps (Meta AutoParallel).

The checker `checkMeshSharding` verifies:
1. Valid specification (`meshDims` non-empty and positive, `numNodes > 0`, every
   node `v < numNodes` has a non-empty list of legal strategies `S_v`, well-formed
   fixed-boundary constraints, edge redistribution tables, and activation liveness cuts).
2. Valid per-node strategy index `s_v < |S_v|` for every node `v < numNodes`.
3. Fixed boundary / `local_map` sharding constraints (`s_v = req` for every `(v, req)`).
4. Edge sharding-compatibility (every edge `(u, v)` selects a legal pair `(s_u, s_v)`
   with `redistCost(e, s_u, s_v) = some c`, rejecting forbidden transitions such as
   `Replicate → Partial`).
5. Exact per-device parameter memory `∑_v paramMem(v, s_v) ≤ paramCap` and exact
   per-device peak activation memory across every forward-backward liveness cut
   `∀ cut ∈ actCuts, ∑_{v ∈ cut} actMem(v, s_v) ≤ actCap`.
6. Exact total step cost `∑_v compCost(v, s_v) + ∑_{e ∈ E} redistCost(e, s_u, s_v) = claimedCost ≤ maxCost`.
-/

namespace RaceToZero.Families.MeshShardingSynthesis

/-- A single legal DTensor sharding strategy for a DAG operator node. -/
structure NodeStrat where
  compCost : Nat
  paramMem : Nat
  actMem : Nat
  outPlacementId : Nat
  deriving Repr, BEq, DecidableEq

/-- Directed operator DAG edge with exact redistribution collective cost matrix
    (`none` marks a forbidden sharding transition, `some c` gives exact cost `c`). -/
structure ShardingEdge where
  src : Nat
  dst : Nat
  srcCount : Nat
  dstCount : Nat
  redistTable : List (Option Nat)
  deriving Repr, BEq, DecidableEq

/-- Specification of a `D`-axis SPMD DTensor sharding synthesis instance. -/
structure MeshSpec where
  meshDims : List Nat
  numNodes : Nat
  nodeStrategies : List (List NodeStrat)
  fixedNodes : List (Nat × Nat)
  edges : List ShardingEdge
  actCuts : List (List Nat)
  paramCap : Nat
  actCap : Nat
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Boolean universal check over `0 .. n - 1`. -/
def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allNat k p && p k

theorem allNat_sound (n : Nat) (p : Nat → Bool) (h : allNat n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < k
    · exact ih h.1 i hlt
    · have heq : i = k := by omega
      subst heq; exact h.2

/-- Lookup the chosen strategy for node `v`. -/
def chosenStrat (spec : MeshSpec) (assign : Array Nat) (v : Nat) : Option NodeStrat :=
  match spec.nodeStrategies[v]? with
  | none => none
  | some strats =>
    let idx := assign.getD v 0
    strats[idx]?

/-- Lookup redistribution cost for edge `e` under `assign` (`none` if forbidden/OOB). -/
def edgeRedistCost (assign : Array Nat) (e : ShardingEdge) : Option Nat :=
  let su := assign.getD e.src 0
  let sv := assign.getD e.dst 0
  if su < e.srcCount && sv < e.dstCount then
    match e.redistTable[su * e.dstCount + sv]? with
    | some (some c) => some c
    | _ => none
  else
    none

/-- Sum of compute costs across nodes `0 .. k - 1`. -/
def sumCompAux (spec : MeshSpec) (assign : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let c := match chosenStrat spec assign k with
      | some st => st.compCost
      | none => 0
    sumCompAux spec assign k + c

/-- Total compute cost across all `spec.numNodes` nodes. -/
def totalCompCost (spec : MeshSpec) (assign : Array Nat) : Nat :=
  sumCompAux spec assign spec.numNodes

/-- Sum of per-device parameter memory across nodes `0 .. k - 1`. -/
def sumParamAux (spec : MeshSpec) (assign : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let m := match chosenStrat spec assign k with
      | some st => st.paramMem
      | none => 0
    sumParamAux spec assign k + m

/-- Total per-device parameter memory across all `spec.numNodes` nodes. -/
def totalParamMem (spec : MeshSpec) (assign : Array Nat) : Nat :=
  sumParamAux spec assign spec.numNodes

/-- Activation memory of a single liveness cut `cut : List Nat`. -/
def cutActMem (spec : MeshSpec) (assign : Array Nat) : List Nat → Nat
  | [] => 0
  | v :: rest =>
    let a := match chosenStrat spec assign v with
      | some st => st.actMem
      | none => 0
    a + cutActMem spec assign rest

/-- Total redistribution cost across a list of edges (`none` if any edge is forbidden). -/
def totalRedistCost (assign : Array Nat) : List ShardingEdge → Option Nat
  | [] => some 0
  | e :: rest =>
    match edgeRedistCost assign e, totalRedistCost assign rest with
    | some c, some r => some (c + r)
    | _, _ => none

private theorem totalRedistCost_edges_valid
    (assign : Array Nat) (edges : List ShardingEdge) (tot : Nat)
    (h : totalRedistCost assign edges = some tot) :
    ∀ e ∈ edges, ∃ c, edgeRedistCost assign e = some c := by
  induction edges generalizing tot with
  | nil => intro e he; simp at he
  | cons e rest ih =>
    simp only [totalRedistCost] at h
    cases he1 : edgeRedistCost assign e with
    | none => simp [he1] at h
    | some c =>
      cases hr : totalRedistCost assign rest with
      | none => simp [he1, hr] at h
      | some r =>
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact ⟨c, he1⟩
        · exact ih r hr x hrest

/-- Executable pure-core verifier for `MeshShardingSynthesis`. -/
def checkMeshSharding
    (spec : MeshSpec)
    (assignment : List Nat)
    (claimedCost : Nat) : Bool :=
  let V := spec.numNodes
  let arr := assignment.toArray
  -- 1. Spec well-formedness
  decide (0 < spec.meshDims.length) &&
  spec.meshDims.all (fun d => decide (0 < d)) &&
  decide (0 < V) &&
  (spec.nodeStrategies.length == V) &&
  spec.nodeStrategies.all (fun ss => decide (0 < ss.length)) &&
  (assignment.length == V) &&
  spec.fixedNodes.all (fun p => decide (p.1 < V)) &&
  spec.edges.all (fun e =>
    decide (e.src < V) &&
    decide (e.dst < V) &&
    (e.srcCount == (spec.nodeStrategies.getD e.src []).length) &&
    (e.dstCount == (spec.nodeStrategies.getD e.dst []).length) &&
    (e.redistTable.length == e.srcCount * e.dstCount)) &&
  spec.actCuts.all (fun cut => cut.all (fun v => decide (v < V))) &&
  -- 2. Valid strategy index per node
  allNat V (fun v => decide (arr.getD v 0 < (spec.nodeStrategies.getD v []).length)) &&
  -- 3. Fixed boundary / local_map sharding constraints
  spec.fixedNodes.all (fun p => arr.getD p.1 0 == p.2) &&
  -- 4. Exact parameter & peak activation memory caps
  decide (totalParamMem spec arr ≤ spec.paramCap) &&
  spec.actCuts.all (fun cut => decide (cutActMem spec arr cut ≤ spec.actCap)) &&
  -- 5. Edge compatibility & exact total step cost
  match totalRedistCost arr spec.edges with
  | none => false
  | some rCost =>
    let tot := totalCompCost spec arr + rCost
    (tot == claimedCost) && decide (claimedCost ≤ spec.maxCost)

/--
**Master Soundness Theorem (`checkMeshSharding_sound`):**
Whenever `checkMeshSharding spec assignment claimedCost = true`, ALL of the
following invariants hold universally:
1. Non-empty positive `D`-axis device mesh, `0 < numNodes`, and `assignment.length = numNodes`.
2. Valid strategy index for every node `v < numNodes`: `assignment[v] < |S_v|`.
3. Every fixed boundary / `local_map` constraint `(v, req)` is satisfied: `assignment[v] = req`.
4. Exact per-device parameter memory satisfies `totalParamMem spec arr ≤ spec.paramCap`.
5. Exact per-device peak activation memory satisfies `cutActMem spec arr cut ≤ spec.actCap`
   for EVERY liveness cut `cut ∈ spec.actCuts`.
6. Every edge `e ∈ spec.edges` selects a legal (non-forbidden) sharding transition,
   and `totalCompCost spec arr + rCost = claimedCost ≤ spec.maxCost`.
-/
theorem checkMeshSharding_sound
    (spec : MeshSpec)
    (assignment : List Nat)
    (claimedCost : Nat)
    (h : checkMeshSharding spec assignment claimedCost = true) :
    let arr := assignment.toArray
    0 < spec.meshDims.length ∧
    (∀ d ∈ spec.meshDims, 0 < d) ∧
    0 < spec.numNodes ∧
    assignment.length = spec.numNodes ∧
    (∀ v, v < spec.numNodes → arr.getD v 0 < (spec.nodeStrategies.getD v []).length) ∧
    (∀ p ∈ spec.fixedNodes, arr.getD p.1 0 = p.2) ∧
    totalParamMem spec arr ≤ spec.paramCap ∧
    (∀ cut ∈ spec.actCuts, cutActMem spec arr cut ≤ spec.actCap) ∧
    (∃ rCost,
      totalRedistCost arr spec.edges = some rCost ∧
      (∀ e ∈ spec.edges, ∃ c, edgeRedistCost arr e = some c) ∧
      totalCompCost spec arr + rCost = claimedCost ∧
      claimedCost ≤ spec.maxCost) := by
  unfold checkMeshSharding at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMeshPos, hMeshDims⟩, hV⟩, _⟩, _⟩, hLen⟩, _⟩, _⟩, _⟩, hIdx⟩, hFix⟩, hParam⟩, hAct⟩, hRed⟩
  cases hTotR : totalRedistCost assignment.toArray spec.edges with
  | none => simp [hTotR] at hRed
  | some rCost =>
    simp only [hTotR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRed
    refine ⟨hMeshPos, hMeshDims, hV, hLen, ?_, ?_, hParam, ?_, ⟨rCost, rfl, ?_, hRed.1, hRed.2⟩⟩
    · intro v hv
      exact of_decide_eq_true (allNat_sound spec.numNodes _ hIdx v hv)
    · intro p hp
      exact hFix p hp
    · intro cut hcut
      exact hAct cut hcut
    · exact totalRedistCost_edges_valid assignment.toArray spec.edges rCost hTotR

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 3-node 3D-mesh `[2, 2, 2]` toy forward-backward DAG:
    strat 0 = Replicated (fast comp, high param/act mem),
    strat 1 = TP-sharded (moderate comp, half mem),
    strat 2 = FSDP+TP 2D-sharded (slightly higher comp, lowest mem). -/
private def exMeshSpec : MeshSpec :=
  { meshDims := [2, 2, 2]
    numNodes := 3
    nodeStrategies := [
      [{ compCost := 10, paramMem := 40, actMem := 30, outPlacementId := 0 },
       { compCost := 12, paramMem := 20, actMem := 15, outPlacementId := 1 },
       { compCost := 15, paramMem := 10, actMem := 10, outPlacementId := 2 }],
      [{ compCost := 10, paramMem := 40, actMem := 30, outPlacementId := 0 },
       { compCost := 12, paramMem := 20, actMem := 15, outPlacementId := 1 },
       { compCost := 15, paramMem := 10, actMem := 10, outPlacementId := 2 }],
      [{ compCost := 10, paramMem := 40, actMem := 30, outPlacementId := 0 },
       { compCost := 12, paramMem := 20, actMem := 15, outPlacementId := 1 },
       { compCost := 15, paramMem := 10, actMem := 10, outPlacementId := 2 }]
    ]
    fixedNodes := [(0, 1)]
    edges := [
      { src := 0, dst := 1, srcCount := 3, dstCount := 3
        redistTable := [some 0, some 12, none,
                        some 12, some 0, some 8,
                        some 20, some 8, some 0] },
      { src := 1, dst := 2, srcCount := 3, dstCount := 3
        redistTable := [some 0, some 12, none,
                        some 12, some 0, some 8,
                        some 20, some 8, some 0] }
    ]
    actCuts := [[0, 1], [1, 2]]
    paramCap := 60
    actCap := 35
    maxCost := 100 }

/-- Baseline `[1, 2, 2]`: param=40<=60, act cuts=[25,20]<=35, comp=42, redist=8+0=8 => total=50. -/
theorem ex_mesh_baseline_verified : checkMeshSharding exMeshSpec [1, 2, 2] 50 = true := by decide
/-- Optimized `[1, 1, 1]`: param=60<=60, act cuts=[30,30]<=35, comp=36, redist=0+0=0 => total=36. -/
theorem ex_mesh_opt_verified : checkMeshSharding exMeshSpec [1, 1, 1] 36 = true := by decide
/-- Rejected: `[1, 0, 1]` exceeds paramCap (20+40+20=80 > 60) and actCap (15+30=45 > 35). -/
theorem ex_mesh_oom_rejected : checkMeshSharding exMeshSpec [1, 0, 1] 58 = false := by decide
/-- Rejected: `[1, 0, 2]` uses forbidden `Replicate → Partial` edge transition `0 -> 2`. -/
theorem ex_mesh_forbidden_edge_rejected : checkMeshSharding exMeshSpec [1, 0, 2] 49 = false := by decide
/-- Rejected: `[2, 2, 2]` violates fixed boundary node 0 == 1. -/
theorem ex_mesh_fixed_rejected : checkMeshSharding exMeshSpec [2, 2, 2] 45 = false := by decide

end RaceToZero.Families.MeshShardingSynthesis
