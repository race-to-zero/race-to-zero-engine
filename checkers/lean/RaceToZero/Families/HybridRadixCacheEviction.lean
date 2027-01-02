-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Dependency-Aware Hybrid Radix Cache Eviction (`HybridRadixCacheEviction`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for dependency-aware
multi-tier (HBM / host DRAM) prefix-graph eviction in hybrid Attention + SSM/linear
serving (Premix / PEEK `RadixGraph`, strongly NP-hard, non-submodular and non-supermodular).

For each request `t = 0 .. T-1`:
1. The chosen restore point `u_t` must appear in `requests[t].validRestores` with
   exact additive recompute cost `recompute_cost(u_t, P_t)`.
2. Every node `v ∈ promoted_t` must be distinct, `< numNodes`, and resident in `prevDRAM`.
3. Every node `v ∈ requires(u_t)` must be resident in HBM at serving time (`v ∈ prevHBM ∨ v ∈ promoted_t`).
4. Every node retained in `nextHBM_t` and `nextDRAM_t` must be `< numNodes`, duplicate-free,
   mutually disjoint between tiers, and legally available (`v ∈ prevHBM ∨ v ∈ prevDRAM ∨ v ∈ requests[t].produced`).
5. Exact tier capacity bounds hold at every step `t`:
   `sumSize nodeSize nextHBM_t ≤ capHBM` and `sumSize nodeSize nextDRAM_t ≤ capDRAM`.
6. Exact total integer cost equals
   `∑_t (recompute_cost(u_t, P_t) + ∑_{v ∈ promoted_t} load_cost(v)) = claimedCost ≤ maxCost`.
-/

namespace RaceToZero.Families.HybridRadixCacheEviction

/-- A single serving request targeting prompt node `target`, with legal restore points
    `(restoreNode, recomputeCost)` and cache nodes `produced` by executing the prefill. -/
structure RequestSpec where
  target : Nat
  validRestores : List (Nat × Nat)
  produced : List Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a hybrid Attention+SSM `RadixGraph` two-tier cache eviction instance. -/
structure HybridCacheSpec where
  numNodes : Nat
  nodeSize : List Nat
  nodeLoadCost : List Nat
  requires : List (List Nat)
  capHBM : Nat
  capDRAM : Nat
  requests : List RequestSpec
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Per-request eviction & promotion decision in a candidate plan. -/
structure CacheStep where
  restoreNode : Nat
  promoted : List Nat
  nextHBM : List Nat
  nextDRAM : List Nat
  deriving Repr, BEq, DecidableEq

/-- Membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

theorem memNat_eq_true_iff (x : Nat) (xs : List Nat) :
    memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Duplicate-free check on `List Nat`. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && nodupNat xs

theorem nodupNat_sound (xs : List Nat) (h : nodupNat xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro y hy heq
    subst heq
    have hmem : memNat x xs = true := (memNat_eq_true_iff x xs).mpr hy
    rw [h.1] at hmem
    contradiction

/-- Check whether two `List Nat` sets are disjoint. -/
def disjointNat (xs ys : List Nat) : Bool :=
  xs.all (fun x => !(memNat x ys))

theorem disjointNat_sound (xs ys : List Nat) (h : disjointNat xs ys = true) :
    ∀ x, x ∈ xs → x ∉ ys := by
  intro x hx hy
  unfold disjointNat at h
  simp only [List.all_eq_true, Bool.not_eq_true'] at h
  have h1 := h x hx
  have h2 := (memNat_eq_true_iff x ys).mpr hy
  rw [h1] at h2
  contradiction

/-- Lookup recompute cost of restore point `u` in `validRestores`. -/
def lookupRestoreCost (u : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (r, c) :: rest => if r == u then some c else lookupRestoreCost u rest

theorem lookupRestoreCost_mem (u c : Nat) (rs : List (Nat × Nat))
    (h : lookupRestoreCost u rs = some c) :
    (u, c) ∈ rs := by
  induction rs with
  | nil => simp [lookupRestoreCost] at h
  | cons pair rest ih =>
    rcases pair with ⟨r, rc⟩
    simp only [lookupRestoreCost] at h
    by_cases heq : (r == u) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hru : r = u := beq_iff_eq.mp heq
      subst hru; subst h
      exact List.Mem.head _
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.Mem.tail _ (ih h)

/-- Sum of `weights[v]` over all `v ∈ xs`. -/
def sumWeights (weights : Array Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => weights.getD v 0 + sumWeights weights vs

/-- Check a single step transition from `(prevHBM, prevDRAM)` on request `req`,
    returning `some (stepCost, nextHBM, nextDRAM)` if valid, else `none`. -/
def execCacheStep
    (numNodes capHBM capDRAM : Nat)
    (sizes loadCosts : Array Nat)
    (reqsArr : Array (List Nat))
    (prevHBM prevDRAM : List Nat)
    (req : RequestSpec)
    (step : CacheStep) : Option (Nat × List Nat × List Nat) :=
  match lookupRestoreCost step.restoreNode req.validRestores with
  | none => none
  | some recompCost =>
    let reqNodes := reqsArr.getD step.restoreNode []
    let promOk :=
      nodupNat step.promoted &&
      step.promoted.all (fun v => decide (v < numNodes) && memNat v prevDRAM)
    let restoreOk :=
      decide (step.restoreNode < numNodes) &&
      reqNodes.all (fun v => memNat v prevHBM || memNat v step.promoted)
    let hbmOk :=
      nodupNat step.nextHBM &&
      step.nextHBM.all (fun v =>
        decide (v < numNodes) &&
        (memNat v prevHBM || memNat v prevDRAM || memNat v req.produced)) &&
      decide (sumWeights sizes step.nextHBM ≤ capHBM)
    let dramOk :=
      nodupNat step.nextDRAM &&
      step.nextDRAM.all (fun v =>
        decide (v < numNodes) &&
        (memNat v prevHBM || memNat v prevDRAM || memNat v req.produced)) &&
      decide (sumWeights sizes step.nextDRAM ≤ capDRAM)
    let disjOk := disjointNat step.nextHBM step.nextDRAM
    if promOk && restoreOk && hbmOk && dramOk && disjOk then
      some (recompCost + sumWeights loadCosts step.promoted, step.nextHBM, step.nextDRAM)
    else
      none

/-- Propositional invariant for a valid single-step cache transition. -/
def StepValid
    (spec : HybridCacheSpec)
    (sizes loadCosts : Array Nat)
    (reqsArr : Array (List Nat))
    (prevHBM prevDRAM : List Nat)
    (req : RequestSpec)
    (step : CacheStep)
    (stepCost : Nat) : Prop :=
  ∃ recompCost,
    (step.restoreNode, recompCost) ∈ req.validRestores ∧
    step.restoreNode < spec.numNodes ∧
    step.promoted.Nodup ∧
    (∀ v ∈ step.promoted, v < spec.numNodes ∧ v ∈ prevDRAM) ∧
    (∀ v ∈ reqsArr.getD step.restoreNode [], v ∈ prevHBM ∨ v ∈ step.promoted) ∧
    step.nextHBM.Nodup ∧
    (∀ v ∈ step.nextHBM, v < spec.numNodes ∧ (v ∈ prevHBM ∨ v ∈ prevDRAM ∨ v ∈ req.produced)) ∧
    sumWeights sizes step.nextHBM ≤ spec.capHBM ∧
    step.nextDRAM.Nodup ∧
    (∀ v ∈ step.nextDRAM, v < spec.numNodes ∧ (v ∈ prevHBM ∨ v ∈ prevDRAM ∨ v ∈ req.produced)) ∧
    sumWeights sizes step.nextDRAM ≤ spec.capDRAM ∧
    (∀ v ∈ step.nextHBM, v ∉ step.nextDRAM) ∧
    stepCost = recompCost + sumWeights loadCosts step.promoted

private theorem execCacheStep_sound
    (spec : HybridCacheSpec)
    (sizes loadCosts : Array Nat)
    (reqsArr : Array (List Nat))
    (prevHBM prevDRAM : List Nat)
    (req : RequestSpec)
    (step : CacheStep)
    (cost : Nat) (nH nD : List Nat)
    (h : execCacheStep spec.numNodes spec.capHBM spec.capDRAM sizes loadCosts reqsArr
          prevHBM prevDRAM req step = some (cost, nH, nD)) :
    nH = step.nextHBM ∧ nD = step.nextDRAM ∧
    StepValid spec sizes loadCosts reqsArr prevHBM prevDRAM req step cost := by
  unfold execCacheStep at h
  cases hlu : lookupRestoreCost step.restoreNode req.validRestores with
  | none => simp [hlu] at h
  | some recompCost =>
    simp only [hlu] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hCost, hH, hD⟩
      subst hH; subst hD
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hPromNd, hPromAll⟩, ⟨hRestLt, hRestAll⟩⟩,
        ⟨⟨hHbmNd, hHbmAll⟩, hHbmCap⟩⟩, ⟨⟨hDramNd, hDramAll⟩, hDramCap⟩⟩, hDisj⟩
      refine ⟨rfl, rfl, recompCost, lookupRestoreCost_mem _ _ _ hlu, hRestLt,
        nodupNat_sound _ hPromNd, ?_, ?_, nodupNat_sound _ hHbmNd, ?_, hHbmCap,
        nodupNat_sound _ hDramNd, ?_, hDramCap, disjointNat_sound _ _ hDisj, hCost.symm⟩
      · intro v hv
        have hv' := hPromAll v hv
        exact ⟨hv'.1, (memNat_eq_true_iff v prevDRAM).mp hv'.2⟩
      · intro v hv
        rcases hRestAll v hv with hh | hp
        · exact Or.inl ((memNat_eq_true_iff v prevHBM).mp hh)
        · exact Or.inr ((memNat_eq_true_iff v step.promoted).mp hp)
      · intro v hv
        have hv' := hHbmAll v hv
        refine ⟨hv'.1, ?_⟩
        rcases hv'.2 with (hh | hd) | hp
        · exact Or.inl ((memNat_eq_true_iff v prevHBM).mp hh)
        · exact Or.inr (Or.inl ((memNat_eq_true_iff v prevDRAM).mp hd))
        · exact Or.inr (Or.inr ((memNat_eq_true_iff v req.produced).mp hp))
      · intro v hv
        have hv' := hDramAll v hv
        refine ⟨hv'.1, ?_⟩
        rcases hv'.2 with (hh | hd) | hp
        · exact Or.inl ((memNat_eq_true_iff v prevHBM).mp hh)
        · exact Or.inr (Or.inl ((memNat_eq_true_iff v prevDRAM).mp hd))
        · exact Or.inr (Or.inr ((memNat_eq_true_iff v req.produced).mp hp))
    · simp at h

/-- Replay the full request trace starting from `(prevHBM, prevDRAM)` with accumulated cost. -/
def replayTraceAux
    (numNodes capHBM capDRAM : Nat)
    (sizes loadCosts : Array Nat)
    (reqsArr : Array (List Nat))
    (prevHBM prevDRAM : List Nat)
    (accCost : Nat) : List RequestSpec → List CacheStep → Option Nat
  | [], [] => some accCost
  | req :: reqs, step :: steps =>
    match execCacheStep numNodes capHBM capDRAM sizes loadCosts reqsArr prevHBM prevDRAM req step with
    | none => none
    | some (sc, nH, nD) =>
      replayTraceAux numNodes capHBM capDRAM sizes loadCosts reqsArr nH nD (accCost + sc) reqs steps
  | _, _ => none

/-- Propositional full-trace validity starting from `(prevHBM, prevDRAM)` with exact total cost. -/
def TraceValid
    (spec : HybridCacheSpec)
    (sizes loadCosts : Array Nat)
    (reqsArr : Array (List Nat))
    (prevHBM prevDRAM : List Nat) : List RequestSpec → List CacheStep → Nat → Prop
  | [], [], total => total = 0
  | req :: reqs, step :: steps, total =>
    ∃ sc restCost,
      StepValid spec sizes loadCosts reqsArr prevHBM prevDRAM req step sc ∧
      TraceValid spec sizes loadCosts reqsArr step.nextHBM step.nextDRAM reqs steps restCost ∧
      total = sc + restCost
  | _, _, _ => False

private theorem replayTraceAux_sound
    (spec : HybridCacheSpec)
    (sizes loadCosts : Array Nat)
    (reqsArr : Array (List Nat))
    (prevHBM prevDRAM : List Nat)
    (accCost finalCost : Nat)
    (reqs : List RequestSpec) (steps : List CacheStep)
    (h : replayTraceAux spec.numNodes spec.capHBM spec.capDRAM sizes loadCosts reqsArr
          prevHBM prevDRAM accCost reqs steps = some finalCost) :
    reqs.length = steps.length ∧
    accCost ≤ finalCost ∧
    TraceValid spec sizes loadCosts reqsArr prevHBM prevDRAM reqs steps (finalCost - accCost) := by
  induction reqs generalizing prevHBM prevDRAM accCost steps with
  | nil =>
    cases steps with
    | nil =>
      simp only [replayTraceAux, Option.some.injEq] at h
      subst h
      exact ⟨rfl, Nat.le_refl _, by simp [TraceValid]⟩
    | cons _ _ => simp [replayTraceAux] at h
  | cons req rrest ih =>
    cases steps with
    | nil => simp [replayTraceAux] at h
    | cons step srest =>
      simp only [replayTraceAux] at h
      cases hstep : execCacheStep spec.numNodes spec.capHBM spec.capDRAM sizes loadCosts reqsArr
          prevHBM prevDRAM req step with
      | none => simp [hstep] at h
      | some triple =>
        rcases triple with ⟨sc, nH, nD⟩
        simp only [hstep] at h
        have ⟨hH, hD, hStepVal⟩ :=
          execCacheStep_sound spec sizes loadCosts reqsArr prevHBM prevDRAM req step sc nH nD hstep
        subst hH; subst hD
        have ⟨hlen, hle, htr⟩ := ih step.nextHBM step.nextDRAM (accCost + sc) srest h
        refine ⟨by simp [hlen], by omega, sc, finalCost - (accCost + sc), hStepVal, htr, by omega⟩

/-- Executable pure-core verifier for `HybridRadixCacheEviction`. -/
def checkHybridRadixCache
    (spec : HybridCacheSpec)
    (steps : List CacheStep)
    (claimedCost : Nat) : Bool :=
  let sizes := spec.nodeSize.toArray
  let loadCosts := spec.nodeLoadCost.toArray
  let reqsArr := spec.requires.toArray
  decide (0 < spec.numNodes) &&
  (spec.nodeSize.length == spec.numNodes) &&
  (spec.nodeLoadCost.length == spec.numNodes) &&
  (spec.requires.length == spec.numNodes) &&
  decide (0 < spec.requests.length) &&
  (steps.length == spec.requests.length) &&
  decide (claimedCost ≤ spec.maxCost) &&
  match replayTraceAux spec.numNodes spec.capHBM spec.capDRAM sizes loadCosts reqsArr [] [] 0 spec.requests steps with
  | none => false
  | some tot => tot == claimedCost

/--
**Master Soundness Theorem (`checkHybridRadixCache_sound`):**
Whenever `checkHybridRadixCache spec steps claimedCost = true`, ALL of the following hold:
1. Valid `RadixGraph` specification (`0 < numNodes`, metadata lengths match, `0 < requests.length`,
   `steps.length = requests.length`).
2. `claimedCost ≤ spec.maxCost`.
3. `TraceValid`: starting from empty `(HBM = [], DRAM = [])`, every step `t = 0..T-1` chooses a valid
   restore point `u_t`, every node in `requires(u_t)` is resident in HBM (retained or promoted from DRAM),
   every promoted node was in DRAM, every retained HBM/DRAM node is duplicate-free, tier-disjoint,
   legally retained or produced at step `t`, obeys exact tier caps `≤ capHBM` and `≤ capDRAM`,
   and the exact sum of recompute + promotion costs equals `claimedCost`.
-/
theorem checkHybridRadixCache_sound
    (spec : HybridCacheSpec)
    (steps : List CacheStep)
    (claimedCost : Nat)
    (h : checkHybridRadixCache spec steps claimedCost = true) :
    0 < spec.numNodes ∧
    spec.nodeSize.length = spec.numNodes ∧
    spec.nodeLoadCost.length = spec.numNodes ∧
    spec.requires.length = spec.numNodes ∧
    0 < spec.requests.length ∧
    steps.length = spec.requests.length ∧
    claimedCost ≤ spec.maxCost ∧
    TraceValid spec spec.nodeSize.toArray spec.nodeLoadCost.toArray spec.requires.toArray
      [] [] spec.requests steps claimedCost := by
  unfold checkHybridRadixCache at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hN, hSz⟩, hLd⟩, hRq⟩, hReqPos⟩, hLen⟩, hMax⟩, hRep⟩
  cases hExec : replayTraceAux spec.numNodes spec.capHBM spec.capDRAM
      spec.nodeSize.toArray spec.nodeLoadCost.toArray spec.requires.toArray
      [] [] 0 spec.requests steps with
  | none => simp [hExec] at hRep
  | some tot =>
    simp only [hExec, beq_iff_eq] at hRep
    subst hRep
    have ⟨_, _, hTr⟩ := replayTraceAux_sound spec spec.nodeSize.toArray spec.nodeLoadCost.toArray
      spec.requires.toArray [] [] 0 tot spec.requests steps hExec
    refine ⟨hN, hSz, hLd, hRq, hReqPos, hLen, hMax, ?_⟩
    simpa using hTr

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-node hybrid Attention+SSM graph:
    node 0: cold start (size 0, requires [])
    node 1: shared KV prefix block (size 2, loadCost 2, requires [1])
    node 2: recurrent state checkpoint (size 5, loadCost 4, requires [1, 2])
    node 3: branch-B KV block (size 2, loadCost 2, requires [1, 3]).
    HBM cap = 6 (cannot hold 1+2+3=9), DRAM cap = 6. -/
private def exHybridSpec : HybridCacheSpec :=
  { numNodes := 4
    nodeSize := [0, 2, 5, 2]
    nodeLoadCost := [0, 2, 4, 2]
    requires := [[], [1], [1, 2], [1, 3]]
    capHBM := 7
    capDRAM := 6
    requests :=
      [ { target := 2, validRestores := [(0, 20), (1, 12), (2, 0)], produced := [1, 2] }
      , { target := 3, validRestores := [(0, 18), (1, 8), (3, 0)], produced := [1, 3] }
      , { target := 2, validRestores := [(0, 20), (1, 12), (2, 0)], produced := [1, 2] } ]
    maxCost := 60 }

/-- Baseline: never caches node 2 in DRAM (drops it to fit node 3), paying 20 + 8 + 12 = 40. -/
private def exHybridBase : List CacheStep :=
  [ { restoreNode := 0, promoted := [], nextHBM := [1], nextDRAM := [] }
  , { restoreNode := 1, promoted := [], nextHBM := [1, 3], nextDRAM := [] }
  , { restoreNode := 1, promoted := [], nextHBM := [1, 2], nextDRAM := [] } ]

/-- Optimized: demotes recurrent state node 2 to DRAM on step 1, promotes on step 2 (cost 20 + 8 + 4 = 32). -/
private def exHybridOpt : List CacheStep :=
  [ { restoreNode := 0, promoted := [], nextHBM := [1], nextDRAM := [2] }
  , { restoreNode := 1, promoted := [], nextHBM := [1, 3], nextDRAM := [2] }
  , { restoreNode := 2, promoted := [2], nextHBM := [1, 2], nextDRAM := [3] } ]

/-- Invalid: claims restoreNode 2 on step 2 without promoting node 2 from DRAM. -/
private def exHybridBadRestore : List CacheStep :=
  [ { restoreNode := 0, promoted := [], nextHBM := [1], nextDRAM := [2] }
  , { restoreNode := 1, promoted := [], nextHBM := [1, 3], nextDRAM := [2] }
  , { restoreNode := 2, promoted := [], nextHBM := [1, 2], nextDRAM := [3] } ]

/-- Invalid: keeps [1, 2, 3] in HBM (size 2+5+2 = 9 > capHBM 7). -/
private def exHybridBadCap : List CacheStep :=
  [ { restoreNode := 0, promoted := [], nextHBM := [1, 2], nextDRAM := [] }
  , { restoreNode := 1, promoted := [], nextHBM := [1, 2, 3], nextDRAM := [] }
  , { restoreNode := 2, promoted := [], nextHBM := [1, 2], nextDRAM := [] } ]

theorem ex_hybrid_base_verified : checkHybridRadixCache exHybridSpec exHybridBase 40 = true := by decide
theorem ex_hybrid_opt_verified : checkHybridRadixCache exHybridSpec exHybridOpt 32 = true := by decide
theorem ex_hybrid_bad_restore_rejected : checkHybridRadixCache exHybridSpec exHybridBadRestore 28 = false := by decide
theorem ex_hybrid_bad_cap_rejected : checkHybridRadixCache exHybridSpec exHybridBadCap 28 = false := by decide

end RaceToZero.Families.HybridRadixCacheEviction
