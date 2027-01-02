-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Hierarchical MoE Expert Placement, Replication & Skewed Routing (`MoEExpertPlacementRouting`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for joint 2-tier
(intra-node NVLink vs. inter-node InfiniBand) MoE expert placement, bounded
replication, and zero-drop multi-commodity token routing (DeepSeek-V3/R1, Qwen3 wide-EP).

The checker `checkMoEPlacementRouting` verifies:
1. Valid specification (`numExperts > 0`, `numGpus > 0`, `numNodes > 0`,
   valid `gpuNode` mapping and positive per-GPU `gpuSlotCap`, `replicaBudget ≥ numExperts`,
   and distinct positive `(srcGpu, expert, tokens)` demands).
2. Valid binary placement `x[e, g] ∈ {0, 1}` represented as a duplicate-free list
   of placed `(expert, gpu)` pairs:
   - every pair is in bounds (`e < E`, `g < G`),
   - every expert `e < E` is placed on at least 1 GPU,
   - every GPU `g < G` hosts at most `gpuSlotCap[g]` experts,
   - total replicas `placement.length ≤ replicaBudget`.
3. Valid zero-drop token routing `f[u, g, e] ∈ Nat`:
   - every flow entry is in bounds with `tokens > 0` and routes ONLY to a placed
     replica (`x[e, g] = 1`),
   - exact zero-drop demand conservation for ALL `(u, e)`:
     `∑_g f[u, g, e] = D[u, e]`,
   - optional per-replica capacity cap (`repCap > 0 → ∑_u f[u, g, e] ≤ repCap`).
4. Exact synchronized tail-latency makespan:
   `claimedMakespan = max_{g < G} (alpha * comp(g) + betaIntra * intra(g) + betaInter * inter(g))`
   and `claimedMakespan ≤ maxMakespan`.
-/

namespace RaceToZero.Families.MoEExpertPlacementRouting

/-- A single nonzero token routing demand from source GPU `srcGpu` to logical expert `expert`. -/
structure DemandEntry where
  srcGpu : Nat
  expert : Nat
  tokens : Nat
  deriving Repr, BEq, DecidableEq

/-- A single positive token flow routed from `srcGpu` to expert replica `(expert, dstGpu)`. -/
structure FlowEntry where
  srcGpu : Nat
  dstGpu : Nat
  expert : Nat
  tokens : Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a 2-tier hierarchical MoE placement + routing instance. -/
structure MoESpec where
  numExperts : Nat
  numGpus : Nat
  numNodes : Nat
  gpuNode : List Nat
  gpuSlotCap : List Nat
  replicaBudget : Nat
  repCap : Nat          -- 0 means unbounded; > 0 enforces per-replica load <= repCap
  alpha : Nat           -- compute cost weight per token on destination GPU
  betaIntra : Nat       -- intra-node (NVLink) transfer weight when srcGpu != dstGpu, same node
  betaInter : Nat       -- inter-node (IB) transfer weight when node(srcGpu) != node(dstGpu)
  demands : List DemandEntry
  maxMakespan : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate placement + sparse token flow plan. -/
structure MoEPlan where
  placement : List (Nat × Nat)   -- distinct (expert, gpu) placed replicas
  flows : List FlowEntry         -- sparse positive token flows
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

/-- Check that a list of `(expert, gpu)` placement pairs has no duplicates. -/
def noDupPairs : List (Nat × Nat) → Bool
  | [] => true
  | p :: rest => !(rest.any (fun q => q == p)) && noDupPairs rest

/-- Check that a demand list has no duplicate `(srcGpu, expert)` keys. -/
def demandsDistinct : List DemandEntry → Bool
  | [] => true
  | d :: rest =>
    !(rest.any (fun q => q.srcGpu == d.srcGpu && q.expert == d.expert)) && demandsDistinct rest

/-- Lookup demand `D[u, e]` in a sparse demand list (returns `0` if absent). -/
def demandOf : List DemandEntry → Nat → Nat → Nat
  | [], _, _ => 0
  | d :: rest, u, e =>
    if d.srcGpu == u && d.expert == e then d.tokens else demandOf rest u e

/-- Whether expert `e` is placed on GPU `g`. -/
def isPlaced (placement : List (Nat × Nat)) (e g : Nat) : Bool :=
  placement.any (fun p => p.1 == e && p.2 == g)

/-- Number of GPUs hosting expert `e`. -/
def countPlacedExpert (placement : List (Nat × Nat)) (e : Nat) : Nat :=
  placement.foldl (fun acc p => if p.1 == e then acc + 1 else acc) 0

/-- Number of experts hosted on GPU `g`. -/
def countPlacedGpu (placement : List (Nat × Nat)) (g : Nat) : Nat :=
  placement.foldl (fun acc p => if p.2 == g then acc + 1 else acc) 0

/-- Total routed tokens from `u` for expert `e` across all destination GPUs. -/
def flowSumFor : List FlowEntry → Nat → Nat → Nat
  | [], _, _ => 0
  | f :: rest, u, e =>
    (if f.srcGpu == u && f.expert == e then f.tokens else 0) + flowSumFor rest u e

/-- Total tokens routed to expert replica `(e, g)`. -/
def replicaLoad : List FlowEntry → Nat → Nat → Nat
  | [], _, _ => 0
  | f :: rest, e, g =>
    (if f.expert == e && f.dstGpu == g then f.tokens else 0) + replicaLoad rest e g

/-- Total compute tokens processed on destination GPU `g`. -/
def compLoad : List FlowEntry → Nat → Nat
  | [], _ => 0
  | f :: rest, g => (if f.dstGpu == g then f.tokens else 0) + compLoad rest g

/-- Total intra-node remote tokens received by GPU `g` (`u != g` and `node(u) == node(g)`). -/
def intraLoad (gpuNode : List Nat) : List FlowEntry → Nat → Nat
  | [], _ => 0
  | f :: rest, g =>
    let add :=
      if f.dstGpu == g && f.srcGpu != g && gpuNode.getD f.srcGpu 0 == gpuNode.getD g 0
      then f.tokens else 0
    add + intraLoad gpuNode rest g

/-- Total inter-node remote tokens received by GPU `g` (`node(u) != node(g)`). -/
def interLoad (gpuNode : List Nat) : List FlowEntry → Nat → Nat
  | [], _ => 0
  | f :: rest, g =>
    let add :=
      if f.dstGpu == g && gpuNode.getD f.srcGpu 0 != gpuNode.getD g 0
      then f.tokens else 0
    add + interLoad gpuNode rest g

/-- Total synchronized latency of GPU `g`. -/
def gpuLatency (spec : MoESpec) (flows : List FlowEntry) (g : Nat) : Nat :=
  spec.alpha * compLoad flows g +
  spec.betaIntra * intraLoad spec.gpuNode flows g +
  spec.betaInter * interLoad spec.gpuNode flows g

/-- Maximum GPU latency over `0 .. k - 1`. -/
def computeMakespanAux (spec : MoESpec) (flows : List FlowEntry) : Nat → Nat
  | 0 => 0
  | k + 1 => max (computeMakespanAux spec flows k) (gpuLatency spec flows k)

/-- Synchronized tail-latency makespan across all `spec.numGpus` GPUs. -/
def computeMakespan (spec : MoESpec) (flows : List FlowEntry) : Nat :=
  computeMakespanAux spec flows spec.numGpus

private theorem computeMakespanAux_ge (spec : MoESpec) (flows : List FlowEntry) (k : Nat) :
    ∀ g, g < k → gpuLatency spec flows g ≤ computeMakespanAux spec flows k := by
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
    intro g hg
    simp only [computeMakespanAux]
    by_cases hlt : g < k
    · exact Nat.le_trans (ih g hlt) (Nat.le_max_left _ _)
    · have heq : g = k := by omega
      subst heq
      exact Nat.le_max_right _ _

private theorem computeMakespanAux_attained (spec : MoESpec) (flows : List FlowEntry) (k : Nat) (hk : 0 < k) :
    ∃ g, g < k ∧ gpuLatency spec flows g = computeMakespanAux spec flows k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [computeMakespanAux]
    cases k with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      simp [computeMakespanAux]
    | succ k' =>
      rcases ih (by omega) with ⟨g0, hg0, hEq0⟩
      by_cases hcmp : computeMakespanAux spec flows (k' + 1) ≤ gpuLatency spec flows (k' + 1)
      · refine ⟨k' + 1, by omega, ?_⟩
        rw [Nat.max_eq_right hcmp]
      · refine ⟨g0, by omega, ?_⟩
        have hlt : gpuLatency spec flows (k' + 1) ≤ computeMakespanAux spec flows (k' + 1) := by omega
        rw [Nat.max_eq_left hlt, hEq0]

private theorem demandOf_eq_of_mem_distinct
    (demands : List DemandEntry) (hd : demandsDistinct demands = true)
    (d : DemandEntry) (hmem : d ∈ demands) :
    demandOf demands d.srcGpu d.expert = d.tokens := by
  induction demands with
  | nil => simp at hmem
  | cons x rest ih =>
    simp only [demandsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · simp [demandOf]
    · have hnot : ¬ (x.srcGpu = d.srcGpu ∧ x.expert = d.expert) := by
        intro ⟨hs, he⟩
        have hany : rest.any (fun q => q.srcGpu == x.srcGpu && q.expert == x.expert) = true := by
          rw [List.any_eq_true]
          refine ⟨d, hrest, ?_⟩
          simp [hs, he]
        rw [hany] at hd
        exact Bool.false_ne_true hd.1.symm
      have hcond : (x.srcGpu == d.srcGpu && x.expert == d.expert) = false := by
        cases h1 : (x.srcGpu == d.srcGpu) with
        | false => simp
        | true =>
          cases h2 : (x.expert == d.expert) with
          | false => simp
          | true =>
            exact False.elim (hnot ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩)
      simp only [demandOf, hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hd.2 hrest

private theorem demandOf_eq_zero_of_not_mem
    (demands : List DemandEntry) (u e : Nat)
    (hnone : ∀ d ∈ demands, ¬ (d.srcGpu = u ∧ d.expert = e)) :
    demandOf demands u e = 0 := by
  induction demands with
  | nil => rfl
  | cons x rest ih =>
    have hnot : ¬ (x.srcGpu = u ∧ x.expert = e) := hnone x (List.mem_cons_self _ _)
    have hcond : (x.srcGpu == u && x.expert == e) = false := by
      cases h1 : (x.srcGpu == u) with
      | false => simp
      | true =>
        cases h2 : (x.expert == e) with
        | false => simp
        | true => exact False.elim (hnot ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩)
    simp only [demandOf, hcond, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun d hd => hnone d (List.mem_cons_of_mem _ hd))

private theorem flowSumFor_eq_zero_of_not_mem
    (flows : List FlowEntry) (u e : Nat)
    (hnone : ∀ f ∈ flows, ¬ (f.srcGpu = u ∧ f.expert = e)) :
    flowSumFor flows u e = 0 := by
  induction flows with
  | nil => rfl
  | cons f rest ih =>
    have hnot : ¬ (f.srcGpu = u ∧ f.expert = e) := hnone f (List.mem_cons_self _ _)
    have hcond : (f.srcGpu == u && f.expert == e) = false := by
      cases h1 : (f.srcGpu == u) with
      | false => simp
      | true =>
        cases h2 : (f.expert == e) with
        | false => simp
        | true => exact False.elim (hnot ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩)
    simp only [flowSumFor, hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun g hg => hnone g (List.mem_cons_of_mem _ hg))

private theorem replicaLoad_eq_zero_of_unplaced
    (placement : List (Nat × Nat)) (flows : List FlowEntry) (e g : Nat)
    (hvalid : ∀ f ∈ flows, isPlaced placement f.expert f.dstGpu = true)
    (hunp : isPlaced placement e g = false) :
    replicaLoad flows e g = 0 := by
  induction flows with
  | nil => rfl
  | cons f rest ih =>
    have hf := hvalid f (List.mem_cons_self _ _)
    have hcond : (f.expert == e && f.dstGpu == g) = false := by
      cases h1 : (f.expert == e) with
      | false => simp
      | true =>
        cases h2 : (f.dstGpu == g) with
        | false => simp
        | true =>
          have he : f.expert = e := beq_iff_eq.mp h1
          have hg : f.dstGpu = g := beq_iff_eq.mp h2
          rw [he, hg, hunp] at hf
          contradiction
    simp only [replicaLoad, hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))

/-- Executable pure-core verifier for `MoEExpertPlacementRouting`. -/
def checkMoEPlacementRouting
    (spec : MoESpec)
    (plan : MoEPlan)
    (claimedMakespan : Nat) : Bool :=
  let E := spec.numExperts
  let G := spec.numGpus
  let N := spec.numNodes
  -- 1. Spec well-formedness
  decide (0 < E) &&
  decide (0 < G) &&
  decide (0 < N) &&
  (spec.gpuNode.length == G) &&
  spec.gpuNode.all (fun nd => decide (nd < N)) &&
  (spec.gpuSlotCap.length == G) &&
  spec.gpuSlotCap.all (fun c => decide (0 < c)) &&
  decide (E ≤ spec.replicaBudget) &&
  demandsDistinct spec.demands &&
  spec.demands.all (fun d => decide (d.srcGpu < G) && decide (d.expert < E) && decide (0 < d.tokens)) &&
  -- 2. Placement validity: bounds, no duplicates, coverage, per-GPU slot cap, global replica cap
  plan.placement.all (fun p => decide (p.1 < E) && decide (p.2 < G)) &&
  noDupPairs plan.placement &&
  decide (plan.placement.length ≤ spec.replicaBudget) &&
  allNat E (fun e => decide (1 ≤ countPlacedExpert plan.placement e)) &&
  allNat G (fun g => decide (countPlacedGpu plan.placement g ≤ spec.gpuSlotCap.getD g 0)) &&
  -- 3. Routing validity: bounds, positive tokens, placed replicas only, demand support & exact conservation
  plan.flows.all (fun f =>
    decide (f.srcGpu < G) &&
    decide (f.dstGpu < G) &&
    decide (f.expert < E) &&
    decide (0 < f.tokens) &&
    isPlaced plan.placement f.expert f.dstGpu &&
    spec.demands.any (fun d => d.srcGpu == f.srcGpu && d.expert == f.expert)) &&
  spec.demands.all (fun d => flowSumFor plan.flows d.srcGpu d.expert == d.tokens) &&
  -- 4. Optional per-replica capacity cap
  (if spec.repCap == 0 then true
   else plan.placement.all (fun p => decide (replicaLoad plan.flows p.1 p.2 ≤ spec.repCap))) &&
  -- 5. Exact synchronized tail-latency makespan
  (computeMakespan spec plan.flows == claimedMakespan) &&
  decide (claimedMakespan ≤ spec.maxMakespan)

/--
**Master Soundness Theorem (`checkMoEPlacementRouting_sound`):**
Whenever `checkMoEPlacementRouting spec plan claimedMakespan = true`, ALL of the
following invariants hold universally:
1. Valid specification (`0 < E`, `0 < G`, `0 < N`, `E ≤ replicaBudget`, distinct demands).
2. Binary duplicate-free placement within bounds, global replica cap `≤ replicaBudget`,
   every expert `e < E` placed on `≥ 1` GPU, and every GPU `g < G` within `gpuSlotCap[g]`.
3. Every flow entry routes positive tokens only to placed replicas (`isPlaced placement e g = true`).
4. **Universal zero-drop demand conservation**: for ALL `(u, e) : Nat × Nat`,
   `flowSumFor plan.flows u e = demandOf spec.demands u e`.
5. **Universal per-replica capacity cap**: if `0 < spec.repCap`, then for ALL `(e, g) : Nat × Nat`,
   `replicaLoad plan.flows e g ≤ spec.repCap`.
6. **Exact synchronized tail-latency makespan**: every GPU `g < G` has
   `gpuLatency spec plan.flows g ≤ claimedMakespan`, some bottleneck GPU `g* < G`
   attains `gpuLatency spec plan.flows g* = claimedMakespan`, and `claimedMakespan ≤ spec.maxMakespan`.
-/
theorem checkMoEPlacementRouting_sound
    (spec : MoESpec)
    (plan : MoEPlan)
    (claimedMakespan : Nat)
    (h : checkMoEPlacementRouting spec plan claimedMakespan = true) :
    0 < spec.numExperts ∧
    0 < spec.numGpus ∧
    0 < spec.numNodes ∧
    noDupPairs plan.placement = true ∧
    plan.placement.length ≤ spec.replicaBudget ∧
    (∀ e, e < spec.numExperts → 1 ≤ countPlacedExpert plan.placement e) ∧
    (∀ g, g < spec.numGpus → countPlacedGpu plan.placement g ≤ spec.gpuSlotCap.getD g 0) ∧
    (∀ f ∈ plan.flows,
      f.srcGpu < spec.numGpus ∧ f.dstGpu < spec.numGpus ∧
      f.expert < spec.numExperts ∧ 0 < f.tokens ∧
      isPlaced plan.placement f.expert f.dstGpu = true) ∧
    (∀ u e : Nat, flowSumFor plan.flows u e = demandOf spec.demands u e) ∧
    (0 < spec.repCap → ∀ e g : Nat, replicaLoad plan.flows e g ≤ spec.repCap) ∧
    ((∀ g, g < spec.numGpus → gpuLatency spec plan.flows g ≤ claimedMakespan) ∧
     (∃ gStar, gStar < spec.numGpus ∧ gpuLatency spec plan.flows gStar = claimedMakespan) ∧
     claimedMakespan ≤ spec.maxMakespan) := by
  unfold checkMoEPlacementRouting at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hG⟩, hN⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hDist⟩, _⟩, _⟩, hNoDup⟩, hRepBud⟩, hCovE⟩, hCapG⟩, hFlows⟩, hDemCons⟩, hRepCap⟩, hMkEq⟩, hMkLe⟩
  have hFlowValid : ∀ f ∈ plan.flows,
      f.srcGpu < spec.numGpus ∧ f.dstGpu < spec.numGpus ∧
      f.expert < spec.numExperts ∧ 0 < f.tokens ∧
      isPlaced plan.placement f.expert f.dstGpu = true := by
    intro f hf
    have h1 := hFlows f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2⟩
  refine ⟨hE, hG, hN, hNoDup, hRepBud, ?_, ?_, hFlowValid, ?_, ?_, ?_⟩
  · -- Every expert placed >= 1
    intro e he
    exact of_decide_eq_true (allNat_sound spec.numExperts _ hCovE e he)
  · -- Every GPU within slot cap
    intro g hg
    exact of_decide_eq_true (allNat_sound spec.numGpus _ hCapG g hg)
  · -- Universal zero-drop demand conservation
    intro u e
    by_cases hex : ∃ d ∈ spec.demands, d.srcGpu = u ∧ d.expert = e
    · rcases hex with ⟨d, hdMem, hdu, hde⟩
      have hdEq := demandOf_eq_of_mem_distinct spec.demands hDist d hdMem
      have hfEq := hDemCons d hdMem
      rw [← hdu, ← hde, hdEq, hfEq]
    · have hnone : ∀ d ∈ spec.demands, ¬ (d.srcGpu = u ∧ d.expert = e) := fun d hd hpair =>
        hex ⟨d, hd, hpair⟩
      have hdem0 := demandOf_eq_zero_of_not_mem spec.demands u e hnone
      have hfl0 : flowSumFor plan.flows u e = 0 := by
        apply flowSumFor_eq_zero_of_not_mem
        intro f hf ⟨hfu, hfe⟩
        have h1 := hFlows f hf
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h1
        rcases h1.2 with ⟨d, hdMem, hdu, hde⟩
        exact hnone d hdMem ⟨hdu.trans hfu, hde.trans hfe⟩
      rw [hdem0, hfl0]
  · -- Universal per-replica capacity cap
    intro hPos e g
    split at hRepCap
    · rename_i h0
      omega
    · simp only [List.all_eq_true, decide_eq_true_eq] at hRepCap
      cases hp : isPlaced plan.placement e g with
      | false =>
        have h0 := replicaLoad_eq_zero_of_unplaced plan.placement plan.flows e g
          (fun f hf => (hFlowValid f hf).2.2.2.2) hp
        rw [h0]; exact Nat.zero_le _
      | true =>
        unfold isPlaced at hp
        rw [List.any_eq_true] at hp
        rcases hp with ⟨⟨pe, pg⟩, hpmem, hpEq⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hpEq
        rcases hpEq with ⟨rfl, rfl⟩
        exact hRepCap (pe, pg) hpmem
  · -- Exact synchronized tail-latency makespan
    refine ⟨?_, ?_, hMkLe⟩
    · intro g hg
      rw [← hMkEq]
      exact computeMakespanAux_ge spec plan.flows spec.numGpus g hg
    · rcases computeMakespanAux_attained spec plan.flows spec.numGpus hG with ⟨gStar, hgStar, hAtt⟩
      exact ⟨gStar, hgStar, hAtt.trans hMkEq⟩

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-expert, 4-GPU, 2-node MoE instance with skewed hot expert 0 and replica budget 5. -/
private def exMoESpec : MoESpec :=
  { numExperts := 4
    numGpus := 4
    numNodes := 2
    gpuNode := [0, 0, 1, 1]
    gpuSlotCap := [2, 2, 2, 2]
    replicaBudget := 5
    repCap := 0
    alpha := 1
    betaIntra := 1
    betaInter := 3
    demands := [
      { srcGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 1, expert := 0, tokens := 20 },
      { srcGpu := 2, expert := 0, tokens := 20 },
      { srcGpu := 3, expert := 0, tokens := 20 },
      { srcGpu := 0, expert := 1, tokens := 10 },
      { srcGpu := 1, expert := 2, tokens := 10 },
      { srcGpu := 2, expert := 3, tokens := 10 },
      { srcGpu := 3, expert := 1, tokens := 10 }
    ]
    maxMakespan := 300 }

/-- Unreplicated baseline: expert 0 only on GPU 0 -> GPU 0 handles 80 tokens
    (20 local + 20 intra + 40 inter) => latency = 1*80 + 1*20 + 3*40 = 220. -/
private def exMoEBaseline : MoEPlan :=
  { placement := [(0, 0), (1, 1), (2, 2), (3, 3)]
    flows := [
      { srcGpu := 0, dstGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 1, dstGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 2, dstGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 3, dstGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 0, dstGpu := 1, expert := 1, tokens := 10 },
      { srcGpu := 1, dstGpu := 2, expert := 2, tokens := 10 },
      { srcGpu := 2, dstGpu := 3, expert := 3, tokens := 10 },
      { srcGpu := 3, dstGpu := 1, expert := 1, tokens := 10 }
    ] }

/-- Replicated topology-aware plan: hot expert 0 replicated on GPU 0 (node 0) and GPU 2 (node 1),
    eliminating inter-node traffic for expert 0 => max latency drops from 220 to 70! -/
private def exMoERefGood : MoEPlan :=
  { placement := [(0, 0), (0, 2), (1, 3), (2, 1), (3, 2)]
    flows := [
      { srcGpu := 0, dstGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 1, dstGpu := 0, expert := 0, tokens := 20 },
      { srcGpu := 2, dstGpu := 2, expert := 0, tokens := 20 },
      { srcGpu := 3, dstGpu := 2, expert := 0, tokens := 20 },
      { srcGpu := 0, dstGpu := 3, expert := 1, tokens := 10 },
      { srcGpu := 1, dstGpu := 1, expert := 2, tokens := 10 },
      { srcGpu := 2, dstGpu := 2, expert := 3, tokens := 10 },
      { srcGpu := 3, dstGpu := 3, expert := 1, tokens := 10 }
    ] }

/-- Invalid plan: drops 5 tokens from demand (0, 0). -/
private def exMoEDrop : MoEPlan :=
  { placement := exMoERefGood.placement
    flows := { srcGpu := 0, dstGpu := 0, expert := 0, tokens := 15 } :: exMoERefGood.flows.tail }

/-- Invalid plan: routes expert 0 to unplaced GPU 1. -/
private def exMoEUnplaced : MoEPlan :=
  { placement := exMoERefGood.placement
    flows := { srcGpu := 0, dstGpu := 1, expert := 0, tokens := 20 } :: exMoERefGood.flows.tail }

theorem ex_moe_baseline_verified : checkMoEPlacementRouting exMoESpec exMoEBaseline 220 = true := by decide
theorem ex_moe_ref_verified : checkMoEPlacementRouting exMoESpec exMoERefGood 70 = true := by decide
theorem ex_moe_drop_rejected : checkMoEPlacementRouting exMoESpec exMoEDrop 70 = false := by decide
theorem ex_moe_unplaced_rejected : checkMoEPlacementRouting exMoESpec exMoEUnplaced 70 = false := by decide

end RaceToZero.Families.MoEExpertPlacementRouting
