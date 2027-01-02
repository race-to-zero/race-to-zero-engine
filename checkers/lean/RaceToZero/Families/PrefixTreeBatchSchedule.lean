-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Shared-Prefix RLVR/GRPO Micro-Batch Scheduling (`PrefixTreeBatchSchedule`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for agentic
RLVR/GRPO shared-prefix micro-batching + Adaptive Block Allocation (ABA) +
Dynamic Block Caching (DBC) under hard device memory and token caps (psRL).

Given `R` rollout trajectories on `P` shared prefix blocks partitioned into `G`
indivisible semantic groups:
1. Every rollout trajectory `s ∈ 0..R-1` is scheduled in **exact** partition across
   the ordered sequence of micro-batches (each rollout appears once, no duplicates, none omitted).
2. **Semantic-group atomicity:** all rollouts sharing the same `groupId` live in the
   exact same micro-batch.
3. **Micro-batch token cap:** every micro-batch satisfies `∑_{s ∈ mb} totalLen(s) ≤ maxBatchTokens`.
4. **Dynamic Block Caching (DBC) legality & memory cap:** starting from empty prefix cache `[]`,
   at micro-batch `m`, let `needed_m` be the deduplicated set of `prefixId`s required by `mb_m`,
   and `live_m = union prevCache needed_m`:
   - `sumSize prefixSize live_m ≤ maxCacheMem` (live prefix memory never exceeds `M_max`),
   - `retainAfter_m` is duplicate-free and a subset of `live_m`.
5. **Exact integer cost:** every rollout pays its quadratic suffix-attention cost `suffixCost(s)`,
   and every uncached prefix `p ∈ needed_m \ prevCache` incurs `prefixRecomputeCost(p)`.
   Total cost across all micro-batches equals `claimedCost ≤ maxCost`.
-/

namespace RaceToZero.Families.PrefixTreeBatchSchedule

/-- Specification of a single RLVR/GRPO rollout trajectory. -/
structure RolloutSpec where
  prefixId : Nat
  groupId : Nat
  totalLen : Nat
  suffixLen : Nat
  suffixCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a `PrefixTreeBatchSchedule` instance. -/
structure PrefixBatchSpec where
  numRollouts : Nat
  numPrefixes : Nat
  numGroups : Nat
  maxBatchTokens : Nat
  maxCacheMem : Nat
  prefixSize : List Nat
  prefixRecomputeCost : List Nat
  rollouts : List RolloutSpec
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- A single ordered micro-batch step: rollouts executed and prefix blocks retained afterwards. -/
structure MicroBatchStep where
  rollouts : List Nat
  retainAfter : List Nat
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

/-- Boolean universal quantifier over `0 .. n - 1`. -/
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

/-- Deduplicate a `List Nat` preserving first occurrence. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let r := dedupNat xs
    if memNat x r then r else x :: r

/-- Union of two `List Nat` sets without duplicates (assuming `base` is nodup). -/
def unionNat (base extra : List Nat) : List Nat :=
  extra.foldl (fun acc x => if memNat x acc then acc else acc ++ [x]) base

/-- Sum of `arr[v]` over `v ∈ xs`. -/
def sumArr (arr : Array Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => arr.getD v 0 + sumArr arr vs

/-- Prefix IDs needed by rollouts in a micro-batch (deduplicated). -/
def neededPrefixes (rArr : Array RolloutSpec) (rs : List Nat) : List Nat :=
  dedupNat (rs.map (fun s => (rArr.getD s { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }).prefixId))

/-- Total token count of rollouts in a micro-batch. -/
def batchTokens (rArr : Array RolloutSpec) : List Nat → Nat
  | [] => 0
  | s :: ss =>
    (rArr.getD s { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }).totalLen +
    batchTokens rArr ss

/-- Total suffix-attention cost of rollouts in a micro-batch. -/
def batchSuffixCost (rArr : Array RolloutSpec) : List Nat → Nat
  | [] => 0
  | s :: ss =>
    (rArr.getD s { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }).suffixCost +
    batchSuffixCost rArr ss

/-- Uncached prefix recompute cost for `needed` given `prevCache`. -/
def batchRecomputeCost (recompArr : Array Nat) (prevCache : List Nat) : List Nat → Nat
  | [] => 0
  | p :: ps =>
    let c := if memNat p prevCache then 0 else recompArr.getD p 0
    c + batchRecomputeCost recompArr prevCache ps

/-- Count occurrences of `s` across all micro-batches. -/
def countRolloutInBatches (s : Nat) : List MicroBatchStep → Nat
  | [] => 0
  | mb :: rest => (mb.rollouts.filter (fun x => x == s)).length + countRolloutInBatches s rest

/-- Find the micro-batch index containing rollout `s` (if any). -/
def findBatchIdxAux (s idx : Nat) : List MicroBatchStep → Option Nat
  | [] => none
  | mb :: rest => if memNat s mb.rollouts then some idx else findBatchIdxAux s (idx + 1) rest

def findBatchIdx (s : Nat) (batches : List MicroBatchStep) : Option Nat :=
  findBatchIdxAux s 0 batches

/-- Check that all rollouts in `0..R-1` appear exactly once across `batches`,
    every entry is `< R`, and no micro-batch is empty. -/
def checkExactPartition (R : Nat) (batches : List MicroBatchStep) : Bool :=
  let allFlat := batches.flatMap (fun mb => mb.rollouts)
  batches.all (fun mb => decide (0 < mb.rollouts.length)) &&
  (allFlat.length == R) &&
  nodupNat allFlat &&
  allFlat.all (fun s => decide (s < R)) &&
  allNat R (fun s => memNat s allFlat)

/-- Check semantic-group atomicity: any two rollouts `s1, s2 < R` with the same `groupId`
    appear in the exact same micro-batch. -/
def checkGroupAtomicity (R : Nat) (rArr : Array RolloutSpec) (batches : List MicroBatchStep) : Bool :=
  let dflt : RolloutSpec := { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }
  allNat R (fun s1 =>
    let g1 := (rArr.getD s1 dflt).groupId
    let b1 := findBatchIdx s1 batches
    allNat R (fun s2 =>
      let g2 := (rArr.getD s2 dflt).groupId
      if g1 == g2 then b1 == findBatchIdx s2 batches else true))

/-- Execute and validate one micro-batch step starting from `prevCache`. -/
def execBatchStep
    (spec : PrefixBatchSpec)
    (rArr : Array RolloutSpec)
    (pSizeArr pRecompArr : Array Nat)
    (prevCache : List Nat)
    (mb : MicroBatchStep) : Option (Nat × List Nat) :=
  let needed := neededPrefixes rArr mb.rollouts
  let live := unionNat prevCache needed
  let tokOk := decide (batchTokens rArr mb.rollouts ≤ spec.maxBatchTokens)
  let memOk := decide (sumArr pSizeArr live ≤ spec.maxCacheMem)
  let retOk :=
    nodupNat mb.retainAfter &&
    mb.retainAfter.all (fun p => decide (p < spec.numPrefixes) && memNat p live)
  if tokOk && memOk && retOk then
    let sc := batchSuffixCost rArr mb.rollouts + batchRecomputeCost pRecompArr prevCache needed
    some (sc, mb.retainAfter)
  else
    none

/-- Propositional validity of a single micro-batch step. -/
def BatchStepValid
    (spec : PrefixBatchSpec)
    (rArr : Array RolloutSpec)
    (pSizeArr pRecompArr : Array Nat)
    (prevCache : List Nat)
    (mb : MicroBatchStep)
    (stepCost : Nat) : Prop :=
  let needed := neededPrefixes rArr mb.rollouts
  let live := unionNat prevCache needed
  batchTokens rArr mb.rollouts ≤ spec.maxBatchTokens ∧
  sumArr pSizeArr live ≤ spec.maxCacheMem ∧
  mb.retainAfter.Nodup ∧
  (∀ p ∈ mb.retainAfter, p < spec.numPrefixes ∧ p ∈ live) ∧
  stepCost = batchSuffixCost rArr mb.rollouts + batchRecomputeCost pRecompArr prevCache needed

private theorem execBatchStep_sound
    (spec : PrefixBatchSpec)
    (rArr : Array RolloutSpec)
    (pSizeArr pRecompArr : Array Nat)
    (prevCache : List Nat)
    (mb : MicroBatchStep)
    (sc : Nat) (nextC : List Nat)
    (h : execBatchStep spec rArr pSizeArr pRecompArr prevCache mb = some (sc, nextC)) :
    nextC = mb.retainAfter ∧
    BatchStepValid spec rArr pSizeArr pRecompArr prevCache mb sc := by
  unfold execBatchStep at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hCost, hNC⟩
    subst hNC
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    rcases hcond with ⟨⟨hTok, hMem⟩, ⟨hRetNd, hRetAll⟩⟩
    refine ⟨rfl, hTok, hMem, nodupNat_sound _ hRetNd, ?_, hCost.symm⟩
    intro p hp
    have hp' := hRetAll p hp
    exact ⟨hp'.1, (memNat_eq_true_iff p _).mp hp'.2⟩
  · simp at h

/-- Replay all micro-batch steps starting from `prevCache` and accumulating cost. -/
def replayBatchesAux
    (spec : PrefixBatchSpec)
    (rArr : Array RolloutSpec)
    (pSizeArr pRecompArr : Array Nat)
    (prevCache : List Nat)
    (accCost : Nat) : List MicroBatchStep → Option Nat
  | [] => some accCost
  | mb :: rest =>
    match execBatchStep spec rArr pSizeArr pRecompArr prevCache mb with
    | none => none
    | some (sc, nextC) =>
      replayBatchesAux spec rArr pSizeArr pRecompArr nextC (accCost + sc) rest

/-- Propositional full micro-batch schedule validity with exact cost. -/
def BatchesValid
    (spec : PrefixBatchSpec)
    (rArr : Array RolloutSpec)
    (pSizeArr pRecompArr : Array Nat)
    (prevCache : List Nat) : List MicroBatchStep → Nat → Prop
  | [], total => total = 0
  | mb :: rest, total =>
    ∃ sc restCost,
      BatchStepValid spec rArr pSizeArr pRecompArr prevCache mb sc ∧
      BatchesValid spec rArr pSizeArr pRecompArr mb.retainAfter rest restCost ∧
      total = sc + restCost

private theorem replayBatchesAux_sound
    (spec : PrefixBatchSpec)
    (rArr : Array RolloutSpec)
    (pSizeArr pRecompArr : Array Nat)
    (prevCache : List Nat)
    (accCost finalCost : Nat)
    (batches : List MicroBatchStep)
    (h : replayBatchesAux spec rArr pSizeArr pRecompArr prevCache accCost batches = some finalCost) :
    accCost ≤ finalCost ∧
    BatchesValid spec rArr pSizeArr pRecompArr prevCache batches (finalCost - accCost) := by
  induction batches generalizing prevCache accCost with
  | nil =>
    simp only [replayBatchesAux, Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_refl _, by simp [BatchesValid]⟩
  | cons mb rest ih =>
    simp only [replayBatchesAux] at h
    cases hstep : execBatchStep spec rArr pSizeArr pRecompArr prevCache mb with
    | none => simp [hstep] at h
    | some pair =>
      rcases pair with ⟨sc, nextC⟩
      simp only [hstep] at h
      have ⟨hNC, hSV⟩ := execBatchStep_sound spec rArr pSizeArr pRecompArr prevCache mb sc nextC hstep
      subst hNC
      have ⟨hle, hBV⟩ := ih mb.retainAfter (accCost + sc) h
      exact ⟨by omega, sc, finalCost - (accCost + sc), hSV, hBV, by omega⟩

/-- Executable pure-core verifier for `PrefixTreeBatchSchedule`. -/
def checkPrefixTreeBatch
    (spec : PrefixBatchSpec)
    (batches : List MicroBatchStep)
    (claimedCost : Nat) : Bool :=
  let rArr := spec.rollouts.toArray
  let pSizeArr := spec.prefixSize.toArray
  let pRecompArr := spec.prefixRecomputeCost.toArray
  decide (0 < spec.numRollouts) &&
  decide (0 < spec.numPrefixes) &&
  decide (0 < spec.numGroups) &&
  (spec.rollouts.length == spec.numRollouts) &&
  (spec.prefixSize.length == spec.numPrefixes) &&
  (spec.prefixRecomputeCost.length == spec.numPrefixes) &&
  spec.rollouts.all (fun r =>
    decide (r.prefixId < spec.numPrefixes) &&
    decide (r.groupId < spec.numGroups) &&
    decide (r.suffixLen ≤ r.totalLen)) &&
  checkExactPartition spec.numRollouts batches &&
  checkGroupAtomicity spec.numRollouts rArr batches &&
  decide (claimedCost ≤ spec.maxCost) &&
  match replayBatchesAux spec rArr pSizeArr pRecompArr [] 0 batches with
  | none => false
  | some tot => tot == claimedCost

/--
**Master Soundness Theorem (`checkPrefixTreeBatch_sound`):**
Whenever `checkPrefixTreeBatch spec batches claimedCost = true`, ALL of the following hold:
1. Valid spec metadata (`0 < numRollouts`, `0 < numPrefixes`, `0 < numGroups`, array lengths match).
2. Exact rollout partition: flattened scheduled rollouts have length `numRollouts`, are duplicate-free,
   all `< numRollouts`, and cover every `s < numRollouts`.
3. **Semantic-group atomicity:** for EVERY pair of rollouts `s1, s2 < numRollouts` with the same
   `groupId`, `findBatchIdx s1 batches = findBatchIdx s2 batches`.
4. **Universal micro-batch token cap, Dynamic Block Caching legality, memory cap `≤ maxCacheMem`,
   and exact suffix-attention + uncached prefix-recompute cost:** `BatchesValid ... batches claimedCost`
   and `claimedCost ≤ spec.maxCost`.
-/
theorem checkPrefixTreeBatch_sound
    (spec : PrefixBatchSpec)
    (batches : List MicroBatchStep)
    (claimedCost : Nat)
    (h : checkPrefixTreeBatch spec batches claimedCost = true) :
    let rArr := spec.rollouts.toArray
    let dflt : RolloutSpec := { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }
    let allFlat := batches.flatMap (fun mb => mb.rollouts)
    0 < spec.numRollouts ∧
    0 < spec.numPrefixes ∧
    0 < spec.numGroups ∧
    allFlat.length = spec.numRollouts ∧
    allFlat.Nodup ∧
    (∀ s, s < spec.numRollouts → s ∈ allFlat) ∧
    (∀ s1 s2, s1 < spec.numRollouts → s2 < spec.numRollouts →
      (rArr.getD s1 dflt).groupId = (rArr.getD s2 dflt).groupId →
      findBatchIdx s1 batches = findBatchIdx s2 batches) ∧
    claimedCost ≤ spec.maxCost ∧
    BatchesValid spec rArr spec.prefixSize.toArray spec.prefixRecomputeCost.toArray [] batches claimedCost := by
  unfold checkPrefixTreeBatch at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hP⟩, hG⟩, _⟩, _⟩, _⟩, _⟩, hPart⟩, hAtom⟩, hMax⟩, hRep⟩
  unfold checkExactPartition at hPart
  simp only [Bool.and_eq_true, beq_iff_eq] at hPart
  rcases hPart with ⟨⟨⟨⟨_, hFlatLen⟩, hFlatNd⟩, _⟩, hCover⟩
  cases hExec : replayBatchesAux spec spec.rollouts.toArray spec.prefixSize.toArray
      spec.prefixRecomputeCost.toArray [] 0 batches with
  | none => simp [hExec] at hRep
  | some tot =>
    simp only [hExec, beq_iff_eq] at hRep
    subst hRep
    have ⟨_, hBV⟩ := replayBatchesAux_sound spec spec.rollouts.toArray spec.prefixSize.toArray
      spec.prefixRecomputeCost.toArray [] 0 tot batches hExec
    refine ⟨hR, hP, hG, hFlatLen, nodupNat_sound _ hFlatNd, ?_, ?_, hMax, ?_⟩
    · intro s hs
      exact (memNat_eq_true_iff s _).mp (allNat_sound spec.numRollouts _ hCover s hs)
    · intro s1 s2 hs1 hs2 hgeq
      unfold checkGroupAtomicity at hAtom
      have h1 := allNat_sound spec.numRollouts _ hAtom s1 hs1
      have h2 := allNat_sound spec.numRollouts _ h1 s2 hs2
      have hbeq : ((spec.rollouts.toArray.getD s1 { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }).groupId ==
                   (spec.rollouts.toArray.getD s2 { prefixId := 0, groupId := 0, totalLen := 0, suffixLen := 0, suffixCost := 0 }).groupId) = true :=
        beq_iff_eq.mpr hgeq
      simp only [hbeq, ↓reduceIte, beq_iff_eq] at h2
      exact h2
    · simpa using hBV

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4 rollouts, 2 shared prefixes (p0 size 4 recomp 30, p1 size 4 recomp 25),
    3 semantic groups (g0: {0,1} on p0; g1: {2} on p1; g2: {3} on p0).
    maxBatchTokens = 10, maxCacheMem = 4 (can only hold 1 prefix at a time!). -/
private def exPrefixSpec : PrefixBatchSpec :=
  { numRollouts := 4
    numPrefixes := 2
    numGroups := 3
    maxBatchTokens := 10
    maxCacheMem := 4
    prefixSize := [4, 4]
    prefixRecomputeCost := [30, 25]
    rollouts :=
      [ { prefixId := 0, groupId := 0, totalLen := 5, suffixLen := 2, suffixCost := 10 }
      , { prefixId := 0, groupId := 0, totalLen := 5, suffixLen := 2, suffixCost := 10 }
      , { prefixId := 1, groupId := 1, totalLen := 6, suffixLen := 3, suffixCost := 12 }
      , { prefixId := 0, groupId := 2, totalLen := 5, suffixLen := 2, suffixCost := 10 } ]
    maxCost := 150 }

/-- Baseline: executes g0, then g1 (evicts p0!), then g2 (must recompute p0!).
    Cost = (20 + 30) + (12 + 25) + (10 + 30) = 127. -/
private def exPrefixBase : List MicroBatchStep :=
  [ { rollouts := [0, 1], retainAfter := [] }
  , { rollouts := [2], retainAfter := [] }
  , { rollouts := [3], retainAfter := [] } ]

/-- Optimized: executes g0 (retains p0), then g2 (hits cached p0!), then g1.
    Cost = (20 + 30) + (10 + 0) + (12 + 25) = 97. -/
private def exPrefixOpt : List MicroBatchStep :=
  [ { rollouts := [0, 1], retainAfter := [0] }
  , { rollouts := [3], retainAfter := [] }
  , { rollouts := [2], retainAfter := [] } ]

/-- Invalid: splits semantic group 0 across two micro-batches. -/
private def exPrefixBadGroup : List MicroBatchStep :=
  [ { rollouts := [0, 3], retainAfter := [0] }
  , { rollouts := [1], retainAfter := [] }
  , { rollouts := [2], retainAfter := [] } ]

/-- Invalid: retains p0 into batch with p1, so live memory = 4 + 4 = 8 > maxCacheMem 4. -/
private def exPrefixBadMem : List MicroBatchStep :=
  [ { rollouts := [0, 1], retainAfter := [0] }
  , { rollouts := [2], retainAfter := [0] }
  , { rollouts := [3], retainAfter := [] } ]

theorem ex_prefix_base_verified : checkPrefixTreeBatch exPrefixSpec exPrefixBase 127 = true := by decide
theorem ex_prefix_opt_verified : checkPrefixTreeBatch exPrefixSpec exPrefixOpt 97 = true := by decide
theorem ex_prefix_bad_group_rejected : checkPrefixTreeBatch exPrefixSpec exPrefixBadGroup 97 = false := by decide
theorem ex_prefix_bad_mem_rejected : checkPrefixTreeBatch exPrefixSpec exPrefixBadMem 97 = false := by decide

end RaceToZero.Families.PrefixTreeBatchSchedule
