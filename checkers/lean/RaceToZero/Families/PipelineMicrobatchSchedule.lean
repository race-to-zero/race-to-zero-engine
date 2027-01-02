-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Exact Pipeline Microbatch Scheduling (`PipelineMicrobatchSchedule`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for exact
Zero-Bubble (ZB-1P / ZB-2P) / 1F1B / DualPipe F/B/W pipeline-parallel microbatch
scheduling with hard per-stage activation memory caps (directly covering **ML121**
and 3D-parallel LLM training pipelines).

Each `(microbatch m, stage s, phase p ∈ {fwd, bwd, wgt})` has an explicit start
time in canonical `(m, s, p)` order (`idx = (m * numStages + s) * 3 + phaseIdx p`),
and duration `opDur spec s p > 0`.

The checker `checkPipelineSchedule` verifies:
1. Valid specification (`numStages > 0`, `numMicrobatches > 0`, positive durations,
   positive per-stage activation memory caps) and exact schedule length `3 * M * S`.
2. Strict dataflow precedence for every microbatch `m`:
   - `end(F_{m, s-1}) ≤ start(F_{m, s})` for all `0 < s < S`,
   - `end(F_{m, S-1}) ≤ start(B_{m, S-1})`,
   - `end(B_{m, s+1}) ≤ start(B_{m, s})` for all `s + 1 < S`,
   - `end(B_{m, s}) ≤ start(W_{m, s})` for all `s < S`.
3. Per-stage single-machine non-overlap: on every stage `s`, every pair of
   distinct operations `(m1, p1) ≠ (m2, p2)` has disjoint half-open execution
   intervals `[start1, end1) ∩ [start2, end2) = ∅`.
4. Hard per-stage activation memory cap: at EVERY timestamp `t : Nat` (proved
   universally over all `t : Nat` from the `M` forward-start event timestamps!),
   the count of microbatches `m < M` whose activation is live on stage `s`
   (`start(F_{m, s}) ≤ t < end(W_{m, s})`) is `≤ stageMemCap[s]`.
5. Exact makespan: `claimedMakespan` equals the maximum completion time across
   all `3 * M * S` operations and `claimedMakespan ≤ maxMakespan`.
-/

namespace RaceToZero.Families.PipelineMicrobatchSchedule

/-- Pipeline execution phase: forward activation (`fwd`), input-gradient backward (`bwd`),
    or weight-gradient backward (`wgt`, releasing saved activation memory upon completion). -/
inductive PipePhase where
  | fwd
  | bwd
  | wgt
  deriving Repr, BEq, DecidableEq

/-- Canonical numeric index for a pipeline phase. -/
def PipePhase.toNat : PipePhase → Nat
  | .fwd => 0
  | .bwd => 1
  | .wgt => 2

/-- All three phases in canonical order. -/
def allPhases : List PipePhase := [.fwd, .bwd, .wgt]

/-- Specification of an exact F/B/W pipeline microbatch scheduling instance. -/
structure PipelineSpec where
  numStages : Nat
  numMicrobatches : Nat
  stageForwardDur : List Nat
  stageBackwardDur : List Nat
  stageWeightDur : List Nat
  stageMemCap : List Nat
  maxMakespan : Nat
  deriving Repr, BEq, DecidableEq

/-- Canonical flat index of `(m, s, p)` in a `3 * M * S` start-time table. -/
def opIndex (numStages m s : Nat) (p : PipePhase) : Nat :=
  (m * numStages + s) * 3 + p.toNat

/-- Duration of phase `p` on stage `s`. -/
def opDur (spec : PipelineSpec) (s : Nat) (p : PipePhase) : Nat :=
  match p with
  | .fwd => spec.stageForwardDur.getD s 0
  | .bwd => spec.stageBackwardDur.getD s 0
  | .wgt => spec.stageWeightDur.getD s 0

/-- Start time of `(m, s, p)` from a flat `Array Nat` of length `3 * M * S`. -/
def opStart (starts : Array Nat) (numStages m s : Nat) (p : PipePhase) : Nat :=
  starts.getD (opIndex numStages m s p) 0

/-- Completion time of `(m, s, p)`. -/
def opEnd (spec : PipelineSpec) (starts : Array Nat) (m s : Nat) (p : PipePhase) : Nat :=
  opStart starts spec.numStages m s p + opDur spec s p

/-- Count of microbatches `m < M` whose activation is live on stage `s` at timestamp `t`:
    `start(F_{m, s}) ≤ t < end(W_{m, s})`. -/
def liveMemCountAux (spec : PipelineSpec) (starts : Array Nat) (s t : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let rest := liveMemCountAux spec starts s t m
    let a := opStart starts spec.numStages m s .fwd
    let b := opEnd spec starts m s .wgt
    if a ≤ t ∧ t < b then rest + 1 else rest

/-- Activation memory occupancy on stage `s` at arbitrary timestamp `t : Nat`. -/
def liveMemAt (spec : PipelineSpec) (starts : Array Nat) (s t : Nat) : Nat :=
  liveMemCountAux spec starts s t spec.numMicrobatches

/-- Helper: if every `m < k` active at `t` is also active at `t'`, then `liveMemCountAux ... t k ≤ liveMemCountAux ... t' k`. -/
private theorem liveMemCountAux_mono
    (spec : PipelineSpec) (starts : Array Nat) (s t t' : Nat) (k : Nat)
    (himp : ∀ m, m < k →
      (opStart starts spec.numStages m s .fwd ≤ t ∧ t < opEnd spec starts m s .wgt) →
      (opStart starts spec.numStages m s .fwd ≤ t' ∧ t' < opEnd spec starts m s .wgt)) :
    liveMemCountAux spec starts s t k ≤ liveMemCountAux spec starts s t' k := by
  induction k with
  | zero => simp [liveMemCountAux]
  | succ k ih =>
    simp only [liveMemCountAux]
    have hprev := ih (fun m hm => himp m (by omega))
    by_cases hk : opStart starts spec.numStages k s .fwd ≤ t ∧ t < opEnd spec starts k s .wgt
    · have hk' := himp k (by omega) hk
      simp [hk, hk']; omega
    · simp only [hk, ↓reduceIte]
      by_cases hk' : opStart starts spec.numStages k s .fwd ≤ t' ∧ t' < opEnd spec starts k s .wgt
      · simp [hk']; omega
      · simp [hk']; exact hprev

/-- Helper: either `liveMemCountAux = 0`, or there exists an active microbatch `m* < k`
    whose forward start time `t* = start(F_{m*, s})` is maximal among all microbatches
    `< k` active at `t` (so `t* ≤ t` and every active `m < k` satisfies `start(F_{m,s}) ≤ t*`). -/
private theorem liveMemCountAux_exists_max_start
    (spec : PipelineSpec) (starts : Array Nat) (s t : Nat) (k : Nat) :
    liveMemCountAux spec starts s t k = 0 ∨
    ∃ mStar, mStar < k ∧
      opStart starts spec.numStages mStar s .fwd ≤ t ∧
      ∀ m, m < k →
        (opStart starts spec.numStages m s .fwd ≤ t ∧ t < opEnd spec starts m s .wgt) →
        opStart starts spec.numStages m s .fwd ≤ opStart starts spec.numStages mStar s .fwd := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [liveMemCountAux]
    by_cases hk : opStart starts spec.numStages k s .fwd ≤ t ∧ t < opEnd spec starts k s .wgt
    · simp only [hk, ↓reduceIte]
      rcases ih with hzero | ⟨mStar, hmLt, hmLe, hmMax⟩
      · right
        refine ⟨k, by omega, hk.1, ?_⟩
        intro m hm hact
        by_cases hmk : m < k
        · -- Contradiction: if m < k is active at t, then liveMemCountAux > 0
          have hpos : ∀ j, m < j →
              (opStart starts spec.numStages m s .fwd ≤ t ∧ t < opEnd spec starts m s .wgt) →
              0 < liveMemCountAux spec starts s t j := by
            intro j hmj ha
            induction j with
            | zero => omega
            | succ j' ihj =>
              simp only [liveMemCountAux]
              by_cases hmeq : m = j'
              · subst hmeq; simp [ha]
              · have hlt' : m < j' := by omega
                have hp := ihj hlt'
                split <;> omega
          have := hpos k hmk hact
          omega
        · have heq : m = k := by omega
          subst heq; exact Nat.le_refl _
      · right
        by_cases hcmp : opStart starts spec.numStages mStar s .fwd ≤ opStart starts spec.numStages k s .fwd
        · refine ⟨k, by omega, hk.1, ?_⟩
          intro m hm hact
          by_cases hmk : m < k
          · exact Nat.le_trans (hmMax m hmk hact) hcmp
          · have heq : m = k := by omega
            subst heq; exact Nat.le_refl _
        · refine ⟨mStar, by omega, hmLe, ?_⟩
          intro m hm hact
          by_cases hmk : m < k
          · exact hmMax m hmk hact
          · have heq : m = k := by omega
            subst heq; omega
    · simp only [hk, ↓reduceIte]
      rcases ih with hzero | ⟨mStar, hmLt, hmLe, hmMax⟩
      · exact Or.inl hzero
      · right
        refine ⟨mStar, by omega, hmLe, ?_⟩
        intro m hm hact
        by_cases hmk : m < k
        · exact hmMax m hmk hact
        · have heq : m = k := by omega
          subst heq; exact False.elim (hk hact)

/-- Universal peak-memory reduction theorem:
    if `liveMemAt spec starts s (start(F_{m, s})) ≤ cap` holds at the `M` forward-start
    timestamps `m < M`, then `liveMemAt spec starts s t ≤ cap` holds for **EVERY**
    timestamp `t : Nat`! -/
theorem liveMemAt_le_of_start_events
    (spec : PipelineSpec) (starts : Array Nat) (s cap : Nat)
    (hevt : ∀ m, m < spec.numMicrobatches →
      liveMemAt spec starts s (opStart starts spec.numStages m s .fwd) ≤ cap) :
    ∀ t : Nat, liveMemAt spec starts s t ≤ cap := by
  intro t
  unfold liveMemAt
  rcases liveMemCountAux_exists_max_start spec starts s t spec.numMicrobatches with
    hzero | ⟨mStar, hmLt, hmLe, hmMax⟩
  · rw [hzero]; exact Nat.zero_le cap
  · let tStar := opStart starts spec.numStages mStar s .fwd
    have hle : liveMemCountAux spec starts s t spec.numMicrobatches ≤
               liveMemCountAux spec starts s tStar spec.numMicrobatches := by
      apply liveMemCountAux_mono spec starts s t tStar spec.numMicrobatches
      intro m hm hact
      exact ⟨hmMax m hm hact, Nat.lt_of_le_of_lt hmLe hact.2⟩
    exact Nat.le_trans hle (hevt mStar hmLt)

/-- Boolean check over `0 .. n - 1`. -/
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

/-- Check all strict dataflow precedences for microbatch `m`. -/
def checkMicrobatchPrecedence (spec : PipelineSpec) (starts : Array Nat) (m : Nat) : Bool :=
  let S := spec.numStages
  -- Forward chain: end(F_{m, s}) <= start(F_{m, s+1}) for s + 1 < S
  allNat (S - 1) (fun s =>
    decide (opEnd spec starts m s .fwd ≤ opStart starts S m (s + 1) .fwd)) &&
  -- Turnaround at last stage: end(F_{m, S-1}) <= start(B_{m, S-1})
  decide (opEnd spec starts m (S - 1) .fwd ≤ opStart starts S m (S - 1) .bwd) &&
  -- Backward chain: end(B_{m, s+1}) <= start(B_{m, s}) for s + 1 < S
  allNat (S - 1) (fun s =>
    decide (opEnd spec starts m (s + 1) .bwd ≤ opStart starts S m s .bwd)) &&
  -- Weight gradient after backward on every stage: end(B_{m, s}) <= start(W_{m, s})
  allNat S (fun s =>
    decide (opEnd spec starts m s .bwd ≤ opStart starts S m s .wgt))

/-- Two half-open intervals `[a1, b1)` and `[a2, b2)` are disjoint. -/
def intervalsDisjoint (a1 b1 a2 b2 : Nat) : Bool :=
  decide (b1 ≤ a2 ∨ b2 ≤ a1)

/-- Check single-machine non-overlap of all `3 * M` operations on stage `s`. -/
def checkStageNonOverlap (spec : PipelineSpec) (starts : Array Nat) (s : Nat) : Bool :=
  let M := spec.numMicrobatches
  let S := spec.numStages
  allNat M (fun m1 =>
    allPhases.all (fun p1 =>
      let a1 := opStart starts S m1 s p1
      let b1 := opEnd spec starts m1 s p1
      allNat M (fun m2 =>
        allPhases.all (fun p2 =>
          if m1 == m2 && p1 == p2 then true
          else
            let a2 := opStart starts S m2 s p2
            let b2 := opEnd spec starts m2 s p2
            intervalsDisjoint a1 b1 a2 b2))))

/-- Check per-stage activation memory cap at every forward-start timestamp on stage `s`. -/
def checkStageMemCap (spec : PipelineSpec) (starts : Array Nat) (s : Nat) : Bool :=
  let cap := spec.stageMemCap.getD s 0
  allNat spec.numMicrobatches (fun m =>
    decide (liveMemAt spec starts s (opStart starts spec.numStages m s .fwd) ≤ cap))

/-- Compute maximum completion time across all `3 * M * S` operations. -/
def computeMakespan (spec : PipelineSpec) (starts : Array Nat) : Nat :=
  (List.range spec.numMicrobatches).foldl (fun accM m =>
    (List.range spec.numStages).foldl (fun accS s =>
      allPhases.foldl (fun accP p =>
        max accP (opEnd spec starts m s p)) accS) accM) 0

/-- Check that every `(m, s, p)` finishes by `makespan` and at least one reaches `makespan`. -/
def checkMakespan (spec : PipelineSpec) (starts : Array Nat) (claimedMakespan : Nat) : Bool :=
  decide (claimedMakespan ≤ spec.maxMakespan) &&
  allNat spec.numMicrobatches (fun m =>
    allNat spec.numStages (fun s =>
      allPhases.all (fun p =>
        decide (opEnd spec starts m s p ≤ claimedMakespan)))) &&
  (computeMakespan spec starts == claimedMakespan)

/-- Executable pure-core verifier for `PipelineMicrobatchSchedule`.
    `starts` is a flat list of `3 * numMicrobatches * numStages` start times in
    canonical `(m, s, p)` order (`idx = (m * numStages + s) * 3 + p.toNat`). -/
def checkPipelineSchedule
    (spec : PipelineSpec)
    (starts : List Nat)
    (claimedMakespan : Nat) : Bool :=
  let arr := starts.toArray
  let S := spec.numStages
  let M := spec.numMicrobatches
  decide (0 < S) &&
  decide (0 < M) &&
  (spec.stageForwardDur.length == S) &&
  (spec.stageBackwardDur.length == S) &&
  (spec.stageWeightDur.length == S) &&
  (spec.stageMemCap.length == S) &&
  spec.stageForwardDur.all (fun d => decide (0 < d)) &&
  spec.stageBackwardDur.all (fun d => decide (0 < d)) &&
  spec.stageWeightDur.all (fun d => decide (0 < d)) &&
  spec.stageMemCap.all (fun c => decide (0 < c)) &&
  (starts.length == 3 * M * S) &&
  allNat M (fun m => checkMicrobatchPrecedence spec arr m) &&
  allNat S (fun s => checkStageNonOverlap spec arr s) &&
  allNat S (fun s => checkStageMemCap spec arr s) &&
  checkMakespan spec arr claimedMakespan

/-- Helper: every `PipePhase` belongs to `allPhases`. -/
private theorem mem_allPhases (p : PipePhase) : p ∈ allPhases := by
  cases p <;> simp [allPhases]

/--
**Master Soundness Theorem (`checkPipelineSchedule_sound`):**
Whenever `checkPipelineSchedule spec starts claimedMakespan = true`, ALL of the
following invariants hold universally:
1. Valid specification (`0 < numStages`, `0 < numMicrobatches`, `starts.length = 3 * M * S`).
2. Strict dataflow precedence for every microbatch `m < M` across all stages `s < S`:
   `F_{m,s} → F_{m,s+1}`, `F_{m,S-1} → B_{m,S-1}`, `B_{m,s+1} → B_{m,s}`, `B_{m,s} → W_{m,s}`.
3. Per-stage single-machine non-overlap for EVERY timestamp `t : Nat` and EVERY stage `s < S`:
   no two distinct operations `(m1, p1) ≠ (m2, p2)` on stage `s` can both be executing at `t`.
4. **Universal per-stage activation memory cap for EVERY timestamp `t : Nat`** and EVERY stage `s < S`:
   `liveMemAt spec starts.toArray s t ≤ spec.stageMemCap.getD s 0`.
5. Exact makespan bound: every `(m, s, p)` finishes `≤ claimedMakespan`,
   `computeMakespan spec starts.toArray = claimedMakespan`, and `claimedMakespan ≤ spec.maxMakespan`.
-/
theorem checkPipelineSchedule_sound
    (spec : PipelineSpec)
    (starts : List Nat)
    (claimedMakespan : Nat)
    (h : checkPipelineSchedule spec starts claimedMakespan = true) :
    let arr := starts.toArray
    0 < spec.numStages ∧
    0 < spec.numMicrobatches ∧
    starts.length = 3 * spec.numMicrobatches * spec.numStages ∧
    (∀ m, m < spec.numMicrobatches →
      (∀ s, s + 1 < spec.numStages →
        opEnd spec arr m s .fwd ≤ opStart arr spec.numStages m (s + 1) .fwd) ∧
      opEnd spec arr m (spec.numStages - 1) .fwd ≤ opStart arr spec.numStages m (spec.numStages - 1) .bwd ∧
      (∀ s, s + 1 < spec.numStages →
        opEnd spec arr m (s + 1) .bwd ≤ opStart arr spec.numStages m s .bwd) ∧
      (∀ s, s < spec.numStages →
        opEnd spec arr m s .bwd ≤ opStart arr spec.numStages m s .wgt)) ∧
    (∀ s, s < spec.numStages →
      ∀ m1 m2, m1 < spec.numMicrobatches → m2 < spec.numMicrobatches →
      ∀ p1 p2 : PipePhase, (m1 ≠ m2 ∨ p1 ≠ p2) →
      ∀ t : Nat,
        ¬ (opStart arr spec.numStages m1 s p1 ≤ t ∧ t < opEnd spec arr m1 s p1 ∧
           opStart arr spec.numStages m2 s p2 ≤ t ∧ t < opEnd spec arr m2 s p2)) ∧
    (∀ s, s < spec.numStages →
      ∀ t : Nat, liveMemAt spec arr s t ≤ spec.stageMemCap.getD s 0) ∧
    (claimedMakespan ≤ spec.maxMakespan ∧
      computeMakespan spec arr = claimedMakespan ∧
      ∀ m, m < spec.numMicrobatches → ∀ s, s < spec.numStages → ∀ p : PipePhase,
        opEnd spec arr m s p ≤ claimedMakespan) := by
  unfold checkPipelineSchedule at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hM⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hLen⟩, hPrec⟩, hNoOv⟩, hMem⟩, hMk⟩
  refine ⟨hS, hM, hLen, ?_, ?_, ?_, ?_⟩
  · -- Strict dataflow precedence
    intro m hm
    have hpm := allNat_sound spec.numMicrobatches _ hPrec m hm
    unfold checkMicrobatchPrecedence at hpm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
    rcases hpm with ⟨⟨⟨hFwd, hTurn⟩, hBwd⟩, hWgt⟩
    refine ⟨?_, hTurn, ?_, ?_⟩
    · intro s hs
      have h1 := allNat_sound (spec.numStages - 1) _ hFwd s (by omega)
      exact of_decide_eq_true h1
    · intro s hs
      have h1 := allNat_sound (spec.numStages - 1) _ hBwd s (by omega)
      exact of_decide_eq_true h1
    · intro s hs
      have h1 := allNat_sound spec.numStages _ hWgt s hs
      exact of_decide_eq_true h1
  · -- Per-stage single-machine non-overlap at every timestamp t
    intro s hs m1 m2 hm1 hm2 p1 p2 hne t hboth
    have hst := allNat_sound spec.numStages _ hNoOv s hs
    unfold checkStageNonOverlap at hst
    have h1 := allNat_sound spec.numMicrobatches _ hst m1 hm1
    simp only [List.all_eq_true] at h1
    have h2 := h1 p1 (mem_allPhases p1)
    have h3 := allNat_sound spec.numMicrobatches _ h2 m2 hm2
    simp only [List.all_eq_true] at h3
    have h4 := h3 p2 (mem_allPhases p2)
    have hnotEq : (m1 == m2 && p1 == p2) = false := by
      cases hme : (m1 == m2) with
      | false => simp
      | true =>
        cases hpe : (p1 == p2) with
        | false => simp
        | true =>
          have hmEq : m1 = m2 := beq_iff_eq.mp hme
          have hpEq : p1 = p2 := by cases p1 <;> cases p2 <;> first | rfl | exact absurd hpe (by decide)
          rcases hne with hmn | hpn
          · exact False.elim (hmn hmEq)
          · exact False.elim (hpn hpEq)
    simp only [hnotEq, Bool.false_eq_true, ↓reduceIte, intervalsDisjoint, decide_eq_true_eq] at h4
    rcases h4 with h12 | h21 <;> omega
  · -- Universal per-stage activation memory cap for all t : Nat
    intro s hs
    have hsm := allNat_sound spec.numStages _ hMem s hs
    unfold checkStageMemCap at hsm
    apply liveMemAt_le_of_start_events spec starts.toArray s (spec.stageMemCap.getD s 0)
    intro m hm
    exact of_decide_eq_true (allNat_sound spec.numMicrobatches _ hsm m hm)
  · -- Exact makespan bound
    unfold checkMakespan at hMk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMk
    rcases hMk with ⟨⟨hLeMax, hAllEnd⟩, hEqMk⟩
    refine ⟨hLeMax, hEqMk, ?_⟩
    intro m hm s hs p
    have h1 := allNat_sound spec.numMicrobatches _ hAllEnd m hm
    have h2 := allNat_sound spec.numStages _ h1 s hs
    simp only [List.all_eq_true] at h2
    exact of_decide_eq_true (h2 p (mem_allPhases p))

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 2-stage, 2-microbatch unit-duration pipeline with memCap `[2, 2]` (1F1B vs ZB-1P). -/
private def exPipeSpec : PipelineSpec :=
  { numStages := 2
    numMicrobatches := 2
    stageForwardDur := [1, 1]
    stageBackwardDur := [1, 1]
    stageWeightDur := [1, 1]
    stageMemCap := [2, 2]
    maxMakespan := 12 }

/-- Naive sequential (GPipe-style) schedule:
    m0: s0 F@0 B@3 W@4; s1 F@1 B@2 W@3
    m1: s0 F@5 B@8 W@9; s1 F@6 B@7 W@8 -> makespan 10. -/
private def exPipeBaseline : List Nat :=
  [0, 3, 4,   1, 2, 3,
   5, 8, 9,   6, 7, 8]

/-- Zero-bubble interleaved F/B/W schedule:
    m0: s0 F@0 B@3 W@4; s1 F@1 B@2 W@5
    m1: s0 F@1 B@5 W@6; s1 F@3 B@4 W@6 -> makespan 7. -/
private def exPipeZB : List Nat :=
  [0, 3, 4,   1, 2, 5,
   1, 5, 6,   3, 4, 6]

/-- Invalid schedule violating stage 0 memory cap when cap = 1 (both m0 and m1 live at t=1). -/
private def exPipeTightSpec : PipelineSpec :=
  { exPipeSpec with stageMemCap := [1, 2] }

/-- Invalid schedule violating dataflow precedence (F_{0,1} starts before F_{0,0} ends). -/
private def exPipeBadPrec : List Nat :=
  [0, 3, 4,   0, 2, 5,
   1, 5, 6,   3, 4, 6]

theorem ex_pipe_baseline_verified : checkPipelineSchedule exPipeSpec exPipeBaseline 10 = true := by decide
theorem ex_pipe_zb_verified : checkPipelineSchedule exPipeSpec exPipeZB 7 = true := by decide
theorem ex_pipe_memcap_rejected : checkPipelineSchedule exPipeTightSpec exPipeZB 7 = false := by decide
theorem ex_pipe_badprec_rejected : checkPipelineSchedule exPipeSpec exPipeBadPrec 7 = false := by decide

end RaceToZero.Families.PipelineMicrobatchSchedule
