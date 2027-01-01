-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.JointCommComputeSchedule

/-!
# Pipeline Release + Bottleneck-Rank Capacity + Downstream-Tail Lower Bound
(`JointCommPipelineLowerBound`)

Pure core Lean 4.14.0 universal lower-bound certificate for
`RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule` (NO Mathlib,
ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only).

**Mathematical principle (`checkPipelineReleaseTailLB_sound`):**
Consider a bottleneck rank `r_b` with `spec.computeSlots = 1` and a non-empty list
of distinct tasks `T = [t_1, ..., t_k]` assigned to rank `r_b`. Suppose that for
each `t_i ∈ T`:
1. **Upstream release (`release ≤ s_i`)**: a verified causal dependency chain
   (combining direct `depsTasks` links and unique-producer `depsChunks` links with
   valid Bellman-Ford shortest-path lower-bound potentials over `spec.edges`)
   forces `t_i` to start no earlier than `release`.
2. **Mandatory execution & downstream tail (`s_i + d_i + tail ≤ ms`)**: a verified
   causal dependency chain backward from some mandatory target task in
   `spec.targetTasks` to `t_i` forces `t_i` to execute and complete at least
   `tail` slots before the makespan `ms`.
3. **Single-slot rank capacity**: because `spec.computeSlots = 1`, the execution
   intervals `[s_i, s_i + d_i)` on rank `r_b` are pairwise disjoint and all lie
   inside `[release, maxEnd)` where `maxEnd = max_i (s_i + d_i)`. By shifted
   interval pigeonhole, `release + ∑_i minDur(t_i) ≤ maxEnd`, and since
   `maxEnd + tail ≤ ms`, we conclude:
   ```
     release + ∑_{t ∈ T} minDur(t) + tail ≤ ms
   ```
   universally over ALL valid schedules (arbitrary extra sends/tasks, relaying,
   reordering, idling, and overlap).

Concrete certified theorems exported here:
- `opt_ml098_1`: `18 ≤ ms` for `ML098-1` (matches frozen reference cost 18).
- `opt_ml098_2`: `27 ≤ ms` for `ML098-2` (matches frozen reference cost 27).
- `opt_ml098_3`: `34 ≤ ms` for `ML098-3` (matches frozen reference cost 34).
-/

namespace RaceToZero.Families.JointCommPipelineLowerBound

open RaceToZero.Families.JointCommComputeSchedule

/-- One backward causal step from a consumer task `nextTask` to its mandatory
    predecessor `prevTask`:
    - `taskDep prevTask`: `prevTask ∈ nextTask.depsTasks` (transfer delay `0`).
    - `chunkDep prevTask chunk dist`: `chunk ∈ nextTask.depsChunks`, `chunk` is
      absent from `spec.initChunks` on all ranks, `prevTask` is the unique task
      whose `outChunks` contains `chunk`, and `dist : List (Option Nat)` is a
      valid Bellman-Ford shortest-path lower-bound potential from `prevTask.rank`
      for `chunk` with `dist[nextTask.rank] = some delay`. -/
inductive CausalStep where
  | taskDep (prevTask : Nat)
  | chunkDep (prevTask : Nat) (chunk : Nat) (dist : List (Option Nat))
  deriving Repr, BEq, DecidableEq

/-- Per-task certificate on the bottleneck rank. -/
structure BottleneckTaskCert where
  taskId : Nat
  upstreamChain : List CausalStep
  targetTask : Nat
  downstreamChain : List CausalStep
  deriving Repr, BEq, DecidableEq

/-- Declarative pipeline release + rank-capacity + downstream-tail certificate. -/
structure PipelineReleaseTailCert where
  bottleneckRank : Nat
  release : Nat
  tail : Nat
  tasks : List BottleneckTaskCert
  deriving Repr, BEq, DecidableEq

/-- Verify that `dist` is a valid Bellman-Ford lower-bound distance potential from
    `srcRank` for sending `ch` along `spec.edges`:
    - `dist.length = spec.numRanks`,
    - `dist[srcRank] = some 0`,
    - for every edge `e ∈ spec.edges`, whenever `dist[e.src] = some ds`, we have
      `dist[e.dst] = some dd` with `dd ≤ ds + minSendDur spec e ch`. -/
def checkChunkPotential (spec : CommCompSpec) (srcRank ch : Nat)
    (dist : List (Option Nat)) : Bool :=
  (dist.length == spec.numRanks) &&
  (dist[srcRank]? == some (some 0)) &&
  spec.edges.all (fun e =>
    match dist[e.src]? with
    | some (some ds) =>
      match dist[e.dst]? with
      | some (some dd) => decide (dd ≤ ds + minSendDur spec e ch)
      | _ => false
    | _ => true)

/-- Verify a single backward causal link from `nextTid` to `prevTid`, returning
    `some (prevTid, linkDelay)` on success. -/
def checkCausalStep (spec : CommCompSpec) (nextTid : Nat) (step : CausalStep) :
    Option (Nat × Nat) :=
  match lookupTask spec nextTid with
  | none => none
  | some nextTask =>
    match step with
    | .taskDep prevTid =>
      if nextTask.depsTasks.contains prevTid then
        match lookupTask spec prevTid with
        | some _ => some (prevTid, 0)
        | none => none
      else none
    | .chunkDep prevTid ch dist =>
      match lookupTask spec prevTid with
      | none => none
      | some prevTask =>
        if nextTask.depsChunks.contains ch &&
           spec.initChunks.all (fun rc => rc.2 != ch) &&
           spec.tasks.all (fun tk => !(tk.outChunks.contains ch) || (tk.id == prevTid)) &&
           checkChunkPotential spec prevTask.rank ch dist then
          match dist[nextTask.rank]? with
          | some (some d) => some (prevTid, d)
          | _ => none
        else none

/-- Compute the certified minimum start-time release of `curTid` along a backward
    upstream causal chain. -/
def evalUpstreamDelay (spec : CommCompSpec) (curTid : Nat) : List CausalStep → Option Nat
  | [] => some 0
  | step :: rest =>
    match checkCausalStep spec curTid step with
    | none => none
    | some (prevTid, linkDelay) =>
      match lookupTask spec prevTid, evalUpstreamDelay spec prevTid rest with
      | some prevTask, some restDelay => some (restDelay + prevTask.minDur + linkDelay)
      | _, _ => none

/-- Compute the certified minimum downstream tail from `goalTid`'s completion to
    `curTid`'s completion along a backward causal chain from `curTid` to `goalTid`. -/
def evalDownstreamTail (spec : CommCompSpec) (curTid goalTid : Nat) :
    List CausalStep → Option Nat
  | [] => if curTid == goalTid then some 0 else none
  | step :: rest =>
    match lookupTask spec curTid, checkCausalStep spec curTid step with
    | some curTask, some (prevTid, linkDelay) =>
      match evalDownstreamTail spec prevTid goalTid rest with
      | some restTail => some (restTail + linkDelay + curTask.minDur)
      | none => none
    | _, _ => none

/-- Sum of `minDur` over the bottleneck tasks in a certificate. -/
def sumCertMinDur (spec : CommCompSpec) : List BottleneckTaskCert → Nat
  | [] => 0
  | c :: rest =>
    (match lookupTask spec c.taskId with
     | some tk => tk.minDur
     | none => 0) + sumCertMinDur spec rest

/-- Master executable checker for `PipelineReleaseTailCert`. -/
def checkPipelineReleaseTailLB
    (spec : CommCompSpec)
    (cert : PipelineReleaseTailCert)
    (lb : Nat) : Bool :=
  validCommCompSpec spec &&
  (spec.computeSlots == 1) &&
  decide (cert.bottleneckRank < spec.numRanks) &&
  decide (1 ≤ cert.tasks.length) &&
  allDistinct (cert.tasks.map (·.taskId)) &&
  cert.tasks.all (fun tc =>
    match lookupTask spec tc.taskId with
    | none => false
    | some task =>
      (task.rank == cert.bottleneckRank) &&
      spec.targetTasks.contains tc.targetTask &&
      (match evalUpstreamDelay spec tc.taskId tc.upstreamChain with
       | some rel => decide (cert.release ≤ rel)
       | none => false) &&
      (match evalDownstreamTail spec tc.targetTask tc.taskId tc.downstreamChain with
       | some tl => decide (cert.tail ≤ tl)
       | none => false)) &&
  decide (lb ≤ cert.release + sumCertMinDur spec cert.tasks + cert.tail)

-- ============================================================================
-- Shifted Interval Pigeonhole Helpers
-- ============================================================================

private def inRange (s d t : Nat) : Nat :=
  if s ≤ t ∧ t < s + d then 1 else 0

private def sumOverRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumOverRange f n + f n

private theorem sumOverRange_mono {f g : Nat → Nat} (n : Nat)
    (h : ∀ t, t < n → f t ≤ g t) :
    sumOverRange f n ≤ sumOverRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    exact Nat.add_le_add (ih (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h k (Nat.lt_succ_self k))

private theorem sumOverRange_const (c n : Nat) :
    sumOverRange (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sumOverRange]
  | succ k ih => simp [sumOverRange, ih, Nat.mul_succ]

private theorem sumOverRange_add (f g : Nat → Nat) (n : Nat) :
    sumOverRange (fun t => f t + g t) n = sumOverRange f n + sumOverRange g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumOverRange, ih]; omega

private theorem sumOverRange_inRange_le_eq (s d n : Nat) :
    sumOverRange (fun t => inRange s d t) n =
      if s < n then Nat.min (n - s) d else 0 := by
  induction n with
  | zero => simp [sumOverRange]
  | succ k ih =>
    rw [sumOverRange, ih]
    unfold inRange
    by_cases h1 : s < k <;> by_cases h2 : s ≤ k ∧ k < s + d <;> by_cases h3 : s < k + 1 <;>
      simp [h1, h2, h3, Nat.min_def] <;> (try split) <;> (try split) <;> omega

private theorem sumOverRange_inRange_eq (s d n : Nat) (hbound : s + d ≤ n) :
    sumOverRange (fun t => inRange s d t) n = d := by
  rw [sumOverRange_inRange_le_eq]
  by_cases hs : s < n
  · simp [hs, Nat.min_def]; omega
  · simp [hs]; omega

private theorem sumOverRange_ge_release (rel n : Nat) :
    sumOverRange (fun t => if rel ≤ t then 1 else 0) n = n - rel := by
  induction n with
  | zero => simp [sumOverRange]
  | succ k ih =>
    rw [sumOverRange, ih]
    by_cases h : rel ≤ k
    · simp [h]; omega
    · simp [h]; omega

private def sumIntervalsAt (ivs : List (Nat × Nat)) (t : Nat) : Nat :=
  match ivs with
  | [] => 0
  | (s, d) :: rest => inRange s d t + sumIntervalsAt rest t

private def sumDurs : List (Nat × Nat) → Nat
  | [] => 0
  | (_, d) :: rest => d + sumDurs rest

private def maxEndOf : List (Nat × Nat) → Nat
  | [] => 0
  | (s, d) :: rest => Nat.max (s + d) (maxEndOf rest)

private theorem sumOverRange_sumIntervalsAt (ivs : List (Nat × Nat)) (n : Nat)
    (hbound : ∀ p ∈ ivs, p.1 + p.2 ≤ n) :
    sumOverRange (fun t => sumIntervalsAt ivs t) n = sumDurs ivs := by
  induction ivs with
  | nil =>
    simp only [sumIntervalsAt, sumDurs]
    simpa using sumOverRange_const 0 n
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    simp only [sumIntervalsAt, sumDurs]
    rw [sumOverRange_add, sumOverRange_inRange_eq s d n (hbound (s, d) (List.Mem.head _)),
        ih (fun q hq => hbound q (List.Mem.tail _ hq))]

private theorem sumIntervalsAt_zero_before (ivs : List (Nat × Nat)) (rel t : Nat)
    (hrel : ∀ p ∈ ivs, rel ≤ p.1) (hlt : t < rel) :
    sumIntervalsAt ivs t = 0 := by
  induction ivs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    simp only [sumIntervalsAt]
    have hs : rel ≤ s := hrel (s, d) (List.Mem.head _)
    have h0 : inRange s d t = 0 := by simp [inRange]; omega
    rw [h0, Nat.zero_add]
    exact ih (fun q hq => hrel q (List.Mem.tail _ hq))

private theorem maxEndOf_ge_mem (ivs : List (Nat × Nat)) :
    ∀ p ∈ ivs, p.1 + p.2 ≤ maxEndOf ivs := by
  induction ivs with
  | nil => intro _ hm; cases hm
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    intro q hq
    simp only [maxEndOf]
    cases hq with
    | head => exact Nat.le_max_left _ _
    | tail _ ht => exact Nat.le_trans (ih q ht) (Nat.le_max_right _ _)

private theorem maxEndOf_attained (ivs : List (Nat × Nat)) (hne : ivs ≠ []) :
    ∃ p ∈ ivs, p.1 + p.2 = maxEndOf ivs := by
  induction ivs with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    cases rest with
    | nil =>
      refine ⟨(s, d), List.Mem.head _, ?_⟩
      simp [maxEndOf]
    | cons q rest' =>
      obtain ⟨r, hr_mem, hr_eq⟩ := ih (by simp)
      by_cases hge : s + d ≥ maxEndOf (q :: rest')
      · refine ⟨(s, d), List.Mem.head _, ?_⟩
        change s + d = Nat.max (s + d) (maxEndOf (q :: rest'))
        simp only [Nat.max_def]; split <;> omega
      · refine ⟨r, List.Mem.tail _ hr_mem, ?_⟩
        change r.1 + r.2 = Nat.max (s + d) (maxEndOf (q :: rest'))
        rw [hr_eq]; simp only [Nat.max_def]; split <;> omega

private theorem release_add_sumDurs_le_maxEnd (ivs : List (Nat × Nat)) (rel : Nat)
    (hne : ivs ≠ [])
    (hrel : ∀ p ∈ ivs, rel ≤ p.1)
    (hcap : ∀ t, t < maxEndOf ivs → sumIntervalsAt ivs t ≤ 1) :
    rel + sumDurs ivs ≤ maxEndOf ivs := by
  have hsum_le : sumDurs ivs ≤ maxEndOf ivs - rel := by
    calc sumDurs ivs
        = sumOverRange (fun t => sumIntervalsAt ivs t) (maxEndOf ivs) :=
          (sumOverRange_sumIntervalsAt ivs (maxEndOf ivs) (maxEndOf_ge_mem ivs)).symm
      _ ≤ sumOverRange (fun t => if rel ≤ t then 1 else 0) (maxEndOf ivs) := by
          apply sumOverRange_mono
          intro t ht
          by_cases hrt : rel ≤ t
          · simp [hrt, hcap t ht]
          · have h0 := sumIntervalsAt_zero_before ivs rel t hrel (by omega)
            simp [hrt, h0]
      _ = maxEndOf ivs - rel := sumOverRange_ge_release rel (maxEndOf ivs)
  obtain ⟨p, hp_mem, hp_eq⟩ := maxEndOf_attained ivs hne
  have hp_rel : rel ≤ p.1 := hrel p hp_mem
  omega

-- ============================================================================
-- List & Spec Unpacking Helpers
-- ============================================================================

private theorem contains_eq_true_iff_nat : ∀ (xs : List Nat) (x : Nat), xs.contains x = true ↔ x ∈ xs
  | [], _ => by simp [List.contains]
  | y :: ys, x => by
    simp only [List.contains, List.elem_cons]
    by_cases hxy : (x == y) = true
    · simp [hxy, eq_of_beq hxy]
    · simp only [Bool.not_eq_true] at hxy
      simp only [hxy, Bool.false_eq_true, ↓reduceIte]
      have hne : x ≠ y := fun heq => by rw [heq, beq_self_eq_true] at hxy; contradiction
      constructor
      · intro h; exact List.Mem.tail _ ((contains_eq_true_iff_nat ys x).mp h)
      · intro h
        cases h with
        | head => exact absurd rfl hne
        | tail _ hr => exact (contains_eq_true_iff_nat ys x).mpr hr

private theorem allDistinct_nodup_pl : ∀ (xs : List Nat), allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold allDistinct at h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hnot, hrest⟩
    have hnotin : x ∉ xs := by
      intro hm
      have hc : xs.contains x = true := (contains_eq_true_iff_nat xs x).mpr hm
      rw [hc] at hnot
      contradiction
    exact List.nodup_cons.mpr ⟨hnotin, allDistinct_nodup_pl xs hrest⟩

private theorem validExec_unpack
    (spec : CommCompSpec) (events : List CCEvent) (r tid s d : Nat)
    (hv : validEvent spec events (.exec r tid s d) = true) :
    tid < spec.numTasks ∧
    ∃ task, lookupTask spec tid = some task ∧ task.id = tid ∧ task.rank = r ∧
      task.minDur ≤ d ∧
      (∀ c ∈ task.depsChunks, chunkAvailableAt spec events r c s = true) ∧
      (∀ dt ∈ task.depsTasks, taskAvailableAt events dt s = true) := by
  unfold validEvent at hv
  dsimp only at hv
  rcases (Bool.and_eq_true _ _).mp hv with ⟨h1, hrest⟩
  rcases (Bool.and_eq_true _ _).mp h1 with ⟨h2, _⟩
  rcases (Bool.and_eq_true _ _).mp h2 with ⟨_, htid_dec⟩
  have htid : tid < spec.numTasks := decide_eq_true_eq.mp htid_dec
  cases hl : lookupTask spec tid with
  | none => simp [hl] at hrest
  | some task =>
    simp only [hl, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrest
    exact ⟨htid, task, rfl, eq_of_beq hrest.1.1.1.1.1, eq_of_beq hrest.1.1.1.1.2,
      hrest.1.1.1.2, hrest.1.2, hrest.2⟩

private theorem spec_task_slots_ge1
    (spec : CommCompSpec) (tid : Nat) (task : TaskSpec)
    (hspec : validCommCompSpec spec = true)
    (htid : tid < spec.numTasks)
    (hl : lookupTask spec tid = some task) :
    1 ≤ task.computeSlots := by
  unfold validCommCompSpec at hspec
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hspec
  have hspec_t := hspec.1.1.1.2 tid htid
  unfold lookupTask at hl
  simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hspec_t
  exact hspec_t.1.1.1.1.2

private theorem lookupEdge_props (es : List TopoEdge) (src dst : Nat) (e : TopoEdge)
    (h : lookupEdge es src dst = some e) :
    e ∈ es ∧ e.src = src ∧ e.dst = dst := by
  induction es with
  | nil => simp [lookupEdge] at h
  | cons x xs ih =>
    unfold lookupEdge at h
    simp only [List.find?_cons] at h
    cases hpx : (x.src == src && x.dst == dst) with
    | true =>
      simp [hpx] at h
      subst h
      rcases (Bool.and_eq_true _ _).mp hpx with ⟨hs, hd⟩
      exact ⟨List.Mem.head _, eq_of_beq hs, eq_of_beq hd⟩
    | false =>
      simp [hpx] at h
      obtain ⟨hm, hs, hd⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hs, hd⟩

private theorem lookupTask_mem (spec : CommCompSpec) (tid : Nat) (tk : TaskSpec)
    (hl : lookupTask spec tid = some tk) : tk ∈ spec.tasks := by
  unfold lookupTask at hl
  rw [List.getElem?_eq_some_iff] at hl
  obtain ⟨_, h⟩ := hl
  exact h ▸ List.getElem_mem _

-- ============================================================================
-- Unique-Producer Shortest-Path Causal Delay Theorem
-- ============================================================================

/-- Strong induction on time `t`: if chunk `ch` is not in `initChunks` at any rank,
    is uniquely output by `prevTask` (at `prevTask.rank`), and `dist` is a valid
    Bellman-Ford lower-bound potential from `prevTask.rank`, then whenever `ch` is
    available at `(r, t)`, we have `dist[r] = some d` and `prevTid` executes with
    `endSlot + d ≤ t`. -/
private theorem chunkAvailable_unique_producer_delay
    (spec : CommCompSpec) (events : List CCEvent)
    (prevTid ch : Nat) (prevTask : TaskSpec) (dist : List (Option Nat))
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    (hl_prev : lookupTask spec prevTid = some prevTask)
    (hno_init : ∀ rc ∈ spec.initChunks, rc.2 ≠ ch)
    (huniq_out : ∀ tk ∈ spec.tasks, tk.outChunks.contains ch = true → tk.id = prevTid)
    (hpot : checkChunkPotential spec prevTask.rank ch dist = true) :
    ∀ t r, chunkAvailableAt spec events r ch t = true →
      ∃ d, dist[r]? = some (some d) ∧
        ∃ s d_p, CCEvent.exec prevTask.rank prevTid s d_p ∈ events ∧
          prevTask.minDur ≤ d_p ∧ s + d_p + d ≤ t := by
  unfold checkChunkPotential at hpot
  simp only [Bool.and_eq_true, List.all_eq_true] at hpot
  obtain ⟨⟨_, hdist0_b⟩, hedge_ok⟩ := hpot
  have hdist0 : dist[prevTask.rank]? = some (some 0) := eq_of_beq hdist0_b
  -- Strong induction on t via a standard Nat induction on upper bound N ≥ t
  have hstrong : ∀ N t, t ≤ N → ∀ r, chunkAvailableAt spec events r ch t = true →
      ∃ d, dist[r]? = some (some d) ∧
        ∃ s d_p, CCEvent.exec prevTask.rank prevTid s d_p ∈ events ∧
          prevTask.minDur ≤ d_p ∧ s + d_p + d ≤ t := by
    intro N
    induction N with
    | zero =>
      intro t ht r hav
      have ht0 : t = 0 := by omega
      subst ht0
      unfold chunkAvailableAt at hav
      rcases (Bool.or_eq_true _ _).mp hav with hinit | hany
      · exfalso
        have hm : (r, ch) ∈ spec.initChunks := by simpa [List.contains] using hinit
        exact hno_init (r, ch) hm rfl
      · rw [List.any_eq_true] at hany
        obtain ⟨ev, hev_mem, hev_ok⟩ := hany
        rcases (Bool.and_eq_true _ _).mp hev_ok with ⟨_, hev_le⟩
        have hle0 : ev.endSlot ≤ 0 := decide_eq_true_eq.mp hev_le
        have hve := hevs ev hev_mem
        cases ev with
        | send src dst c s d =>
          unfold validEvent at hve
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hve
          dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hle0
          omega
        | exec rk tid s d =>
          unfold validEvent at hve
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hve
          dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hle0
          omega
    | succ M ih =>
      intro t ht r hav
      unfold chunkAvailableAt at hav
      rcases (Bool.or_eq_true _ _).mp hav with hinit | hany
      · exfalso
        have hm : (r, ch) ∈ spec.initChunks := by simpa [List.contains] using hinit
        exact hno_init (r, ch) hm rfl
      · rw [List.any_eq_true] at hany
        obtain ⟨ev, hev_mem, hev_ok⟩ := hany
        rcases (Bool.and_eq_true _ _).mp hev_ok with ⟨hev_prod, hev_le⟩
        have hev_le' : ev.endSlot ≤ t := decide_eq_true_eq.mp hev_le
        cases ev with
        | exec rk tid s d =>
          unfold eventProducesChunk at hev_prod
          dsimp only at hev_prod
          split at hev_prod
          · contradiction
          · rename_i hrk_not_ne
            have hrk_eq : rk = r := by
              cases h : (rk == r)
              · exfalso; apply hrk_not_ne; simp [bne, h]
              · exact eq_of_beq h
            subst hrk_eq
            cases hl_e : lookupTask spec tid with
            | none => simp [hl_e] at hev_prod
            | some tk =>
              simp only [hl_e, Bool.and_eq_true] at hev_prod
              have hm_tk : tk ∈ spec.tasks := lookupTask_mem spec tid tk hl_e
              have htid_id : tk.id = prevTid := huniq_out tk hm_tk hev_prod.2
              obtain ⟨_, tk', hl_e', htk_id, htk_rk, htk_dur, _, _⟩ :=
                validExec_unpack spec events rk tid s d (hevs _ hev_mem)
              rw [hl_e] at hl_e'
              injection hl_e' with htk_eq
              subst htk_eq
              have htid_eq : tid = prevTid := htk_id.symm.trans htid_id
              subst htid_eq
              rw [hl_prev] at hl_e
              injection hl_e with hp_eq
              subst hp_eq
              subst htk_rk
              dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hev_le'
              exact ⟨0, hdist0, s, d, hev_mem, htk_dur, by omega⟩
        | send src dst c s d =>
          simp only [eventProducesChunk, Bool.and_eq_true] at hev_prod
          have hdst_eq : dst = r := eq_of_beq hev_prod.1
          have hc_eq : c = ch := eq_of_beq hev_prod.2
          subst hdst_eq; subst hc_eq
          have hve := hevs (.send src dst c s d) hev_mem
          unfold validEvent at hve
          dsimp only at hve
          rcases (Bool.and_eq_true _ _).mp hve with ⟨h1, hrest⟩
          rcases (Bool.and_eq_true _ _).mp h1 with ⟨_, hd1_dec⟩
          have hd1 : 1 ≤ d := decide_eq_true_eq.mp hd1_dec
          cases hedge : lookupEdge spec.edges src dst with
          | none => simp [hedge] at hrest
          | some e =>
            simp only [hedge, Bool.and_eq_true, decide_eq_true_eq] at hrest
            obtain ⟨he_mem, he_src, he_dst⟩ := lookupEdge_props spec.edges src dst e hedge
            dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hev_le'
            have hs_le_M : s ≤ M := by omega
            obtain ⟨ds, hds_eq, sp, dp, hp_mem, hp_dur, hp_le⟩ :=
              ih s hs_le_M src hrest.2
            have he_pot := hedge_ok e he_mem
            rw [he_src, hds_eq] at he_pot
            rw [he_dst] at he_pot
            cases hdd : dist[dst]? with
            | none => simp [hdd] at he_pot
            | some od =>
              cases od with
              | none => simp [hdd] at he_pot
              | some dd =>
                simp only [hdd, decide_eq_true_eq] at he_pot
                refine ⟨dd, rfl, sp, dp, hp_mem, hp_dur, ?_⟩
                omega
  intro t r hav
  exact hstrong t t (Nat.le_refl t) r hav

/-- Soundness of a single verified `CausalStep`: if `nextTid` executes at `[s, s + d)`,
    then `prevTid` must execute with `s_p + d_p + linkDelay ≤ s`. -/
private theorem checkCausalStep_sound
    (spec : CommCompSpec) (events : List CCEvent)
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    (nextTid prevTid linkDelay r s d : Nat) (step : CausalStep)
    (hstep : checkCausalStep spec nextTid step = some (prevTid, linkDelay))
    (hmem : CCEvent.exec r nextTid s d ∈ events) :
    ∃ prevTask, lookupTask spec prevTid = some prevTask ∧
      ∃ sp dp, CCEvent.exec prevTask.rank prevTid sp dp ∈ events ∧
        prevTask.minDur ≤ dp ∧ sp + dp + linkDelay ≤ s := by
  obtain ⟨_, nextTask, hl_next, _, hnext_rk, _, hdepsC, hdepsT⟩ :=
    validExec_unpack spec events r nextTid s d (hevs _ hmem)
  unfold checkCausalStep at hstep
  rw [hl_next] at hstep
  cases step with
  | taskDep pt =>
    dsimp only at hstep
    split at hstep
    · rename_i hcont
      cases hl_p : lookupTask spec pt with
      | none => simp [hl_p] at hstep
      | some prevTask =>
        simp only [hl_p, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hpt_mem : pt ∈ nextTask.depsTasks := (contains_eq_true_iff_nat _ _).mp hcont
        have hav := hdepsT pt hpt_mem
        unfold taskAvailableAt at hav
        rw [List.any_eq_true] at hav
        obtain ⟨evP, hevP_mem, hevP_ok⟩ := hav
        rcases (Bool.and_eq_true _ _).mp hevP_ok with ⟨hevP_comp, hevP_le⟩
        cases evP with
        | send _ _ _ _ _ => simp [eventCompletesTask] at hevP_comp
        | exec rp tidp sp dp =>
          have htid_eq : tidp = pt := eq_of_beq hevP_comp
          subst htid_eq
          obtain ⟨_, pt', hl_p', _, hrp_eq, hdp_dur, _, _⟩ :=
            validExec_unpack spec events rp tidp sp dp (hevs _ hevP_mem)
          rw [hl_p] at hl_p'
          injection hl_p' with hp_eq
          subst hp_eq
          subst hrp_eq
          have hle := decide_eq_true_eq.mp hevP_le
          dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hle
          exact ⟨prevTask, hl_p, sp, dp, hevP_mem, hdp_dur, by omega⟩
    · cases hstep
  | chunkDep pt ch dist =>
    dsimp only at hstep
    cases hl_p : lookupTask spec pt with
    | none => simp [hl_p] at hstep
    | some prevTask =>
      simp only [hl_p] at hstep
      split at hstep
      · rename_i hconds
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hconds
        obtain ⟨⟨⟨hdepC_b, hnoInit_b⟩, huniq_b⟩, hpot⟩ := hconds
        cases hdist_r : dist[nextTask.rank]? with
        | none => simp [hdist_r] at hstep
        | some od =>
          cases od with
          | none => simp [hdist_r] at hstep
          | some dd =>
            simp only [hdist_r, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hch_dep : ch ∈ nextTask.depsChunks := (contains_eq_true_iff_nat _ _).mp hdepC_b
            have hav : chunkAvailableAt spec events nextTask.rank ch s = true := by
              rw [hnext_rk]; exact hdepsC ch hch_dep
            have hno_init : ∀ rc ∈ spec.initChunks, rc.2 ≠ ch := by
              intro rc hrc heq
              have hne := hnoInit_b rc hrc
              rw [heq] at hne
              simp [bne] at hne
            have huniq_out : ∀ tk ∈ spec.tasks, tk.outChunks.contains ch = true → tk.id = pt := by
              intro tk htk hout
              rcases huniq_b tk htk with hf | heq
              · rw [hout] at hf; cases hf
              · exact eq_of_beq heq
            obtain ⟨dd', hdd'_eq, sp, dp, hp_mem, hp_dur, hp_le⟩ :=
              chunkAvailable_unique_producer_delay spec events pt ch prevTask dist
                hevs hl_p hno_init huniq_out hpot s nextTask.rank hav
            rw [hdist_r] at hdd'_eq
            injection hdd'_eq with h1
            injection h1 with h2
            subst h2
            exact ⟨prevTask, hl_p, sp, dp, hp_mem, hp_dur, hp_le⟩
      · cases hstep

/-- Soundness of `evalUpstreamDelay`: if `curTid` executes at `[s, s + d)`, then
    `rel ≤ s`. -/
private theorem evalUpstreamDelay_sound
    (spec : CommCompSpec) (events : List CCEvent)
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    (chain : List CausalStep) :
    ∀ curTid rel r s d,
      evalUpstreamDelay spec curTid chain = some rel →
      CCEvent.exec r curTid s d ∈ events →
      rel ≤ s := by
  induction chain with
  | nil =>
    intro curTid rel r s d hev _
    simp only [evalUpstreamDelay, Option.some.injEq] at hev
    subst hev; exact Nat.zero_le _
  | cons step rest ih =>
    intro curTid rel r s d hev hmem
    unfold evalUpstreamDelay at hev
    cases hst : checkCausalStep spec curTid step with
    | none => simp [hst] at hev
    | some pair =>
      rcases pair with ⟨prevTid, linkDelay⟩
      simp only [hst] at hev
      cases hlp : lookupTask spec prevTid with
      | none => simp [hlp] at hev
      | some prevTask =>
        cases hrest : evalUpstreamDelay spec prevTid rest with
        | none => simp [hlp, hrest] at hev
        | some restDelay =>
          simp only [hlp, hrest, Option.some.injEq] at hev
          subst hev
          obtain ⟨pt', hlp', sp, dp, hp_mem, hp_dur, hp_le⟩ :=
            checkCausalStep_sound spec events hevs curTid prevTid linkDelay r s d step hst hmem
          rw [hlp] at hlp'
          injection hlp' with hpt_eq
          subst hpt_eq
          have hsp := ih prevTid restDelay prevTask.rank sp dp hrest hp_mem
          omega

/-- Soundness of `evalDownstreamTail`: if `curTid` completes by `T`, then `goalTid`
    must execute and complete with `s_g + d_g + tail ≤ T`. -/
private theorem evalDownstreamTail_sound
    (spec : CommCompSpec) (events : List CCEvent)
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    (chain : List CausalStep) :
    ∀ curTid goalTid tail T,
      evalDownstreamTail spec curTid goalTid chain = some tail →
      taskAvailableAt events curTid T = true →
      ∃ goalTask, lookupTask spec goalTid = some goalTask ∧
        ∃ sg dg, CCEvent.exec goalTask.rank goalTid sg dg ∈ events ∧
          goalTask.minDur ≤ dg ∧ sg + dg + tail ≤ T := by
  induction chain with
  | nil =>
    intro curTid goalTid tail T hev hav
    unfold evalDownstreamTail at hev
    split at hev
    · rename_i heq_b
      injection hev with ht0
      subst ht0
      have heq : curTid = goalTid := eq_of_beq heq_b
      subst heq
      unfold taskAvailableAt at hav
      rw [List.any_eq_true] at hav
      obtain ⟨ev, hev_mem, hev_ok⟩ := hav
      rcases (Bool.and_eq_true _ _).mp hev_ok with ⟨hcomp, hle⟩
      cases ev with
      | send _ _ _ _ _ => simp [eventCompletesTask] at hcomp
      | exec rk tid s d =>
        have htid : tid = curTid := eq_of_beq hcomp
        subst htid
        obtain ⟨_, tk, hlk, _, hrk, hdur, _, _⟩ := validExec_unpack spec events rk tid s d (hevs _ hev_mem)
        subst hrk
        have hle' := decide_eq_true_eq.mp hle
        dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hle'
        exact ⟨tk, hlk, s, d, hev_mem, hdur, by omega⟩
    · cases hev
  | cons step rest ih =>
    intro curTid goalTid tail T hev hav
    unfold evalDownstreamTail at hev
    cases hlc : lookupTask spec curTid with
    | none => simp [hlc] at hev
    | some curTask =>
      cases hst : checkCausalStep spec curTid step with
      | none => simp [hlc, hst] at hev
      | some pair =>
        rcases pair with ⟨prevTid, linkDelay⟩
        simp only [hlc, hst] at hev
        cases hrest : evalDownstreamTail spec prevTid goalTid rest with
        | none => simp [hrest] at hev
        | some restTail =>
          simp only [hrest, Option.some.injEq] at hev
          subst hev
          unfold taskAvailableAt at hav
          rw [List.any_eq_true] at hav
          obtain ⟨ev, hev_mem, hev_ok⟩ := hav
          rcases (Bool.and_eq_true _ _).mp hev_ok with ⟨hcomp, hle⟩
          cases ev with
          | send _ _ _ _ _ => simp [eventCompletesTask] at hcomp
          | exec rk tid s d =>
            have htid : tid = curTid := eq_of_beq hcomp
            subst htid
            obtain ⟨_, tk', hlk', _, _, hdur, _, _⟩ := validExec_unpack spec events rk tid s d (hevs _ hev_mem)
            rw [hlc] at hlk'
            injection hlk' with htk_eq
            subst htk_eq
            have hle' := decide_eq_true_eq.mp hle
            dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hle'
            obtain ⟨prevTask, hlp, sp, dp, hp_mem, _, hp_le⟩ :=
              checkCausalStep_sound spec events hevs tid prevTid linkDelay rk s d step hst hev_mem
            have hp_av : taskAvailableAt events prevTid (sp + dp) = true := by
              unfold taskAvailableAt
              rw [List.any_eq_true]
              refine ⟨.exec prevTask.rank prevTid sp dp, hp_mem, ?_⟩
              simp [eventCompletesTask, CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur]
            obtain ⟨goalTask, hlg, sg, dg, hg_mem, hg_dur, hg_le⟩ :=
              ih prevTid goalTid restTail (sp + dp) hrest hp_av
            exact ⟨goalTask, hlg, sg, dg, hg_mem, hg_dur, by omega⟩

-- ============================================================================
-- Single-Slot Pairwise Disjointness & Master Soundness Theorem
-- ============================================================================

private theorem exec_events_pairwise_slot_disjoint
    (spec : CommCompSpec) (events : List CCEvent) (rank t : Nat)
    (hspec : validCommCompSpec spec = true)
    (hcap1 : computeSlotsUsed spec events rank t ≤ 1)
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    {t1 t2 s1 d1 s2 d2 : Nat}
    (hne : t1 ≠ t2)
    (hm1 : CCEvent.exec rank t1 s1 d1 ∈ events)
    (hm2 : CCEvent.exec rank t2 s2 d2 ∈ events)
    (h1 : s1 ≤ t ∧ t < s1 + d1)
    (h2 : s2 ≤ t ∧ t < s2 + d2) :
    False := by
  obtain ⟨ht1, task1, hl1, _, _, _, _, _⟩ := validExec_unpack spec events rank t1 s1 d1 (hevs _ hm1)
  obtain ⟨ht2, task2, hl2, _, _, _, _, _⟩ := validExec_unpack spec events rank t2 s2 d2 (hevs _ hm2)
  have hs1 := spec_task_slots_ge1 spec t1 task1 hspec ht1 hl1
  have hs2 := spec_task_slots_ge1 spec t2 task2 hspec ht2 hl2
  let f : CCEvent → Nat := fun ev =>
    match ev with
    | .send _ _ _ _ _ => 0
    | .exec r tid _ _ =>
      if (r == rank) && activeAt ev t then
        match lookupTask spec tid with
        | some task => task.computeSlots
        | none => 0
      else 0
  have hfold_eq : ∀ (xs : List CCEvent) (acc : Nat),
      xs.foldl (fun a ev =>
        match ev with
        | .send _ _ _ _ _ => a
        | .exec r tid _ _ =>
          if (r == rank) && activeAt ev t then
            match lookupTask spec tid with
            | some task => a + task.computeSlots
            | none => a
          else a) acc = xs.foldl (fun a ev => a + f ev) acc := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons ev rest ih =>
      intro acc
      simp only [List.foldl_cons]
      cases ev with
      | send _ _ _ _ _ => simp only [f, Nat.add_zero]; exact ih acc
      | exec r tid s d =>
        change rest.foldl _ (if (r == rank) && activeAt (.exec r tid s d) t then
            match lookupTask spec tid with | some task => acc + task.computeSlots | none => acc
          else acc) = rest.foldl _ (acc + f (.exec r tid s d))
        dsimp only [f]
        cases hc : ((r == rank) && activeAt (.exec r tid s d) t)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih acc
        · cases hl : lookupTask spec tid with
          | none => simp only [↓reduceIte, Nat.add_zero]; exact ih acc
          | some task => simp only [↓reduceIte]; exact ih (acc + task.computeSlots)
  have hsum_add : ∀ (xs : List CCEvent) (acc : Nat),
      xs.foldl (fun a ev => a + f ev) acc = acc + xs.foldl (fun a ev => a + f ev) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons ev rest ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + f ev), ih (f ev)]; omega
  have hge_one : ∀ (ys : List CCEvent) (e : CCEvent), e ∈ ys → f e ≤ ys.foldl (fun a ev => a + f ev) 0 := by
    intro ys e he
    induction ys with
    | nil => contradiction
    | cons y ys ihy =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hsum_add ys (f y)]
      cases he with
      | head => exact Nat.le_add_right _ _
      | tail _ ht => exact Nat.le_trans (ihy ht) (Nat.le_add_left _ _)
  have hge_pair : ∀ (xs : List CCEvent) (e1 e2 : CCEvent),
      e1 ≠ e2 → e1 ∈ xs → e2 ∈ xs →
      f e1 + f e2 ≤ xs.foldl (fun a ev => a + f ev) 0 := by
    intro xs e1 e2 he_ne hm1' hm2'
    induction xs with
    | nil => contradiction
    | cons x xs ihx =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hsum_add xs (f x)]
      cases hm1' with
      | head =>
        cases hm2' with
        | head => exact absurd rfl he_ne
        | tail _ h2t => exact Nat.add_le_add_left (hge_one xs e2 h2t) (f e1)
      | tail _ h1t =>
        cases hm2' with
        | head => rw [Nat.add_comm (f e1) (f e2)]; exact Nat.add_le_add_left (hge_one xs e1 h1t) (f e2)
        | tail _ h2t => exact Nat.le_trans (ihx h1t h2t) (Nat.le_add_left _ _)
  have hpair_ne : CCEvent.exec rank t1 s1 d1 ≠ CCEvent.exec rank t2 s2 d2 := by
    intro heq; injection heq; contradiction
  have hf1 : f (.exec rank t1 s1 d1) = task1.computeSlots := by
    simp [f, activeAt, CCEvent.startSlot, CCEvent.endSlot, CCEvent.dur, hl1, h1.1, h1.2]
  have hf2 : f (.exec rank t2 s2 d2) = task2.computeSlots := by
    simp [f, activeAt, CCEvent.startSlot, CCEvent.endSlot, CCEvent.dur, hl2, h2.1, h2.2]
  have htot := hge_pair events (.exec rank t1 s1 d1) (.exec rank t2 s2 d2) hpair_ne hm1 hm2
  unfold computeSlotsUsed at hcap1
  have hcap_f : events.foldl (fun a ev => a + f ev) 0 ≤ 1 := by
    rw [← hfold_eq events 0]
    exact hcap1
  omega

/-- **Universal Pipeline Release + Rank-Capacity + Downstream-Tail Lower Bound Theorem
    (`checkPipelineReleaseTailLB_sound`)**:
    If `checkPipelineReleaseTailLB spec cert lb = true`, then EVERY valid schedule
    accepted by `checkCommCompSchedule spec events ms = true` satisfies `lb ≤ ms`. -/
theorem checkPipelineReleaseTailLB_sound
    (spec : CommCompSpec)
    (cert : PipelineReleaseTailCert)
    (lb : Nat)
    (hlb : checkPipelineReleaseTailLB spec cert lb = true)
    (events : List CCEvent)
    (ms : Nat)
    (hacc : checkCommCompSchedule spec events ms = true) :
    lb ≤ ms := by
  have ⟨hvspec, _, _, _, _, hevs, hcaps, _, htgT⟩ :=
    checkCommCompSchedule_sound spec events ms hacc
  unfold checkPipelineReleaseTailLB at hlb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlb
  obtain ⟨⟨⟨⟨⟨⟨_, hslots_eq⟩, hrank_lt⟩, hlen_pos⟩, hdist⟩, htasks_ok⟩, hlb_le⟩ := hlb
  have hslots1 : spec.computeSlots = 1 := eq_of_beq hslots_eq
  have hnodup : (cert.tasks.map (·.taskId)).Nodup := allDistinct_nodup_pl _ hdist
  have build_tagged : ∀ (cs : List BottleneckTaskCert),
      (cs.map (·.taskId)).Nodup →
      (∀ tc ∈ cs,
        match lookupTask spec tc.taskId with
        | none => False
        | some task =>
          task.rank = cert.bottleneckRank ∧
          tc.targetTask ∈ spec.targetTasks ∧
          (∃ rel, evalUpstreamDelay spec tc.taskId tc.upstreamChain = some rel ∧ cert.release ≤ rel) ∧
          (∃ tl, evalDownstreamTail spec tc.targetTask tc.taskId tc.downstreamChain = some tl ∧ cert.tail ≤ tl)) →
      ∃ tagged : List (Nat × Nat × Nat),
        tagged.map Prod.fst = cs.map (·.taskId) ∧
        (∀ tr ∈ tagged,
          CCEvent.exec cert.bottleneckRank tr.1 tr.2.1 tr.2.2 ∈ events ∧
          cert.release ≤ tr.2.1 ∧
          tr.2.1 + tr.2.2 + cert.tail ≤ ms) ∧
        sumCertMinDur spec cs ≤ sumDurs (tagged.map Prod.snd) := by
    intro cs
    induction cs with
    | nil =>
      intro _ _
      exact ⟨[], rfl, by simp, Nat.le_refl 0⟩
    | cons tc rest ih =>
      intro hnd hok
      rw [List.map_cons, List.nodup_cons] at hnd
      have hrest_nd := hnd.2
      have htc := hok tc (List.Mem.head _)
      cases hl : lookupTask spec tc.taskId with
      | none => simp [hl] at htc
      | some task =>
        simp only [hl] at htc
        obtain ⟨hrk, htg_mem, ⟨rel, hrel_ev, hrel_le⟩, ⟨tl, htl_ev, htl_le⟩⟩ := htc
        have hav_tg : taskAvailableAt events tc.targetTask ms = true := htgT tc.targetTask htg_mem
        obtain ⟨goalTask, hl_g, sg, dg, hg_mem, hg_dur, hg_tail⟩ :=
          evalDownstreamTail_sound spec events hevs tc.downstreamChain tc.targetTask tc.taskId tl ms htl_ev hav_tg
        rw [hl] at hl_g
        injection hl_g with hgt_eq
        subst hgt_eq
        rw [hrk] at hg_mem
        have hrel_s : rel ≤ sg :=
          evalUpstreamDelay_sound spec events hevs tc.upstreamChain tc.taskId rel cert.bottleneckRank sg dg hrel_ev hg_mem
        obtain ⟨tail, htmap, htev, htdur⟩ := ih hrest_nd (fun y hy => hok y (List.Mem.tail _ hy))
        refine ⟨(tc.taskId, sg, dg) :: tail, by simp [htmap], ?_, ?_⟩
        · intro tr htr
          cases htr with
          | head => exact ⟨hg_mem, Nat.le_trans hrel_le hrel_s, by dsimp only; omega⟩
          | tail _ hm => exact htev tr hm
        · simp only [sumCertMinDur, hl, List.map_cons, sumDurs]
          exact Nat.add_le_add hg_dur htdur
  have htasks_parsed : ∀ tc ∈ cert.tasks,
      match lookupTask spec tc.taskId with
      | none => False
      | some task =>
        task.rank = cert.bottleneckRank ∧
        tc.targetTask ∈ spec.targetTasks ∧
        (∃ rel, evalUpstreamDelay spec tc.taskId tc.upstreamChain = some rel ∧ cert.release ≤ rel) ∧
        (∃ tl, evalDownstreamTail spec tc.targetTask tc.taskId tc.downstreamChain = some tl ∧ cert.tail ≤ tl) := by
    intro tc htc
    have h := htasks_ok tc htc
    cases hl : lookupTask spec tc.taskId with
    | none => simp [hl] at h
    | some task =>
      simp only [hl, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hrk_b, htg_b⟩, hup⟩, hdn⟩ := h
      refine ⟨eq_of_beq hrk_b, (contains_eq_true_iff_nat _ _).mp htg_b, ?_, ?_⟩
      · cases hu : evalUpstreamDelay spec tc.taskId tc.upstreamChain with
        | none => simp [hu] at hup
        | some rel =>
          simp only [hu, decide_eq_true_eq] at hup
          exact ⟨rel, rfl, hup⟩
      · cases hd : evalDownstreamTail spec tc.targetTask tc.taskId tc.downstreamChain with
        | none => simp [hd] at hdn
        | some tl =>
          simp only [hd, decide_eq_true_eq] at hdn
          exact ⟨tl, rfl, hdn⟩
  obtain ⟨tagged, hmap, htev, hsum_le⟩ := build_tagged cert.tasks hnodup htasks_parsed
  let ivs := tagged.map Prod.snd
  have hne_ivs : ivs ≠ [] := by
    intro hempty
    have h1 : (tagged.map Prod.fst).length = 0 := by
      have : tagged = [] := List.map_eq_nil_iff.mp hempty
      simp [this]
    rw [hmap, List.length_map] at h1
    omega
  have hrel_ivs : ∀ p ∈ ivs, cert.release ≤ p.1 := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨tr, htr, rfl⟩ := hp
    exact (htev tr htr).2.1
  have hcap_iv : ∀ t, t < maxEndOf ivs → sumIntervalsAt ivs t ≤ 1 := by
    intro t _
    have hcap1 : computeSlotsUsed spec events cert.bottleneckRank t ≤ 1 := by
      rw [← hslots1]; exact (hcaps cert.bottleneckRank hrank_lt t).2.2
    have hzero_of_all_out : ∀ (ts : List (Nat × Nat × Nat)),
        (∀ tr ∈ ts, CCEvent.exec cert.bottleneckRank tr.1 tr.2.1 tr.2.2 ∈ events ∧
          ¬(tr.2.1 ≤ t ∧ t < tr.2.1 + tr.2.2)) →
        sumIntervalsAt (ts.map Prod.snd) t = 0 := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons tr r2 ihr =>
        intro hall
        simp only [List.map_cons, sumIntervalsAt]
        have hz : inRange tr.2.1 tr.2.2 t = 0 := by simp [inRange, (hall tr (List.Mem.head _)).2]
        rw [hz, Nat.zero_add]
        exact ihr (fun x hx => hall x (List.Mem.tail _ hx))
    have hdisj : ∀ (ts : List (Nat × Nat × Nat)),
        (ts.map Prod.fst).Nodup →
        (∀ tr ∈ ts, CCEvent.exec cert.bottleneckRank tr.1 tr.2.1 tr.2.2 ∈ events) →
        sumIntervalsAt (ts.map Prod.snd) t ≤ 1 := by
      intro ts
      induction ts with
      | nil => intro _ _; simp [sumIntervalsAt]
      | cons tr1 rest ih =>
        intro hnd1 hev1
        have ⟨hnotin1, hrest_nd1⟩ := List.nodup_cons.mp hnd1
        simp only [List.map_cons, sumIntervalsAt]
        by_cases hin1 : tr1.2.1 ≤ t ∧ t < tr1.2.1 + tr1.2.2
        · have hrest_zero : sumIntervalsAt (rest.map Prod.snd) t = 0 :=
            hzero_of_all_out rest (fun tr2 htr2 =>
              ⟨hev1 tr2 (List.Mem.tail _ htr2), fun hin2 =>
                have hne : tr1.1 ≠ tr2.1 := fun heq => hnotin1 (heq ▸ List.mem_map_of_mem Prod.fst htr2)
                exec_events_pairwise_slot_disjoint spec events cert.bottleneckRank t hvspec hcap1 hevs hne
                  (hev1 tr1 (List.Mem.head _)) (hev1 tr2 (List.Mem.tail _ htr2)) hin1 hin2⟩)
          have h1 : inRange tr1.2.1 tr1.2.2 t = 1 := by simp [inRange, hin1]
          rw [h1, hrest_zero]
          exact Nat.le_refl 1
        · have h0 : inRange tr1.2.1 tr1.2.2 t = 0 := by simp [inRange, hin1]
          rw [h0, Nat.zero_add]
          exact ih hrest_nd1 (fun tr htr => hev1 tr (List.Mem.tail _ htr))
    exact hdisj tagged (by rw [hmap]; exact hnodup) (fun tr htr => (htev tr htr).1)
  have hrel_sum := release_add_sumDurs_le_maxEnd ivs cert.release hne_ivs hrel_ivs hcap_iv
  obtain ⟨pmax, hpmax_mem, hpmax_eq⟩ := maxEndOf_attained ivs hne_ivs
  rw [List.mem_map] at hpmax_mem
  obtain ⟨trmax, htrmax_mem, htrmax_eq⟩ := hpmax_mem
  have hmax_tail : maxEndOf ivs + cert.tail ≤ ms := by
    have ht := (htev trmax htrmax_mem).2.2
    rw [← hpmax_eq, ← htrmax_eq]
    exact ht
  have hsum_ivs : sumCertMinDur spec cert.tasks ≤ sumDurs ivs := hsum_le
  omega

-- ============================================================================
-- Concrete Certified Lower Bounds: ML098-1, ML098-2, ML098-3
-- ============================================================================

def spec_ml098_1 : CommCompSpec :=
  { numRanks := 3, numChunks := 8, numTasks := 6, portLimit := 1, computeSlots := 1,
    maxEvents := 80, maxMakespan := 240,
    chunkSizes := [1, 1, 1, 1, 1, 1, 1, 1],
    edges := [{ src := 0, dst := 1, latency := 1, bwSlots := 1 },
              { src := 1, dst := 2, latency := 1, bwSlots := 1 }],
    tasks := [{ id := 0, rank := 0, depsChunks := [0], depsTasks := [], minDur := 3, outChunks := [2], computeSlots := 1 },
              { id := 1, rank := 1, depsChunks := [2], depsTasks := [], minDur := 4, outChunks := [3], computeSlots := 1 },
              { id := 2, rank := 2, depsChunks := [3], depsTasks := [], minDur := 3, outChunks := [], computeSlots := 1 },
              { id := 3, rank := 0, depsChunks := [1], depsTasks := [], minDur := 3, outChunks := [5], computeSlots := 1 },
              { id := 4, rank := 1, depsChunks := [5], depsTasks := [], minDur := 4, outChunks := [6], computeSlots := 1 },
              { id := 5, rank := 2, depsChunks := [6], depsTasks := [], minDur := 3, outChunks := [], computeSlots := 1 }],
    initChunks := [(0, 0), (0, 1)], targetChunks := [], targetTasks := [2, 5] }

def cert_ml098_1 : PipelineReleaseTailCert :=
  { bottleneckRank := 1, release := 5, tail := 5,
    tasks := [
      { taskId := 1,
        upstreamChain := [.chunkDep 0 2 [some 0, some 2, some 4]],
        targetTask := 2,
        downstreamChain := [.chunkDep 1 3 [none, some 0, some 2]] },
      { taskId := 4,
        upstreamChain := [.chunkDep 3 5 [some 0, some 2, some 4]],
        targetTask := 5,
        downstreamChain := [.chunkDep 4 6 [none, some 0, some 2]] }
    ] }

theorem lb_ml098_1_ok : checkPipelineReleaseTailLB spec_ml098_1 cert_ml098_1 18 = true := rfl

theorem opt_ml098_1 (events : List CCEvent) (ms : Nat)
    (h : checkCommCompSchedule spec_ml098_1 events ms = true) : 18 ≤ ms :=
  checkPipelineReleaseTailLB_sound spec_ml098_1 cert_ml098_1 18 lb_ml098_1_ok events ms h

def spec_ml098_2 : CommCompSpec :=
  { numRanks := 3, numChunks := 12, numTasks := 9, portLimit := 1, computeSlots := 1,
    maxEvents := 80, maxMakespan := 240,
    chunkSizes := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    edges := [{ src := 0, dst := 1, latency := 1, bwSlots := 1 },
              { src := 1, dst := 2, latency := 1, bwSlots := 1 }],
    tasks := [{ id := 0, rank := 0, depsChunks := [0], depsTasks := [], minDur := 4, outChunks := [3], computeSlots := 1 },
              { id := 1, rank := 1, depsChunks := [3], depsTasks := [], minDur := 5, outChunks := [4], computeSlots := 1 },
              { id := 2, rank := 2, depsChunks := [4], depsTasks := [], minDur := 4, outChunks := [], computeSlots := 1 },
              { id := 3, rank := 0, depsChunks := [1], depsTasks := [], minDur := 4, outChunks := [6], computeSlots := 1 },
              { id := 4, rank := 1, depsChunks := [6], depsTasks := [], minDur := 5, outChunks := [7], computeSlots := 1 },
              { id := 5, rank := 2, depsChunks := [7], depsTasks := [], minDur := 4, outChunks := [], computeSlots := 1 },
              { id := 6, rank := 0, depsChunks := [2], depsTasks := [], minDur := 4, outChunks := [9], computeSlots := 1 },
              { id := 7, rank := 1, depsChunks := [9], depsTasks := [], minDur := 5, outChunks := [10], computeSlots := 1 },
              { id := 8, rank := 2, depsChunks := [10], depsTasks := [], minDur := 4, outChunks := [], computeSlots := 1 }],
    initChunks := [(0, 0), (0, 1), (0, 2)], targetChunks := [], targetTasks := [2, 5, 8] }

def cert_ml098_2 : PipelineReleaseTailCert :=
  { bottleneckRank := 1, release := 6, tail := 6,
    tasks := [
      { taskId := 1,
        upstreamChain := [.chunkDep 0 3 [some 0, some 2, some 4]],
        targetTask := 2,
        downstreamChain := [.chunkDep 1 4 [none, some 0, some 2]] },
      { taskId := 4,
        upstreamChain := [.chunkDep 3 6 [some 0, some 2, some 4]],
        targetTask := 5,
        downstreamChain := [.chunkDep 4 7 [none, some 0, some 2]] },
      { taskId := 7,
        upstreamChain := [.chunkDep 6 9 [some 0, some 2, some 4]],
        targetTask := 8,
        downstreamChain := [.chunkDep 7 10 [none, some 0, some 2]] }
    ] }

theorem lb_ml098_2_ok : checkPipelineReleaseTailLB spec_ml098_2 cert_ml098_2 27 = true := rfl

theorem opt_ml098_2 (events : List CCEvent) (ms : Nat)
    (h : checkCommCompSchedule spec_ml098_2 events ms = true) : 27 ≤ ms :=
  checkPipelineReleaseTailLB_sound spec_ml098_2 cert_ml098_2 27 lb_ml098_2_ok events ms h

def spec_ml098_3 : CommCompSpec :=
  { numRanks := 4, numChunks := 15, numTasks := 12, portLimit := 1, computeSlots := 1,
    maxEvents := 80, maxMakespan := 240,
    chunkSizes := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    edges := [{ src := 0, dst := 1, latency := 1, bwSlots := 1 },
              { src := 1, dst := 2, latency := 1, bwSlots := 1 },
              { src := 2, dst := 3, latency := 1, bwSlots := 1 }],
    tasks := [{ id := 0, rank := 0, depsChunks := [0], depsTasks := [], minDur := 4, outChunks := [3], computeSlots := 1 },
              { id := 1, rank := 1, depsChunks := [3], depsTasks := [], minDur := 5, outChunks := [4], computeSlots := 1 },
              { id := 2, rank := 2, depsChunks := [4], depsTasks := [], minDur := 4, outChunks := [5], computeSlots := 1 },
              { id := 3, rank := 3, depsChunks := [5], depsTasks := [], minDur := 5, outChunks := [], computeSlots := 1 },
              { id := 4, rank := 0, depsChunks := [1], depsTasks := [], minDur := 4, outChunks := [7], computeSlots := 1 },
              { id := 5, rank := 1, depsChunks := [7], depsTasks := [], minDur := 5, outChunks := [8], computeSlots := 1 },
              { id := 6, rank := 2, depsChunks := [8], depsTasks := [], minDur := 4, outChunks := [9], computeSlots := 1 },
              { id := 7, rank := 3, depsChunks := [9], depsTasks := [], minDur := 5, outChunks := [], computeSlots := 1 },
              { id := 8, rank := 0, depsChunks := [2], depsTasks := [], minDur := 4, outChunks := [11], computeSlots := 1 },
              { id := 9, rank := 1, depsChunks := [11], depsTasks := [], minDur := 5, outChunks := [12], computeSlots := 1 },
              { id := 10, rank := 2, depsChunks := [12], depsTasks := [], minDur := 4, outChunks := [13], computeSlots := 1 },
              { id := 11, rank := 3, depsChunks := [13], depsTasks := [], minDur := 5, outChunks := [], computeSlots := 1 }],
    initChunks := [(0, 0), (0, 1), (0, 2)], targetChunks := [], targetTasks := [3, 7, 11] }

def cert_ml098_3 : PipelineReleaseTailCert :=
  { bottleneckRank := 1, release := 6, tail := 13,
    tasks := [
      { taskId := 1,
        upstreamChain := [.chunkDep 0 3 [some 0, some 2, some 4, some 6]],
        targetTask := 3,
        downstreamChain := [.chunkDep 2 5 [none, none, some 0, some 2],
                            .chunkDep 1 4 [none, some 0, some 2, some 4]] },
      { taskId := 5,
        upstreamChain := [.chunkDep 4 7 [some 0, some 2, some 4, some 6]],
        targetTask := 7,
        downstreamChain := [.chunkDep 6 9 [none, none, some 0, some 2],
                            .chunkDep 5 8 [none, some 0, some 2, some 4]] },
      { taskId := 9,
        upstreamChain := [.chunkDep 8 11 [some 0, some 2, some 4, some 6]],
        targetTask := 11,
        downstreamChain := [.chunkDep 10 13 [none, none, some 0, some 2],
                            .chunkDep 9 12 [none, some 0, some 2, some 4]] }
    ] }

theorem lb_ml098_3_ok : checkPipelineReleaseTailLB spec_ml098_3 cert_ml098_3 34 = true := rfl

theorem opt_ml098_3 (events : List CCEvent) (ms : Nat)
    (h : checkCommCompSchedule spec_ml098_3 events ms = true) : 34 ≤ ms :=
  checkPipelineReleaseTailLB_sound spec_ml098_3 cert_ml098_3 34 lb_ml098_3_ok events ms h

end RaceToZero.Families.JointCommPipelineLowerBound
