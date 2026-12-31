-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.JointCommComputeSchedule

/-!
# Universal Lower-Bound Certificate for `JointCommComputeSchedule`

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`;
standard axioms `{propext, Classical.choice, Quot.sound}` only).

**Theorem (`checkRankComputeLB_sound`):**
For any `spec` with `spec.computeSlots = 1`, any `rank < spec.numRanks`, and any
distinct `reqTasks : List Nat` whose tasks execute on `rank` and are transitively
required by `spec.targetTasks`, EVERY valid schedule accepted by
`checkCommCompSchedule spec events ms = true` satisfies `sumMinDur spec reqTasks ≤ ms`.
-/

namespace RaceToZero.Families.JointCommComputeLowerBound

open RaceToZero.Families.JointCommComputeSchedule

/-- Whether `tid` is transitively required by `seeds` within `fuel` dependency hops. -/
def reachableDep (spec : CommCompSpec) (fuel : Nat) (seeds : List Nat) (tid : Nat) : Bool :=
  if seeds.contains tid then true
  else
    match fuel with
    | 0 => false
    | f + 1 =>
      seeds.any (fun s =>
        match lookupTask spec s with
        | none => false
        | some task => reachableDep spec f task.depsTasks tid)

/-- Sum of `minDur` across a list of task IDs. -/
def sumMinDur (spec : CommCompSpec) : List Nat → Nat
  | [] => 0
  | tid :: rest =>
    (match lookupTask spec tid with
     | some task => task.minDur
     | none => 0) + sumMinDur spec rest

/-- Executable lower-bound certificate check for a single bottleneck rank (`computeSlots = 1`). -/
def checkRankComputeLB (spec : CommCompSpec) (rank : Nat) (reqTasks : List Nat) (lb : Nat) : Bool :=
  validCommCompSpec spec &&
  (spec.computeSlots == 1) &&
  decide (rank < spec.numRanks) &&
  allDistinct reqTasks &&
  reqTasks.all (fun tid =>
    match lookupTask spec tid with
    | none => false
    | some task =>
      (task.rank == rank) &&
      reachableDep spec spec.numTasks spec.targetTasks tid) &&
  (sumMinDur spec reqTasks == lb)

-- ----------------------------------------------------------------------------
-- Pure Nat interval pigeonhole
-- ----------------------------------------------------------------------------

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

private def sumIntervalsAt (ivs : List (Nat × Nat)) (t : Nat) : Nat :=
  match ivs with
  | [] => 0
  | (s, d) :: rest => inRange s d t + sumIntervalsAt rest t

private def sumDurs : List (Nat × Nat) → Nat
  | [] => 0
  | (_, d) :: rest => d + sumDurs rest

private theorem sumOverRange_sumIntervalsAt (ivs : List (Nat × Nat)) (n : Nat)
    (hbound : ∀ p ∈ ivs, p.1 + p.2 ≤ n) :
    sumOverRange (fun t => sumIntervalsAt ivs t) n = sumDurs ivs := by
  induction ivs with
  | nil =>
    simp only [sumIntervalsAt, sumDurs]
    have h := sumOverRange_const 0 n
    simpa using h
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    simp only [sumIntervalsAt, sumDurs]
    rw [sumOverRange_add, sumOverRange_inRange_eq s d n (hbound (s, d) (List.Mem.head _)),
        ih (fun q hq => hbound q (List.Mem.tail _ hq))]

private theorem sumDurs_le_of_disjoint (ivs : List (Nat × Nat)) (ms : Nat)
    (hbound : ∀ p ∈ ivs, p.1 + p.2 ≤ ms)
    (hcap : ∀ t, t < ms → sumIntervalsAt ivs t ≤ 1) :
    sumDurs ivs ≤ ms := by
  calc sumDurs ivs
      = sumOverRange (fun t => sumIntervalsAt ivs t) ms := (sumOverRange_sumIntervalsAt ivs ms hbound).symm
    _ ≤ sumOverRange (fun _ => 1) ms := sumOverRange_mono ms hcap
    _ = ms := by simpa using sumOverRange_const 1 ms

-- ----------------------------------------------------------------------------
-- Connecting `checkCommCompSchedule` to disjoint intervals
-- ----------------------------------------------------------------------------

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

private theorem allDistinct_nodup_lb : ∀ (xs : List Nat), allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold allDistinct at h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hnot, hrest⟩
    have hnotin : x ∉ xs := by
      intro hm
      have hc : xs.contains x = true := (contains_eq_true_iff_nat xs x).mpr hm
      rw [hc] at hnot
      contradiction
    exact List.nodup_cons.mpr ⟨hnotin, allDistinct_nodup_lb xs hrest⟩

private theorem reachable_task_executed
    (spec : CommCompSpec) (events : List CCEvent) (ms : Nat)
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    (fuel : Nat) (seeds : List Nat)
    (hseeds : ∀ s ∈ seeds, taskAvailableAt events s ms = true)
    (tid : Nat) (hreach : reachableDep spec fuel seeds tid = true) :
    taskAvailableAt events tid ms = true := by
  induction fuel generalizing seeds with
  | zero =>
    unfold reachableDep at hreach
    split at hreach
    · next hc => exact hseeds tid ((contains_eq_true_iff_nat seeds tid).mp hc)
    · contradiction
  | succ f ih =>
    unfold reachableDep at hreach
    split at hreach
    · next hc => exact hseeds tid ((contains_eq_true_iff_nat seeds tid).mp hc)
    · rw [List.any_eq_true] at hreach
      obtain ⟨s, hs_mem, hs_ok⟩ := hreach
      have hs_av := hseeds s hs_mem
      unfold taskAvailableAt at hs_av
      rw [List.any_eq_true] at hs_av
      obtain ⟨ev, hev_mem, hev_ok⟩ := hs_av
      rcases (Bool.and_eq_true _ _).mp hev_ok with ⟨hev_comp, hev_le⟩
      have hev_le' : ev.endSlot ≤ ms := decide_eq_true_eq.mp hev_le
      cases ev with
      | send _ _ _ _ _ => simp [eventCompletesTask] at hev_comp
      | exec r t0 st d =>
        have ht0 : t0 = s := eq_of_beq hev_comp
        subst ht0
        have hve := hevs (.exec r t0 st d) hev_mem
        unfold validEvent at hve
        dsimp only at hve
        cases hl : lookupTask spec t0 with
        | none => simp [hl] at hve
        | some task =>
          simp only [hl, Bool.and_eq_true, List.all_eq_true] at hs_ok hve
          have hdeps_av : ∀ dt ∈ task.depsTasks, taskAvailableAt events dt ms = true := by
            intro dt hdt
            have hdt_st : taskAvailableAt events dt st = true := hve.2.2 dt hdt
            unfold taskAvailableAt at hdt_st ⊢
            rw [List.any_eq_true] at hdt_st ⊢
            obtain ⟨ev2, hm2, ho2⟩ := hdt_st
            rcases (Bool.and_eq_true _ _).mp ho2 with ⟨hc2, hl2⟩
            refine ⟨ev2, hm2, (Bool.and_eq_true _ _).mpr ⟨hc2, decide_eq_true ?_⟩⟩
            have h1 : ev2.endSlot ≤ st := decide_eq_true_eq.mp hl2
            dsimp [CCEvent.endSlot, CCEvent.startSlot, CCEvent.dur] at hev_le'
            omega
          exact ih task.depsTasks hdeps_av hs_ok

private theorem validExec_unpack
    (spec : CommCompSpec) (events : List CCEvent) (r tid s d : Nat)
    (hv : validEvent spec events (.exec r tid s d) = true) :
    tid < spec.numTasks ∧
    ∃ task, lookupTask spec tid = some task ∧ task.rank = r ∧ task.minDur ≤ d := by
  unfold validEvent at hv
  dsimp only at hv
  rcases (Bool.and_eq_true _ _).mp hv with ⟨h1, hrest⟩
  rcases (Bool.and_eq_true _ _).mp h1 with ⟨h2, _⟩
  rcases (Bool.and_eq_true _ _).mp h2 with ⟨_, htid_dec⟩
  have htid : tid < spec.numTasks := decide_eq_true_eq.mp htid_dec
  cases hl : lookupTask spec tid with
  | none => simp [hl] at hrest
  | some task =>
    simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hrest
    exact ⟨htid, task, rfl, eq_of_beq hrest.1.1.1.1.2, hrest.1.1.1.2⟩

private theorem exec_interval_for_task
    (spec : CommCompSpec) (events : List CCEvent) (rank ms tid : Nat)
    (hevs : ∀ ev ∈ events, validEvent spec events ev = true)
    (htask_rank : match lookupTask spec tid with | some t => t.rank = rank | none => False)
    (hav : taskAvailableAt events tid ms = true) :
    ∃ s d, CCEvent.exec rank tid s d ∈ events ∧ s + d ≤ ms ∧
      (match lookupTask spec tid with | some t => t.minDur ≤ d | none => False) := by
  unfold taskAvailableAt at hav
  rw [List.any_eq_true] at hav
  obtain ⟨ev, hmem, hok⟩ := hav
  rcases (Bool.and_eq_true _ _).mp hok with ⟨hcomp, hle⟩
  cases ev with
  | send _ _ _ _ _ => simp [eventCompletesTask] at hcomp
  | exec r t0 s d =>
    have ht0 : t0 = tid := eq_of_beq hcomp
    subst ht0
    obtain ⟨_, task, hl, hr, hmd⟩ := validExec_unpack spec events r t0 s d (hevs _ hmem)
    simp only [hl] at htask_rank
    have hr_eq : r = rank := by rw [← hr, htask_rank]
    subst hr_eq
    exact ⟨s, d, hmem, decide_eq_true_eq.mp hle, by simp [hl, hmd]⟩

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
  obtain ⟨ht1, task1, hl1, _, _⟩ := validExec_unpack spec events rank t1 s1 d1 (hevs _ hm1)
  obtain ⟨ht2, task2, hl2, _, _⟩ := validExec_unpack spec events rank t2 s2 d2 (hevs _ hm2)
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

/-- **Universal Lower-Bound Soundness Theorem (`checkRankComputeLB_sound`)**:
    If `checkRankComputeLB spec rank reqTasks lb = true`, then NO valid schedule
    accepted by `checkCommCompSchedule` can achieve makespan strictly below `lb`. -/
theorem checkRankComputeLB_sound
    (spec : CommCompSpec)
    (rank : Nat)
    (reqTasks : List Nat)
    (lb : Nat)
    (hlb : checkRankComputeLB spec rank reqTasks lb = true)
    (events : List CCEvent)
    (ms : Nat)
    (hacc : checkCommCompSchedule spec events ms = true) :
    lb ≤ ms := by
  have ⟨hvspec, _, _, _, _, hevs, hcaps, _, htgT⟩ :=
    checkCommCompSchedule_sound spec events ms hacc
  unfold checkRankComputeLB at hlb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlb
  obtain ⟨⟨⟨⟨⟨_, hslots_eq⟩, hrank_lt⟩, hdist⟩, hreq_ok⟩, hsum_eq⟩ := hlb
  have hslots1 : spec.computeSlots = 1 := eq_of_beq hslots_eq
  have hlb_eq : sumMinDur spec reqTasks = lb := eq_of_beq hsum_eq
  have hnodup : reqTasks.Nodup := allDistinct_nodup_lb reqTasks hdist
  have build_tagged : ∀ (xs : List Nat),
      xs.Nodup →
      (∀ tid ∈ xs, match lookupTask spec tid with
        | some t => t.rank = rank ∧ reachableDep spec spec.numTasks spec.targetTasks tid = true
        | none => False) →
      ∃ tagged : List (Nat × Nat × Nat),
        tagged.map Prod.fst = xs ∧
        (∀ tr ∈ tagged, CCEvent.exec rank tr.1 tr.2.1 tr.2.2 ∈ events ∧ tr.2.1 + tr.2.2 ≤ ms) ∧
        sumMinDur spec xs ≤ sumDurs (tagged.map Prod.snd) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _; exact ⟨[], rfl, by simp, Nat.le_refl 0⟩
    | cons tid rest ih =>
      intro hnd hok
      have ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnd
      have htid := hok tid (List.Mem.head _)
      cases hl : lookupTask spec tid with
      | none => simp [hl] at htid
      | some task =>
        simp only [hl] at htid
        have hav := reachable_task_executed spec events ms hevs spec.numTasks spec.targetTasks htgT tid htid.2
        obtain ⟨s, d, hmem, hle_ms, hd_ge⟩ :=
          exec_interval_for_task spec events rank ms tid hevs (by simp [hl, htid.1]) hav
        obtain ⟨tail, htmap, htev, htdur⟩ := ih hrest_nd (fun y hy => hok y (List.Mem.tail _ hy))
        refine ⟨(tid, s, d) :: tail, by simp [htmap], ?_, ?_⟩
        · intro tr htr
          cases htr with
          | head => exact ⟨hmem, hle_ms⟩
          | tail _ hm => exact htev tr hm
        · simp only [sumMinDur, hl, List.map_cons, sumDurs]
          simp only [hl] at hd_ge
          exact Nat.add_le_add hd_ge htdur
  have hreq_parsed : ∀ tid ∈ reqTasks, match lookupTask spec tid with
      | some t => t.rank = rank ∧ reachableDep spec spec.numTasks spec.targetTasks tid = true
      | none => False := by
    intro tid htid
    have h := hreq_ok tid htid
    cases hl : lookupTask spec tid with
    | none => simp [hl] at h
    | some task =>
      simp only [hl, Bool.and_eq_true] at h
      exact ⟨eq_of_beq h.1, h.2⟩
  obtain ⟨tagged, hmap, htev, hsum_le⟩ := build_tagged reqTasks hnodup hreq_parsed
  have hbound : ∀ p ∈ tagged.map Prod.snd, p.1 + p.2 ≤ ms := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨tr, htr, rfl⟩ := hp
    exact (htev tr htr).2
  have hcap_iv : ∀ t, t < ms → sumIntervalsAt (tagged.map Prod.snd) t ≤ 1 := by
    intro t _
    have hcap1 : computeSlotsUsed spec events rank t ≤ 1 := by
      rw [← hslots1]; exact (hcaps rank hrank_lt t).2.2
    have hzero_of_all_out : ∀ (ts : List (Nat × Nat × Nat)),
        (∀ tr ∈ ts, CCEvent.exec rank tr.1 tr.2.1 tr.2.2 ∈ events ∧ ¬(tr.2.1 ≤ t ∧ t < tr.2.1 + tr.2.2)) →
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
        (∀ tr ∈ ts, CCEvent.exec rank tr.1 tr.2.1 tr.2.2 ∈ events) →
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
                exec_events_pairwise_slot_disjoint spec events rank t hvspec hcap1 hevs hne
                  (hev1 tr1 (List.Mem.head _)) (hev1 tr2 (List.Mem.tail _ htr2)) hin1 hin2⟩)
          have h1 : inRange tr1.2.1 tr1.2.2 t = 1 := by simp [inRange, hin1]
          rw [h1, hrest_zero]
          exact Nat.le_refl 1
        · have h0 : inRange tr1.2.1 tr1.2.2 t = 0 := by simp [inRange, hin1]
          rw [h0, Nat.zero_add]
          exact ih hrest_nd1 (fun tr htr => hev1 tr (List.Mem.tail _ htr))
    exact hdisj tagged (by rw [hmap]; exact hnodup) (fun tr htr => (htev tr htr).1)
  calc lb
      = sumMinDur spec reqTasks := hlb_eq.symm
    _ ≤ sumDurs (tagged.map Prod.snd) := hsum_le
    _ ≤ ms := sumDurs_le_of_disjoint (tagged.map Prod.snd) ms hbound hcap_iv

end RaceToZero.Families.JointCommComputeLowerBound
