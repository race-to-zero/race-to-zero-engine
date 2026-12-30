-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 19: Joint Communication + Compute Discrete-Event Scheduling (`JointCommComputeSchedule`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `axiom`,
ZERO `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
for coupled multi-rank discrete-event schedules combining:
- `send(src, dst, chunk, startSlot, dur)` over explicit directed topology links
  with per-link `latency` and `bwSlots` (`dur ≥ max 1 (latency + bwSlots * chunkSize)`),
- `exec(rank, taskId, startSlot, dur)` for compute tasks with chunk-to-task
  dependencies, task-to-task dependencies, `minDur`, `computeSlots`, and output
  chunks produced on completion.

Because every event has `dur ≥ 1`, causal availability (`ev_producer.endSlot ≤ ev_consumer.startSlot`)
implies strict ordering `ev_producer.startSlot < ev_consumer.startSlot`, proving
acyclicity regardless of event listing order.

Furthermore, peak interval concurrency is always attained at some event's `startSlot`;
checking per-rank `sendPortsUsed`, `recvPortsUsed`, and `computeSlotsUsed` at every
event start slot PROVES zero port and compute-slot violations universally for ALL `t : Nat`!

Master soundness theorem (`checkCommCompSchedule_sound`) proves:
1. Valid topology/task specification, bounded event count, and exact makespan `≤ maxMakespan`.
2. Zero duplicate task executions.
3. Every `send` uses a valid topology link with valid duration and causally available source chunk.
4. Every `exec` matches its task's rank, minimum duration, and causally available chunk & task deps.
5. For ALL ranks `r < numRanks` and ALL time slots `t : Nat`:
   `sendPortsUsed events r t ≤ portLimit`, `recvPortsUsed events r t ≤ portLimit`, and
   `computeSlotsUsed spec events r t ≤ computeSlots`.
6. Every target chunk and target task completes by `expectedMakespan`.
-/

namespace RaceToZero.Families.JointCommComputeSchedule

structure TopoEdge where
  src : Nat
  dst : Nat
  latency : Nat
  bwSlots : Nat
  deriving Repr, BEq, DecidableEq

structure TaskSpec where
  id : Nat
  rank : Nat
  depsChunks : List Nat
  depsTasks : List Nat
  minDur : Nat
  outChunks : List Nat
  computeSlots : Nat
  deriving Repr, BEq, DecidableEq

inductive CCEvent where
  | send (src dst chunk startSlot dur : Nat)
  | exec (rank taskId startSlot dur : Nat)
  deriving Repr, BEq, DecidableEq

def CCEvent.startSlot : CCEvent → Nat
  | .send _ _ _ s _ => s
  | .exec _ _ s _ => s

def CCEvent.dur : CCEvent → Nat
  | .send _ _ _ _ d => d
  | .exec _ _ _ d => d

def CCEvent.endSlot (ev : CCEvent) : Nat :=
  ev.startSlot + ev.dur

structure CommCompSpec where
  numRanks : Nat
  numChunks : Nat
  numTasks : Nat
  portLimit : Nat
  computeSlots : Nat
  maxEvents : Nat
  maxMakespan : Nat
  chunkSizes : List Nat
  edges : List TopoEdge
  tasks : List TaskSpec
  initChunks : List (Nat × Nat)
  targetChunks : List (Nat × Nat)
  targetTasks : List Nat
  deriving Repr, BEq, DecidableEq

/-- Lookup chunk size (defaults to 1 when `chunkSizes` is empty or entry missing). -/
def chunkSize (spec : CommCompSpec) (c : Nat) : Nat :=
  spec.chunkSizes.getD c 1

/-- Lookup first matching directed topology link `(u, v)`. -/
def lookupEdge (edges : List TopoEdge) (u v : Nat) : Option TopoEdge :=
  edges.find? (fun e => e.src == u && e.dst == v)

/-- Lookup task specification by ID. -/
def lookupTask (spec : CommCompSpec) (tid : Nat) : Option TaskSpec :=
  spec.tasks[tid]?

/-- Minimum legal duration of sending `chunk` on directed edge `e`. -/
def minSendDur (spec : CommCompSpec) (e : TopoEdge) (chunk : Nat) : Nat :=
  let raw := e.latency + e.bwSlots * chunkSize spec chunk
  if raw == 0 then 1 else raw

/-- Whether a single event produces chunk `c` on rank `r` at time `ev.endSlot`. -/
def eventProducesChunk (spec : CommCompSpec) (ev : CCEvent) (r c : Nat) : Bool :=
  match ev with
  | .send _ dst ch _ _ => (dst == r) && (ch == c)
  | .exec rank tid _ _ =>
    if rank != r then false
    else
      match lookupTask spec tid with
      | none => false
      | some task => (task.rank == rank) && task.outChunks.contains c

/-- Whether a single event completes task `tid` at time `ev.endSlot`. -/
def eventCompletesTask (ev : CCEvent) (tid : Nat) : Bool :=
  match ev with
  | .send _ _ _ _ _ => false
  | .exec _ t _ _ => t == tid

/-- Executable check: chunk `(r, c)` is available at or before time `t`. -/
def chunkAvailableAt (spec : CommCompSpec) (events : List CCEvent) (r c t : Nat) : Bool :=
  spec.initChunks.contains (r, c) ||
  events.any (fun ev => eventProducesChunk spec ev r c && decide (ev.endSlot ≤ t))

/-- Executable check: task `tid` completes at or before time `t`. -/
def taskAvailableAt (events : List CCEvent) (tid t : Nat) : Bool :=
  events.any (fun ev => eventCompletesTask ev tid && decide (ev.endSlot ≤ t))

/-- Active-interval predicate: `ev` occupies slot `t` (half-open `[start, start + dur)`). -/
def activeAt (ev : CCEvent) (t : Nat) : Bool :=
  decide (ev.startSlot ≤ t) && decide (t < ev.endSlot)

/-- Outbound send ports used by `rank` at slot `t`. -/
def sendPortsUsed (events : List CCEvent) (rank t : Nat) : Nat :=
  (events.filter (fun ev =>
    match ev with
    | .send src _ _ _ _ => (src == rank) && activeAt ev t
    | .exec _ _ _ _ => false)).length

/-- Inbound recv ports used by `rank` at slot `t`. -/
def recvPortsUsed (events : List CCEvent) (rank t : Nat) : Nat :=
  (events.filter (fun ev =>
    match ev with
    | .send _ dst _ _ _ => (dst == rank) && activeAt ev t
    | .exec _ _ _ _ => false)).length

/-- Compute slots used by `rank` at slot `t`. -/
def computeSlotsUsed (spec : CommCompSpec) (events : List CCEvent) (rank t : Nat) : Nat :=
  events.foldl (fun acc ev =>
    match ev with
    | .send _ _ _ _ _ => acc
    | .exec r tid _ _ =>
      if (r == rank) && activeAt ev t then
        match lookupTask spec tid with
        | some task => acc + task.computeSlots
        | none => acc
      else acc) 0

/-- Makespan = maximum `endSlot` over all events (0 if empty). -/
def eventsMakespan (events : List CCEvent) : Nat :=
  events.foldl (fun acc ev => Nat.max acc ev.endSlot) 0

/-- Extract list of executed task IDs (for duplicate-execution rejection). -/
def executedTaskIds : List CCEvent → List Nat
  | [] => []
  | .send _ _ _ _ _ :: rest => executedTaskIds rest
  | .exec _ tid _ _ :: rest => tid :: executedTaskIds rest

/-- Check pairwise uniqueness of a `List Nat` (kernel-friendly Bool). -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Check a single event's topology, duration, rank, and causal dependencies. -/
def validEvent (spec : CommCompSpec) (events : List CCEvent) (ev : CCEvent) : Bool :=
  match ev with
  | .send src dst ch start d =>
    decide (src < spec.numRanks) &&
    decide (dst < spec.numRanks) &&
    decide (src ≠ dst) &&
    decide (ch < spec.numChunks) &&
    decide (1 ≤ d) &&
    match lookupEdge spec.edges src dst with
    | none => false
    | some e =>
      decide (minSendDur spec e ch ≤ d) &&
      chunkAvailableAt spec events src ch start
  | .exec rank tid start d =>
    decide (rank < spec.numRanks) &&
    decide (tid < spec.numTasks) &&
    decide (1 ≤ d) &&
    match lookupTask spec tid with
    | none => false
    | some task =>
      (task.id == tid) &&
      (task.rank == rank) &&
      decide (task.minDur ≤ d) &&
      decide (task.computeSlots ≤ spec.computeSlots) &&
      task.depsChunks.all (fun c => chunkAvailableAt spec events rank c start) &&
      task.depsTasks.all (fun dt => taskAvailableAt events dt start)

/-- Check port & compute-slot capacities at every event's start slot. -/
def checkCapacitiesAtStarts (spec : CommCompSpec) (events : List CCEvent) : Bool :=
  events.all (fun ev =>
    let t := ev.startSlot
    (List.range spec.numRanks).all (fun r =>
      decide (sendPortsUsed events r t ≤ spec.portLimit) &&
      decide (recvPortsUsed events r t ≤ spec.portLimit) &&
      decide (computeSlotsUsed spec events r t ≤ spec.computeSlots)))

/-- Well-formed joint communication-compute specification check. -/
def validCommCompSpec (spec : CommCompSpec) : Bool :=
  decide (1 ≤ spec.numRanks) &&
  decide (1 ≤ spec.numChunks) &&
  decide (1 ≤ spec.portLimit) &&
  decide (1 ≤ spec.computeSlots) &&
  (spec.tasks.length == spec.numTasks) &&
  ((spec.chunkSizes.isEmpty) || (spec.chunkSizes.length == spec.numChunks)) &&
  spec.chunkSizes.all (fun s => decide (1 ≤ s)) &&
  spec.edges.all (fun e =>
    decide (e.src < spec.numRanks) &&
    decide (e.dst < spec.numRanks) &&
    decide (e.src ≠ e.dst)) &&
  (List.range spec.numTasks).all (fun i =>
    match spec.tasks[i]? with
    | none => false
    | some task =>
      (task.id == i) &&
      decide (task.rank < spec.numRanks) &&
      decide (1 ≤ task.minDur) &&
      decide (1 ≤ task.computeSlots) &&
      decide (task.computeSlots ≤ spec.computeSlots) &&
      task.depsChunks.all (fun c => decide (c < spec.numChunks)) &&
      task.depsTasks.all (fun dt => decide (dt < spec.numTasks)) &&
      task.outChunks.all (fun c => decide (c < spec.numChunks))) &&
  spec.initChunks.all (fun rc =>
    decide (rc.1 < spec.numRanks) && decide (rc.2 < spec.numChunks)) &&
  spec.targetChunks.all (fun rc =>
    decide (rc.1 < spec.numRanks) && decide (rc.2 < spec.numChunks)) &&
  spec.targetTasks.all (fun tid => decide (tid < spec.numTasks))

/-- Master executable verifier for `JointCommComputeSchedule`. -/
def checkCommCompSchedule
    (spec : CommCompSpec)
    (events : List CCEvent)
    (expectedMakespan : Nat) : Bool :=
  validCommCompSpec spec &&
  decide (events.length ≤ spec.maxEvents) &&
  allDistinct (executedTaskIds events) &&
  events.all (validEvent spec events) &&
  checkCapacitiesAtStarts spec events &&
  let ms := eventsMakespan events
  (ms == expectedMakespan) &&
  decide (ms ≤ spec.maxMakespan) &&
  spec.targetChunks.all (fun rc => chunkAvailableAt spec events rc.1 rc.2 ms) &&
  spec.targetTasks.all (fun tid => taskAvailableAt events tid ms)

-- ============================================================================
-- Universal Peak-Concurrency Theorem & Master Soundness Theorem
-- ============================================================================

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

private theorem allDistinct_nodup (xs : List Nat) (h : allDistinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hin => by
      have := (contains_iff_mem_nat xs x).mpr hin; rw [this] at h; cases h.1
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

/-- Find the active event in `events` with the maximum `startSlot` at time `t`. -/
private theorem exists_active_max_start (p : CCEvent → Bool) (events : List CCEvent) (t : Nat)
    (hex : ∃ ev ∈ events, p ev = true ∧ activeAt ev t = true) :
    ∃ ev0 ∈ events, p ev0 = true ∧ activeAt ev0 t = true ∧
      ∀ ev ∈ events, p ev = true → activeAt ev t = true → ev.startSlot ≤ ev0.startSlot := by
  induction events with
  | nil =>
    rcases hex with ⟨_, hm, _⟩; cases hm
  | cons hd tl ih =>
    by_cases htl : ∃ ev ∈ tl, p ev = true ∧ activeAt ev t = true
    · obtain ⟨ev0, hmem0, hp0, hact0, hmax0⟩ := ih htl
      by_cases hhd : p hd = true ∧ activeAt hd t = true
      · by_cases hgt : ev0.startSlot ≤ hd.startSlot
        · refine ⟨hd, List.Mem.head _, hhd.1, hhd.2, ?_⟩
          intro ev hev hpe hacte
          cases hev with
          | head => exact Nat.le_refl _
          | tail _ ht => exact Nat.le_trans (hmax0 ev ht hpe hacte) hgt
        · refine ⟨ev0, List.Mem.tail _ hmem0, hp0, hact0, ?_⟩
          intro ev hev hpe hacte
          cases hev with
          | head => omega
          | tail _ ht => exact hmax0 ev ht hpe hacte
      · refine ⟨ev0, List.Mem.tail _ hmem0, hp0, hact0, ?_⟩
        intro ev hev hpe hacte
        cases hev with
        | head => exact absurd ⟨hpe, hacte⟩ hhd
        | tail _ ht => exact hmax0 ev ht hpe hacte
    · rcases hex with ⟨ev, hev, hpe, hacte⟩
      cases hev with
      | head =>
        refine ⟨hd, List.Mem.head _, hpe, hacte, ?_⟩
        intro ev' hev' hpe' hacte'
        cases hev' with
        | head => exact Nat.le_refl _
        | tail _ ht => exact absurd ⟨ev', ht, hpe', hacte'⟩ htl
      | tail _ ht => exact absurd ⟨ev, ht, hpe, hacte⟩ htl

private theorem activeAt_mono_start {ev ev0 : CCEvent} {t : Nat}
    (h1 : activeAt ev t = true) (h2 : activeAt ev0 t = true)
    (hle : ev.startSlot ≤ ev0.startSlot) :
    activeAt ev ev0.startSlot = true := by
  simp only [activeAt, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  omega

private theorem filter_length_le_of_imp {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) :
    (xs.filter f).length ≤ (xs.filter g).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.Mem.tail _ hy))
    simp only [List.filter_cons]
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgx : g x
      · simp [ih']
      · simp; omega
    · have hgx : g x = true := h x (List.Mem.head _) hfx
      simp [hgx, ih']

private theorem foldl_add_le_of_imp (xs : List CCEvent) (w : CCEvent → Nat)
    (f g : CCEvent → Bool) (h : ∀ x ∈ xs, f x = true → g x = true) :
    ∀ acc1 acc2, acc1 ≤ acc2 →
      xs.foldl (fun a x => if f x then a + w x else a) acc1 ≤
      xs.foldl (fun a x => if g x then a + w x else a) acc2 := by
  induction xs with
  | nil => intro acc1 acc2 hle; exact hle
  | cons x xs ih =>
    intro acc1 acc2 hle
    simp only [List.foldl_cons]
    apply ih (fun y hy => h y (List.Mem.tail _ hy))
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgx : g x
      · simp [hle]
      · simp; omega
    · have hgx : g x = true := h x (List.Mem.head _) hfx
      simp [hgx]; omega

private theorem sendPortsUsed_univ (events : List CCEvent) (rank portLimit : Nat)
    (hstarts : ∀ ev ∈ events, sendPortsUsed events rank ev.startSlot ≤ portLimit)
    (t : Nat) :
    sendPortsUsed events rank t ≤ portLimit := by
  let p : CCEvent → Bool := fun ev =>
    match ev with
    | .send src _ _ _ _ => src == rank
    | .exec _ _ _ _ => false
  by_cases hex : ∃ ev ∈ events, p ev = true ∧ activeAt ev t = true
  · obtain ⟨ev0, hmem0, _, hact0, hmax0⟩ := exists_active_max_start p events t hex
    have hle : sendPortsUsed events rank t ≤ sendPortsUsed events rank ev0.startSlot := by
      unfold sendPortsUsed
      apply filter_length_le_of_imp
      intro ev hev hf
      cases ev with
      | exec _ _ _ _ => simp at hf
      | send src dst ch s d =>
        simp only [Bool.and_eq_true] at hf ⊢
        refine ⟨hf.1, activeAt_mono_start hf.2 hact0 ?_⟩
        exact hmax0 (.send src dst ch s d) hev hf.1 hf.2
    exact Nat.le_trans hle (hstarts ev0 hmem0)
  · have hzero : sendPortsUsed events rank t = 0 := by
      unfold sendPortsUsed
      have hempty : events.filter (fun ev =>
          match ev with
          | .send src _ _ _ _ => (src == rank) && activeAt ev t
          | .exec _ _ _ _ => false) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro ev hev hf
        cases ev with
        | exec _ _ _ _ => simp at hf
        | send src dst ch s d =>
          simp only [Bool.and_eq_true] at hf
          exact hex ⟨.send src dst ch s d, hev, hf.1, hf.2⟩
      rw [hempty]; rfl
    rw [hzero]; exact Nat.zero_le _

private theorem recvPortsUsed_univ (events : List CCEvent) (rank portLimit : Nat)
    (hstarts : ∀ ev ∈ events, recvPortsUsed events rank ev.startSlot ≤ portLimit)
    (t : Nat) :
    recvPortsUsed events rank t ≤ portLimit := by
  let p : CCEvent → Bool := fun ev =>
    match ev with
    | .send _ dst _ _ _ => dst == rank
    | .exec _ _ _ _ => false
  by_cases hex : ∃ ev ∈ events, p ev = true ∧ activeAt ev t = true
  · obtain ⟨ev0, hmem0, _, hact0, hmax0⟩ := exists_active_max_start p events t hex
    have hle : recvPortsUsed events rank t ≤ recvPortsUsed events rank ev0.startSlot := by
      unfold recvPortsUsed
      apply filter_length_le_of_imp
      intro ev hev hf
      cases ev with
      | exec _ _ _ _ => simp at hf
      | send src dst ch s d =>
        simp only [Bool.and_eq_true] at hf ⊢
        refine ⟨hf.1, activeAt_mono_start hf.2 hact0 ?_⟩
        exact hmax0 (.send src dst ch s d) hev hf.1 hf.2
    exact Nat.le_trans hle (hstarts ev0 hmem0)
  · have hzero : recvPortsUsed events rank t = 0 := by
      unfold recvPortsUsed
      have hempty : events.filter (fun ev =>
          match ev with
          | .send _ dst _ _ _ => (dst == rank) && activeAt ev t
          | .exec _ _ _ _ => false) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro ev hev hf
        cases ev with
        | exec _ _ _ _ => simp at hf
        | send src dst ch s d =>
          simp only [Bool.and_eq_true] at hf
          exact hex ⟨.send src dst ch s d, hev, hf.1, hf.2⟩
      rw [hempty]; rfl
    rw [hzero]; exact Nat.zero_le _

private theorem computeSlotsUsed_eq_weighted (spec : CommCompSpec) (events : List CCEvent)
    (rank t : Nat) :
    let w : CCEvent → Nat := fun ev =>
      match ev with
      | .send _ _ _ _ _ => 0
      | .exec _ tid _ _ =>
        match lookupTask spec tid with
        | some task => task.computeSlots
        | none => 0
    let f : CCEvent → Bool := fun ev =>
      match ev with
      | .send _ _ _ _ _ => false
      | .exec r _ _ _ => (r == rank) && activeAt ev t
    computeSlotsUsed spec events rank t =
    events.foldl (fun a x => if f x then a + w x else a) 0 := by
  intro w f
  unfold computeSlotsUsed
  have hgen : ∀ (xs : List CCEvent) (acc : Nat),
      xs.foldl (fun a ev =>
        match ev with
        | .send _ _ _ _ _ => a
        | .exec r tid _ _ =>
          if (r == rank) && activeAt ev t then
            match lookupTask spec tid with
            | some task => a + task.computeSlots
            | none => a
          else a) acc =
      xs.foldl (fun a x => if f x then a + w x else a) acc := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons ev rest ih =>
      intro acc
      simp only [List.foldl_cons]
      cases ev with
      | send _ _ _ _ _ =>
        exact ih acc
      | exec r tid s d =>
        dsimp only [f, w]
        cases hc : ((r == rank) && activeAt (.exec r tid s d) t)
        · exact ih acc
        · cases hl : lookupTask spec tid with
          | none => simp only [Nat.add_zero]; exact ih acc
          | some task => exact ih (acc + task.computeSlots)
  exact hgen events 0

private theorem computeSlotsUsed_univ (spec : CommCompSpec) (events : List CCEvent)
    (rank cap : Nat)
    (hstarts : ∀ ev ∈ events, computeSlotsUsed spec events rank ev.startSlot ≤ cap)
    (t : Nat) :
    computeSlotsUsed spec events rank t ≤ cap := by
  let p : CCEvent → Bool := fun ev =>
    match ev with
    | .send _ _ _ _ _ => false
    | .exec r _ _ _ => r == rank
  let w : CCEvent → Nat := fun ev =>
    match ev with
    | .send _ _ _ _ _ => 0
    | .exec _ tid _ _ =>
      match lookupTask spec tid with
      | some task => task.computeSlots
      | none => 0
  by_cases hex : ∃ ev ∈ events, p ev = true ∧ activeAt ev t = true
  · obtain ⟨ev0, hmem0, _, hact0, hmax0⟩ := exists_active_max_start p events t hex
    have hle : computeSlotsUsed spec events rank t ≤ computeSlotsUsed spec events rank ev0.startSlot := by
      rw [computeSlotsUsed_eq_weighted spec events rank t,
          computeSlotsUsed_eq_weighted spec events rank ev0.startSlot]
      apply foldl_add_le_of_imp
      · intro ev hev hf
        cases ev with
        | send _ _ _ _ _ => simp at hf
        | exec r tid s d =>
          simp only [Bool.and_eq_true] at hf ⊢
          exact ⟨hf.1, activeAt_mono_start hf.2 hact0 (hmax0 (.exec r tid s d) hev hf.1 hf.2)⟩
      · exact Nat.le_refl 0
    exact Nat.le_trans hle (hstarts ev0 hmem0)
  · have hzero : computeSlotsUsed spec events rank t = 0 := by
      rw [computeSlotsUsed_eq_weighted spec events rank t]
      have hgen : ∀ (xs : List CCEvent) (acc : Nat),
          (∀ ev ∈ xs, p ev = true → activeAt ev t = false) →
          xs.foldl (fun a x =>
            if (match x with | .send _ _ _ _ _ => false | .exec r _ _ _ => (r == rank) && activeAt x t)
            then a + w x else a) acc = acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons ev rest ih =>
          intro acc hnone
          simp only [List.foldl_cons]
          have hf_false : ∀ (x : CCEvent),
              (p x = true → activeAt x t = false) →
              (match x with | .send _ _ _ _ _ => false | .exec r _ _ _ => (r == rank) && activeAt x t) = false := by
            intro x hx
            cases x with
            | send _ _ _ _ _ => rfl
            | exec r tid s d =>
              cases hr : (r == rank)
              · simp [hr]
              · simp [hx hr]
          have hhd := hf_false ev (hnone ev (List.Mem.head _))
          rw [hhd]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih acc (fun y hy => hnone y (List.Mem.tail _ hy))
      apply hgen events 0
      intro ev hev hp
      cases ha : activeAt ev t
      · rfl
      · exact absurd ⟨ev, hev, hp, ha⟩ hex
    rw [hzero]; exact Nat.zero_le _

/-- **Master Soundness Theorem (`checkCommCompSchedule_sound`)**:
    Acceptance proves:
    1. Valid topology/task spec, `events.length ≤ spec.maxEvents`, exact makespan `≤ spec.maxMakespan`.
    2. Zero duplicate task executions (`(executedTaskIds events).Nodup`).
    3. Every `send` and `exec` event satisfies link/task bounds, minimum durations,
       and causal availability at `startSlot` (guaranteeing acyclicity since `dur ≥ 1`).
    4. **Universal safety for ALL ranks `r < numRanks` and ALL time slots `t : Nat`**:
       `sendPortsUsed ≤ portLimit`, `recvPortsUsed ≤ portLimit`, and
       `computeSlotsUsed ≤ computeSlots`.
    5. All `targetChunks` and `targetTasks` complete by `expectedMakespan`. -/
theorem checkCommCompSchedule_sound
    (spec : CommCompSpec)
    (events : List CCEvent)
    (expectedMakespan : Nat)
    (h : checkCommCompSchedule spec events expectedMakespan = true) :
    validCommCompSpec spec = true ∧
    events.length ≤ spec.maxEvents ∧
    eventsMakespan events = expectedMakespan ∧
    expectedMakespan ≤ spec.maxMakespan ∧
    (executedTaskIds events).Nodup ∧
    (∀ ev ∈ events, validEvent spec events ev = true) ∧
    (∀ r, r < spec.numRanks → ∀ t : Nat,
      sendPortsUsed events r t ≤ spec.portLimit ∧
      recvPortsUsed events r t ≤ spec.portLimit ∧
      computeSlotsUsed spec events r t ≤ spec.computeSlots) ∧
    (∀ rc ∈ spec.targetChunks, chunkAvailableAt spec events rc.1 rc.2 expectedMakespan = true) ∧
    (∀ tid ∈ spec.targetTasks, taskAvailableAt events tid expectedMakespan = true) := by
  unfold checkCommCompSchedule at h
  dsimp only at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h1, htail⟩
  rcases (Bool.and_eq_true _ _).mp h1 with ⟨h2, hcaps⟩
  rcases (Bool.and_eq_true _ _).mp h2 with ⟨h3, hevs⟩
  rcases (Bool.and_eq_true _ _).mp h3 with ⟨h4, hdist⟩
  rcases (Bool.and_eq_true _ _).mp h4 with ⟨hvspec, hmaxEv⟩
  rcases (Bool.and_eq_true _ _).mp htail with ⟨htail2, htgT⟩
  rcases (Bool.and_eq_true _ _).mp htail2 with ⟨htail3, htgC⟩
  rcases (Bool.and_eq_true _ _).mp htail3 with ⟨hmsEq, hmsLe⟩
  have hmaxEv' := decide_eq_true_eq.mp hmaxEv
  have hmsLe' := decide_eq_true_eq.mp hmsLe
  have hmsEq' := eq_of_beq hmsEq
  have hevs' := List.all_eq_true.mp hevs
  have htgC' := List.all_eq_true.mp htgC
  have htgT' := List.all_eq_true.mp htgT
  have hnodup := allDistinct_nodup (executedTaskIds events) hdist
  have hcaps_all : ∀ r, r < spec.numRanks → ∀ t : Nat,
      sendPortsUsed events r t ≤ spec.portLimit ∧
      recvPortsUsed events r t ≤ spec.portLimit ∧
      computeSlotsUsed spec events r t ≤ spec.computeSlots := by
    intro r hr t
    simp only [checkCapacitiesAtStarts, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hcaps
    refine ⟨?_, ?_, ?_⟩
    · exact sendPortsUsed_univ events r spec.portLimit (fun ev hev => (hcaps ev hev r hr).1.1) t
    · exact recvPortsUsed_univ events r spec.portLimit (fun ev hev => (hcaps ev hev r hr).1.2) t
    · exact computeSlotsUsed_univ spec events r spec.computeSlots (fun ev hev => (hcaps ev hev r hr).2) t
  refine ⟨hvspec, hmaxEv', hmsEq', hmsEq' ▸ hmsLe', hnodup, hevs', hcaps_all, ?_, ?_⟩
  · intro rc hrc; rw [← hmsEq']; exact htgC' rc hrc
  · intro tid htid; rw [← hmsEq']; exact htgT' tid htid

end RaceToZero.Families.JointCommComputeSchedule
