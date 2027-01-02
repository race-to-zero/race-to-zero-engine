-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Cyclic Warp-Specialized Modulo Scheduling (`WarpSpecModuloSchedule`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for joint cyclic
software pipelining and producer-consumer warp specialization (Twill OSDI 2026 /
FlashAttention-3 & FlashAttention-4).

Given a cyclic loop dependence graph with tile-op functional units, durations,
register footprints, variable-latency flags, loop-carried dependence edges
`(src, dst, latency, distDelta, bufSize)`, per-unit capacities, cyclic SMEM/TMEM
buffer capacity, and per-warp register caps, a candidate schedule specifies:
- Initiation Interval `ii ≥ 1`,
- Modulo start tick `starts[v]` for every op `v < numOps`,
- Warp assignment `warps[v] < numWarps` for every op `v < numOps`.

`checkWarpSpecModulo_sound` proves ALL 6 hardware invariants:
1. `ii ≥ 1`, valid dimensions, and valid warp assignments.
2. Exact loop-carried dependence legality for every edge `e`:
   `M(src) + latency ≤ M(dst) + distDelta * ii`.
3. Exact functional-unit concurrency at EVERY cycle residue `r < ii` and EVERY
   functional unit `f < numUnits`: `unitLoadAt spec plan f r ≤ unitCaps[f]`.
4. Exact cyclic SMEM/TMEM liveness capacity at EVERY cycle residue `r < ii`:
   `smemLiveAt spec plan r ≤ smemCap`.
5. Exact per-warp register cap for EVERY warp `w < numWarps`:
   `warpRegUse spec plan w ≤ warpRegCap[w]`.
6. Variable-latency warp isolation: no warp mixes variable-latency and
   fixed-latency operations.
7. Exact integer cost: `claimedCost = ii * 1000 + scheduleLength` (primary: `ii`).
-/

namespace RaceToZero.Families.WarpSpecModuloSchedule

/-- Per-operation hardware resource specification. -/
structure ModuloOpSpec where
  unit : Nat
  duration : Nat
  regs : Nat
  isVarLatency : Bool
  deriving Repr, BEq, DecidableEq

/-- Loop-carried dependence and optional cyclic SMEM/TMEM buffer edge `(src -> dst)`. -/
structure ModuloDepEdge where
  src : Nat
  dst : Nat
  latency : Nat
  distDelta : Nat
  bufSize : Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a cyclic warp-specialized modulo scheduling instance. -/
structure WarpSpecModuloSpec where
  numOps : Nat
  numWarps : Nat
  numUnits : Nat
  unitCaps : List Nat
  smemCap : Nat
  warpRegCap : List Nat
  ops : List ModuloOpSpec
  edges : List ModuloDepEdge
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate cyclic modulo schedule + warp assignment. -/
structure WarpSpecModuloPlan where
  ii : Nat
  starts : List Nat
  warps : List Nat
  deriving Repr, BEq, DecidableEq

/-- Default op placeholder (never reached for valid indices `< numOps`). -/
def defaultOp : ModuloOpSpec :=
  { unit := 0, duration := 1, regs := 0, isVarLatency := false }

/-- Exact number of concurrently active cyclic instances of an interval `[start, start + span)`
    repeated every `ii` cycles, evaluated at steady-state cycle residue `r < ii`. -/
def cyclicMult (start span ii r : Nat) : Nat :=
  if ii == 0 then 0
  else
    let s0 := start % ii
    let offset := (r + ii - s0) % ii
    (span / ii) + (if offset < span % ii then 1 else 0)

/-- Functional-unit occupancy on unit `f` at steady-state cycle residue `r < ii`. -/
def unitLoadAtAux (ops : List ModuloOpSpec) (starts : Array Nat) (ii f r : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 =>
    let rest := unitLoadAtAux ops starts ii f r v
    let op := ops.getD v defaultOp
    if op.unit == f then
      rest + cyclicMult (starts.getD v 0) op.duration ii r
    else rest

def unitLoadAt (spec : WarpSpecModuloSpec) (plan : WarpSpecModuloPlan) (f r : Nat) : Nat :=
  unitLoadAtAux spec.ops plan.starts.toArray plan.ii f r spec.numOps

/-- Cyclic SMEM/TMEM live buffer bytes at steady-state cycle residue `r < ii`. -/
def smemLiveAt (spec : WarpSpecModuloSpec) (plan : WarpSpecModuloPlan) (r : Nat) : Nat :=
  let st := plan.starts.toArray
  spec.edges.foldl (fun acc e =>
    if e.bufSize == 0 then acc
    else
      let su := st.getD e.src 0
      let sv := st.getD e.dst 0
      let span := (sv + e.distDelta * plan.ii) - su
      acc + cyclicMult su span plan.ii r * e.bufSize) 0

/-- Total registers allocated to warp `w`. -/
def warpRegUseAux (ops : List ModuloOpSpec) (warps : Array Nat) (w : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 =>
    let rest := warpRegUseAux ops warps w v
    if warps.getD v 0 == w then
      rest + (ops.getD v defaultOp).regs
    else rest

def warpRegUse (spec : WarpSpecModuloSpec) (plan : WarpSpecModuloPlan) (w : Nat) : Nat :=
  warpRegUseAux spec.ops plan.warps.toArray w spec.numOps

/-- Single-iteration schedule length `max_{v < numOps} (M(v) + duration(v))`. -/
def scheduleLengthAux (ops : List ModuloOpSpec) (starts : Array Nat) : Nat → Nat
  | 0 => 0
  | v + 1 =>
    max (scheduleLengthAux ops starts v)
      (starts.getD v 0 + (ops.getD v defaultOp).duration)

def scheduleLength (spec : WarpSpecModuloSpec) (plan : WarpSpecModuloPlan) : Nat :=
  scheduleLengthAux spec.ops plan.starts.toArray spec.numOps

/-- Exact integer objective: `ii * 1000 + scheduleLength`. -/
def moduloCost (spec : WarpSpecModuloSpec) (plan : WarpSpecModuloPlan) : Nat :=
  plan.ii * 1000 + scheduleLength spec plan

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

/-- Executable pure-core verifier for `WarpSpecModuloSchedule`. -/
def checkWarpSpecModulo
    (spec : WarpSpecModuloSpec)
    (plan : WarpSpecModuloPlan)
    (claimedCost : Nat) : Bool :=
  let st := plan.starts.toArray
  let wp := plan.warps.toArray
  decide (0 < spec.numOps) &&
  decide (0 < spec.numWarps) &&
  decide (0 < spec.numUnits) &&
  (spec.ops.length == spec.numOps) &&
  (spec.unitCaps.length == spec.numUnits) &&
  (spec.warpRegCap.length == spec.numWarps) &&
  spec.ops.all (fun op => decide (op.unit < spec.numUnits) && decide (0 < op.duration)) &&
  spec.edges.all (fun e => decide (e.src < spec.numOps) && decide (e.dst < spec.numOps)) &&
  decide (0 < plan.ii) &&
  (plan.starts.length == spec.numOps) &&
  (plan.warps.length == spec.numOps) &&
  allNat spec.numOps (fun v => decide (wp.getD v 0 < spec.numWarps)) &&
  -- Loop-carried dependence constraints: M(u) + latency <= M(v) + dist_delta * I
  spec.edges.all (fun e =>
    decide (st.getD e.src 0 + e.latency ≤ st.getD e.dst 0 + e.distDelta * plan.ii)) &&
  -- Functional-unit concurrency at every residue r < I and unit f < numUnits
  allNat plan.ii (fun r =>
    allNat spec.numUnits (fun f =>
      decide (unitLoadAt spec plan f r ≤ spec.unitCaps.getD f 0))) &&
  -- Cyclic SMEM/TMEM liveness capacity at every residue r < I
  allNat plan.ii (fun r =>
    decide (smemLiveAt spec plan r ≤ spec.smemCap)) &&
  -- Per-warp register capacity
  allNat spec.numWarps (fun w =>
    decide (warpRegUse spec plan w ≤ spec.warpRegCap.getD w 0)) &&
  -- Variable-latency warp isolation: no warp mixes var-latency and fixed-latency ops
  allNat spec.numOps (fun u =>
    allNat spec.numOps (fun v =>
      if wp.getD u 0 == wp.getD v 0 then
        (spec.ops.getD u defaultOp).isVarLatency == (spec.ops.getD v defaultOp).isVarLatency
      else true)) &&
  -- Exact integer objective
  (moduloCost spec plan == claimedCost) &&
  decide (claimedCost ≤ spec.maxCost)

/-- `scheduleLengthAux` upper-bounds `M(v) + duration(v)` for every `v < k`. -/
private theorem scheduleLengthAux_ge (ops : List ModuloOpSpec) (starts : Array Nat) :
    ∀ k v, v < k →
      starts.getD v 0 + (ops.getD v defaultOp).duration ≤ scheduleLengthAux ops starts k := by
  intro k
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv
    simp only [scheduleLengthAux]
    by_cases hlt : v < k
    · exact Nat.le_trans (ih v hlt) (Nat.le_max_left _ _)
    · have heq : v = k := by omega
      subst heq
      exact Nat.le_max_right _ _

/--
**Master Soundness Theorem (`checkWarpSpecModulo_sound`):**
Whenever `checkWarpSpecModulo spec plan claimedCost = true`, ALL of the following hold:
1. Valid spec & positive initiation interval `0 < plan.ii`, with exact lengths
   `plan.starts.length = spec.numOps`, `plan.warps.length = spec.numOps`, and
   every `warp(v) < spec.numWarps`.
2. Every loop-carried dependence edge `e ∈ spec.edges` satisfies:
   `M(e.src) + e.latency ≤ M(e.dst) + e.distDelta * plan.ii`.
3. Functional-unit concurrency holds at every residue `r < plan.ii` and unit `f < spec.numUnits`:
   `unitLoadAt spec plan f r ≤ spec.unitCaps.getD f 0`.
4. Cyclic SMEM/TMEM liveness capacity holds at every residue `r < plan.ii`:
   `smemLiveAt spec plan r ≤ spec.smemCap`.
5. Per-warp register cap holds for every warp `w < spec.numWarps`:
   `warpRegUse spec plan w ≤ spec.warpRegCap.getD w 0`.
6. Variable-latency warp isolation holds for every pair `u, v < spec.numOps`:
   same assigned warp implies equal `isVarLatency` class.
7. Exact integer cost & schedule-length bound:
   `∀ v < spec.numOps, M(v) + duration(v) ≤ scheduleLength spec plan`,
   `claimedCost = plan.ii * 1000 + scheduleLength spec plan`, and `claimedCost ≤ spec.maxCost`.
-/
theorem checkWarpSpecModulo_sound
    (spec : WarpSpecModuloSpec)
    (plan : WarpSpecModuloPlan)
    (claimedCost : Nat)
    (h : checkWarpSpecModulo spec plan claimedCost = true) :
    0 < spec.numOps ∧
    0 < spec.numWarps ∧
    0 < spec.numUnits ∧
    0 < plan.ii ∧
    plan.starts.length = spec.numOps ∧
    plan.warps.length = spec.numOps ∧
    (∀ v, v < spec.numOps → plan.warps.toArray.getD v 0 < spec.numWarps) ∧
    (∀ e ∈ spec.edges,
      plan.starts.toArray.getD e.src 0 + e.latency ≤
        plan.starts.toArray.getD e.dst 0 + e.distDelta * plan.ii) ∧
    (∀ r, r < plan.ii → ∀ f, f < spec.numUnits →
      unitLoadAt spec plan f r ≤ spec.unitCaps.getD f 0) ∧
    (∀ r, r < plan.ii → smemLiveAt spec plan r ≤ spec.smemCap) ∧
    (∀ w, w < spec.numWarps → warpRegUse spec plan w ≤ spec.warpRegCap.getD w 0) ∧
    (∀ u v, u < spec.numOps → v < spec.numOps →
      plan.warps.toArray.getD u 0 = plan.warps.toArray.getD v 0 →
      (spec.ops.getD u defaultOp).isVarLatency = (spec.ops.getD v defaultOp).isVarLatency) ∧
    (∀ v, v < spec.numOps →
      plan.starts.toArray.getD v 0 + (spec.ops.getD v defaultOp).duration ≤ scheduleLength spec plan) ∧
    claimedCost = plan.ii * 1000 + scheduleLength spec plan ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkWarpSpecModulo at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOps, hWarps⟩, hUnits⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hII⟩, hStLen⟩, hWpLen⟩, hWpBnd⟩, hDeps⟩, hUnitCap⟩, hSmem⟩, hRegs⟩, hIso⟩, hCostEq⟩, hCostMax⟩
  refine ⟨hOps, hWarps, hUnits, hII, hStLen, hWpLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCostMax⟩
  · intro v hv
    exact of_decide_eq_true (allNat_sound spec.numOps _ hWpBnd v hv)
  · intro e he
    exact hDeps e he
  · intro r hr f hf
    have h1 := allNat_sound plan.ii _ hUnitCap r hr
    exact of_decide_eq_true (allNat_sound spec.numUnits _ h1 f hf)
  · intro r hr
    exact of_decide_eq_true (allNat_sound plan.ii _ hSmem r hr)
  · intro w hw
    exact of_decide_eq_true (allNat_sound spec.numWarps _ hRegs w hw)
  · intro u v hu hv hsame
    have h1 := allNat_sound spec.numOps _ hIso u hu
    have h2 := allNat_sound spec.numOps _ h1 v hv
    simp only [hsame, ↓reduceIte, beq_iff_eq] at h2
    exact h2
  · intro v hv
    exact scheduleLengthAux_ge spec.ops plan.starts.toArray spec.numOps v hv
  · unfold moduloCost at hCostEq
    exact hCostEq.symm

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-op producer-consumer cyclic loop (TMA load -> MMA -> Softmax -> Store) on 2 warps, 3 units. -/
private def exModSpec : WarpSpecModuloSpec :=
  { numOps := 4
    numWarps := 2
    numUnits := 3
    unitCaps := [1, 1, 1]
    smemCap := 4
    warpRegCap := [64, 128]
    ops := [
      { unit := 0, duration := 2, regs := 32, isVarLatency := true },   -- 0: TMA
      { unit := 1, duration := 2, regs := 48, isVarLatency := false },  -- 1: MMA
      { unit := 2, duration := 2, regs := 48, isVarLatency := false },  -- 2: Softmax
      { unit := 1, duration := 1, regs := 32, isVarLatency := false }   -- 3: PV MMA
    ]
    edges := [
      { src := 0, dst := 1, latency := 2, distDelta := 0, bufSize := 2 },
      { src := 1, dst := 2, latency := 2, distDelta := 0, bufSize := 1 },
      { src := 2, dst := 3, latency := 2, distDelta := 0, bufSize := 1 },
      { src := 3, dst := 1, latency := 1, distDelta := 1, bufSize := 0 }
    ]
    maxCost := 10000 }

/-- Sequential non-pipelined schedule: II = 7, L = 7 -> cost 7007. -/
private def exModBase : WarpSpecModuloPlan :=
  { ii := 7, starts := [0, 2, 4, 6], warps := [0, 1, 1, 1] }

/-- Pipelined modulo schedule: II = 5, L = 7 -> cost 5007 (unit 1 at residues 2,3 and 1 mod 5). -/
private def exModOpt : WarpSpecModuloPlan :=
  { ii := 5, starts := [0, 2, 4, 6], warps := [0, 1, 1, 1] }

/-- Invalid: mixes variable-latency TMA op 0 onto fixed-latency consumer warp 1. -/
private def exModBadIso : WarpSpecModuloPlan :=
  { ii := 5, starts := [0, 2, 4, 6], warps := [1, 1, 1, 1] }

/-- Invalid: violates loop-carried dependence `3 -> 1` (delta 1, II=2: 6+1 <= 2+2 false). -/
private def exModBadDep : WarpSpecModuloPlan :=
  { ii := 2, starts := [0, 2, 4, 6], warps := [0, 1, 1, 1] }

theorem ex_mod_base_verified : checkWarpSpecModulo exModSpec exModBase 7007 = true := by decide
theorem ex_mod_opt_verified : checkWarpSpecModulo exModSpec exModOpt 5007 = true := by decide
theorem ex_mod_badiso_rejected : checkWarpSpecModulo exModSpec exModBadIso 5007 = false := by decide
theorem ex_mod_baddep_rejected : checkWarpSpecModulo exModSpec exModBadDep 2007 = false := by decide

end RaceToZero.Families.WarpSpecModuloSchedule
