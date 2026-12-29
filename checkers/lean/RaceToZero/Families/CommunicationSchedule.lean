-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 10: Collective Communication Schedules (`CommunicationSchedule`)

General formal checker for Bulk Synchronous Parallel (BSP) multi-rank collective
communication schedules (`AllReduce`, `AllGather`, `ReduceScatter`, `HaloExchange`,
`Broadcast`, hybrid ring/tree/mesh collectives — `P01..P04`, `P06`, `P07`) in
pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom
axioms).

Formal obligations proved here (`checkCommSchedule_sound`):
1. **Topology & edge validity**: every transfer `send u -> v chunk c` or
   `reduce u -> v chunk c` uses a valid directed link `(u, v, cost) ∈ spec.edges`
   with `u < numRanks`, `v < numRanks`, `u ≠ v`, and `c < numChunks`.
2. **Per-round BSP snapshot & port limits**: every round reads `src` from the
   start-of-round snapshot; every rank executes at most `portLimit` sends and at
   most `portLimit` receives per round; `send` is exclusive on `(dst, c)` within
   a round; `reduce` enforces bitwise disjoint masks `(curMask &&& srcMask) = 0`.
3. **Universal algebraic value conservation (`∀ initVals : Nat → Nat → Int`)**:
   inductively proves across all rounds that every `(rank, chunk)` buffer holds
   the exact integer sum `∑_{i : mask.testBit i} initVals i chunk`, and at
   completion every non-zero `targetMasks[r][c]` is matched identically!
4. **Exact α-β latency + bandwidth cost**:
   `spec.alpha * rounds.length + totalTransferCost spec.edges rounds = expectedCost`
   with `rounds.length ≤ spec.maxRounds` and `totalTransfers rounds ≤ spec.maxTransfers`.
-/

namespace RaceToZero.Families.CommunicationSchedule

structure CommEdge where
  src : Nat
  dst : Nat
  cost : Nat
  deriving Repr, BEq, DecidableEq

inductive CommOpKind where
  | send
  | reduce
  deriving Repr, BEq, DecidableEq

structure CommOp where
  kind : CommOpKind
  src : Nat
  dst : Nat
  chunk : Nat
  deriving Repr, BEq, DecidableEq

structure CommSpec where
  numRanks : Nat
  numChunks : Nat
  edges : List CommEdge
  portLimit : Nat
  maxRounds : Nat
  maxTransfers : Nat
  alpha : Nat
  initMasks : List (List Nat)
  targetMasks : List (List Nat)
  deriving Repr, BEq, DecidableEq

abbrev MaskGrid := List (List Nat)
abbrev ValGrid := Nat → Nat → Int

/-- Read `(r, c)` bitmask from a `MaskGrid` (0 if out of bounds). -/
def getMask (grid : MaskGrid) (r c : Nat) : Nat :=
  match grid[r]? with
  | some row => row.getD c 0
  | none => 0

/-- Update entry `idx` of a list with `val`. -/
def setList {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setList xs i v

/-- Update `(r, c)` entry of a `MaskGrid`. -/
def setMask (grid : MaskGrid) (r c : Nat) (m : Nat) : MaskGrid :=
  match grid[r]? with
  | some row => setList grid r (setList row c m)
  | none => grid

/-- Update `(r, c)` entry of a functional `ValGrid`. -/
def setVal (vals : ValGrid) (r c : Nat) (v : Int) : ValGrid :=
  fun r' c' => if r' == r && c' == c then v else vals r' c'

/-- Sum of `initVals k c` over all ranks `0 ≤ k < n` whose bit `k` is set in `mask`. -/
def maskSumAux (initVals : Nat → Nat → Int) (c mask : Nat) : Nat → Int
  | 0 => 0
  | k + 1 =>
    (if Nat.testBit mask k then initVals k c else 0) + maskSumAux initVals c mask k

/-- Exact integer sum represented by bitmask `mask` over ranks `0 .. numRanks - 1`. -/
def maskSum (numRanks : Nat) (initVals : Nat → Nat → Int) (c mask : Nat) : Int :=
  maskSumAux initVals c mask numRanks

/-- Look up the first matching directed link `(u, v)` in `edges`. -/
def lookupEdgeCost (edges : List CommEdge) (u v : Nat) : Option Nat :=
  match edges.find? (fun e => e.src == u && e.dst == v) with
  | some e => some e.cost
  | none => none

/-- Total number of point-to-point transfers across all rounds. -/
def totalTransfers (rounds : List (List CommOp)) : Nat :=
  rounds.foldl (fun acc r => acc + r.length) 0

/-- Sum of edge costs for one round's operations (fails if any edge is missing). -/
def roundTransferCost (edges : List CommEdge) : List CommOp → Option Nat
  | [] => some 0
  | op :: rest =>
    match lookupEdgeCost edges op.src op.dst, roundTransferCost edges rest with
    | some c, some rc => some (c + rc)
    | _, _ => none

/-- Sum of edge costs across all rounds. -/
def totalTransferCost (edges : List CommEdge) : List (List CommOp) → Option Nat
  | [] => some 0
  | r :: rs =>
    match roundTransferCost edges r, totalTransferCost edges rs with
    | some c, some rc => some (c + rc)
    | _, _ => none

/-- Check that every rank sends at most `portLimit` and receives at most `portLimit`
    messages in a single round. -/
def checkRoundPorts (numRanks portLimit : Nat) (ops : List CommOp) : Bool :=
  (List.range numRanks).all (fun r =>
    decide ((ops.filter (fun op => op.src == r)).length ≤ portLimit) &&
    decide ((ops.filter (fun op => op.dst == r)).length ≤ portLimit))

/-- Executable symbolic mask execution of a single round's operations, reading
    source masks from `prevMasks`, enforcing `send` exclusivity and `reduce`
    bitwise mask disjointness, and accumulating cost. -/
def stepRoundOpsMask
    (spec : CommSpec)
    (prevMasks : MaskGrid)
    (curMasks : MaskGrid)
    (sentTargets : List (Nat × Nat))
    (anyTargets : List (Nat × Nat)) :
    List CommOp → Option (MaskGrid × Nat)
  | [] => some (curMasks, 0)
  | op :: rest =>
    if decide (op.src < spec.numRanks) &&
       decide (op.dst < spec.numRanks) &&
       decide (op.src ≠ op.dst) &&
       decide (op.chunk < spec.numChunks) then
      match lookupEdgeCost spec.edges op.src op.dst with
      | none => none
      | some ecost =>
        let srcMask := getMask prevMasks op.src op.chunk
        if srcMask == 0 then none
        else
          let tgt := (op.dst, op.chunk)
          match op.kind with
          | .send =>
            if anyTargets.contains tgt then none
            else
              let nextMasks := setMask curMasks op.dst op.chunk srcMask
              match stepRoundOpsMask spec prevMasks nextMasks (tgt :: sentTargets) (tgt :: anyTargets) rest with
              | none => none
              | some (fm, rc) => some (fm, ecost + rc)
          | .reduce =>
            if sentTargets.contains tgt then none
            else
              let dstMask := getMask curMasks op.dst op.chunk
              if (dstMask &&& srcMask) != 0 then none
              else
                let nextMasks := setMask curMasks op.dst op.chunk (dstMask ||| srcMask)
                match stepRoundOpsMask spec prevMasks nextMasks sentTargets (tgt :: anyTargets) rest with
                | none => none
                | some (fm, rc) => some (fm, ecost + rc)
    else none

/-- Executable concrete BSP execution of a single round's operations on `ValGrid`. -/
def evalRoundOps
    (prevVals : ValGrid)
    (curVals : ValGrid) :
    List CommOp → ValGrid
  | [] => curVals
  | op :: rest =>
    let sv := prevVals op.src op.chunk
    let nextVals :=
      match op.kind with
      | .send => setVal curVals op.dst op.chunk sv
      | .reduce => setVal curVals op.dst op.chunk (curVals op.dst op.chunk + sv)
    evalRoundOps prevVals nextVals rest

/-- Concrete BSP evaluation of an entire multi-round schedule starting from `initVals`. -/
def evalCommSchedule (spec : CommSpec) (initVals : Nat → Nat → Int) (rounds : List (List CommOp)) : ValGrid :=
  let initGrid : ValGrid := fun r c => maskSum spec.numRanks initVals c (getMask spec.initMasks r c)
  rounds.foldl (fun vals ops => evalRoundOps vals vals ops) initGrid

/-- Symbolic mask simulation across all rounds, checking port limits and accumulating
    total transfer bandwidth cost. -/
def simCommRounds (spec : CommSpec) (masks : MaskGrid) : List (List CommOp) → Option (MaskGrid × Nat)
  | [] => some (masks, 0)
  | ops :: rest =>
    if checkRoundPorts spec.numRanks spec.portLimit ops then
      match stepRoundOpsMask spec masks masks [] [] ops with
      | none => none
      | some (nextMasks, rc) =>
        match simCommRounds spec nextMasks rest with
        | none => none
        | some (finalMasks, restCost) => some (finalMasks, rc + restCost)
    else none

/-- Well-formedness check on a `numRanks × numChunks` mask grid. -/
def gridWellFormed (numRanks numChunks : Nat) (grid : MaskGrid) : Bool :=
  (grid.length == numRanks) && grid.all (fun row => row.length == numChunks)

/-- Final delivery check: every non-zero `targetMasks[r][c]` matches `finalMasks[r][c]`. -/
def checkTargetMasks (spec : CommSpec) (finalMasks : MaskGrid) : Bool :=
  (List.range spec.numRanks).all (fun r =>
    (List.range spec.numChunks).all (fun c =>
      let tm := getMask spec.targetMasks r c
      (tm == 0) || (getMask finalMasks r c == tm)))

/-- Master executable checker for `CommunicationSchedule`. -/
def checkCommSchedule
    (spec : CommSpec)
    (rounds : List (List CommOp))
    (expectedCost : Nat) : Bool :=
  gridWellFormed spec.numRanks spec.numChunks spec.initMasks &&
  gridWellFormed spec.numRanks spec.numChunks spec.targetMasks &&
  decide (rounds.length ≤ spec.maxRounds) &&
  decide (totalTransfers rounds ≤ spec.maxTransfers) &&
  match simCommRounds spec spec.initMasks rounds with
  | none => false
  | some (finalMasks, bwCost) =>
    checkTargetMasks spec finalMasks &&
    (spec.alpha * rounds.length + bwCost == expectedCost)

-- ============================================================================
-- Pure Core Lean 4.14.0 Soundness Proofs
-- ============================================================================

private theorem setList_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (setList xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [setList]
    | succ k => simp [setList, ih]

private theorem getElem?_setList_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (setList xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [setList]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [setList, List.getElem?_cons_succ]
      exact ih k (by omega)

private theorem getElem?_setList_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) :
    (setList xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ i' =>
      cases j with
      | zero => simp [setList]
      | succ j' =>
        simp only [setList, List.getElem?_cons_succ]
        exact ih i' j' (by omega)

private theorem getD_eq_of_getElem? (xs : List Nat) (i : Nat) (v : Nat)
    (h : xs[i]? = some v) : xs.getD i 0 = v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.getD_cons_succ]
      exact ih k h

private theorem getD_setList_eq (xs : List Nat) (i : Nat) (v : Nat) (hi : i < xs.length) :
    (setList xs i v).getD i 0 = v :=
  getD_eq_of_getElem? (setList xs i v) i v (getElem?_setList_eq xs i v hi)

private theorem getD_setList_ne (xs : List Nat) (i j : Nat) (v : Nat) (hne : j ≠ i) :
    (setList xs i v).getD j 0 = xs.getD j 0 := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ i' =>
      cases j with
      | zero => simp [setList]
      | succ j' =>
        simp only [setList, List.getD_cons_succ]
        exact ih i' j' (by omega)

private theorem gridWellFormed_setMask (numRanks numChunks : Nat) (grid : MaskGrid)
    (r c m : Nat) (hwf : gridWellFormed numRanks numChunks grid = true) :
    gridWellFormed numRanks numChunks (setMask grid r c m) = true := by
  simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf ⊢
  rcases hwf with ⟨hlen, hrows⟩
  unfold setMask
  cases hgr : grid[r]? with
  | none => exact ⟨hlen, hrows⟩
  | some row =>
    constructor
    · rw [setList_length, hlen]
    · intro row' hmem
      have hsub : ∀ (xs : List (List Nat)) (idx : Nat) (v : List Nat),
          v.length = numChunks → (∀ y ∈ xs, y.length = numChunks) →
          ∀ y ∈ setList xs idx v, y.length = numChunks := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ y hy; cases hy
        | cons x xs ih =>
          intro idx v hv hall y hy
          cases idx with
          | zero =>
            simp only [setList, List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact hv
            · exact hall y (List.mem_cons_of_mem _ hy')
          | succ k =>
            simp only [setList, List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact hall y (List.mem_cons_self _ _)
            · exact ih k v hv (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y hy'
      have hrow_mem : row ∈ grid := by
        have : ∀ (l : List (List Nat)) (i : Nat) (a : List Nat), l[i]? = some a → a ∈ l := by
          intro l; induction l with
          | nil => intro _ _ h; simp at h
          | cons hd tl ih =>
            intro i a h; cases i with
            | zero => simp at h; subst h; exact List.mem_cons_self _ _
            | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
        exact this grid r row hgr
      have hrow_len : (setList row c m).length = numChunks := by
        rw [setList_length]; exact hrows row hrow_mem
      exact hsub grid r (setList row c m) hrow_len hrows row' hmem

private theorem getMask_setMask (numRanks numChunks : Nat) (grid : MaskGrid)
    (r c m r' c' : Nat)
    (hwf : gridWellFormed numRanks numChunks grid = true)
    (hr : r < numRanks) (hc : c < numChunks) :
    getMask (setMask grid r c m) r' c' =
    if r' == r && c' == c then m else getMask grid r' c' := by
  simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨hlen, hrows⟩
  have hr_len : r < grid.length := by omega
  cases hgr : grid[r]? with
  | none =>
    have : grid[r]? = some (grid[r]'hr_len) := List.getElem?_eq_getElem hr_len
    rw [hgr] at this; cases this
  | some row =>
    have hrow_mem : row ∈ grid := by
      have : ∀ (l : List (List Nat)) (i : Nat) (a : List Nat), l[i]? = some a → a ∈ l := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      exact this grid r row hgr
    have hc_len : c < row.length := by have := hrows row hrow_mem; omega
    unfold setMask
    rw [hgr]
    by_cases hreq : r' = r
    · subst hreq
      have hget := getElem?_setList_eq grid r' (setList row c m) hr_len
      unfold getMask
      rw [hget, hgr]
      simp only [beq_self_eq_true, Bool.true_and]
      by_cases hceq : c' = c
      · subst hceq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact getD_setList_eq row c' m hc_len
      · have hcb : (c' == c) = false := by
          cases h : (c' == c)
          · rfl
          · exact absurd (eq_of_beq h) hceq
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        exact getD_setList_ne row c c' m hceq
    · have hrb : (r' == r) = false := by
        cases h : (r' == r)
        · rfl
        · exact absurd (eq_of_beq h) hreq
      simp only [hrb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold getMask
      rw [getElem?_setList_ne grid r r' (setList row c m) hreq]

/-- Disjoint bitmask additivity for `maskSumAux`: if `(m1 &&& m2) = 0`, then
    the sum over `m1 ||| m2` equals the exact sum of the two sub-sums. -/
private theorem maskSumAux_lor_of_disjoint (initVals : Nat → Nat → Int) (c m1 m2 : Nat)
    (hdisj : (m1 &&& m2) = 0) :
    ∀ k, maskSumAux initVals c (m1 ||| m2) k =
         maskSumAux initVals c m1 k + maskSumAux initVals c m2 k := by
  intro k
  induction k with
  | zero => simp [maskSumAux]
  | succ j ih =>
    simp only [maskSumAux, ih]
    have hlor : Nat.testBit (m1 ||| m2) j = (Nat.testBit m1 j || Nat.testBit m2 j) :=
      Nat.testBit_or m1 m2 j
    have hand : (Nat.testBit m1 j && Nat.testBit m2 j) = false := by
      have h1 : Nat.testBit (m1 &&& m2) j = (Nat.testBit m1 j && Nat.testBit m2 j) :=
        Nat.testBit_and m1 m2 j
      rw [hdisj, Nat.zero_testBit] at h1
      exact h1.symm
    rw [hlor]
    cases hb1 : Nat.testBit m1 j <;> cases hb2 : Nat.testBit m2 j
    · simp
    · simp; omega
    · simp; omega
    · rw [hb1, hb2] at hand; simp at hand

theorem maskSum_lor_of_disjoint (numRanks : Nat) (initVals : Nat → Nat → Int) (c m1 m2 : Nat)
    (hdisj : (m1 &&& m2) = 0) :
    maskSum numRanks initVals c (m1 ||| m2) =
    maskSum numRanks initVals c m1 + maskSum numRanks initVals c m2 :=
  maskSumAux_lor_of_disjoint initVals c m1 m2 hdisj numRanks

private theorem stepRoundOpsMask_agree
    (spec : CommSpec) (initVals : Nat → Nat → Int)
    (prevMasks curMasks : MaskGrid)
    (prevVals curVals : ValGrid)
    (sentTargets anyTargets : List (Nat × Nat))
    (ops : List CommOp)
    (hwf_cur : gridWellFormed spec.numRanks spec.numChunks curMasks = true)
    (hprev : ∀ r c, prevVals r c = maskSum spec.numRanks initVals c (getMask prevMasks r c))
    (hcur : ∀ r c, curVals r c = maskSum spec.numRanks initVals c (getMask curMasks r c)) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentTargets anyTargets ops = some (fm, rc) →
      gridWellFormed spec.numRanks spec.numChunks fm = true ∧
      roundTransferCost spec.edges ops = some rc ∧
      (∀ r c, evalRoundOps prevVals curVals ops r c = maskSum spec.numRanks initVals c (getMask fm r c)) := by
  induction ops generalizing curMasks curVals sentTargets anyTargets with
  | nil =>
    intro fm rc hs
    simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨hwf_cur, rfl, hcur⟩
  | cons op rest ih =>
    intro fm rc hs
    simp only [stepRoundOpsMask] at hs
    split at hs
    · rename_i hbnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
      rcases hbnd with ⟨⟨⟨hsrc_lt, hdst_lt⟩, hne⟩, hchk_lt⟩
      cases hedge : lookupEdgeCost spec.edges op.src op.dst with
      | none => rw [hedge] at hs; cases hs
      | some ecost =>
        rw [hedge] at hs
        dsimp only at hs
        split at hs
        · cases hs
        · cases hkind : op.kind with
          | send =>
            rw [hkind] at hs
            dsimp only at hs
            split at hs
            · cases hs
            · cases hsub : stepRoundOpsMask spec prevMasks
                (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk))
                ((op.dst, op.chunk) :: sentTargets) ((op.dst, op.chunk) :: anyTargets) rest with
              | none => rw [hsub] at hs; cases hs
              | some pair =>
                rcases pair with ⟨fm', rc'⟩
                rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                have hwf' := gridWellFormed_setMask spec.numRanks spec.numChunks curMasks
                  op.dst op.chunk (getMask prevMasks op.src op.chunk) hwf_cur
                have hcur' : ∀ r c,
                    setVal curVals op.dst op.chunk (prevVals op.src op.chunk) r c =
                    maskSum spec.numRanks initVals c
                      (getMask (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk)) r c) := by
                  intro r c
                  rw [getMask_setMask spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk (getMask prevMasks op.src op.chunk) r c hwf_cur hdst_lt hchk_lt]
                  unfold setVal
                  by_cases hhit : (r == op.dst && c == op.chunk) = true
                  · rw [hhit]
                    simp only [↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                    rw [hhit.2]
                    exact hprev op.src op.chunk
                  · have hhitf : (r == op.dst && c == op.chunk) = false := by
                      cases h : (r == op.dst && c == op.chunk)
                      · rfl
                      · exact absurd h hhit
                    rw [hhitf]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hcur r c
                obtain ⟨hwf_fm, hrc_rest, heval_rest⟩ :=
                  ih (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk))
                     (setVal curVals op.dst op.chunk (prevVals op.src op.chunk))
                     ((op.dst, op.chunk) :: sentTargets) ((op.dst, op.chunk) :: anyTargets)
                     hwf' hcur' fm' rc' hsub
                refine ⟨hwf_fm, ?_, ?_⟩
                · simp only [roundTransferCost, hedge, hrc_rest]
                · intro r c
                  simp only [evalRoundOps, hkind]
                  exact heval_rest r c
          | reduce =>
            rw [hkind] at hs
            dsimp only at hs
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · rename_i hdisj_not
                have hdisj : (getMask curMasks op.dst op.chunk &&& getMask prevMasks op.src op.chunk) = 0 := by
                  cases h : ((getMask curMasks op.dst op.chunk &&& getMask prevMasks op.src op.chunk) == 0)
                  · exfalso; apply hdisj_not; simp [bne, h]
                  · exact eq_of_beq h
                cases hsub : stepRoundOpsMask spec prevMasks
                  (setMask curMasks op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk))
                  sentTargets ((op.dst, op.chunk) :: anyTargets) rest with
                | none => rw [hsub] at hs; cases hs
                | some pair =>
                  rcases pair with ⟨fm', rc'⟩
                  rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  have hwf' := gridWellFormed_setMask spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk) hwf_cur
                  have hcur' : ∀ r c,
                      setVal curVals op.dst op.chunk (curVals op.dst op.chunk + prevVals op.src op.chunk) r c =
                      maskSum spec.numRanks initVals c
                        (getMask (setMask curMasks op.dst op.chunk
                          (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk)) r c) := by
                    intro r c
                    rw [getMask_setMask spec.numRanks spec.numChunks curMasks
                      op.dst op.chunk
                      (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk)
                      r c hwf_cur hdst_lt hchk_lt]
                    unfold setVal
                    by_cases hhit : (r == op.dst && c == op.chunk) = true
                    · rw [hhit]
                      simp only [↓reduceIte]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                      rw [hhit.2, maskSum_lor_of_disjoint spec.numRanks initVals op.chunk _ _ hdisj]
                      rw [hcur op.dst op.chunk, hprev op.src op.chunk]
                    · have hhitf : (r == op.dst && c == op.chunk) = false := by
                        cases h : (r == op.dst && c == op.chunk)
                        · rfl
                        · exact absurd h hhit
                      rw [hhitf]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact hcur r c
                  obtain ⟨hwf_fm, hrc_rest, heval_rest⟩ :=
                    ih (setMask curMasks op.dst op.chunk
                          (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk))
                       (setVal curVals op.dst op.chunk (curVals op.dst op.chunk + prevVals op.src op.chunk))
                       sentTargets ((op.dst, op.chunk) :: anyTargets)
                       hwf' hcur' fm' rc' hsub
                  refine ⟨hwf_fm, ?_, ?_⟩
                  · simp only [roundTransferCost, hedge, hrc_rest]
                  · intro r c
                    simp only [evalRoundOps, hkind]
                    exact heval_rest r c
    · cases hs

private theorem simCommRounds_agree
    (spec : CommSpec) (initVals : Nat → Nat → Int)
    (masks : MaskGrid) (vals : ValGrid) (rounds : List (List CommOp))
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true)
    (hrel : ∀ r c, vals r c = maskSum spec.numRanks initVals c (getMask masks r c)) :
    ∀ fm bwCost, simCommRounds spec masks rounds = some (fm, bwCost) →
      (∀ ops ∈ rounds, checkRoundPorts spec.numRanks spec.portLimit ops = true) ∧
      totalTransferCost spec.edges rounds = some bwCost ∧
      (∀ r c, rounds.foldl (fun v ops => evalRoundOps v v ops) vals r c =
        maskSum spec.numRanks initVals c (getMask fm r c)) := by
  induction rounds generalizing masks vals with
  | nil =>
    intro fm bwCost hs
    simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨(fun _ h => by cases h), rfl, hrel⟩
  | cons ops rest ih =>
    intro fm bwCost hs
    simp only [simCommRounds] at hs
    split at hs
    · rename_i hports
      cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp only [hstep] at hs; cases hs
      | some pair =>
        rcases pair with ⟨nextMasks, rc⟩
        simp only [hstep] at hs
        cases hrest : simCommRounds spec nextMasks rest with
        | none => simp only [hrest] at hs; cases hs
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨hwf_next, hrc_eq, heval_next⟩ :=
            stepRoundOpsMask_agree spec initVals masks masks vals vals [] [] ops hwf hrel hrel nextMasks rc hstep
          obtain ⟨hports_rest, htc_rest, heval_final⟩ :=
            ih nextMasks (evalRoundOps vals vals ops) hwf_next heval_next fm' restCost hrest
          refine ⟨?_, ?_, ?_⟩
          · intro o ho
            simp only [List.mem_cons] at ho
            rcases ho with rfl | ho'
            · exact hports
            · exact hports_rest o ho'
          · simp only [totalTransferCost, hrc_eq, htc_rest]
          · intro r c
            simp only [List.foldl_cons]
            exact heval_final r c
    · cases hs

/-- **Master Soundness Theorem (`checkCommSchedule_sound`)**:
    Acceptance proves:
    1. `rounds.length ≤ spec.maxRounds` and `totalTransfers rounds ≤ spec.maxTransfers`,
    2. every round satisfies the per-rank send/receive `portLimit`,
    3. every transfer uses a valid link in `spec.edges` with exact total bandwidth
       cost `bwCost` and total α-β cost `spec.alpha * rounds.length + bwCost = expectedCost`, AND
    4. for EVERY initial integer tensor `initVals : Nat → Nat → Int` and every
       `(r, c)` with `targetMasks[r][c] ≠ 0`, concrete BSP execution produces the
       exact algebraic sum `∑_{i ∈ targetMasks[r][c]} initVals i c`! -/
theorem checkCommSchedule_sound
    (spec : CommSpec)
    (rounds : List (List CommOp))
    (expectedCost : Nat)
    (h : checkCommSchedule spec rounds expectedCost = true) :
    rounds.length ≤ spec.maxRounds ∧
    totalTransfers rounds ≤ spec.maxTransfers ∧
    (∀ ops ∈ rounds, checkRoundPorts spec.numRanks spec.portLimit ops = true) ∧
    (∃ bwCost, totalTransferCost spec.edges rounds = some bwCost ∧
      spec.alpha * rounds.length + bwCost = expectedCost) ∧
    (∀ (initVals : Nat → Nat → Int) (r c : Nat),
      r < spec.numRanks → c < spec.numChunks →
      getMask spec.targetMasks r c ≠ 0 →
      evalCommSchedule spec initVals rounds r c =
      maskSum spec.numRanks initVals c (getMask spec.targetMasks r c)) := by
  unfold checkCommSchedule at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hwf_init, _⟩, hmaxR⟩, hmaxT⟩, hsim⟩
  cases hsr : simCommRounds spec spec.initMasks rounds with
  | none => rw [hsr] at hsim; cases hsim
  | some pair =>
    rcases pair with ⟨finalMasks, bwCost⟩
    rw [hsr, Bool.and_eq_true, beq_iff_eq] at hsim
    rcases hsim with ⟨htgt, hcost⟩
    refine ⟨hmaxR, hmaxT, ?_, ?_, ?_⟩
    · have h0 := simCommRounds_agree spec (fun _ _ => 0) spec.initMasks
        (fun r c => maskSum spec.numRanks (fun _ _ => 0) c (getMask spec.initMasks r c))
        rounds hwf_init (fun _ _ => rfl) finalMasks bwCost hsr
      exact h0.1
    · have h0 := simCommRounds_agree spec (fun _ _ => 0) spec.initMasks
        (fun r c => maskSum spec.numRanks (fun _ _ => 0) c (getMask spec.initMasks r c))
        rounds hwf_init (fun _ _ => rfl) finalMasks bwCost hsr
      exact ⟨bwCost, h0.2.1, hcost⟩
    · intro initVals r c hr hc hne0
      have h0 := simCommRounds_agree spec initVals spec.initMasks
        (fun r c => maskSum spec.numRanks initVals c (getMask spec.initMasks r c))
        rounds hwf_init (fun _ _ => rfl) finalMasks bwCost hsr
      have heval := h0.2.2 r c
      simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt
      have hrc := htgt r hr c hc
      rcases hrc with hz | heq
      · exact absurd hz hne0
      · unfold evalCommSchedule
        rw [heval, heq]

end RaceToZero.Families.CommunicationSchedule
