-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.CommunicationSchedule

/-!
# Formal Collective Communication Partition Cut Lower Bounds (`CommCutLowerBound`)

Pure core Lean 4.14.0 declarative lower-bound certificate checker proving exact
α-β latency + bandwidth lower bounds across ALL valid BSP schedules accepted by
`RaceToZero.Families.CommunicationSchedule.checkCommSchedule`.

Four rigorously proved, composable mechanisms in `CommCutCert`:
1. **Balanced Partition Bisection Cut (`sideS`, `inChunks`, `outChunks`,
   `minInEdgeCost`, `minOutEdgeCost`)**: proves that every chunk `c ∈ inChunks`
   whose required bit `k` is absent from all ranks in `sideS` initially must cross
   `sideSᶜ → sideS` on some edge of cost `≥ minInEdgeCost`, and every chunk
   `c ∈ outChunks` crossing `sideS → sideSᶜ` must use some edge of cost
   `≥ minOutEdgeCost`. Crossings across distinct directions and distinct chunks
   are pairwise disjoint, giving `bwCost ≥ |inChunks| * minInEdgeCost + |outChunks| * minOutEdgeCost`.
2. **Per-Rank Ingress Cut (`rankIngress`)**: pairwise distinct `(r, c)` pairs
   where rank `r` initially lacks bit `k` of chunk `c` required by `targetMasks[r][c]`.
   Every `(r, c)` forces a distinct transfer into `r` of cost `≥ minInRankCost r`.
3. **Per-Rank Egress Cut (`rankEgress`)**: pairwise distinct `(r, c)` pairs
   where bit `k` of chunk `c` starts exclusively on rank `r` and is required by
   some rank `t ≠ r`. Every `(r, c)` forces a distinct transfer out of `r` of
   cost `≥ minOutRankCost r`.
4. **Graph-Distance Latency Hop Witness (`hopWitness`)**: proves by induction
   over rounds that if a rank `t` requiring bit `k` of chunk `c` lies outside
   the `d`-hop forward reachability closure of `{r | testBit initMasks[r][c] k}`,
   then `rounds.length > d` (i.e., `minRounds = d + 1 ≤ rounds.length`).

Scope classification: **`full_contract`** (covers ALL valid BSP schedules
accepted by `checkCommSchedule` for ANY `maxRounds`, `maxTransfers`, and
`portLimit`).

ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, standard
axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace RaceToZero.Families.CommCutLowerBound

open RaceToZero.Families.CommunicationSchedule

/-- Crossing witness for a chunk across a rank subset `side`:
    bit `bitIdx` of `chunk` is absent from every rank on `side` initially,
    yet required by `targetRank ∈ side` at completion. -/
structure ChunkCrossWitness where
  chunk : Nat
  targetRank : Nat
  bitIdx : Nat
  deriving Repr, BEq, DecidableEq

/-- Per-rank ingress or egress demand witness `(rank, chunk, bitIdx, targetRank)`.
    For ingress, `targetRank` is ignored (rank itself requires `bitIdx`).
    For egress, `targetRank ≠ rank` requires `bitIdx` which starts only on `rank`. -/
structure RankChunkWitness where
  rank : Nat
  chunk : Nat
  bitIdx : Nat
  targetRank : Nat
  deriving Repr, BEq, DecidableEq

/-- Latency hop witness: after `minRounds - 1` rounds, bit `bitIdx` of `chunk`
    still cannot reach `targetRank` from the initial owner set along `spec.edges`. -/
structure HopWitness where
  chunk : Nat
  bitIdx : Nat
  targetRank : Nat
  minRounds : Nat
  deriving Repr, BEq, DecidableEq

/-- Declarative balanced-partition + ingress/egress + latency cut certificate. -/
structure CommCutCert where
  /-- Rank subset `S ⊆ {0 .. numRanks - 1}` defining the partition `(S, Sᶜ)`. -/
  sideS : List Nat
  /-- Require balanced bisection `| |S| - |Sᶜ| | ≤ 1` when true. -/
  requireBalanced : Bool
  inChunks : List ChunkCrossWitness
  outChunks : List ChunkCrossWitness
  minInEdgeCost : Nat
  minOutEdgeCost : Nat
  rankIngress : List RankChunkWitness
  rankEgress : List RankChunkWitness
  hopWitness : Option HopWitness
  deriving Repr, BEq, DecidableEq

/-- Boolean `Nodup` check on any `BEq` list. -/
def nodupList {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupList xs

/-- Minimum cost of an edge entering rank `r` (0 if no incoming edge exists). -/
def minIncomingEdgeCost (edges : List CommEdge) (r : Nat) : Nat :=
  let inc := edges.filter (fun e => e.dst == r)
  match inc with
  | [] => 0
  | e0 :: rest => rest.foldl (fun acc e => Nat.min acc e.cost) e0.cost

/-- Minimum cost of an edge leaving rank `r` (0 if no outgoing edge exists). -/
def minOutgoingEdgeCost (edges : List CommEdge) (r : Nat) : Nat :=
  let out := edges.filter (fun e => e.src == r)
  match out with
  | [] => 0
  | e0 :: rest => rest.foldl (fun acc e => Nat.min acc e.cost) e0.cost

/-- Sum of `minIncomingEdgeCost` over `rankIngress` witnesses. -/
def ingressCostSum (edges : List CommEdge) : List RankChunkWitness → Nat
  | [] => 0
  | w :: ws => minIncomingEdgeCost edges w.rank + ingressCostSum edges ws

/-- Sum of `minOutgoingEdgeCost` over `rankEgress` witnesses. -/
def egressCostSum (edges : List CommEdge) : List RankChunkWitness → Nat
  | [] => 0
  | w :: ws => minOutgoingEdgeCost edges w.rank + egressCostSum edges ws

/-- Forward-expand a set of reached ranks by 1 hop along `spec.edges`. -/
def expandOneHop (spec : CommSpec) (reached : List Nat) : List Nat :=
  (List.range spec.numRanks).filter (fun v =>
    reached.contains v ||
    spec.edges.any (fun e => (e.dst == v) && reached.contains e.src))

/-- Ranks reachable in at most `steps` hops from `init`. -/
def expandHops (spec : CommSpec) (init : List Nat) : Nat → List Nat
  | 0 => init
  | k + 1 => expandOneHop spec (expandHops spec init k)

/-- Initial ranks holding bit `bitIdx` of `chunk`. -/
def initOwners (spec : CommSpec) (chunk bitIdx : Nat) : List Nat :=
  (List.range spec.numRanks).filter (fun r => Nat.testBit (getMask spec.initMasks r chunk) bitIdx)

/-- Check that `side` is a valid non-empty proper subset of `{0 .. numRanks - 1}`. -/
def validSide (spec : CommSpec) (side : List Nat) (requireBalanced : Bool) : Bool :=
  nodupList side &&
  side.all (fun r => decide (r < spec.numRanks)) &&
  if requireBalanced then
    decide (1 ≤ side.length) &&
    decide (side.length < spec.numRanks) &&
    decide (2 * side.length ≤ spec.numRanks + 1) &&
    decide (spec.numRanks ≤ 2 * side.length + 1)
  else true

/-- Check one crossing witness into `side` (absent from all `r ∈ side`, required by `targetRank ∈ side`). -/
def checkCrossIn (spec : CommSpec) (side : List Nat) (w : ChunkCrossWitness) : Bool :=
  decide (w.chunk < spec.numChunks) &&
  decide (w.targetRank < spec.numRanks) &&
  decide (w.bitIdx < spec.numRanks) &&
  side.contains w.targetRank &&
  (getMask spec.targetMasks w.targetRank w.chunk != 0) &&
  Nat.testBit (getMask spec.targetMasks w.targetRank w.chunk) w.bitIdx &&
  side.all (fun r => !Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx)

/-- Check one crossing witness out of `side` (absent from all `r ∉ side`, required by `targetRank ∉ side`). -/
def checkCrossOut (spec : CommSpec) (side : List Nat) (w : ChunkCrossWitness) : Bool :=
  decide (w.chunk < spec.numChunks) &&
  decide (w.targetRank < spec.numRanks) &&
  decide (w.bitIdx < spec.numRanks) &&
  !side.contains w.targetRank &&
  (getMask spec.targetMasks w.targetRank w.chunk != 0) &&
  Nat.testBit (getMask spec.targetMasks w.targetRank w.chunk) w.bitIdx &&
  (List.range spec.numRanks).all (fun r =>
    side.contains r || !Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx)

/-- Check one per-rank ingress witness. -/
def checkIngressWitness (spec : CommSpec) (w : RankChunkWitness) : Bool :=
  decide (w.rank < spec.numRanks) &&
  decide (w.chunk < spec.numChunks) &&
  decide (w.bitIdx < spec.numRanks) &&
  (getMask spec.targetMasks w.rank w.chunk != 0) &&
  Nat.testBit (getMask spec.targetMasks w.rank w.chunk) w.bitIdx &&
  !Nat.testBit (getMask spec.initMasks w.rank w.chunk) w.bitIdx

/-- Check one per-rank egress witness. -/
def checkEgressWitness (spec : CommSpec) (w : RankChunkWitness) : Bool :=
  decide (w.rank < spec.numRanks) &&
  decide (w.chunk < spec.numChunks) &&
  decide (w.bitIdx < spec.numRanks) &&
  decide (w.targetRank < spec.numRanks) &&
  decide (w.targetRank ≠ w.rank) &&
  (getMask spec.targetMasks w.targetRank w.chunk != 0) &&
  Nat.testBit (getMask spec.targetMasks w.targetRank w.chunk) w.bitIdx &&
  (List.range spec.numRanks).all (fun r =>
    (r == w.rank) || !Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx)

/-- Check the hop-distance latency witness. -/
def checkHopWitness (spec : CommSpec) (hw : HopWitness) : Bool :=
  decide (1 ≤ hw.minRounds) &&
  decide (hw.minRounds ≤ spec.numRanks) &&
  decide (hw.chunk < spec.numChunks) &&
  decide (hw.bitIdx < spec.numRanks) &&
  decide (hw.targetRank < spec.numRanks) &&
  (getMask spec.targetMasks hw.targetRank hw.chunk != 0) &&
  Nat.testBit (getMask spec.targetMasks hw.targetRank hw.chunk) hw.bitIdx &&
  !(expandHops spec (initOwners spec hw.chunk hw.bitIdx) (hw.minRounds - 1)).contains hw.targetRank

/-- Implied bandwidth lower bound from a verified `CommCutCert`. -/
def certBwLB (spec : CommSpec) (cert : CommCutCert) : Nat :=
  let bisectionLB :=
    cert.inChunks.length * cert.minInEdgeCost +
    cert.outChunks.length * cert.minOutEdgeCost
  let ingLB := ingressCostSum spec.edges cert.rankIngress
  let egLB := egressCostSum spec.edges cert.rankEgress
  Nat.max bisectionLB (Nat.max ingLB egLB)

/-- Implied round (latency) lower bound from a verified `CommCutCert`. -/
def certRoundLB (cert : CommCutCert) : Nat :=
  match cert.hopWitness with
  | none => 0
  | some hw => hw.minRounds

/-- Implied total α-β lower bound from a verified `CommCutCert`. -/
def certTotalLB (spec : CommSpec) (cert : CommCutCert) : Nat :=
  spec.alpha * certRoundLB cert + certBwLB spec cert

/-- Master decidable checker for `CommCutCert`. -/
def checkCommCutCert (spec : CommSpec) (cert : CommCutCert) (expectedLB : Nat) : Bool :=
  gridWellFormed spec.numRanks spec.numChunks spec.initMasks &&
  gridWellFormed spec.numRanks spec.numChunks spec.targetMasks &&
  validSide spec cert.sideS cert.requireBalanced &&
  nodupList (cert.inChunks.map (fun w => w.chunk)) &&
  nodupList (cert.outChunks.map (fun w => w.chunk)) &&
  cert.inChunks.all (fun w => checkCrossIn spec cert.sideS w) &&
  cert.outChunks.all (fun w => checkCrossOut spec cert.sideS w) &&
  spec.edges.all (fun e =>
    if !cert.sideS.contains e.src && cert.sideS.contains e.dst then
      decide (cert.minInEdgeCost ≤ e.cost)
    else true) &&
  spec.edges.all (fun e =>
    if cert.sideS.contains e.src && !cert.sideS.contains e.dst then
      decide (cert.minOutEdgeCost ≤ e.cost)
    else true) &&
  nodupList (cert.rankIngress.map (fun w => (w.rank, w.chunk))) &&
  cert.rankIngress.all (fun w => checkIngressWitness spec w) &&
  nodupList (cert.rankEgress.map (fun w => (w.rank, w.chunk))) &&
  cert.rankEgress.all (fun w => checkEgressWitness spec w) &&
  (match cert.hopWitness with
   | none => true
   | some hw => checkHopWitness spec hw) &&
  decide (expectedLB ≤ certTotalLB spec cert)

-- ============================================================================
-- Helper Lemmas
-- ============================================================================

private theorem contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (a == x)
    · have hne : a ≠ x := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [hne, false_or]
      exact ih
    · have heq : a = x := eq_of_beq h
      simp [heq]

private theorem nodup_getElem_eq {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega : j' < xs.length)) hnot
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < xs.length)) hnot
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd' (by simp at hi; omega) (by simp at hj; omega) heq
        omega

private theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact absurd (eq_of_beq hb) h

private theorem bool_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

private theorem nodupList_sound {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : nodupList xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupList, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hin => by
      have := (contains_iff_mem xs x).mpr hin
      rw [this] at h; cases h.1
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

private theorem foldl_min_le_mem (edges : List CommEdge) (init : Nat) (e : CommEdge)
    (hmem : e ∈ edges) :
    edges.foldl (fun acc x => Nat.min acc x.cost) init ≤ e.cost := by
  induction edges generalizing init with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hmono : ∀ (l : List CommEdge) (a : Nat),
          l.foldl (fun acc x => Nat.min acc x.cost) a ≤ a := by
        intro l; induction l with
        | nil => intro _; exact Nat.le_refl _
        | cons x xs ihx =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (ihx (Nat.min a x.cost)) (Nat.min_le_left _ _)
      exact Nat.le_trans (hmono tl (Nat.min init e.cost)) (Nat.min_le_right _ _)
    · exact ih (Nat.min init hd.cost) hrest

private theorem minIncomingEdgeCost_le (edges : List CommEdge) (e : CommEdge)
    (hmem : e ∈ edges) :
    minIncomingEdgeCost edges e.dst ≤ e.cost := by
  unfold minIncomingEdgeCost
  have hin : e ∈ edges.filter (fun x => x.dst == e.dst) :=
    List.mem_filter.mpr ⟨hmem, beq_self_eq_true e.dst⟩
  cases hf : edges.filter (fun x => x.dst == e.dst) with
  | nil => rw [hf] at hin; cases hin
  | cons e0 rest =>
    rw [hf] at hin
    rcases List.mem_cons.mp hin with rfl | hrest
    · have hmono : ∀ (l : List CommEdge) (a : Nat),
          l.foldl (fun acc x => Nat.min acc x.cost) a ≤ a := by
        intro l; induction l with
        | nil => intro _; exact Nat.le_refl _
        | cons x xs ihx =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (ihx (Nat.min a x.cost)) (Nat.min_le_left _ _)
      exact hmono rest e.cost
    · exact foldl_min_le_mem rest e0.cost e hrest

private theorem minOutgoingEdgeCost_le (edges : List CommEdge) (e : CommEdge)
    (hmem : e ∈ edges) :
    minOutgoingEdgeCost edges e.src ≤ e.cost := by
  unfold minOutgoingEdgeCost
  have hin : e ∈ edges.filter (fun x => x.src == e.src) :=
    List.mem_filter.mpr ⟨hmem, beq_self_eq_true e.src⟩
  cases hf : edges.filter (fun x => x.src == e.src) with
  | nil => rw [hf] at hin; cases hin
  | cons e0 rest =>
    rw [hf] at hin
    rcases List.mem_cons.mp hin with rfl | hrest
    · have hmono : ∀ (l : List CommEdge) (a : Nat),
          l.foldl (fun acc x => Nat.min acc x.cost) a ≤ a := by
        intro l; induction l with
        | nil => intro _; exact Nat.le_refl _
        | cons x xs ihx =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (ihx (Nat.min a x.cost)) (Nat.min_le_left _ _)
      exact hmono rest e.cost
    · exact foldl_min_le_mem rest e0.cost e hrest

private theorem lookupEdgeCost_mem (edges : List CommEdge) (u v c : Nat)
    (h : lookupEdgeCost edges u v = some c) :
    ∃ e ∈ edges, e.src = u ∧ e.dst = v ∧ e.cost = c := by
  unfold lookupEdgeCost at h
  cases hf : edges.find? (fun e => e.src == u && e.dst == v) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨e, hmem, hp.1, hp.2, h⟩

-- Reuse exact mask-grid lemmas matching `CommunicationSchedule.lean`
private theorem setList_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (setList xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i <;> simp [setList, ih]

private theorem getElem?_setList_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) : (setList xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => simp [setList]
    | succ k => simp only [List.length_cons] at hi; simpa [setList] using ih k (by omega)

private theorem getElem?_setList_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) : (setList xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => cases j with | zero => exact absurd rfl hne | succ _ => rfl
    | succ i' =>
      cases j with
      | zero => simp [setList]
      | succ j' => simpa [setList] using ih i' j' (by omega)

private theorem getD_eq_of_getElem? (xs : List Nat) (i v : Nat) (h : xs[i]? = some v) :
    xs.getD i 0 = v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ _ ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ k => exact ih k (by simpa using h)

private theorem getD_setList_ne (xs : List Nat) (i j v : Nat) (hne : j ≠ i) :
    (setList xs i v).getD j 0 = xs.getD j 0 := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => cases j with | zero => exact absurd rfl hne | succ _ => rfl
    | succ i' =>
      cases j with
      | zero => simp [setList]
      | succ j' => simpa [setList] using ih i' j' (by omega)

private theorem gridWellFormed_setMask' (numRanks numChunks : Nat) (grid : MaskGrid)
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
        intro xs; induction xs with
        | nil => intro _ _ _ _ y hy; cases hy
        | cons x xs ih =>
          intro idx v hv hall y hy
          cases idx with
          | zero =>
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hv
            · exact hall y (List.mem_cons_of_mem _ hy')
          | succ k =>
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hall y (List.mem_cons_self _ _)
            · exact ih k v hv (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y hy'
      have hrow_mem : row ∈ grid := by
        have : ∀ (l : List (List Nat)) (i : Nat) (a : List Nat), l[i]? = some a → a ∈ l := by
          intro l; induction l with
          | nil => intro _ _ h; simp at h
          | cons _ _ ih =>
            intro i a h; cases i with
            | zero => simp at h; subst h; exact List.mem_cons_self _ _
            | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
        exact this grid r row hgr
      exact hsub grid r (setList row c m) (by rw [setList_length]; exact hrows row hrow_mem) hrows row' hmem

private theorem getMask_setMask' (numRanks numChunks : Nat) (grid : MaskGrid)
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
        | cons _ _ ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      exact this grid r row hgr
    have hc_len : c < row.length := by have := hrows row hrow_mem; omega
    unfold setMask; rw [hgr]
    by_cases hreq : r' = r
    · subst hreq
      unfold getMask; rw [getElem?_setList_eq grid r' (setList row c m) hr_len, hgr]
      simp only [beq_self_eq_true, Bool.true_and]
      by_cases hceq : c' = c
      · subst hceq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact getD_eq_of_getElem? (setList row c' m) c' m (getElem?_setList_eq row c' m hc_len)
      · have hcb : (c' == c) = false := beq_false_of_ne hceq
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        exact getD_setList_ne row c c' m hceq
    · have hrb : (r' == r) = false := beq_false_of_ne hreq
      simp only [hrb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold getMask
      rw [getElem?_setList_ne grid r r' (setList row c m) hreq]

-- ============================================================================
-- Part 1: Bit-Crossing Preservation Across `stepRoundOpsMask` & `simCommRounds`
-- ============================================================================

private theorem stepRoundOpsMask_preserves_zero_bit
    (spec : CommSpec) (prevMasks curMasks : MaskGrid)
    (sentT anyT : List (Nat × Nat)) (ops : List CommOp)
    (pred : Nat → Bool) (c k : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks curMasks = true)
    (hprev : ∀ r, pred r = true → Nat.testBit (getMask prevMasks r c) k = false)
    (hcur : ∀ r, pred r = true → Nat.testBit (getMask curMasks r c) k = false)
    (hnoCross : ∀ op ∈ ops, !(op.chunk == c && !pred op.src && pred op.dst) = true) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentT anyT ops = some (fm, rc) →
      gridWellFormed spec.numRanks spec.numChunks fm = true ∧
      (∀ r, pred r = true → Nat.testBit (getMask fm r c) k = false) := by
  induction ops generalizing curMasks sentT anyT with
  | nil =>
    intro fm rc hs
    simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨hwf, hcur⟩
  | cons op rest ih =>
    intro fm rc hs
    have hop_nc := hnoCross op (List.mem_cons_self _ _)
    have hrest_nc : ∀ o ∈ rest, !(o.chunk == c && !pred o.src && pred o.dst) = true :=
      fun o ho => hnoCross o (List.mem_cons_of_mem _ ho)
    simp only [stepRoundOpsMask] at hs
    split at hs
    · rename_i hbnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
      rcases hbnd with ⟨⟨⟨_, hdst_lt⟩, _⟩, hchk_lt⟩
      cases hedge : lookupEdgeCost spec.edges op.src op.dst with
      | none => rw [hedge] at hs; cases hs
      | some ecost =>
        rw [hedge] at hs; dsimp only at hs
        split at hs
        · cases hs
        · cases hkind : op.kind with
          | send =>
            rw [hkind] at hs; dsimp only at hs
            split at hs
            · cases hs
            · cases hsub : stepRoundOpsMask spec prevMasks
                (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk))
                ((op.dst, op.chunk) :: sentT) ((op.dst, op.chunk) :: anyT) rest with
              | none => rw [hsub] at hs; cases hs
              | some pair =>
                rcases pair with ⟨fm', rc'⟩
                rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks
                  op.dst op.chunk (getMask prevMasks op.src op.chunk) hwf
                have hcur' : ∀ r, pred r = true →
                    Nat.testBit (getMask (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk)) r c) k = false := by
                  intro r hpr
                  rw [getMask_setMask' spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk _ r c hwf hdst_lt hchk_lt]
                  by_cases hhit : (r == op.dst && c == op.chunk) = true
                  · simp only [hhit, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                    have hps : pred op.src = true := by
                      cases hs' : pred op.src
                      · exfalso
                        rw [hhit.2, beq_self_eq_true, hs', ← hhit.1, hpr] at hop_nc
                        simp at hop_nc
                      · rfl
                    rw [← hhit.2]
                    exact hprev op.src hps
                  · have hf : (r == op.dst && c == op.chunk) = false := bool_false_of_not_true hhit
                    simp only [hf, Bool.false_eq_true, ↓reduceIte]
                    exact hcur r hpr
                exact ih _ _ _ hwf' hcur' hrest_nc fm' rc' hsub
          | reduce =>
            rw [hkind] at hs; dsimp only at hs
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · cases hsub : stepRoundOpsMask spec prevMasks
                  (setMask curMasks op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk))
                  sentT ((op.dst, op.chunk) :: anyT) rest with
                | none => rw [hsub] at hs; cases hs
                | some pair =>
                  rcases pair with ⟨fm', rc'⟩
                  rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk) hwf
                  have hcur' : ∀ r, pred r = true →
                      Nat.testBit (getMask (setMask curMasks op.dst op.chunk
                        (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk)) r c) k = false := by
                    intro r hpr
                    rw [getMask_setMask' spec.numRanks spec.numChunks curMasks
                      op.dst op.chunk _ r c hwf hdst_lt hchk_lt]
                    by_cases hhit : (r == op.dst && c == op.chunk) = true
                    · simp only [hhit, ↓reduceIte, Nat.testBit_or]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                      have hps : pred op.src = true := by
                        cases hs' : pred op.src
                        · exfalso
                          rw [hhit.2, beq_self_eq_true, hs', ← hhit.1, hpr] at hop_nc
                          simp at hop_nc
                        · rfl
                      have h1 := hcur r hpr
                      have h2 := hprev op.src hps
                      rw [hhit.1, hhit.2] at h1
                      rw [← hhit.2] at h1 ⊢
                      rw [h1, h2]; rfl
                    · have hf : (r == op.dst && c == op.chunk) = false := bool_false_of_not_true hhit
                      simp only [hf, Bool.false_eq_true, ↓reduceIte]
                      exact hcur r hpr
                  exact ih _ _ _ hwf' hcur' hrest_nc fm' rc' hsub
    · cases hs

private theorem simCommRounds_exists_crossing
    (spec : CommSpec) (masks : MaskGrid) (rounds : List (List CommOp))
    (pred : Nat → Bool) (c k targetRank : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true)
    (hinit : ∀ r, pred r = true → Nat.testBit (getMask masks r c) k = false)
    (htgt_in : pred targetRank = true) :
    ∀ fm bwCost, simCommRounds spec masks rounds = some (fm, bwCost) →
      Nat.testBit (getMask fm targetRank c) k = true →
      ∃ ops ∈ rounds, ∃ op ∈ ops,
        op.chunk = c ∧ pred op.src = false ∧ pred op.dst = true ∧
        ∃ ecost, lookupEdgeCost spec.edges op.src op.dst = some ecost := by
  have hno_cross_pres : ∀ (ms : MaskGrid) (rs : List (List CommOp)) (fm : MaskGrid) (bw : Nat),
      gridWellFormed spec.numRanks spec.numChunks ms = true →
      (∀ r, pred r = true → Nat.testBit (getMask ms r c) k = false) →
      simCommRounds spec ms rs = some (fm, bw) →
      (∀ ops ∈ rs, ∀ op ∈ ops, !(op.chunk == c && !pred op.src && pred op.dst) = true) →
      ∀ r, pred r = true → Nat.testBit (getMask fm r c) k = false := by
    intro ms rs
    induction rs generalizing ms with
    | nil =>
      intro fm bw _ hi hs _
      simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact hi
    | cons ops rest ih =>
      intro fm bw hwf0 hi hs hnc
      simp only [simCommRounds] at hs
      split at hs
      · cases hstep : stepRoundOpsMask spec ms ms [] [] ops with
        | none => simp only [hstep] at hs; cases hs
        | some pair =>
          rcases pair with ⟨ms', rc⟩
          simp only [hstep] at hs
          cases hsr : simCommRounds spec ms' rest with
          | none => simp only [hsr] at hs; cases hs
          | some pair2 =>
            rcases pair2 with ⟨fm', restC⟩
            simp only [hsr, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            obtain ⟨hwf', hi'⟩ := stepRoundOpsMask_preserves_zero_bit spec ms ms [] [] ops pred c k
              hwf0 hi hi (hnc ops (List.mem_cons_self _ _)) ms' rc hstep
            exact ih ms' fm' restC hwf' hi' hsr (fun o ho => hnc o (List.mem_cons_of_mem _ ho))
      · cases hs
  -- Extract edge validity for every executed op
  have hop_edge_valid : ∀ (ms : MaskGrid) (ops : List CommOp) (fm : MaskGrid) (rc : Nat),
      stepRoundOpsMask spec ms ms [] [] ops = some (fm, rc) →
      ∀ op ∈ ops, ∃ ec, lookupEdgeCost spec.edges op.src op.dst = some ec := by
    have hgen : ∀ (pm cm : MaskGrid) (sT aT : List (Nat × Nat)) (ops : List CommOp)
        (fm : MaskGrid) (rc : Nat),
        stepRoundOpsMask spec pm cm sT aT ops = some (fm, rc) →
        ∀ op ∈ ops, ∃ ec, lookupEdgeCost spec.edges op.src op.dst = some ec := by
      intro pm cm sT aT ops
      induction ops generalizing cm sT aT with
      | nil => intro _ _ _ op ho; cases ho
      | cons o rest ih =>
        intro fm rc hs op ho
        simp only [stepRoundOpsMask] at hs
        split at hs
        · cases hed : lookupEdgeCost spec.edges o.src o.dst with
          | none => rw [hed] at hs; cases hs
          | some ec =>
            rw [hed] at hs; dsimp only at hs
            split at hs
            · cases hs
            · cases hkd : o.kind with
              | send =>
                rw [hkd] at hs; dsimp only at hs
                split at hs
                · cases hs
                · cases hsub : stepRoundOpsMask spec pm _ _ _ rest with
                  | none => rw [hsub] at hs; cases hs
                  | some pr =>
                    rcases List.mem_cons.mp ho with rfl | hr
                    · exact ⟨ec, hed⟩
                    · exact ih _ _ _ pr.1 pr.2 hsub op hr
              | reduce =>
                rw [hkd] at hs; dsimp only at hs
                split at hs
                · cases hs
                · split at hs
                  · cases hs
                  · cases hsub : stepRoundOpsMask spec pm _ _ _ rest with
                    | none => rw [hsub] at hs; cases hs
                    | some pr =>
                      rcases List.mem_cons.mp ho with rfl | hr
                      · exact ⟨ec, hed⟩
                      · exact ih _ _ _ pr.1 pr.2 hsub op hr
        · cases hs
    intro ms ops fm rc hs op ho; exact hgen ms ms [] [] ops fm rc hs op ho
  intro fm bwCost hsim htgt_bit
  -- Find the crossing op by contradiction (classical over finite `rounds`)
  apply Classical.byContradiction
  intro hno
  have hall_nc : ∀ ops ∈ rounds, ∀ op ∈ ops, !(op.chunk == c && !pred op.src && pred op.dst) = true := by
    intro ops hops op hop
    cases hchk : (op.chunk == c && !pred op.src && pred op.dst)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
      rcases hchk with ⟨⟨hcc, hns⟩, hpd⟩
      -- Get edge existence from hsim
      have hget : ∀ (ms : MaskGrid) (rs : List (List CommOp)) (fm' : MaskGrid) (bw' : Nat),
          simCommRounds spec ms rs = some (fm', bw') →
          ∀ os ∈ rs, ∀ o ∈ os, ∃ ec, lookupEdgeCost spec.edges o.src o.dst = some ec := by
        intro ms rs; induction rs generalizing ms with
        | nil => intro _ _ _ os hos; cases hos
        | cons hd tl iht =>
          intro fm' bw' hs' os hos o ho'
          simp only [simCommRounds] at hs'
          split at hs'
          · cases hst : stepRoundOpsMask spec ms ms [] [] hd with
            | none => simp only [hst] at hs'; cases hs'
            | some pr =>
              simp only [hst] at hs'
              cases htl : simCommRounds spec pr.1 tl with
              | none => simp only [htl] at hs'; cases hs'
              | some pr2 =>
                rcases List.mem_cons.mp hos with rfl | hrest
                · exact hop_edge_valid ms os pr.1 pr.2 hst o ho'
                · exact iht pr.1 pr2.1 pr2.2 htl os hrest o ho'
          · cases hs'
      exact hno ⟨ops, hops, op, hop, hcc, hns, hpd, hget masks rounds fm bwCost hsim ops hops op hop⟩
  have hzero := hno_cross_pres masks rounds fm bwCost hwf hinit hsim hall_nc targetRank htgt_in
  rw [htgt_bit] at hzero; cases hzero

-- ============================================================================
-- Part 2: Disjoint Transfer Cost Lower-Bound Accounting
-- ============================================================================

/-- Flatten all rounds into a single list of `(op, edgeCost)` pairs. -/
private def flattenOpsCosts (edges : List CommEdge) (rounds : List (List CommOp)) : List (CommOp × Nat) :=
  rounds.flatMap (fun ops => ops.filterMap (fun op =>
    match lookupEdgeCost edges op.src op.dst with
    | some c => some (op, c)
    | none => none))

private theorem flattenOpsCosts_sum_eq (edges : List CommEdge) (rounds : List (List CommOp)) (bw : Nat)
    (htc : totalTransferCost edges rounds = some bw) :
    (flattenOpsCosts edges rounds).foldl (fun acc p => acc + p.2) 0 = bw := by
  have hfold_add : ∀ (l : List (CommOp × Nat)) (init : Nat),
      l.foldl (fun acc p => acc + p.2) init = init + l.foldl (fun acc p => acc + p.2) 0 := by
    intro l; induction l with
    | nil => intro init; simp
    | cons p rest ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + p.2), ih p.2]; omega
  have hround : ∀ (ops : List CommOp) (rc : Nat),
      roundTransferCost edges ops = some rc →
      (ops.filterMap (fun op =>
        match lookupEdgeCost edges op.src op.dst with
        | some c => some (op, c)
        | none => none)).foldl (fun acc p => acc + p.2) 0 = rc := by
    intro ops; induction ops with
    | nil => intro rc h; simp [roundTransferCost] at h; subst h; rfl
    | cons op rest ih =>
      intro rc h; simp only [roundTransferCost] at h
      cases he : lookupEdgeCost edges op.src op.dst with
      | none => rw [he] at h; cases h
      | some c =>
        cases hr : roundTransferCost edges rest with
        | none => rw [he, hr] at h; cases h
        | some rc' =>
          rw [he, hr, Option.some.injEq] at h; subst h
          simp only [List.filterMap_cons, he, List.foldl_cons, Nat.zero_add]
          rw [hfold_add, ih rc' hr]
  induction rounds generalizing bw with
  | nil => simp [totalTransferCost] at htc; subst htc; rfl
  | cons ops rest ih =>
    simp only [totalTransferCost] at htc
    cases hr : roundTransferCost edges ops with
    | none => rw [hr] at htc; cases htc
    | some c =>
      cases htr : totalTransferCost edges rest with
      | none => rw [hr, htr] at htc; cases htc
      | some rc =>
        rw [hr, htr, Option.some.injEq] at htc; subst htc
        simp only [flattenOpsCosts, List.flatMap_cons, List.foldl_append]
        rw [hfold_add]
        have h1 := hround ops c hr
        have h2 := ih rc htr
        unfold flattenOpsCosts at h2
        rw [h1, h2]

private theorem flattenOpsCosts_mem (edges : List CommEdge) (rounds : List (List CommOp))
    (ops : List CommOp) (op : CommOp) (ec : Nat)
    (hops : ops ∈ rounds) (hop : op ∈ ops) (he : lookupEdgeCost edges op.src op.dst = some ec) :
    (op, ec) ∈ flattenOpsCosts edges rounds := by
  unfold flattenOpsCosts
  refine List.mem_flatMap.mpr ⟨ops, hops, ?_⟩
  refine List.mem_filterMap.mpr ⟨op, hop, ?_⟩
  simp [he]

private def eraseFirstPair (l : List (CommOp × Nat)) (p : CommOp × Nat) : List (CommOp × Nat) :=
  match l with
  | [] => []
  | hd :: tl => if hd = p then tl else hd :: eraseFirstPair tl p

/-- Sum lower bound from pairwise-disjoint predicate demands `(pred, minCost)`. -/
private theorem sum_disjoint_demands_le (pairs : List (CommOp × Nat))
    (demands : List ((CommOp → Bool) × Nat))
    (hdisj : ∀ (i j : Nat) (hi : i < demands.length) (hj : j < demands.length), i ≠ j →
      ∀ op, !((demands[i]'hi).1 op && (demands[j]'hj).1 op) = true)
    (hhit : ∀ d ∈ demands, ∃ p ∈ pairs, d.1 p.1 = true ∧ d.2 ≤ p.2) :
    demands.foldl (fun acc d => acc + d.2) 0 ≤ pairs.foldl (fun acc p => acc + p.2) 0 := by
  have hfold_add : ∀ {α : Type} (l : List α) (f : α → Nat) (init : Nat),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
    intro α l f; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]; omega
  have hmem_eraseFirst : ∀ (l : List (CommOp × Nat)) (p q : CommOp × Nat),
      q ∈ l → q ≠ p → q ∈ eraseFirstPair l p := by
    intro l p q hq hne; induction l with
    | nil => cases hq
    | cons hd tl ih =>
      unfold eraseFirstPair
      by_cases hhe : hd = p
      · subst hhe
        simp only [↓reduceIte]
        rcases List.mem_cons.mp hq with rfl | hr
        · exact absurd rfl hne
        · exact hr
      · simp only [hhe, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.mp hq with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (ih hr)
  have hfold_erase : ∀ (l : List (CommOp × Nat)) (p : CommOp × Nat), p ∈ l →
      p.2 + (eraseFirstPair l p).foldl (fun acc x => acc + x.2) 0 = l.foldl (fun acc x => acc + x.2) 0 := by
    intro l p hp; induction l with
    | nil => cases hp
    | cons hd tl ih =>
      unfold eraseFirstPair
      by_cases hhe : hd = p
      · subst hhe
        simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
        rw [hfold_add tl Prod.snd hd.2]
      · simp only [hhe, ↓reduceIte]
        have hp' : p ∈ tl := by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact absurd rfl hhe
          · exact hr
        have hrec := ih hp'
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hfold_add (eraseFirstPair tl p) Prod.snd hd.2, hfold_add tl Prod.snd hd.2]; omega
  induction demands generalizing pairs with
  | nil => simp
  | cons d rest ih =>
    obtain ⟨p, hpmem, hd1, hd2⟩ := hhit d (List.mem_cons_self _ _)
    have hrest_disj : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
        ∀ op, !((rest[i]'hi).1 op && (rest[j]'hj).1 op) = true :=
      fun i j hi hj hne op => hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) op
    have hrest_hit : ∀ d' ∈ rest, ∃ q ∈ eraseFirstPair pairs p, d'.1 q.1 = true ∧ d'.2 ≤ q.2 := by
      intro d' hd'
      obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd'
      obtain ⟨q, hqmem, hq1, hq2⟩ := hhit d' (List.mem_cons_of_mem _ hd')
      have hne_qp : q ≠ p := by
        intro heq; subst heq
        have hdis := hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega) q.1
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hjd] at hdis
        rw [hd1, hq1] at hdis; simp at hdis
      exact ⟨q, hmem_eraseFirst pairs p q hqmem hne_qp, hq1, hq2⟩
    have hrec := ih (eraseFirstPair pairs p) hrest_disj hrest_hit
    have hsum := hfold_erase pairs p hpmem
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfold_add rest Prod.snd d.2]
    omega

-- ============================================================================
-- Part 3: Hop-Distance Latency Lower Bound
-- ============================================================================

private theorem expandHops_sound (spec : CommSpec) (masks : MaskGrid) (rounds : List (List CommOp))
    (c k : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true)
    (hinit : ∀ r, r < spec.numRanks →
      Nat.testBit (getMask masks r c) k = true → r ∈ initOwners spec c k) :
    ∀ fm bwCost, simCommRounds spec masks rounds = some (fm, bwCost) →
      ∀ r, r < spec.numRanks →
        Nat.testBit (getMask fm r c) k = true →
        r ∈ expandHops spec (initOwners spec c k) rounds.length := by
  have hstep_reach : ∀ (ms : MaskGrid) (ops : List CommOp) (fm : MaskGrid) (rc : Nat)
      (reached : List Nat),
      gridWellFormed spec.numRanks spec.numChunks ms = true →
      (∀ r, r < spec.numRanks → Nat.testBit (getMask ms r c) k = true → r ∈ reached) →
      stepRoundOpsMask spec ms ms [] [] ops = some (fm, rc) →
      ∀ r, r < spec.numRanks → Nat.testBit (getMask fm r c) k = true → r ∈ expandOneHop spec reached := by
    intro ms ops fm rc reached hwf0 hreach hs r hr hbit
    -- Contrapositive directly over `expandOneHop`
    apply Classical.byContradiction
    intro hnot
    let pred : Nat → Bool := fun v => !(expandOneHop spec reached).contains v
    have hpr : pred r = true := by
      simp only [pred, Bool.not_eq_true']
      cases hc : (expandOneHop spec reached).contains r
      · rfl
      · exact absurd ((contains_iff_mem _ _).mp hc) hnot
    have hprev_zero : ∀ v, pred v = true → Nat.testBit (getMask ms v c) k = false := by
      intro v hpv
      cases hb : Nat.testBit (getMask ms v c) k
      · rfl
      · exfalso
        by_cases hv : v < spec.numRanks
        · have hvR := hreach v hv hb
          have hvE : v ∈ expandOneHop spec reached := by
            simp only [expandOneHop, List.mem_filter, List.mem_range, Bool.or_eq_true]
            exact ⟨hv, Or.inl ((contains_iff_mem _ _).mpr hvR)⟩
          simp only [pred, Bool.not_eq_true'] at hpv
          rw [(contains_iff_mem _ _).mpr hvE] at hpv; cases hpv
        · -- out-of-bounds mask is 0
          simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq] at hwf0
          have hnone : ms[v]? = none := List.getElem?_eq_none (by omega)
          simp [getMask, hnone] at hb
    -- Every op in `ops` uses a valid edge in `spec.edges`, so cannot cross from reached into `pred`!
    have hno_cross : ∀ (cm : MaskGrid) (sT aT : List (Nat × Nat)) (os : List CommOp)
        (fm' : MaskGrid) (rc' : Nat),
        gridWellFormed spec.numRanks spec.numChunks cm = true →
        (∀ v, pred v = true → Nat.testBit (getMask cm v c) k = false) →
        stepRoundOpsMask spec ms cm sT aT os = some (fm', rc') →
        ∀ v, pred v = true → Nat.testBit (getMask fm' v c) k = false := by
      intro cm sT aT os
      induction os generalizing cm sT aT with
      | nil =>
        intro fm' rc' _ hcz hst
        simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hst
        rcases hst with ⟨rfl, rfl⟩; exact hcz
      | cons o rest iho =>
        intro fm' rc' hwfC hcz hst
        simp only [stepRoundOpsMask] at hst
        split at hst
        · rename_i hbd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          rcases hbd with ⟨⟨⟨hsrc_lt, hdst_lt⟩, _⟩, hchk_lt⟩
          cases hed : lookupEdgeCost spec.edges o.src o.dst with
          | none => rw [hed] at hst; cases hst
          | some ec =>
            rw [hed] at hst; dsimp only at hst
            obtain ⟨e, hemem, hesrc, hedst, _⟩ := lookupEdgeCost_mem spec.edges o.src o.dst ec hed
            -- Check directly on `o.src` using `reached`!
            have hsrc_ok : Nat.testBit (getMask ms o.src c) k = true → pred o.dst = false := by
              intro hsb
              have hsr : o.src ∈ reached := hreach o.src hsrc_lt hsb
              have hde : o.dst ∈ expandOneHop spec reached := by
                simp only [expandOneHop, List.mem_filter, List.mem_range, Bool.or_eq_true,
                  List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
                exact ⟨hdst_lt, Or.inr ⟨e, hemem, hedst, (contains_iff_mem _ _).mpr (hesrc ▸ hsr)⟩⟩
              simp only [pred, Bool.not_eq_false']
              exact (contains_iff_mem _ _).mpr hde
            split at hst
            · cases hst
            · cases hkd : o.kind with
              | send =>
                rw [hkd] at hst; dsimp only at hst
                split at hst
                · cases hst
                · cases hsub : stepRoundOpsMask spec ms _ _ _ rest with
                  | none => rw [hsub] at hst; cases hst
                  | some pr =>
                    rw [hsub, Option.some.injEq, Prod.mk.injEq] at hst
                    rcases hst with ⟨rfl, rfl⟩
                    · have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks cm o.dst o.chunk
                        (getMask ms o.src o.chunk) hwfC
                      have hcz' : ∀ v, pred v = true →
                          Nat.testBit (getMask (setMask cm o.dst o.chunk (getMask ms o.src o.chunk)) v c) k = false := by
                        intro v hpv
                        rw [getMask_setMask' spec.numRanks spec.numChunks cm o.dst o.chunk _ v c hwfC hdst_lt hchk_lt]
                        by_cases hhit : (v == o.dst && c == o.chunk) = true
                        · simp only [hhit, ↓reduceIte]
                          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                          rw [← hhit.2]
                          cases hsb : Nat.testBit (getMask ms o.src c) k with
                          | false => rfl
                          | true => have hdf := hsrc_ok hsb; rw [← hhit.1, hpv] at hdf; cases hdf
                        · have hf : (v == o.dst && c == o.chunk) = false := bool_false_of_not_true hhit
                          simp only [hf, Bool.false_eq_true, ↓reduceIte]
                          exact hcz v hpv
                      exact iho _ _ _ pr.1 pr.2 hwf' hcz' hsub
              | reduce =>
                rw [hkd] at hst; dsimp only at hst
                split at hst
                · cases hst
                · split at hst
                  · cases hst
                  · cases hsub : stepRoundOpsMask spec ms _ _ _ rest with
                    | none => rw [hsub] at hst; cases hst
                    | some pr =>
                      rw [hsub, Option.some.injEq, Prod.mk.injEq] at hst
                      rcases hst with ⟨rfl, rfl⟩
                      have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks cm o.dst o.chunk
                        (getMask cm o.dst o.chunk ||| getMask ms o.src o.chunk) hwfC
                      have hcz' : ∀ v, pred v = true →
                          Nat.testBit (getMask (setMask cm o.dst o.chunk
                            (getMask cm o.dst o.chunk ||| getMask ms o.src o.chunk)) v c) k = false := by
                        intro v hpv
                        rw [getMask_setMask' spec.numRanks spec.numChunks cm o.dst o.chunk _ v c hwfC hdst_lt hchk_lt]
                        by_cases hhit : (v == o.dst && c == o.chunk) = true
                        · simp only [hhit, ↓reduceIte, Nat.testBit_or]
                          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                          have h1 := hcz v hpv; rw [hhit.1, hhit.2] at h1
                          rw [← hhit.2] at h1 ⊢
                          rw [h1]
                          cases hsb : Nat.testBit (getMask ms o.src c) k with
                          | false => rfl
                          | true => have hdf := hsrc_ok hsb; rw [← hhit.1, hpv] at hdf; cases hdf
                        · have hf : (v == o.dst && c == o.chunk) = false := bool_false_of_not_true hhit
                          simp only [hf, Bool.false_eq_true, ↓reduceIte]
                          exact hcz v hpv
                      exact iho _ _ _ pr.1 pr.2 hwf' hcz' hsub
        · cases hst
    have hzero := hno_cross ms [] [] ops fm rc hwf0 hprev_zero hs r hpr
    rw [hbit] at hzero; cases hzero
  -- Induction on rounds using `expandHops_mono`
  have hgen : ∀ (ms : MaskGrid) (rs : List (List CommOp)) (reached : List Nat)
      (fm : MaskGrid) (bw : Nat),
      gridWellFormed spec.numRanks spec.numChunks ms = true →
      (∀ r, r < spec.numRanks → Nat.testBit (getMask ms r c) k = true → r ∈ reached) →
      simCommRounds spec ms rs = some (fm, bw) →
      ∀ r, r < spec.numRanks → Nat.testBit (getMask fm r c) k = true →
        r ∈ expandHops spec reached rs.length := by
    intro ms rs
    induction rs generalizing ms with
    | nil =>
      intro reached fm bw _ hreach hs r hr hbit
      simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact hreach r hr hbit
    | cons ops rest ih =>
      intro reached fm bw hwf0 hreach hs r hr hbit
      simp only [simCommRounds] at hs
      split at hs
      · cases hstep : stepRoundOpsMask spec ms ms [] [] ops with
        | none => simp only [hstep] at hs; cases hs
        | some pr =>
          simp only [hstep] at hs
          cases hsr : simCommRounds spec pr.1 rest with
          | none => simp only [hsr] at hs; cases hs
          | some pr2 =>
            simp only [hsr, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            have hwf' : gridWellFormed spec.numRanks spec.numChunks pr.1 = true := by
              have hwg : ∀ (cm : MaskGrid) (sT aT : List (Nat × Nat)) (os : List CommOp)
                  (fm' : MaskGrid) (rc' : Nat),
                  gridWellFormed spec.numRanks spec.numChunks cm = true →
                  stepRoundOpsMask spec ms cm sT aT os = some (fm', rc') →
                  gridWellFormed spec.numRanks spec.numChunks fm' = true := by
                intro cm sT aT os; induction os generalizing cm sT aT with
                | nil =>
                  intro fm' rc' hw h'; simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at h'
                  rcases h' with ⟨rfl, rfl⟩; exact hw
                | cons o tl iho =>
                  intro fm' rc' hw h'
                  simp only [stepRoundOpsMask] at h'
                  split at h'
                  · cases hed : lookupEdgeCost spec.edges o.src o.dst with
                    | none => rw [hed] at h'; cases h'
                    | some _ =>
                      rw [hed] at h'; dsimp only at h'
                      split at h'
                      · cases h'
                      · cases hkd : o.kind with
                        | send =>
                          rw [hkd] at h'; dsimp only at h'
                          split at h'
                          · cases h'
                          · cases hsub : stepRoundOpsMask spec ms _ _ _ tl with
                            | none => rw [hsub] at h'; cases h'
                            | some p =>
                              rw [hsub, Option.some.injEq, Prod.mk.injEq] at h'
                              rcases h' with ⟨rfl, rfl⟩
                              exact iho _ _ _ p.1 p.2 (gridWellFormed_setMask' _ _ _ _ _ _ hw) hsub
                        | reduce =>
                          rw [hkd] at h'; dsimp only at h'
                          split at h'
                          · cases h'
                          · split at h'
                            · cases h'
                            · cases hsub : stepRoundOpsMask spec ms _ _ _ tl with
                              | none => rw [hsub] at h'; cases h'
                              | some p =>
                                rw [hsub, Option.some.injEq, Prod.mk.injEq] at h'
                                rcases h' with ⟨rfl, rfl⟩
                                exact iho _ _ _ p.1 p.2 (gridWellFormed_setMask' _ _ _ _ _ _ hw) hsub
                  · cases h'
              exact hwg ms [] [] ops pr.1 pr.2 hwf0 hstep
            have hreach' := hstep_reach ms ops pr.1 pr.2 reached hwf0 hreach hstep
            have hrec := ih pr.1 (expandOneHop spec reached) pr2.1 pr2.2 hwf' hreach' hsr r hr hbit
            have heq_exp : ∀ (a : List Nat) (n : Nat),
                expandHops spec (expandOneHop spec a) n = expandHops spec a (n + 1) := by
              intro a n; induction n with
              | zero => rfl
              | succ m ihm => simp only [expandHops, ihm]
            rw [heq_exp] at hrec
            simpa [List.length_cons] using hrec
      · cases hs
  exact fun fm bwCost hsim r hr hbit => hgen masks rounds (initOwners spec c k) fm bwCost hwf hinit hsim r hr hbit

private theorem expandHops_mono_of_lt (spec : CommSpec) (init : List Nat)
    (hinit_lt : ∀ y ∈ init, y < spec.numRanks) :
    ∀ {a b : Nat}, a ≤ b → ∀ r, r ∈ expandHops spec init a → r ∈ expandHops spec init b := by
  intro a b hab
  induction hab with
  | refl => intro _ h; exact h
  | @step m _ ih =>
    intro r hr
    have h1 := ih r hr
    have hlt : r < spec.numRanks := by
      cases m with
      | zero => exact hinit_lt r h1
      | succ k =>
        simp only [expandHops, expandOneHop, List.mem_filter, List.mem_range] at h1
        exact h1.1
    simp only [expandHops, expandOneHop, List.mem_filter, List.mem_range, Bool.or_eq_true]
    exact ⟨hlt, Or.inl ((contains_iff_mem _ _).mpr h1)⟩

-- ============================================================================
-- Part 4: Master Soundness Theorem (`checkCommCutCert_sound`)
-- ============================================================================

/-- **Master Full-Contract Soundness Theorem (`checkCommCutCert_sound`)**:
    If `checkCommCutCert spec cert expectedLB = true`, then for EVERY valid BSP
    schedule `rounds` and cost `expectedCost` accepted by `checkCommSchedule`:
    1. `certRoundLB cert ≤ rounds.length`,
    2. `certBwLB spec cert ≤ bwCost` (where `bwCost` is the exact verified bandwidth cost), and
    3. `expectedLB ≤ expectedCost` (full α-β latency + bandwidth lower bound!). -/
theorem checkCommCutCert_sound
    (spec : CommSpec)
    (cert : CommCutCert)
    (expectedLB : Nat)
    (hcert : checkCommCutCert spec cert expectedLB = true) :
    ∀ (rounds : List (List CommOp)) (expectedCost : Nat),
      checkCommSchedule spec rounds expectedCost = true →
      certRoundLB cert ≤ rounds.length ∧
      (∃ bwCost, totalTransferCost spec.edges rounds = some bwCost ∧
        certBwLB spec cert ≤ bwCost ∧
        spec.alpha * rounds.length + bwCost = expectedCost) ∧
      expectedLB ≤ expectedCost := by
  unfold checkCommCutCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf_init, _⟩, _⟩, hnd_in⟩, hnd_out⟩, hin_ok⟩, hout_ok⟩,
      hedge_in⟩, hedge_out⟩, hnd_ing⟩, hing_ok⟩, hnd_eg⟩, heg_ok⟩, hhop_ok⟩, hlb_le⟩
  intro rounds expectedCost hsched
  have hsched_orig := hsched
  unfold checkCommSchedule at hsched
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsched
  rcases hsched with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hsim_match⟩
  cases hsim : simCommRounds spec spec.initMasks rounds with
  | none => rw [hsim] at hsim_match; cases hsim_match
  | some pair =>
    rcases pair with ⟨finalMasks, bwCost⟩
    rw [hsim, Bool.and_eq_true, beq_iff_eq] at hsim_match
    rcases hsim_match with ⟨htgt_all, hcost_eq⟩
    have hbw_tot : totalTransferCost spec.edges rounds = some bwCost := by
      obtain ⟨bw', htc', heq'⟩ := (checkCommSchedule_sound spec rounds expectedCost hsched_orig).2.2.2.1
      have hbw_eq : bw' = bwCost := by omega
      subst hbw_eq; exact htc'
    have hflat_eq := flattenOpsCosts_sum_eq spec.edges rounds bwCost hbw_tot
    have hfold_eq_sum : ∀ (l : List (CommOp × Nat)),
        l.foldl (fun acc p => acc + p.2) 0 = l.foldl (fun acc p => acc + p.2) 0 := fun _ => rfl
    -- 1. Bisection bandwidth lower bound
    have hbis_lb : cert.inChunks.length * cert.minInEdgeCost +
        cert.outChunks.length * cert.minOutEdgeCost ≤ bwCost := by
      let inDems : List ((CommOp → Bool) × Nat) :=
        cert.inChunks.map (fun w =>
          (fun op => op.chunk == w.chunk && !cert.sideS.contains op.src && cert.sideS.contains op.dst,
           cert.minInEdgeCost))
      let outDems : List ((CommOp → Bool) × Nat) :=
        cert.outChunks.map (fun w =>
          (fun op => op.chunk == w.chunk && cert.sideS.contains op.src && !cert.sideS.contains op.dst,
           cert.minOutEdgeCost))
      let dems := inDems ++ outDems
      have hnd_in' : (cert.inChunks.map (fun w => w.chunk)).Nodup := nodupList_sound hnd_in
      have hnd_out' : (cert.outChunks.map (fun w => w.chunk)).Nodup := nodupList_sound hnd_out
      have hdisj : ∀ (i j : Nat) (hi : i < dems.length) (hj : j < dems.length), i ≠ j →
          ∀ op, !((dems[i]'hi).1 op && (dems[j]'hj).1 op) = true := by
        intro i j hi hj hne op
        cases hchk : ((dems[i]'hi).1 op && (dems[j]'hj).1 op)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨hi_t, hj_t⟩
          by_cases h1 : i < inDems.length <;> by_cases h2 : j < inDems.length
          · simp only [dems, List.getElem_append_left h1, List.getElem_append_left h2,
              inDems, List.getElem_map, Bool.and_eq_true, beq_iff_eq] at hi_t hj_t
            have hi' : i < cert.inChunks.length := by simpa [inDems] using h1
            have hj' : j < cert.inChunks.length := by simpa [inDems] using h2
            have hceq : (cert.inChunks.map (fun w => w.chunk))[i]'(by simpa using hi') =
                (cert.inChunks.map (fun w => w.chunk))[j]'(by simpa using hj') := by
              simp only [List.getElem_map]; rw [← hi_t.1.1, hj_t.1.1]
            exact hne (nodup_getElem_eq hnd_in' _ _ hceq)
          · have h2' : j - inDems.length < outDems.length := by
              simp only [dems, List.length_append] at hj; omega
            simp only [dems, List.getElem_append_left h1, List.getElem_append_right (by omega : inDems.length ≤ j),
              inDems, outDems, List.getElem_map, Bool.and_eq_true, Bool.not_eq_true'] at hi_t hj_t
            rw [hi_t.2] at hj_t; cases hj_t.2
          · have h1' : i - inDems.length < outDems.length := by
              simp only [dems, List.length_append] at hi; omega
            simp only [dems, List.getElem_append_right (by omega : inDems.length ≤ i), List.getElem_append_left h2,
              inDems, outDems, List.getElem_map, Bool.and_eq_true, Bool.not_eq_true'] at hi_t hj_t
            rw [hj_t.2] at hi_t; cases hi_t.2
          · have h1' : i - inDems.length < outDems.length := by
              simp only [dems, List.length_append] at hi; omega
            have h2' : j - inDems.length < outDems.length := by
              simp only [dems, List.length_append] at hj; omega
            simp only [dems, List.getElem_append_right (by omega : inDems.length ≤ i),
              List.getElem_append_right (by omega : inDems.length ≤ j),
              outDems, List.getElem_map, Bool.and_eq_true, beq_iff_eq] at hi_t hj_t
            have h1'' : i - inDems.length < cert.outChunks.length := by simpa [outDems] using h1'
            have h2'' : j - inDems.length < cert.outChunks.length := by simpa [outDems] using h2'
            have hceq : (cert.outChunks.map (fun w => w.chunk))[i - inDems.length]'(by simpa using h1'') =
                (cert.outChunks.map (fun w => w.chunk))[j - inDems.length]'(by simpa using h2'') := by
              simp only [List.getElem_map]; rw [← hi_t.1.1, hj_t.1.1]
            have hval := nodup_getElem_eq hnd_out' _ _ hceq
            omega
      have hhit : ∀ d ∈ dems, ∃ p ∈ flattenOpsCosts spec.edges rounds, d.1 p.1 = true ∧ d.2 ≤ p.2 := by
        intro d hd
        simp only [dems, List.mem_append, inDems, outDems, List.mem_map] at hd
        rcases hd with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · have hc := hin_ok w hw
          simp only [checkCrossIn, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
            List.all_eq_true, Bool.not_eq_true'] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨hck, htr⟩, _⟩, htin⟩, hnz⟩, htbit⟩, hzero⟩
          simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_all
          have hfm_eq : getMask finalMasks w.targetRank w.chunk = getMask spec.targetMasks w.targetRank w.chunk := by
            rcases htgt_all w.targetRank htr w.chunk hck with hz | heq
            · exact absurd hz hnz
            · exact heq
          obtain ⟨ops, hops, op, hop, hcc, hns, hpd, ec, hec⟩ :=
            simCommRounds_exists_crossing spec spec.initMasks rounds
              (fun r => cert.sideS.contains r) w.chunk w.bitIdx w.targetRank
              hwf_init (fun r hr => hzero r ((contains_iff_mem _ _).mp hr)) htin finalMasks bwCost hsim (by rw [hfm_eq]; exact htbit)
          obtain ⟨e, hemem, hesrc, hedst, hecost⟩ := lookupEdgeCost_mem spec.edges op.src op.dst ec hec
          have hce := hedge_in e hemem
          rw [hesrc, hedst] at hce
          simp only [contains_iff_mem] at hce hns hpd
          have hns_f : op.src ∉ cert.sideS := fun hm => by
            have := (contains_iff_mem _ _).mpr hm; rw [this] at hns; cases hns
          simp only [hns, hpd, Bool.not_false, Bool.true_and, true_and, ↓reduceIte, decide_eq_true_eq] at hce
          have hle_in : cert.minInEdgeCost ≤ ec := by rw [← hecost]; exact hce
          exact ⟨(op, ec), flattenOpsCosts_mem spec.edges rounds ops op ec hops hop hec,
            by simp [hcc, hns_f, hpd], hle_in⟩
        · have hc := hout_ok w hw
          simp only [checkCrossOut, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
            List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨hck, htr⟩, _⟩, htout⟩, hnz⟩, htbit⟩, hzero⟩
          simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_all
          have hfm_eq : getMask finalMasks w.targetRank w.chunk = getMask spec.targetMasks w.targetRank w.chunk := by
            rcases htgt_all w.targetRank htr w.chunk hck with hz | heq
            · exact absurd hz hnz
            · exact heq
          have hzero' : ∀ r, (!cert.sideS.contains r) = true →
              Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx = false := by
            intro r hnr
            by_cases hr : r < spec.numRanks
            · rcases hzero r hr with hinS | hf
              · rw [hinS] at hnr; cases hnr
              · exact hf
            · simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq] at hwf_init
              have hnone : spec.initMasks[r]? = none := List.getElem?_eq_none (by omega)
              simp [getMask, hnone]
          obtain ⟨ops, hops, op, hop, hcc, hns, hpd, ec, hec⟩ :=
            simCommRounds_exists_crossing spec spec.initMasks rounds
              (fun r => !cert.sideS.contains r) w.chunk w.bitIdx w.targetRank
              hwf_init hzero' (by
                have ht : ¬ w.targetRank ∈ cert.sideS := fun hm => by
                  rw [(contains_iff_mem _ _).mpr hm] at htout; cases htout
                simp only [Bool.not_eq_true', htout]) finalMasks bwCost hsim (by rw [hfm_eq]; exact htbit)
          have hsrc_in : cert.sideS.contains op.src = true := by
            cases h : cert.sideS.contains op.src with
            | false => rw [h] at hns; cases hns
            | true => rfl
          have hdst_out : cert.sideS.contains op.dst = false := by
            cases h : cert.sideS.contains op.dst with
            | false => rfl
            | true => rw [h] at hpd; cases hpd
          obtain ⟨e, hemem, hesrc, hedst, hecost⟩ := lookupEdgeCost_mem spec.edges op.src op.dst ec hec
          have hce := hedge_out e hemem
          rw [hesrc, hedst, hsrc_in, hdst_out] at hce
          simp only [Bool.not_false, Bool.true_and, true_and, ↓reduceIte, decide_eq_true_eq] at hce
          have hle_out : cert.minOutEdgeCost ≤ ec := by
            rw [← hecost]
            exact hce
          have hs_mem : op.src ∈ cert.sideS := (contains_iff_mem _ _).mp hsrc_in
          have hd_nmem : op.dst ∉ cert.sideS := fun hm => by
            have := (contains_iff_mem _ _).mpr hm; rw [hdst_out] at this; cases this
          exact ⟨(op, ec), flattenOpsCosts_mem spec.edges rounds ops op ec hops hop hec,
            by simp [hcc, hs_mem, hd_nmem], hle_out⟩
      have hsum := sum_disjoint_demands_le (flattenOpsCosts spec.edges rounds) dems hdisj hhit
      have hconst : ∀ (α : Type) (l : List α) (f : α → Nat) (c : Nat) (init : Nat),
          (∀ x ∈ l, f x = c) → l.foldl (fun acc x => acc + f x) init = init + l.length * c := by
        intro α l f c; induction l with
        | nil => intro init _; simp
        | cons x xs ih =>
          intro init hfc
          simp only [List.foldl_cons, List.length_cons]
          rw [ih (init + f x) (fun y hy => hfc y (List.mem_cons_of_mem _ hy)), hfc x (List.mem_cons_self _ _)]
          rw [Nat.add_mul, Nat.one_mul]; omega
      have hleft : dems.foldl (fun acc d => acc + d.2) 0 =
          cert.inChunks.length * cert.minInEdgeCost + cert.outChunks.length * cert.minOutEdgeCost := by
        simp only [dems, List.foldl_append]
        rw [hconst _ inDems Prod.snd cert.minInEdgeCost 0 (by intro d hd; simp [inDems] at hd; rcases hd with ⟨_, _, rfl⟩; rfl)]
        rw [hconst _ outDems Prod.snd cert.minOutEdgeCost _ (by intro d hd; simp [outDems] at hd; rcases hd with ⟨_, _, rfl⟩; rfl)]
        simp [inDems, outDems]
      omega
    -- 2. Per-rank ingress lower bound
    have hing_lb : ingressCostSum spec.edges cert.rankIngress ≤ bwCost := by
      let dems : List ((CommOp → Bool) × Nat) :=
        cert.rankIngress.map (fun w =>
          (fun op => op.dst == w.rank && op.chunk == w.chunk,
           minIncomingEdgeCost spec.edges w.rank))
      have hnd' : (cert.rankIngress.map (fun w => (w.rank, w.chunk))).Nodup := nodupList_sound hnd_ing
      have hdisj : ∀ (i j : Nat) (hi : i < dems.length) (hj : j < dems.length), i ≠ j →
          ∀ op, !((dems[i]'hi).1 op && (dems[j]'hj).1 op) = true := by
        intro i j hi hj hne op
        cases hchk : ((dems[i]'hi).1 op && (dems[j]'hj).1 op)
        · rfl
        · exfalso
          simp only [dems, List.getElem_map, Bool.and_eq_true, beq_iff_eq] at hchk
          have hi' : i < cert.rankIngress.length := by simpa [dems] using hi
          have hj' : j < cert.rankIngress.length := by simpa [dems] using hj
          have heq : (cert.rankIngress.map (fun w => (w.rank, w.chunk)))[i]'(by simpa using hi') =
                     (cert.rankIngress.map (fun w => (w.rank, w.chunk)))[j]'(by simpa using hj') := by
            simp only [List.getElem_map]
            exact Prod.ext (by rw [← hchk.1.1, hchk.2.1]) (by rw [← hchk.1.2, hchk.2.2])
          exact hne (nodup_getElem_eq hnd' _ _ heq)
      have hhit : ∀ d ∈ dems, ∃ p ∈ flattenOpsCosts spec.edges rounds, d.1 p.1 = true ∧ d.2 ≤ p.2 := by
        intro d hd
        simp only [dems, List.mem_map] at hd
        rcases hd with ⟨w, hw, rfl⟩
        have hc := hing_ok w hw
        simp only [checkIngressWitness, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
          Bool.not_eq_true'] at hc
        rcases hc with ⟨⟨⟨⟨⟨hr, hck⟩, _⟩, hnz⟩, htbit⟩, hzero⟩
        simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_all
        have hfm_eq : getMask finalMasks w.rank w.chunk = getMask spec.targetMasks w.rank w.chunk := by
          rcases htgt_all w.rank hr w.chunk hck with hz | heq
          · exact absurd hz hnz
          · exact heq
        obtain ⟨ops, hops, op, hop, hcc, _, hpd, ec, hec⟩ :=
          simCommRounds_exists_crossing spec spec.initMasks rounds
            (fun r => r == w.rank) w.chunk w.bitIdx w.rank
            hwf_init (fun r hrr => by rw [eq_of_beq hrr]; exact hzero) (beq_self_eq_true _)
            finalMasks bwCost hsim (by rw [hfm_eq]; exact htbit)
        obtain ⟨e, hemem, _, hedst, hecost⟩ := lookupEdgeCost_mem spec.edges op.src op.dst ec hec
        have hdeq : op.dst = w.rank := eq_of_beq hpd
        have hmin := minIncomingEdgeCost_le spec.edges e hemem
        rw [hedst, hdeq, hecost] at hmin
        exact ⟨(op, ec), flattenOpsCosts_mem spec.edges rounds ops op ec hops hop hec,
          by simp [hdeq, hcc], hmin⟩
      have hsum := sum_disjoint_demands_le (flattenOpsCosts spec.edges rounds) dems hdisj hhit
      have hfold_map : ∀ (ws : List RankChunkWitness) (init : Nat),
          (ws.map (fun w => (fun (op : CommOp) => op.dst == w.rank && op.chunk == w.chunk,
            minIncomingEdgeCost spec.edges w.rank))).foldl (fun acc d => acc + d.2) init =
          init + ingressCostSum spec.edges ws := by
        intro ws; induction ws with
        | nil => intro init; simp [ingressCostSum]
        | cons w rest ih =>
          intro init; simp only [List.map_cons, List.foldl_cons, ingressCostSum]
          rw [ih]; omega
      rw [hfold_map cert.rankIngress 0, Nat.zero_add] at hsum
      omega
    -- 3. Per-rank egress lower bound
    have heg_lb : egressCostSum spec.edges cert.rankEgress ≤ bwCost := by
      let dems : List ((CommOp → Bool) × Nat) :=
        cert.rankEgress.map (fun w =>
          (fun op => op.src == w.rank && op.chunk == w.chunk,
           minOutgoingEdgeCost spec.edges w.rank))
      have hnd' : (cert.rankEgress.map (fun w => (w.rank, w.chunk))).Nodup := nodupList_sound hnd_eg
      have hdisj : ∀ (i j : Nat) (hi : i < dems.length) (hj : j < dems.length), i ≠ j →
          ∀ op, !((dems[i]'hi).1 op && (dems[j]'hj).1 op) = true := by
        intro i j hi hj hne op
        cases hchk : ((dems[i]'hi).1 op && (dems[j]'hj).1 op)
        · rfl
        · exfalso
          simp only [dems, List.getElem_map, Bool.and_eq_true, beq_iff_eq] at hchk
          have hi' : i < cert.rankEgress.length := by simpa [dems] using hi
          have hj' : j < cert.rankEgress.length := by simpa [dems] using hj
          have heq : (cert.rankEgress.map (fun w => (w.rank, w.chunk)))[i]'(by simpa using hi') =
                     (cert.rankEgress.map (fun w => (w.rank, w.chunk)))[j]'(by simpa using hj') := by
            simp only [List.getElem_map]
            exact Prod.ext (by rw [← hchk.1.1, hchk.2.1]) (by rw [← hchk.1.2, hchk.2.2])
          exact hne (nodup_getElem_eq hnd' _ _ heq)
      have hhit : ∀ d ∈ dems, ∃ p ∈ flattenOpsCosts spec.edges rounds, d.1 p.1 = true ∧ d.2 ≤ p.2 := by
        intro d hd
        simp only [dems, List.mem_map] at hd
        rcases hd with ⟨w, hw, rfl⟩
        have hc := heg_ok w hw
        simp only [checkEgressWitness, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
          List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨hr, hck⟩, _⟩, htr⟩, hne⟩, hnz⟩, htbit⟩, hzero⟩
        simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_all
        have hfm_eq : getMask finalMasks w.targetRank w.chunk = getMask spec.targetMasks w.targetRank w.chunk := by
          rcases htgt_all w.targetRank htr w.chunk hck with hz | heq
          · exact absurd hz hnz
          · exact heq
        have hzero' : ∀ r, (r != w.rank) = true →
            Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx = false := by
          intro r hnr
          by_cases hrr : r < spec.numRanks
          · rcases hzero r hrr with he | hf
            · simp [he] at hnr
            · exact hf
          · simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq] at hwf_init
            have hnone : spec.initMasks[r]? = none := List.getElem?_eq_none (by omega)
            simp [getMask, hnone]
        obtain ⟨ops, hops, op, hop, hcc, hns, _, ec, hec⟩ :=
          simCommRounds_exists_crossing spec spec.initMasks rounds
            (fun r => r != w.rank) w.chunk w.bitIdx w.targetRank
            hwf_init hzero' (by simp [hne]) finalMasks bwCost hsim (by rw [hfm_eq]; exact htbit)
        have hseq : op.src = w.rank := by
          cases h : (op.src == w.rank)
          · simp [bne, h] at hns
          · exact eq_of_beq h
        obtain ⟨e, hemem, hesrc, _, hecost⟩ := lookupEdgeCost_mem spec.edges op.src op.dst ec hec
        have hmin := minOutgoingEdgeCost_le spec.edges e hemem
        rw [hesrc, hseq, hecost] at hmin
        exact ⟨(op, ec), flattenOpsCosts_mem spec.edges rounds ops op ec hops hop hec,
          by simp [hseq, hcc], hmin⟩
      have hsum := sum_disjoint_demands_le (flattenOpsCosts spec.edges rounds) dems hdisj hhit
      have hfold_map : ∀ (ws : List RankChunkWitness) (init : Nat),
          (ws.map (fun w => (fun (op : CommOp) => op.src == w.rank && op.chunk == w.chunk,
            minOutgoingEdgeCost spec.edges w.rank))).foldl (fun acc d => acc + d.2) init =
          init + egressCostSum spec.edges ws := by
        intro ws; induction ws with
        | nil => intro init; simp [egressCostSum]
        | cons w rest ih =>
          intro init; simp only [List.map_cons, List.foldl_cons, egressCostSum]
          rw [ih]; omega
      rw [hfold_map cert.rankEgress 0, Nat.zero_add] at hsum
      omega
    -- 4. Latency hop-count lower bound
    have hround_lb : certRoundLB cert ≤ rounds.length := by
      unfold certRoundLB
      cases hhw : cert.hopWitness with
      | none => exact Nat.zero_le _
      | some hw =>
        rw [hhw] at hhop_ok
        simp only [checkHopWitness, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
          Bool.not_eq_true'] at hhop_ok
        rcases hhop_ok with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, hck⟩, _⟩, htr⟩, hnz⟩, htbit⟩, hnot_reach⟩
        simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_all
        have hfm_eq : getMask finalMasks hw.targetRank hw.chunk = getMask spec.targetMasks hw.targetRank hw.chunk := by
          rcases htgt_all hw.targetRank htr hw.chunk hck with hz | heq
          · exact absurd hz hnz
          · exact heq
        have hreach := expandHops_sound spec spec.initMasks rounds hw.chunk hw.bitIdx
          hwf_init (fun r hr hb => by
            simp only [initOwners, List.mem_filter, List.mem_range]; exact ⟨hr, hb⟩)
          finalMasks bwCost hsim hw.targetRank htr (by rw [hfm_eq]; exact htbit)
        by_cases hge : hw.minRounds ≤ rounds.length
        · exact hge
        · exfalso
          have hle : rounds.length ≤ hw.minRounds - 1 := by omega
          have hlt_init : ∀ y ∈ initOwners spec hw.chunk hw.bitIdx, y < spec.numRanks := by
            intro y hy; simp only [initOwners, List.mem_filter, List.mem_range] at hy; exact hy.1
          have hmono := expandHops_mono_of_lt spec (initOwners spec hw.chunk hw.bitIdx) hlt_init hle hw.targetRank hreach
          rw [(contains_iff_mem _ _).mpr hmono] at hnot_reach
          cases hnot_reach
    have hbw_lb : certBwLB spec cert ≤ bwCost := by
      unfold certBwLB
      exact Nat.max_le.mpr ⟨hbis_lb, Nat.max_le.mpr ⟨hing_lb, heg_lb⟩⟩
    have htot_lb : expectedLB ≤ expectedCost := by
      have hmul : spec.alpha * certRoundLB cert ≤ spec.alpha * rounds.length :=
        Nat.mul_le_mul_left spec.alpha hround_lb
      unfold certTotalLB at hlb_le
      omega
    exact ⟨hround_lb, ⟨bwCost, hbw_tot, hbw_lb, hcost_eq⟩, htot_lb⟩

end RaceToZero.Families.CommCutLowerBound
