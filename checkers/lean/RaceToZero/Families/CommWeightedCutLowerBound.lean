-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.CommunicationSchedule

/-!
# Weighted Ingress + Island-Cut Premium & Full-AllReduce Lower Bounds
(`CommWeightedCutLowerBound`)

Pure core Lean 4.14.0 universal lower-bound theorems for
`RaceToZero.Families.CommunicationSchedule.checkCommSchedule` (NO Mathlib,
ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only).

Contains two reusable full-contract lower-bound theorems:

1. **`checkWeightedIngressCutLB_sound`** (Weighted Ingress + Island-Cut Premium):
   Given a rank-to-island partition `islandOf`, suppose every edge has cost
   `≥ baseEdgeCost` and every inter-island edge (`islandOf u ≠ islandOf v`) has
   cost `≥ baseEdgeCost + crossPremium`. Then for every valid schedule, each
   operation contributes `baseEdgeCost` plus `crossPremium` whenever it crosses
   islands, giving the exact additive decomposition (with ZERO double-counting):
   ```
     baseEdgeCost * |allOps| + crossPremium * |crossingOps| ≤ bwCost
   ```
   Combined with `D = totalIngressNeeds spec ≤ |allOps|`,
   `X = crossWitnesses.length ≤ |crossingOps|` (distinct `(islandId, chunk)` pairs),
   and `ceilDiv (maxIngressNeed spec) spec.portLimit ≤ rounds.length`:
   ```
     baseEdgeCost * D + crossPremium * X + spec.alpha * minRounds ≤ expectedCost.
   ```
   Certifies `P04-1` (`54`), `P04-2` (`66`), `P04-3` (`144`)!

2. **`checkFullAllReduceLB_sound`** (Full-Mask AllReduce Transfer + Round Bound):
   For any `N`-rank (`N ≥ 2`), `C`-chunk (`C ≥ 1`) full-mask AllReduce where each
   rank `r` starts with only its own bit `r` for each chunk and every rank requires
   all `N` bits `{0 .. N-1}` for every chunk:
   - Splitting each chunk's operation sequence at the FIRST operation producing a
     full mask on any rank `r*`:
     * the prefix merges `N` initial connected components down to `1` (at most 1
       merge per operation), forcing `≥ N - 1` operations;
     * immediately after that operation, none of the `N - 1` other ranks hold the
       full mask yet, so each must receive at least one subsequent operation,
       forcing `≥ N - 1` operations in the suffix;
     * hence `≥ 2 * (N - 1)` operations per chunk, and `≥ 2 * (N - 1) * C` total
       transfers across all `C` chunks!
   - With `portLimit` sends per rank per round, each round executes at most
     `N * portLimit` operations, forcing
     `rounds.length ≥ ceilDiv (2 * (N - 1) * C) (N * portLimit)`.
   - Thus `minEdgeCost * (2 * (N - 1) * C) + spec.alpha * minRounds ≤ expectedCost`.
   Certifies `ML048-1` (`84`, matching the frozen reference cost `84`)!
-/

namespace RaceToZero.Families.CommWeightedCutLowerBound

open RaceToZero.Families.CommunicationSchedule

-- ============================================================================
-- Common Arithmetic & List Utilities
-- ============================================================================

/-- Ceiling division for natural numbers (returns `0` when divisor is `0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

/-- Sum of a `Nat`-valued function over a list. -/
def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

/-- Maximum of a `Nat`-valued function over a list (`0` on empty list). -/
def maxMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => Nat.max (f x) (maxMap f xs)

/-- Boolean `Nodup` check on any `BEq` list. -/
def nodupList {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupList xs

/-- Ingress demand predicate: `(r, c)` has a non-zero target mask differing from
    its initial mask. -/
def ingressNeed (spec : CommSpec) (r c : Nat) : Bool :=
  let tm := getMask spec.targetMasks r c
  (tm != 0) && (getMask spec.initMasks r c != tm)

/-- Number of chunks with ingress demand on rank `r`. -/
def rankIngressNeeds (spec : CommSpec) (r : Nat) : Nat :=
  (List.range spec.numChunks).countP (fun c => ingressNeed spec r c)

/-- Total ingress-demanded `(rank, chunk)` pairs. -/
def totalIngressNeeds (spec : CommSpec) : Nat :=
  sumMap (rankIngressNeeds spec) (List.range spec.numRanks)

/-- Maximum ingress demand at any single rank. -/
def maxIngressNeed (spec : CommSpec) : Nat :=
  maxMap (rankIngressNeeds spec) (List.range spec.numRanks)

-- ============================================================================
-- Certificate Definitions
-- ============================================================================

/-- Witness that chunk `chunk` must cross into island `islandId`: bit `bitIdx`
    is absent from all ranks in `islandId` initially, yet required by
    `targetRank` (in `islandId`) at completion. -/
structure IslandCrossWitness where
  islandId : Nat
  chunk : Nat
  bitIdx : Nat
  targetRank : Nat
  deriving Repr, BEq, DecidableEq

/-- Declarative weighted-ingress + island-cut premium certificate. -/
structure WeightedIngressCutCert where
  islandOf : List Nat
  baseEdgeCost : Nat
  crossPremium : Nat
  crossWitnesses : List IslandCrossWitness
  deriving Repr, BEq, DecidableEq

/-- Executable checker for a single island-crossing witness. -/
def checkIslandCrossWitness (spec : CommSpec) (islandOf : List Nat) (w : IslandCrossWitness) : Bool :=
  decide (w.chunk < spec.numChunks) &&
  decide (w.targetRank < spec.numRanks) &&
  decide (w.bitIdx < spec.numRanks) &&
  (islandOf.getD w.targetRank 0 == w.islandId) &&
  (getMask spec.targetMasks w.targetRank w.chunk != 0) &&
  Nat.testBit (getMask spec.targetMasks w.targetRank w.chunk) w.bitIdx &&
  (List.range spec.numRanks).all (fun r =>
    (islandOf.getD r 0 != w.islandId) ||
    !Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx)

/-- Master executable checker for `WeightedIngressCutCert`. -/
def checkWeightedIngressCutLB
    (spec : CommSpec)
    (cert : WeightedIngressCutCert)
    (lb : Nat) : Bool :=
  gridWellFormed spec.numRanks spec.numChunks spec.initMasks &&
  gridWellFormed spec.numRanks spec.numChunks spec.targetMasks &&
  decide (1 ≤ spec.portLimit) &&
  (cert.islandOf.length == spec.numRanks) &&
  spec.edges.all (fun e =>
    decide (cert.baseEdgeCost ≤ e.cost) &&
    (if cert.islandOf.getD e.src 0 != cert.islandOf.getD e.dst 0 then
       decide (cert.baseEdgeCost + cert.crossPremium ≤ e.cost)
     else true)) &&
  nodupList (cert.crossWitnesses.map (fun w => (w.islandId, w.chunk))) &&
  cert.crossWitnesses.all (fun w => checkIslandCrossWitness spec cert.islandOf w) &&
  let D := totalIngressNeeds spec
  let X := cert.crossWitnesses.length
  let minR := ceilDiv (maxIngressNeed spec) spec.portLimit
  decide (lb ≤ cert.baseEdgeCost * D + cert.crossPremium * X + spec.alpha * minR)

/-- Master executable checker for full-mask `N`-rank `C`-chunk AllReduce lower bound. -/
def checkFullAllReduceLB
    (spec : CommSpec)
    (minEdgeCost : Nat)
    (lb : Nat) : Bool :=
  gridWellFormed spec.numRanks spec.numChunks spec.initMasks &&
  gridWellFormed spec.numRanks spec.numChunks spec.targetMasks &&
  decide (2 ≤ spec.numRanks) &&
  decide (1 ≤ spec.numChunks) &&
  decide (1 ≤ spec.portLimit) &&
  spec.edges.all (fun e => decide (minEdgeCost ≤ e.cost)) &&
  (List.range spec.numRanks).all (fun r =>
    (List.range spec.numChunks).all (fun c =>
      (List.range spec.numRanks).all (fun b =>
        Nat.testBit (getMask spec.initMasks r c) b == (b == r)))) &&
  (List.range spec.numRanks).all (fun r =>
    (List.range spec.numChunks).all (fun c =>
      (getMask spec.targetMasks r c != 0) &&
      (List.range spec.numRanks).all (fun b =>
        Nat.testBit (getMask spec.targetMasks r c) b))) &&
  let minT := 2 * (spec.numRanks - 1) * spec.numChunks
  let minR := ceilDiv minT (spec.numRanks * spec.portLimit)
  decide (lb ≤ minEdgeCost * minT + spec.alpha * minR)

-- ============================================================================
-- Shared Pure-Core Helper Lemmas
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

private theorem nodupList_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    (h : nodupList xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupList, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hin => by
      have := (contains_iff_mem xs x).mpr hin
      rw [this] at h
      cases h.1
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

private theorem ceilDiv_le_of_le_mul {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) :
    ceilDiv a b ≤ c := by
  unfold ceilDiv
  have hb0 : b ≠ 0 := by omega
  simp only [hb0, ↓reduceIte]
  by_cases ha : a = 0
  · subst ha
    have : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hlt : a + b - 1 < (c + 1) * b := by
      have : (c + 1) * b = c * b + b := by rw [Nat.succ_mul]
      omega
    have hdiv : (a + b - 1) / b < c + 1 := (Nat.div_lt_iff_lt_mul hb).mpr hlt
    omega

private theorem sumMap_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumMap (fun x => f x + g x) xs = sumMap f xs + sumMap g xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih => simp only [sumMap, ih]; omega

private theorem sumMap_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumMap f xs ≤ sumMap g xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [sumMap]
    have hx := h x (List.mem_cons_self _ _)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem sumMap_const {α : Type} (c : Nat) (xs : List α) :
    sumMap (fun _ => c) xs = c * xs.length := by
  induction xs with
  | nil => simp [sumMap]
  | cons _ xs ih =>
    simp only [sumMap, ih, List.length_cons, Nat.mul_succ]
    omega

private theorem maxMap_le {α : Type} (f : α → Nat) (xs : List α) (bound : Nat)
    (h : ∀ x ∈ xs, f x ≤ bound) :
    maxMap f xs ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [maxMap]
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self _ _), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem countP_eq_sumMap_ite {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = sumMap (fun x => if p x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, sumMap, ih]
    cases p x <;> simp <;> omega

private theorem countP_pos_of_exists {α : Type} {p : α → Bool} {xs : List α}
    (h : ∃ x ∈ xs, p x = true) : 1 ≤ xs.countP p := by
  rcases h with ⟨x, hx, hpx⟩
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    simp only [List.countP_cons]
    rcases hx with rfl | htl
    · rw [hpx]; simp
    · have := ih htl
      cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

private theorem countP_filter_eq {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).countP q = xs.countP (fun x => p x && q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases hpx : p x <;> cases hqx : q x <;> simp [ih, List.countP_cons, hqx]

private theorem sumMap_countP_disjoint_le {α β : Type} (p : β → α → Bool)
    (keys : List β) (hnd : keys.Nodup)
    (hdisj : ∀ x k1 k2, p k1 x = true → p k2 x = true → k1 = k2)
    (xs : List α) :
    sumMap (fun k => xs.countP (p k)) keys ≤ xs.length := by
  induction xs with
  | nil =>
    have h0 : sumMap (fun _ => 0) keys = 0 := by
      have := sumMap_const 0 keys
      simpa using this
    simp [h0]
  | cons x xs ih =>
    have hstep : sumMap (fun k => (x :: xs).countP (p k)) keys =
        sumMap (fun k => if p k x then 1 else 0) keys +
        sumMap (fun k => xs.countP (p k)) keys := by
      rw [← sumMap_add]
      congr 1; funext k
      simp only [List.countP_cons]
      cases p k x <;> simp <;> omega
    have hhit : sumMap (fun k => if p k x then 1 else 0) keys ≤ 1 := by
      clear ih hstep xs
      induction keys with
      | nil => simp [sumMap]
      | cons k ks ihk =>
        rw [List.nodup_cons] at hnd
        simp only [sumMap]
        cases hpk : p k x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ihk hnd.2
        · simp only [↓reduceIte]
          have hrest0 : sumMap (fun k' => if p k' x then 1 else 0) ks = 0 := by
            have : ∀ l, (∀ k' ∈ l, k' ≠ k) → sumMap (fun k' => if p k' x then 1 else 0) l = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons a as ihl =>
                simp only [sumMap]
                have ha_ne : a ≠ k := hl a (List.mem_cons_self _ _)
                have hpa : p a x = false := by
                  cases hp : p a x
                  · rfl
                  · exact absurd (hdisj x a k hp hpk) ha_ne
                simp [hpa, ihl (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
            exact this ks (fun k' hk' heq => hnd.1 (heq ▸ hk'))
          omega
    simp only [List.length_cons]
    omega

private theorem range_nodup (n : Nat) : (List.range n).Nodup :=
  List.nodup_range n

private def flatOps (rounds : List (List CommOp)) : List CommOp :=
  rounds.foldr List.append []

private theorem flatOps_cons (ops : List CommOp) (rest : List (List CommOp)) :
    flatOps (ops :: rest) = ops ++ flatOps rest := rfl

private theorem mem_flatOps_iff {rounds : List (List CommOp)} {op : CommOp} :
    op ∈ flatOps rounds ↔ ∃ ops ∈ rounds, op ∈ ops := by
  induction rounds with
  | nil => simp [flatOps]
  | cons r rs ih =>
    rw [flatOps_cons, List.mem_append, ih]
    constructor
    · rintro (hr | ⟨ops, hops, hop⟩)
      · exact ⟨r, List.mem_cons_self _ _, hr⟩
      · exact ⟨ops, List.mem_cons_of_mem _ hops, hop⟩
    · rintro ⟨ops, hops, hop⟩
      rw [List.mem_cons] at hops
      rcases hops with rfl | htl
      · exact Or.inl hop
      · exact Or.inr ⟨ops, htl, hop⟩

private theorem countP_flatOps_le (p : CommOp → Bool) (cap : Nat) (rounds : List (List CommOp))
    (hcap : ∀ ops ∈ rounds, ops.countP p ≤ cap) :
    (flatOps rounds).countP p ≤ rounds.length * cap := by
  induction rounds with
  | nil => simp [flatOps]
  | cons ops rest ih =>
    rw [flatOps_cons, List.countP_append, List.length_cons]
    have h1 := hcap ops (List.mem_cons_self _ _)
    have h2 := ih (fun o ho => hcap o (List.mem_cons_of_mem _ ho))
    have hmul : (rest.length + 1) * cap = rest.length * cap + cap := Nat.succ_mul rest.length cap
    omega

private theorem lookupEdgeCost_props (edges : List CommEdge) (u v c : Nat)
    (h : lookupEdgeCost edges u v = some c) :
    ∃ e ∈ edges, e.src = u ∧ e.dst = v ∧ e.cost = c := by
  induction edges with
  | nil => simp [lookupEdgeCost] at h
  | cons x xs ih =>
    unfold lookupEdgeCost at h
    simp only [List.find?_cons] at h
    cases hpx : (x.src == u && x.dst == v) with
    | true =>
      simp only [hpx] at h
      injection h with hcost
      rcases (Bool.and_eq_true _ _).mp hpx with ⟨hs, hd⟩
      exact ⟨x, List.Mem.head _, eq_of_beq hs, eq_of_beq hd, hcost⟩
    | false =>
      simp only [hpx] at h
      obtain ⟨e, hm, hs, hd, hc⟩ := ih h
      exact ⟨e, List.Mem.tail _ hm, hs, hd, hc⟩

-- Grid mask preservation helpers (re-proved privately since they are private in CommunicationSchedule)
private theorem setList_len {α : Type} (xs : List α) (i : Nat) (v : α) :
    (setList xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [setList]
    | succ k => simp [setList, ih]

private theorem getElem?_setList_eq' {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) : (setList xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [setList]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [setList, List.getElem?_cons_succ]
      exact ih k (by omega)

private theorem getElem?_setList_ne' {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) : (setList xs i v)[j]? = xs[j]? := by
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

private theorem getD_setList_eq' (xs : List Nat) (i : Nat) (v : Nat) (hi : i < xs.length) :
    (setList xs i v).getD i 0 = v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [setList]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [setList, List.getD_cons_succ]
      exact ih k (by omega)

private theorem getD_setList_ne' (xs : List Nat) (i j : Nat) (v : Nat) (hne : j ≠ i) :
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
    · rw [setList_len, hlen]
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
        rw [List.getElem?_eq_some_iff] at hgr
        obtain ⟨_, h⟩ := hgr
        exact h ▸ List.getElem_mem _
      have hrow_len : (setList row c m).length = numChunks := by
        rw [setList_len]; exact hrows row hrow_mem
      exact hsub grid r (setList row c m) hrow_len hrows row' hmem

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
      rw [List.getElem?_eq_some_iff] at hgr
      obtain ⟨_, h⟩ := hgr
      exact h ▸ List.getElem_mem _
    have hc_len : c < row.length := by have := hrows row hrow_mem; omega
    unfold setMask
    rw [hgr]
    by_cases hreq : r' = r
    · subst hreq
      have hget := getElem?_setList_eq' grid r' (setList row c m) hr_len
      unfold getMask
      rw [hget, hgr]
      simp only [beq_self_eq_true, Bool.true_and]
      by_cases hceq : c' = c
      · subst hceq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact getD_setList_eq' row c' m hc_len
      · have hcb : (c' == c) = false := by
          cases h : (c' == c)
          · rfl
          · exact absurd (eq_of_beq h) hceq
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        exact getD_setList_ne' row c c' m hceq
    · have hrb : (r' == r) = false := by
        cases h : (r' == r)
        · rfl
        · exact absurd (eq_of_beq h) hreq
      simp only [hrb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold getMask
      rw [getElem?_setList_ne' grid r r' (setList row c m) hreq]

/-- Step-level mask change tracking: if `getMask curMasks r c ≠ getMask fm r c`,
    then some `op ∈ ops` has `op.dst = r ∧ op.chunk = c`. -/
private theorem stepRoundOpsMask_change_exists
    (spec : CommSpec) (prevMasks curMasks : MaskGrid)
    (sentTargets anyTargets : List (Nat × Nat))
    (ops : List CommOp)
    (hwf : gridWellFormed spec.numRanks spec.numChunks curMasks = true) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentTargets anyTargets ops = some (fm, rc) →
      gridWellFormed spec.numRanks spec.numChunks fm = true ∧
      (∀ r c, getMask curMasks r c ≠ getMask fm r c →
        ∃ op ∈ ops, op.dst = r ∧ op.chunk = c) := by
  induction ops generalizing curMasks sentTargets anyTargets with
  | nil =>
    intro fm rc hs
    simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨hwf, fun _ _ hne => absurd rfl hne⟩
  | cons op rest ih =>
    intro fm rc hs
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
                ((op.dst, op.chunk) :: sentTargets) ((op.dst, op.chunk) :: anyTargets) rest with
              | none => rw [hsub] at hs; cases hs
              | some pair =>
                rcases pair with ⟨fm', rc'⟩
                rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks
                  op.dst op.chunk (getMask prevMasks op.src op.chunk) hwf
                obtain ⟨hwf_fm, hchg⟩ := ih _ _ _ hwf' fm' rc' hsub
                refine ⟨hwf_fm, ?_⟩
                intro r c hne
                by_cases hhit : op.dst = r ∧ op.chunk = c
                · exact ⟨op, List.Mem.head _, hhit.1, hhit.2⟩
                · have hsame : getMask (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk)) r c =
                      getMask curMasks r c := by
                    rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf hdst_lt hchk_lt]
                    have hf : (r == op.dst && c == op.chunk) = false := by
                      cases h1 : (r == op.dst) <;> cases h2 : (c == op.chunk) <;> simp
                      exact absurd ⟨(eq_of_beq h1).symm, (eq_of_beq h2).symm⟩ hhit
                    simp [hf]
                  obtain ⟨op', hop', hd', hc'⟩ := hchg r c (by rw [hsame]; exact hne)
                  exact ⟨op', List.Mem.tail _ hop', hd', hc'⟩
          | reduce =>
            rw [hkind] at hs; dsimp only at hs
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · cases hsub : stepRoundOpsMask spec prevMasks
                  (setMask curMasks op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk))
                  sentTargets ((op.dst, op.chunk) :: anyTargets) rest with
                | none => rw [hsub] at hs; cases hs
                | some pair =>
                  rcases pair with ⟨fm', rc'⟩
                  rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk) hwf
                  obtain ⟨hwf_fm, hchg⟩ := ih _ _ _ hwf' fm' rc' hsub
                  refine ⟨hwf_fm, ?_⟩
                  intro r c hne
                  by_cases hhit : op.dst = r ∧ op.chunk = c
                  · exact ⟨op, List.Mem.head _, hhit.1, hhit.2⟩
                  · have hsame : getMask (setMask curMasks op.dst op.chunk
                        (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk)) r c =
                        getMask curMasks r c := by
                      rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf hdst_lt hchk_lt]
                      have hf : (r == op.dst && c == op.chunk) = false := by
                        cases h1 : (r == op.dst) <;> cases h2 : (c == op.chunk) <;> simp
                        exact absurd ⟨(eq_of_beq h1).symm, (eq_of_beq h2).symm⟩ hhit
                      simp [hf]
                    obtain ⟨op', hop', hd', hc'⟩ := hchg r c (by rw [hsame]; exact hne)
                    exact ⟨op', List.Mem.tail _ hop', hd', hc'⟩
    · cases hs

private theorem simCommRounds_change_exists
    (spec : CommSpec) (masks : MaskGrid) (rounds : List (List CommOp))
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true) :
    ∀ fm bwCost, simCommRounds spec masks rounds = some (fm, bwCost) →
      ∀ r c, getMask masks r c ≠ getMask fm r c →
        ∃ op ∈ flatOps rounds, op.dst = r ∧ op.chunk = c := by
  induction rounds generalizing masks with
  | nil =>
    intro fm bwCost hs r c hne
    simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact absurd rfl hne
  | cons ops rest ih =>
    intro fm bwCost hs r c hne
    simp only [simCommRounds] at hs
    split at hs
    · cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp [hstep] at hs
      | some pair =>
        rcases pair with ⟨nextMasks, rc⟩
        simp only [hstep] at hs
        cases hrest : simCommRounds spec nextMasks rest with
        | none => simp [hrest] at hs
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨hwf_next, hchg1⟩ := stepRoundOpsMask_change_exists spec masks masks [] [] ops hwf nextMasks rc hstep
          by_cases hmid : getMask masks r c = getMask nextMasks r c
          · obtain ⟨op, hop, hd, hc⟩ := ih nextMasks hwf_next fm' restCost hrest r c (by rw [← hmid]; exact hne)
            exact ⟨op, by rw [flatOps_cons]; exact List.mem_append_right _ hop, hd, hc⟩
          · obtain ⟨op, hop, hd, hc⟩ := hchg1 r c hmid
            exact ⟨op, by rw [flatOps_cons]; exact List.mem_append_left _ hop, hd, hc⟩
    · cases hs

-- ============================================================================
-- Part 1: Weighted Ingress + Island-Cut Premium Soundness
-- ============================================================================

/-- Additive bandwidth cost lower bound per round:
    every op pays `≥ baseCost`, and every crossing op pays an additional `≥ crossPremium`. -/
private theorem roundTransferCost_weighted_ge
    (edges : List CommEdge) (islandOf : List Nat) (baseCost crossPremium : Nat)
    (hedge : ∀ e ∈ edges,
      baseCost ≤ e.cost ∧
      (islandOf.getD e.src 0 ≠ islandOf.getD e.dst 0 → baseCost + crossPremium ≤ e.cost))
    (ops : List CommOp) :
    ∀ rc, roundTransferCost edges ops = some rc →
      baseCost * ops.length +
      crossPremium * (ops.filter (fun op => islandOf.getD op.src 0 != islandOf.getD op.dst 0)).length ≤ rc := by
  induction ops with
  | nil =>
    intro rc h
    simp only [roundTransferCost, Option.some.injEq] at h
    subst h; simp
  | cons op rest ih =>
    intro rc h
    simp only [roundTransferCost] at h
    cases he : lookupEdgeCost edges op.src op.dst with
    | none => rw [he] at h; cases h
    | some c =>
      rw [he] at h
      cases hr : roundTransferCost edges rest with
      | none => rw [hr] at h; cases h
      | some rc' =>
        rw [hr, Option.some.injEq] at h
        subst h
        obtain ⟨e, he_mem, he_src, he_dst, he_cost⟩ := lookupEdgeCost_props edges op.src op.dst c he
        obtain ⟨hbase, hcross⟩ := hedge e he_mem
        have ih' := ih rc' hr
        simp only [List.length_cons, List.filter_cons, Nat.mul_succ]
        cases hcr : (islandOf.getD op.src 0 != islandOf.getD op.dst 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte, List.length_cons, Nat.mul_succ]
          have hne : islandOf.getD e.src 0 ≠ islandOf.getD e.dst 0 := by
            rw [he_src, he_dst]
            intro heq
            rw [heq] at hcr
            simp [bne] at hcr
          have hc_ge := hcross hne
          omega

private theorem totalTransferCost_weighted_ge
    (edges : List CommEdge) (islandOf : List Nat) (baseCost crossPremium : Nat)
    (hedge : ∀ e ∈ edges,
      baseCost ≤ e.cost ∧
      (islandOf.getD e.src 0 ≠ islandOf.getD e.dst 0 → baseCost + crossPremium ≤ e.cost))
    (rounds : List (List CommOp)) :
    ∀ bwCost, totalTransferCost edges rounds = some bwCost →
      baseCost * (flatOps rounds).length +
      crossPremium * ((flatOps rounds).filter (fun op => islandOf.getD op.src 0 != islandOf.getD op.dst 0)).length ≤ bwCost := by
  induction rounds with
  | nil =>
    intro bw h
    simp only [totalTransferCost, Option.some.injEq] at h
    subst h; simp [flatOps]
  | cons ops rest ih =>
    intro bw h
    simp only [totalTransferCost] at h
    cases hr : roundTransferCost edges ops with
    | none => rw [hr] at h; cases h
    | some rc =>
      rw [hr] at h
      cases ht : totalTransferCost edges rest with
      | none => rw [ht] at h; cases h
      | some restCost =>
        rw [ht, Option.some.injEq] at h
        subst h
        have h1 := roundTransferCost_weighted_ge edges islandOf baseCost crossPremium hedge ops rc hr
        have h2 := ih restCost ht
        rw [flatOps_cons, List.length_append, List.filter_append, List.length_append]
        have hm1 : baseCost * (ops.length + (flatOps rest).length) =
            baseCost * ops.length + baseCost * (flatOps rest).length := Nat.mul_add _ _ _
        have hm2 : crossPremium * ((ops.filter (fun op => islandOf.getD op.src 0 != islandOf.getD op.dst 0)).length +
            ((flatOps rest).filter (fun op => islandOf.getD op.src 0 != islandOf.getD op.dst 0)).length) =
            crossPremium * (ops.filter (fun op => islandOf.getD op.src 0 != islandOf.getD op.dst 0)).length +
            crossPremium * ((flatOps rest).filter (fun op => islandOf.getD op.src 0 != islandOf.getD op.dst 0)).length :=
          Nat.mul_add _ _ _
        omega

/-- Within a single round, if no rank in island `isl` holds bit `b` of chunk `c`
    in `prevMasks` or `curMasks`, yet some rank in `isl` holds bit `b` of chunk `c`
    in `fm`, then some `op ∈ ops` crosses into `isl` for chunk `c`. -/
private theorem stepRoundOpsMask_island_cross
    (spec : CommSpec) (islandOf : List Nat) (isl c b : Nat)
    (prevMasks curMasks : MaskGrid)
    (sentTargets anyTargets : List (Nat × Nat))
    (ops : List CommOp)
    (hwf : gridWellFormed spec.numRanks spec.numChunks curMasks = true)
    (hprev : ∀ r < spec.numRanks, islandOf.getD r 0 = isl → Nat.testBit (getMask prevMasks r c) b = false)
    (hcur : ∀ r < spec.numRanks, islandOf.getD r 0 = isl → Nat.testBit (getMask curMasks r c) b = false) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentTargets anyTargets ops = some (fm, rc) →
      (∃ t < spec.numRanks, islandOf.getD t 0 = isl ∧ Nat.testBit (getMask fm t c) b = true) →
      ∃ op ∈ ops, islandOf.getD op.src 0 ≠ isl ∧ islandOf.getD op.dst 0 = isl ∧ op.chunk = c := by
  induction ops generalizing curMasks sentTargets anyTargets with
  | nil =>
    intro fm rc hs hex
    simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    obtain ⟨t, ht_lt, ht_isl, ht_bit⟩ := hex
    rw [hcur t ht_lt ht_isl] at ht_bit
    cases ht_bit
  | cons op rest ih =>
    intro fm rc hs hex
    simp only [stepRoundOpsMask] at hs
    split at hs
    · rename_i hbnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
      rcases hbnd with ⟨⟨⟨hsrc_lt, hdst_lt⟩, _⟩, hchk_lt⟩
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
                ((op.dst, op.chunk) :: sentTargets) ((op.dst, op.chunk) :: anyTargets) rest with
              | none => rw [hsub] at hs; cases hs
              | some pair =>
                rcases pair with ⟨fm', rc'⟩
                rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                by_cases hcross : islandOf.getD op.dst 0 = isl ∧ op.chunk = c ∧
                    Nat.testBit (getMask prevMasks op.src c) b = true
                · rcases hcross with ⟨hdst_isl, hchk_eq, hsrc_bit⟩
                  have hsrc_ne : islandOf.getD op.src 0 ≠ isl := by
                    intro heq
                    rw [hprev op.src hsrc_lt heq] at hsrc_bit
                    cases hsrc_bit
                  exact ⟨op, List.Mem.head _, hsrc_ne, hdst_isl, hchk_eq⟩
                · have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk) hwf
                  have hcur' : ∀ r < spec.numRanks, islandOf.getD r 0 = isl →
                      Nat.testBit (getMask (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk)) r c) b = false := by
                    intro r hr hr_isl
                    rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf hdst_lt hchk_lt]
                    by_cases hhit : (r == op.dst && c == op.chunk) = true
                    · simp only [hhit, ↓reduceIte]
                      rcases (Bool.and_eq_true _ _).mp hhit with ⟨hr_eq, hc_eq⟩
                      have hrd : r = op.dst := eq_of_beq hr_eq
                      have hcd : c = op.chunk := eq_of_beq hc_eq
                      rw [← hcd]
                      cases hbit : Nat.testBit (getMask prevMasks op.src c) b
                      · rfl
                      · exact absurd ⟨hrd ▸ hr_isl, hcd.symm, hbit⟩ hcross
                    · simp only [hhit, ↓reduceIte]
                      exact hcur r hr hr_isl
                  obtain ⟨op', hop', hs', hd', hc'⟩ := ih _ _ _ hwf' hcur' fm' rc' hsub hex
                  exact ⟨op', List.Mem.tail _ hop', hs', hd', hc'⟩
          | reduce =>
            rw [hkind] at hs; dsimp only at hs
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · cases hsub : stepRoundOpsMask spec prevMasks
                  (setMask curMasks op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk))
                  sentTargets ((op.dst, op.chunk) :: anyTargets) rest with
                | none => rw [hsub] at hs; cases hs
                | some pair =>
                  rcases pair with ⟨fm', rc'⟩
                  rw [hsub, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  by_cases hcross : islandOf.getD op.dst 0 = isl ∧ op.chunk = c ∧
                      Nat.testBit (getMask prevMasks op.src c) b = true
                  · rcases hcross with ⟨hdst_isl, hchk_eq, hsrc_bit⟩
                    have hsrc_ne : islandOf.getD op.src 0 ≠ isl := by
                      intro heq
                      rw [hprev op.src hsrc_lt heq] at hsrc_bit
                      cases hsrc_bit
                    exact ⟨op, List.Mem.head _, hsrc_ne, hdst_isl, hchk_eq⟩
                  · have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks op.dst op.chunk (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk) hwf
                    have hcur' : ∀ r < spec.numRanks, islandOf.getD r 0 = isl →
                        Nat.testBit (getMask (setMask curMasks op.dst op.chunk
                          (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk)) r c) b = false := by
                      intro r hr hr_isl
                      rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf hdst_lt hchk_lt]
                      by_cases hhit : (r == op.dst && c == op.chunk) = true
                      · simp only [hhit, ↓reduceIte]
                        rcases (Bool.and_eq_true _ _).mp hhit with ⟨hr_eq, hc_eq⟩
                        have hrd : r = op.dst := eq_of_beq hr_eq
                        have hcd : c = op.chunk := eq_of_beq hc_eq
                        rw [Nat.testBit_or, ← hcd, ← hrd, hcur r hr hr_isl, Bool.false_or]
                        cases hbit : Nat.testBit (getMask prevMasks op.src c) b
                        · rfl
                        · exact absurd ⟨hrd ▸ hr_isl, hcd.symm, hbit⟩ hcross
                      · simp only [hhit, ↓reduceIte]
                        exact hcur r hr hr_isl
                    obtain ⟨op', hop', hs', hd', hc'⟩ := ih _ _ _ hwf' hcur' fm' rc' hsub hex
                    exact ⟨op', List.Mem.tail _ hop', hs', hd', hc'⟩
    · cases hs

/-- Multi-round island-crossing lemma: if no rank in island `isl` initially holds
    bit `b` of chunk `c`, yet some rank in `isl` holds bit `b` of chunk `c` at
    completion, then some operation in `flatOps rounds` crosses into `isl` for chunk `c`. -/
private theorem simCommRounds_island_cross
    (spec : CommSpec) (islandOf : List Nat) (isl c b : Nat)
    (masks : MaskGrid) (rounds : List (List CommOp))
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true)
    (hinit : ∀ r < spec.numRanks, islandOf.getD r 0 = isl → Nat.testBit (getMask masks r c) b = false) :
    ∀ fm bwCost, simCommRounds spec masks rounds = some (fm, bwCost) →
      (∃ t < spec.numRanks, islandOf.getD t 0 = isl ∧ Nat.testBit (getMask fm t c) b = true) →
      ∃ op ∈ flatOps rounds, islandOf.getD op.src 0 ≠ isl ∧ islandOf.getD op.dst 0 = isl ∧ op.chunk = c := by
  induction rounds generalizing masks with
  | nil =>
    intro fm bwCost hs hex
    simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    obtain ⟨t, ht_lt, ht_isl, ht_bit⟩ := hex
    rw [hinit t ht_lt ht_isl] at ht_bit
    cases ht_bit
  | cons ops rest ih =>
    intro fm bwCost hs hex
    simp only [simCommRounds] at hs
    split at hs
    · cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp [hstep] at hs
      | some pair =>
        rcases pair with ⟨nextMasks, rc⟩
        simp only [hstep] at hs
        cases hrest : simCommRounds spec nextMasks rest with
        | none => simp [hrest] at hs
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨hwf_next, _⟩ := stepRoundOpsMask_change_exists spec masks masks [] [] ops hwf nextMasks rc hstep
          by_cases hnow : ∃ t < spec.numRanks, islandOf.getD t 0 = isl ∧ Nat.testBit (getMask nextMasks t c) b = true
          · obtain ⟨op, hop, hs', hd', hc'⟩ :=
              stepRoundOpsMask_island_cross spec islandOf isl c b masks masks [] [] ops hwf hinit hinit nextMasks rc hstep hnow
            exact ⟨op, by rw [flatOps_cons]; exact List.mem_append_left _ hop, hs', hd', hc'⟩
          · have hnext_false : ∀ r < spec.numRanks, islandOf.getD r 0 = isl →
                Nat.testBit (getMask nextMasks r c) b = false := by
              intro r hr hr_isl
              cases hbit : Nat.testBit (getMask nextMasks r c) b
              · rfl
              · exact absurd ⟨r, hr, hr_isl, hbit⟩ hnow
            obtain ⟨op, hop, hs', hd', hc'⟩ := ih nextMasks hwf_next hnext_false fm' restCost hrest hex
            exact ⟨op, by rw [flatOps_cons]; exact List.mem_append_right _ hop, hs', hd', hc'⟩
    · cases hs

/-- **Universal Weighted-Ingress + Island-Cut Premium Lower Bound Theorem
    (`checkWeightedIngressCutLB_sound`)**:
    If `checkWeightedIngressCutLB spec cert lb = true`, then EVERY valid schedule
    accepted by `checkCommSchedule spec rounds expectedCost = true` satisfies
    `lb ≤ expectedCost`. -/
theorem checkWeightedIngressCutLB_sound
    (spec : CommSpec)
    (cert : WeightedIngressCutCert)
    (lb : Nat)
    (hlb : checkWeightedIngressCutLB spec cert lb = true)
    (rounds : List (List CommOp))
    (expectedCost : Nat)
    (hacc : checkCommSchedule spec rounds expectedCost = true) :
    lb ≤ expectedCost := by
  -- Unpack checkWeightedIngressCutLB
  unfold checkWeightedIngressCutLB at hlb
  dsimp only at hlb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlb
  obtain ⟨⟨⟨⟨⟨⟨⟨hwf_init, _⟩, hpl_pos⟩, _⟩, hedge_ok⟩, hnodup_cw⟩, hcw_ok⟩, hlb_le⟩ := hlb
  have hedge_props : ∀ e ∈ spec.edges,
      cert.baseEdgeCost ≤ e.cost ∧
      (cert.islandOf.getD e.src 0 ≠ cert.islandOf.getD e.dst 0 →
        cert.baseEdgeCost + cert.crossPremium ≤ e.cost) := by
    intro e he
    have h := hedge_ok e he
    refine ⟨h.1, ?_⟩
    intro hne
    have hcr : (cert.islandOf.getD e.src 0 != cert.islandOf.getD e.dst 0) = true := by
      cases hb : (cert.islandOf.getD e.src 0 == cert.islandOf.getD e.dst 0)
      · simp only [bne, hb]; rfl
      · exact absurd (eq_of_beq hb) hne
    have h2 := h.2
    rw [hcr] at h2
    simpa using h2
  -- Unpack checkCommSchedule
  have ⟨_, _, hports_all, ⟨bwCost, htc_eq, hcost_eq⟩, _⟩ :=
    checkCommSchedule_sound spec rounds expectedCost hacc
  unfold checkCommSchedule at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨_, hsim_body⟩ := hacc
  cases hsr : simCommRounds spec spec.initMasks rounds with
  | none => rw [hsr] at hsim_body; cases hsim_body
  | some pair =>
    rcases pair with ⟨finalMasks, bwCost'⟩
    rw [hsr, Bool.and_eq_true, beq_iff_eq] at hsim_body
    obtain ⟨htgt_ok, hcost_eq'⟩ := hsim_body
    have hbw_eq : bwCost = bwCost' := by omega
    subst hbw_eq
    simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_ok
    -- 1. Additive edge-cost bound
    let isCross : CommOp → Bool := fun op => cert.islandOf.getD op.src 0 != cert.islandOf.getD op.dst 0
    have hbw_ge := totalTransferCost_weighted_ge spec.edges cert.islandOf cert.baseEdgeCost cert.crossPremium
      hedge_props rounds bwCost htc_eq
    -- 2. Ingress demand per rank and total
    have hrank_ing_le : ∀ r < spec.numRanks,
        rankIngressNeeds spec r ≤ (flatOps rounds).countP (fun op => op.dst == r) := by
      intro r hr
      unfold rankIngressNeeds
      rw [countP_eq_sumMap_ite]
      have hle1 : sumMap (fun c => if ingressNeed spec r c then 1 else 0) (List.range spec.numChunks) ≤
          sumMap (fun c => ((flatOps rounds).filter (fun op => op.dst == r)).countP (fun op => op.chunk == c))
            (List.range spec.numChunks) := by
        apply sumMap_le
        intro c hc
        have hc_lt : c < spec.numChunks := List.mem_range.mp hc
        cases hing : ingressNeed spec r c
        · simp
        · simp only [↓reduceIte]
          unfold ingressNeed at hing
          rcases (Bool.and_eq_true _ _).mp hing with ⟨htm_ne0, hinit_ne⟩
          have htm0 : getMask spec.targetMasks r c ≠ 0 := by
            intro hz; rw [hz] at htm_ne0; simp [bne] at htm_ne0
          have hfin_eq : getMask finalMasks r c = getMask spec.targetMasks r c := by
            rcases htgt_ok r hr c hc_lt with hz | heq
            · exact absurd hz htm0
            · exact heq
          have hchg : getMask spec.initMasks r c ≠ getMask finalMasks r c := by
            rw [hfin_eq]
            intro heq; rw [heq] at hinit_ne; simp [bne] at hinit_ne
          obtain ⟨op, hop, hd, hc_eq⟩ :=
            simCommRounds_change_exists spec spec.initMasks rounds hwf_init finalMasks bwCost hsr r c hchg
          apply countP_pos_of_exists
          refine ⟨op, List.mem_filter.mpr ⟨hop, by simp [hd]⟩, by simp [hc_eq]⟩
      have hle2 : sumMap (fun c => ((flatOps rounds).filter (fun op => op.dst == r)).countP (fun op => op.chunk == c))
            (List.range spec.numChunks) ≤ ((flatOps rounds).filter (fun op => op.dst == r)).length :=
        sumMap_countP_disjoint_le (fun c (op : CommOp) => op.chunk == c) (List.range spec.numChunks)
          (range_nodup spec.numChunks) (fun op c1 c2 h1 h2 => (eq_of_beq h1).symm.trans (eq_of_beq h2)) _
      have hlen_eq : ((flatOps rounds).filter (fun op => op.dst == r)).length =
          (flatOps rounds).countP (fun op => op.dst == r) := (List.countP_eq_length_filter _ _).symm
      omega
    have hD_le : totalIngressNeeds spec ≤ (flatOps rounds).length := by
      unfold totalIngressNeeds
      have h1 : sumMap (rankIngressNeeds spec) (List.range spec.numRanks) ≤
          sumMap (fun r => (flatOps rounds).countP (fun op => op.dst == r)) (List.range spec.numRanks) :=
        sumMap_le _ _ _ (fun r hr => hrank_ing_le r (List.mem_range.mp hr))
      have h2 := sumMap_countP_disjoint_le (fun r op => op.dst == r) (List.range spec.numRanks)
        (range_nodup spec.numRanks) (fun op r1 r2 h1 h2 => (eq_of_beq h1).symm.trans (eq_of_beq h2)) (flatOps rounds)
      omega
    -- 3. Rounds lower bound via maxIngressNeed and portLimit
    have hmax_le_r : maxIngressNeed spec ≤ rounds.length * spec.portLimit := by
      unfold maxIngressNeed
      apply maxMap_le
      intro r hr
      have hr_lt := List.mem_range.mp hr
      have h1 := hrank_ing_le r hr_lt
      have h2 : (flatOps rounds).countP (fun op => op.dst == r) ≤ rounds.length * spec.portLimit := by
        apply countP_flatOps_le
        intro ops hops
        have hp := hports_all ops hops
        simp only [checkRoundPorts, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp
        rw [List.countP_eq_length_filter]
        exact (hp r hr_lt).2
      omega
    have hrounds_ge : ceilDiv (maxIngressNeed spec) spec.portLimit ≤ rounds.length :=
      ceilDiv_le_of_le_mul hpl_pos hmax_le_r
    -- 4. Island crossing witness lower bound: X ≤ ((flatOps rounds).filter isCross).length
    have hX_le : cert.crossWitnesses.length ≤ ((flatOps rounds).filter isCross).length := by
      have hnd_keys : (cert.crossWitnesses.map (fun w => (w.islandId, w.chunk))).Nodup :=
        nodupList_nodup _ hnodup_cw
      have hkey_le : cert.crossWitnesses.length ≤
          sumMap (fun k : Nat × Nat =>
            ((flatOps rounds).filter isCross).countP (fun op =>
              (cert.islandOf.getD op.dst 0 == k.1) && (op.chunk == k.2)))
            (cert.crossWitnesses.map (fun w => (w.islandId, w.chunk))) := by
        have hlen_sum : ∀ (ws : List IslandCrossWitness),
            (∀ w ∈ ws, checkIslandCrossWitness spec cert.islandOf w = true) →
            ws.length ≤ sumMap (fun k : Nat × Nat =>
              ((flatOps rounds).filter isCross).countP (fun op =>
                (cert.islandOf.getD op.dst 0 == k.1) && (op.chunk == k.2)))
              (ws.map (fun w => (w.islandId, w.chunk))) := by
          intro ws
          induction ws with
          | nil => intro _; simp [sumMap]
          | cons w ws ih =>
            intro hok
            simp only [List.length_cons, List.map_cons, sumMap]
            have hw := hok w (List.Mem.head _)
            unfold checkIslandCrossWitness at hw
            simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_true_eq] at hw
            obtain ⟨⟨⟨⟨⟨⟨hc_lt, ht_lt⟩, _⟩, ht_isl_b⟩, htm_ne0⟩, ht_bit⟩, hinit_all⟩ := hw
            have ht_isl : cert.islandOf.getD w.targetRank 0 = w.islandId := eq_of_beq ht_isl_b
            have htm0 : getMask spec.targetMasks w.targetRank w.chunk ≠ 0 := by
              intro hz; rw [hz] at htm_ne0; simp [bne] at htm_ne0
            have hfin_eq : getMask finalMasks w.targetRank w.chunk = getMask spec.targetMasks w.targetRank w.chunk := by
              rcases htgt_ok w.targetRank ht_lt w.chunk hc_lt with hz | heq
              · exact absurd hz htm0
              · exact heq
            have hinit_false : ∀ r < spec.numRanks, cert.islandOf.getD r 0 = w.islandId →
                Nat.testBit (getMask spec.initMasks r w.chunk) w.bitIdx = false := by
              intro r hr hr_isl
              rcases hinit_all r hr with hne | hbf
              · exfalso; rw [hr_isl] at hne; simp [bne] at hne
              · exact hbf
            have hex_fin : ∃ t < spec.numRanks, cert.islandOf.getD t 0 = w.islandId ∧
                Nat.testBit (getMask finalMasks t w.chunk) w.bitIdx = true :=
              ⟨w.targetRank, ht_lt, ht_isl, hfin_eq ▸ ht_bit⟩
            obtain ⟨op, hop, hs_ne, hd_eq, hc_eq⟩ :=
              simCommRounds_island_cross spec cert.islandOf w.islandId w.chunk w.bitIdx
                spec.initMasks rounds hwf_init hinit_false finalMasks bwCost hsr hex_fin
            have hop_cr : isCross op = true := by
              dsimp only [isCross]
              rw [hd_eq]
              cases hb : (cert.islandOf.getD op.src 0 == w.islandId)
              · simp only [bne, hb]; rfl
              · exact absurd (eq_of_beq hb) hs_ne
            have h1 : 1 ≤ ((flatOps rounds).filter isCross).countP (fun op =>
                (cert.islandOf.getD op.dst 0 == w.islandId) && (op.chunk == w.chunk)) := by
              apply countP_pos_of_exists
              refine ⟨op, List.mem_filter.mpr ⟨hop, hop_cr⟩, ?_⟩
              rw [hd_eq, hc_eq]
              simp only [beq_self_eq_true, Bool.and_self]
            have hrest := ih (fun x hx => hok x (List.Mem.tail _ hx))
            omega
        exact hlen_sum cert.crossWitnesses hcw_ok
      have hdisj_le := sumMap_countP_disjoint_le
        (fun (k : Nat × Nat) (op : CommOp) => (cert.islandOf.getD op.dst 0 == k.1) && (op.chunk == k.2))
        (cert.crossWitnesses.map (fun w => (w.islandId, w.chunk)))
        hnd_keys
        (fun op k1 k2 h1 h2 => by
          rcases (Bool.and_eq_true _ _).mp h1 with ⟨a1, b1⟩
          rcases (Bool.and_eq_true _ _).mp h2 with ⟨a2, b2⟩
          have ea : k1.1 = k2.1 := (eq_of_beq a1).symm.trans (eq_of_beq a2)
          have eb : k1.2 = k2.2 := (eq_of_beq b1).symm.trans (eq_of_beq b2)
          cases k1; cases k2; simp only at ea eb; rw [ea, eb])
        ((flatOps rounds).filter isCross)
      omega
    -- 5. Combine all bounds
    have hm1 : cert.baseEdgeCost * totalIngressNeeds spec ≤ cert.baseEdgeCost * (flatOps rounds).length :=
      Nat.mul_le_mul_left _ hD_le
    have hm2 : cert.crossPremium * cert.crossWitnesses.length ≤
        cert.crossPremium * ((flatOps rounds).filter isCross).length :=
      Nat.mul_le_mul_left _ hX_le
    dsimp only [isCross] at hm2
    have hm3 : spec.alpha * ceilDiv (maxIngressNeed spec) spec.portLimit ≤ spec.alpha * rounds.length :=
      Nat.mul_le_mul_left _ hrounds_ge
    omega

-- ============================================================================
-- Part 2: Full-Mask AllReduce Transfer + Round Lower Bound
-- ============================================================================

/-- Predicate: bitmask `m` contains all bits `0 .. numRanks - 1`. -/
private def hasFullMask (numRanks m : Nat) : Bool :=
  (List.range numRanks).all (fun b => Nat.testBit m b)

/-- Canonical representative check for color function `col`: `r` is the smallest
    rank carrying color `col r`. -/
private def isColorRep (col : Nat → Nat) (r : Nat) : Bool :=
  (List.range r).all (fun r' => col r' != col r)

/-- Number of distinct colors present on `{0 .. N - 1}`. -/
private def numColorComps (col : Nat → Nat) (N : Nat) : Nat :=
  (List.range N).countP (isColorRep col)

/-- Merge the color class of `v` into the color class of `u`. -/
private def mergeColor (col : Nat → Nat) (u v : Nat) : Nat → Nat :=
  fun r => if col r == col v then col u else col r

private theorem mergeColor_eq_uv (col : Nat → Nat) (u v : Nat) :
    mergeColor col u v u = mergeColor col u v v := by
  unfold mergeColor
  simp only [beq_self_eq_true, ↓reduceIte]
  split <;> rfl

private theorem mergeColor_mono (col : Nat → Nat) (u v a b : Nat) (h : col a = col b) :
    mergeColor col u v a = mergeColor col u v b := by
  unfold mergeColor
  rw [h]

private theorem numColorComps_id (N : Nat) : numColorComps (fun r => r) N = N := by
  unfold numColorComps
  have hall : ∀ r ∈ List.range N, isColorRep (fun r => r) r = true := by
    intro r _
    unfold isColorRep
    rw [List.all_eq_true]
    intro r' hr'
    have hlt := List.mem_range.mp hr'
    cases h : (r' == r)
    · simp [bne, h]
    · have := eq_of_beq h; omega
  have h1 : (List.range N).countP (isColorRep (fun r => r)) = (List.range N).length := by
    have : ∀ (xs : List Nat) (p : Nat → Bool), (∀ x ∈ xs, p x = true) → xs.countP p = xs.length := by
      intro xs p hp
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.countP_cons, List.length_cons, hp x (List.Mem.head _), ↓reduceIte]
        rw [ih (fun y hy => hp y (List.Mem.tail _ hy))]
    exact this _ _ hall
  rw [h1, List.length_range]

private theorem numColorComps_pos (col : Nat → Nat) {N : Nat} (hN : 1 ≤ N) :
    1 ≤ numColorComps col N := by
  unfold numColorComps
  apply countP_pos_of_exists
  refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
  simp [isColorRep]

private theorem numColorComps_const (col : Nat → Nat) {N : Nat} (hN : 1 ≤ N)
    (hconst : ∀ a < N, ∀ b < N, col a = col b) :
    numColorComps col N = 1 := by
  unfold numColorComps
  have hsplit : ∀ k, k ≤ N → 1 ≤ k → (List.range k).countP (isColorRep col) = 1 := by
    intro k hk h1
    induction k with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.countP_append]
      cases m with
      | zero =>
        simp [isColorRep]
      | succ m' =>
        have hih := ih (by omega) (by omega)
        have hnotrep : isColorRep col (m' + 1) = false := by
          unfold isColorRep
          cases h : (List.range (m' + 1)).all (fun r' => col r' != col (m' + 1))
          · rfl
          · exfalso
            rw [List.all_eq_true] at h
            have h0 := h 0 (List.mem_range.mpr (by omega))
            have heq := hconst 0 (by omega) (m' + 1) (by omega)
            rw [heq] at h0
            simp [bne] at h0
        simp [hih, hnotrep]
  exact hsplit N (Nat.le_refl N) hN

private theorem countP_drop_at_most_one {α : Type} (p q : α → Bool) (xs : List α)
    (hnd : xs.Nodup)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → q a = false → p b = true → q b = false → a = b) :
    xs.countP p ≤ xs.countP q + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    by_cases hdrop : p x = true ∧ q x = false
    · have hrest : xs.countP p ≤ xs.countP q := by
        have hle : ∀ (ys : List α), (∀ y ∈ ys, p y = true → q y = true) → ys.countP p ≤ ys.countP q := by
          intro ys hy
          induction ys with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.countP_cons]
            have hy' := ihy (fun z hz => hy z (List.Mem.tail _ hz))
            cases hpy : p y
            · cases q y <;> simp <;> omega
            · have hqy := hy y (List.Mem.head _) hpy
              simp [hqy]; omega
        apply hle
        intro y hy hpy
        cases hqy : q y
        · exfalso
          have hxy := huniq x (List.Mem.head _) y (List.Mem.tail _ hy) hdrop.1 hdrop.2 hpy hqy
          exact hnd.1 (hxy ▸ hy)
        · rfl
      rw [hdrop.1, hdrop.2]; simp; omega
    · have hih := ih hnd.2 (fun a ha b hb => huniq a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))
      cases hpx : p x <;> cases hqx : q x
      · simp; omega
      · simp; omega
      · exact absurd ⟨hpx, hqx⟩ hdrop
      · simp; omega

/-- Core component-count lemma: merging two colors reduces `numColorComps` by at most 1! -/
private theorem numColorComps_merge_ge (col : Nat → Nat) (u v N : Nat) :
    numColorComps col N ≤ numColorComps (mergeColor col u v) N + 1 := by
  unfold numColorComps
  apply countP_drop_at_most_one (isColorRep col) (isColorRep (mergeColor col u v))
    (List.range N) (range_nodup N)
  intro a _ b _ hpa hqa hpb hqb
  -- Helper: if isColorRep col r = true and isColorRep (mergeColor col u v) r = false,
  -- then either (col r = col v ∧ ∃ r' < r, col r' = col u) or (col r = col u ∧ ∃ r' < r, col r' = col v)
  have hchar : ∀ r, isColorRep col r = true → isColorRep (mergeColor col u v) r = false →
      (∀ r' < r, col r' ≠ col r) ∧
      ((col r = col v ∧ ∃ r' < r, col r' = col u) ∨
       (col r = col u ∧ ∃ r' < r, col r' = col v)) := by
    intro r hpr hqr
    have hmin : ∀ r' < r, col r' ≠ col r := by
      intro r' hr' heq
      unfold isColorRep at hpr
      rw [List.all_eq_true] at hpr
      have h := hpr r' (List.mem_range.mpr hr')
      rw [heq] at h; simp [bne] at h
    refine ⟨hmin, ?_⟩
    unfold isColorRep at hqr
    have hex : ∃ r' < r, mergeColor col u v r' = mergeColor col u v r := by
      by_cases h : ∀ r' ∈ List.range r, (mergeColor col u v r' != mergeColor col u v r) = true
      · have := List.all_eq_true.mpr h
        rw [this] at hqr; cases hqr
      · simp only [Classical.not_forall] at h
        obtain ⟨r', hr', hne⟩ := h
        have hlt := List.mem_range.mp hr'
        cases hb : (mergeColor col u v r' == mergeColor col u v r)
        · exfalso; apply hne; simp [bne, hb]
        · exact ⟨r', hlt, eq_of_beq hb⟩
    obtain ⟨r', hr', heq'⟩ := hex
    have hne : col r' ≠ col r := hmin r' hr'
    unfold mergeColor at heq'
    by_cases h1 : col r' = col v <;> by_cases h2 : col r = col v
    · omega
    · simp only [h1, beq_self_eq_true, ↓reduceIte] at heq'
      have h2f : (col r == col v) = false := by
        cases h : (col r == col v)
        · rfl
        · exact absurd (eq_of_beq h) h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at heq'
      exact Or.inr ⟨heq'.symm, r', hr', h1⟩
    · have h1f : (col r' == col v) = false := by
        cases h : (col r' == col v)
        · rfl
        · exact absurd (eq_of_beq h) h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at heq'
      exact Or.inl ⟨h2, r', hr', heq'⟩
    · have h1f : (col r' == col v) = false := by
        cases h : (col r' == col v)
        · rfl
        · exact absurd (eq_of_beq h) h1
      have h2f : (col r == col v) = false := by
        cases h : (col r == col v)
        · rfl
        · exact absurd (eq_of_beq h) h2
      simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte] at heq'
      exact absurd heq' hne
  obtain ⟨hmin_a, hcases_a⟩ := hchar a hpa hqa
  obtain ⟨hmin_b, hcases_b⟩ := hchar b hpb hqb
  rcases hcases_a with ⟨hav, ra, hra, hra_u⟩ | ⟨hau, ra, hra, hra_v⟩
  · rcases hcases_b with ⟨hbv, _, _, _⟩ | ⟨hbu, rb, hrb, hrb_v⟩
    · -- Both have color col v and are minimal reps of col v, so a = b
      by_cases hab : a < b
      · exact absurd (hav.trans hbv.symm) (hmin_b a hab)
      · by_cases hba : b < a
        · exact absurd (hbv.trans hav.symm) (hmin_a b hba)
        · omega
    · -- a is rep of col v (with ra < a having col u), b is rep of col u (with rb < b having col v)
      have h1 : ¬(rb < a) := fun hlt => hmin_a rb hlt (hrb_v.trans hav.symm)
      have h2 : ¬(ra < b) := fun hlt => hmin_b ra hlt (hra_u.trans hbu.symm)
      omega
  · rcases hcases_b with ⟨hbv, rb, hrb, hrb_u⟩ | ⟨hbu, _, _, _⟩
    · have h1 : ¬(rb < a) := fun hlt => hmin_a rb hlt (hrb_u.trans hau.symm)
      have h2 : ¬(ra < b) := fun hlt => hmin_b ra hlt (hra_v.trans hbv.symm)
      omega
    · by_cases hab : a < b
      · exact absurd (hau.trans hbu.symm) (hmin_b a hab)
      · by_cases hba : b < a
        · exact absurd (hbu.trans hau.symm) (hmin_a b hba)
        · omega

/-- Color-component invariant on a `MaskGrid` for a fixed chunk `c`:
    every bit `b < N` present on rank `r < N` belongs to `r`'s color class. -/
private def GridColOk (N c : Nat) (col : Nat → Nat) (g : MaskGrid) : Prop :=
  ∀ r < N, ∀ b < N, Nat.testBit (getMask g r c) b = true → col b = col r

private theorem gridColOk_merge {N c : Nat} {col : Nat → Nat} {g : MaskGrid} (u v : Nat)
    (h : GridColOk N c col g) : GridColOk N c (mergeColor col u v) g :=
  fun r hr b hb hbit => mergeColor_mono col u v b r (h r hr b hb hbit)

/-- Suffix bound: given remaining ops `ops` of the current round plus `restRounds`,
    if at least `k` distinct ranks lack `fullMask` in `curMasks` while all ranks
    have `fullMask` in `finalMasks`, then the remaining chunk-`c` ops have length `≥ N - 1`. -/
private theorem remaining_ops_suffix_ge
    (spec : CommSpec) (c rStar : Nat) (hrStar : rStar < spec.numRanks)
    (prevMasks curMasks finalMasks : MaskGrid)
    (sentTargets anyTargets : List (Nat × Nat))
    (ops : List CommOp) (restRounds : List (List CommOp))
    (hwf : gridWellFormed spec.numRanks spec.numChunks curMasks = true)
    (hstep_rest : ∃ nextMasks rc restCost,
      stepRoundOpsMask spec prevMasks curMasks sentTargets anyTargets ops = some (nextMasks, rc) ∧
      simCommRounds spec nextMasks restRounds = some (finalMasks, restCost))
    (hothers : ∀ r < spec.numRanks, r ≠ rStar → hasFullMask spec.numRanks (getMask curMasks r c) = false)
    (hfinal : ∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask finalMasks r c) = true) :
    spec.numRanks - 1 ≤ ((ops ++ flatOps restRounds).filter (fun op => op.chunk == c)).length := by
  obtain ⟨nextMasks, rc, restCost, hstep, hsim⟩ := hstep_rest
  obtain ⟨hwf_next, hchg1⟩ := stepRoundOpsMask_change_exists spec prevMasks curMasks sentTargets anyTargets ops hwf nextMasks rc hstep
  have hchg_all : ∀ r < spec.numRanks, r ≠ rStar →
      ∃ op ∈ (ops ++ flatOps restRounds).filter (fun op => op.chunk == c), op.dst = r := by
    intro r hr hne
    have hdiff : getMask curMasks r c ≠ getMask finalMasks r c := by
      intro heq
      have h1 := hothers r hr hne
      have h2 := hfinal r hr
      rw [heq] at h1
      rw [h1] at h2
      cases h2
    by_cases hmid : getMask curMasks r c = getMask nextMasks r c
    · obtain ⟨op, hop, hd, hc⟩ :=
        simCommRounds_change_exists spec nextMasks restRounds hwf_next finalMasks restCost hsim r c (by rw [← hmid]; exact hdiff)
      exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_right _ hop, by simp [hc]⟩, hd⟩
    · obtain ⟨op, hop, hd, hc⟩ := hchg1 r c hmid
      exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [hc]⟩, hd⟩
  let otherRanks := (List.range spec.numRanks).filter (fun r => r != rStar)
  have hnd_other : otherRanks.Nodup := by
    have hfilt_nd : ∀ (xs : List Nat) (p : Nat → Bool), xs.Nodup → (xs.filter p).Nodup := by
      intro xs p hnd
      induction xs with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.filter_cons]
        cases p x
        · exact ih hnd.2
        · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
    exact hfilt_nd _ _ (range_nodup spec.numRanks)
  have hlen_other : otherRanks.length = spec.numRanks - 1 := by
    have hsub : ∀ n k, k < n → ((List.range n).filter (fun r => r != k)).length = n - 1 := by
      intro n k hk
      induction n with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append]
        by_cases hkm : k = m
        · subst hkm
          have hall : (List.range k).filter (fun r => r != k) = List.range k := by
            apply List.filter_eq_self.mpr
            intro r hr
            have hlt := List.mem_range.mp hr
            cases hb : (r == k)
            · simp [bne, hb]
            · have := eq_of_beq hb; omega
          simp [hall]
        · have hne : (m != k) = true := by
            cases hb : (m == k)
            · simp [bne, hb]
            · exact absurd (eq_of_beq hb).symm hkm
          have hih := ih (by omega)
          simp only [List.filter_cons, hne, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
          omega
    exact hsub spec.numRanks rStar hrStar
  have hsum_ge : otherRanks.length ≤
      sumMap (fun r => ((ops ++ flatOps restRounds).filter (fun op => op.chunk == c)).countP (fun op => op.dst == r))
        otherRanks := by
    have h1 : otherRanks.length = sumMap (fun _ => 1) otherRanks := by
      rw [sumMap_const]; omega
    rw [h1]
    apply sumMap_le
    intro r hr
    have hr' := List.mem_filter.mp hr
    have hr_lt := List.mem_range.mp hr'.1
    have hr_ne : r ≠ rStar := by
      intro heq; have h2 := hr'.2; rw [heq] at h2; simp [bne] at h2
    obtain ⟨op, hop, hd⟩ := hchg_all r hr_lt hr_ne
    exact countP_pos_of_exists ⟨op, hop, by simp [hd]⟩
  have hsum_le := sumMap_countP_disjoint_le
    (fun r op => op.dst == r) otherRanks hnd_other
    (fun op r1 r2 h1 h2 => (eq_of_beq h1).symm.trans (eq_of_beq h2))
    ((ops ++ flatOps restRounds).filter (fun op => op.chunk == c))
  omega

/-- Combined prefix + suffix transfer bound for a single chunk `c`:
    starting from any color partition `col` where no rank holds the full mask yet,
    at least `(numColorComps col N - 1) + (N - 1)` chunk-`c` operations are required. -/
private theorem simCommRounds_fullAllReduce_chunk_ge
    (spec : CommSpec) (c : Nat) (hN : 2 ≤ spec.numRanks) (hc : c < spec.numChunks)
    (finalMasks : MaskGrid)
    (hfinal : ∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask finalMasks r c) = true) :
    ∀ (rounds : List (List CommOp)) (masks : MaskGrid) (col : Nat → Nat) (bwCost : Nat),
      gridWellFormed spec.numRanks spec.numChunks masks = true →
      GridColOk spec.numRanks c col masks →
      (∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask masks r c) = false) →
      simCommRounds spec masks rounds = some (finalMasks, bwCost) →
      (numColorComps col spec.numRanks - 1) + (spec.numRanks - 1) ≤
        ((flatOps rounds).filter (fun op => op.chunk == c)).length := by
  intro rounds
  induction rounds with
  | nil =>
    intro masks col bwCost _ _ hnone hsim
    simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hsim
    rcases hsim with ⟨rfl, rfl⟩
    have h1 := hnone 0 (by omega)
    have h2 := hfinal 0 (by omega)
    rw [h1] at h2; cases h2
  | cons ops rest ih_rounds =>
    intro masks col bwCost hwf hcol hnone hsim
    simp only [simCommRounds] at hsim
    split at hsim
    · cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp [hstep] at hsim
      | some pair =>
        rcases pair with ⟨nextMasks, rc⟩
        simp only [hstep] at hsim
        cases hrest : simCommRounds spec nextMasks rest with
        | none => simp [hrest] at hsim
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hsim
          rcases hsim with ⟨rfl, rfl⟩
          -- Inner induction on the operations `ops` of the current round
          have hinner : ∀ (remOps : List CommOp) (curMasks : MaskGrid)
              (sentT anyT : List (Nat × Nat)) (col' : Nat → Nat) (rc' : Nat),
              gridWellFormed spec.numRanks spec.numChunks curMasks = true →
              GridColOk spec.numRanks c col' masks →
              GridColOk spec.numRanks c col' curMasks →
              (∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask curMasks r c) = false) →
              stepRoundOpsMask spec masks curMasks sentT anyT remOps = some (nextMasks, rc') →
              (numColorComps col' spec.numRanks - 1) + (spec.numRanks - 1) ≤
                ((remOps ++ flatOps rest).filter (fun op => op.chunk == c)).length := by
            intro remOps
            induction remOps with
            | nil =>
              intro curMasks sentT anyT col' rc' hwf_c _ hcol_c hnone_c hst
              simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hst
              rcases hst with ⟨rfl, rfl⟩
              simpa using ih_rounds curMasks col' restCost hwf_c hcol_c hnone_c hrest
            | cons op restOps ih_ops =>
              intro curMasks sentT anyT col' rc' hwf_c hcol_prev hcol_c hnone_c hst
              simp only [stepRoundOpsMask] at hst
              split at hst
              · rename_i hbnd
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
                rcases hbnd with ⟨⟨⟨hsrc_lt, hdst_lt⟩, _⟩, hchk_lt⟩
                cases hedge : lookupEdgeCost spec.edges op.src op.dst with
                | none => rw [hedge] at hst; cases hst
                | some ecost =>
                  rw [hedge] at hst; dsimp only at hst
                  split at hst
                  · cases hst
                  · -- Extract nextMask value and tail call uniformly for send / reduce
                    have hunpack : ∃ (newVal : Nat) (sT' aT' : List (Nat × Nat)) (rc2 : Nat),
                        (∀ b, Nat.testBit newVal b = true →
                          Nat.testBit (getMask curMasks op.dst op.chunk) b = true ∨
                          Nat.testBit (getMask masks op.src op.chunk) b = true) ∧
                        stepRoundOpsMask spec masks (setMask curMasks op.dst op.chunk newVal) sT' aT' restOps =
                          some (nextMasks, rc2) := by
                      cases hkind : op.kind with
                      | send =>
                        rw [hkind] at hst; dsimp only at hst
                        split at hst
                        · cases hst
                        · cases hsub : stepRoundOpsMask spec masks
                            (setMask curMasks op.dst op.chunk (getMask masks op.src op.chunk))
                            ((op.dst, op.chunk) :: sentT) ((op.dst, op.chunk) :: anyT) restOps with
                          | none => rw [hsub] at hst; cases hst
                          | some pair3 =>
                            rcases pair3 with ⟨nm3, rc3⟩
                            rw [hsub, Option.some.injEq, Prod.mk.injEq] at hst
                            rcases hst with ⟨rfl, rfl⟩
                            exact ⟨getMask masks op.src op.chunk, _, _, rc3,
                              fun _ hb => Or.inr hb, hsub⟩
                      | reduce =>
                        rw [hkind] at hst; dsimp only at hst
                        split at hst
                        · cases hst
                        · split at hst
                          · cases hst
                          · cases hsub : stepRoundOpsMask spec masks
                              (setMask curMasks op.dst op.chunk
                                (getMask curMasks op.dst op.chunk ||| getMask masks op.src op.chunk))
                              sentT ((op.dst, op.chunk) :: anyT) restOps with
                            | none => rw [hsub] at hst; cases hst
                            | some pair3 =>
                              rcases pair3 with ⟨nm3, rc3⟩
                              rw [hsub, Option.some.injEq, Prod.mk.injEq] at hst
                              rcases hst with ⟨rfl, rfl⟩
                              refine ⟨getMask curMasks op.dst op.chunk ||| getMask masks op.src op.chunk,
                                _, _, rc3, ?_, hsub⟩
                              intro b hb
                              rw [Nat.testBit_or, Bool.or_eq_true] at hb
                              exact hb
                    obtain ⟨newVal, sT', aT', rc2, hbits_src, hsub⟩ := hunpack
                    let cur' := setMask curMasks op.dst op.chunk newVal
                    have hwf' := gridWellFormed_setMask' spec.numRanks spec.numChunks curMasks
                      op.dst op.chunk newVal hwf_c
                    by_cases hop_c : op.chunk = c
                    · -- This operation is on chunk c!
                      subst hop_c
                      have hfilt_cons : ((op :: restOps ++ flatOps rest).filter (fun o => o.chunk == op.chunk)).length =
                          1 + ((restOps ++ flatOps rest).filter (fun o => o.chunk == op.chunk)).length := by
                        simp only [List.cons_append, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
                        omega
                      rw [hfilt_cons]
                      let col'' := mergeColor col' op.src op.dst
                      have hcol_prev'' : GridColOk spec.numRanks op.chunk col'' masks :=
                        gridColOk_merge op.src op.dst hcol_prev
                      have hcol_cur'' : GridColOk spec.numRanks op.chunk col'' cur' := by
                        intro r hr b hb hbit
                        dsimp only [cur'] at hbit
                        rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf_c hdst_lt hchk_lt] at hbit
                        by_cases hrd : r = op.dst
                        · subst hrd
                          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hbit
                          rcases hbits_src b hbit with hcur_b | hprev_b
                          · exact mergeColor_mono col' op.src op.dst b op.dst (hcol_c op.dst hr b hb hcur_b)
                          · have h1 := mergeColor_mono col' op.src op.dst b op.src (hcol_prev op.src hsrc_lt b hb hprev_b)
                            exact h1.trans (mergeColor_eq_uv col' op.src op.dst)
                        · have hrf : (r == op.dst) = false := by
                            cases h : (r == op.dst)
                            · rfl
                            · exact absurd (eq_of_beq h) hrd
                          simp only [hrf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hbit
                          exact mergeColor_mono col' op.src op.dst b r (hcol_c r hr b hb hbit)
                      have hcomp_drop := numColorComps_merge_ge col' op.src op.dst spec.numRanks
                      have hcomp_pos := numColorComps_pos col'' (by omega : 1 ≤ spec.numRanks)
                      by_cases hfull_now : hasFullMask spec.numRanks (getMask cur' op.dst op.chunk) = true
                      · -- FIRST FULL MASK ACHIEVED AT op.dst!
                        have hcol_const : ∀ a < spec.numRanks, ∀ b < spec.numRanks, col'' a = col'' b := by
                          intro a ha b hb
                          have hfull_b : ∀ k < spec.numRanks, Nat.testBit (getMask cur' op.dst op.chunk) k = true := by
                            unfold hasFullMask at hfull_now
                            rw [List.all_eq_true] at hfull_now
                            intro k hk; exact hfull_now k (List.mem_range.mpr hk)
                          have ha_eq := hcol_cur'' op.dst hdst_lt a ha (hfull_b a ha)
                          have hb_eq := hcol_cur'' op.dst hdst_lt b hb (hfull_b b hb)
                          exact ha_eq.trans hb_eq.symm
                        have hcomp1 : numColorComps col'' spec.numRanks = 1 :=
                          numColorComps_const col'' (by omega) hcol_const
                        have hothers : ∀ r < spec.numRanks, r ≠ op.dst →
                            hasFullMask spec.numRanks (getMask cur' r op.chunk) = false := by
                          intro r hr hne
                          dsimp only [cur']
                          rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf_c hdst_lt hchk_lt]
                          have hrf : (r == op.dst) = false := by
                            cases h : (r == op.dst)
                            · rfl
                            · exact absurd (eq_of_beq h) hne
                          simp only [hrf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                          exact hnone_c r hr
                        have hsuf := remaining_ops_suffix_ge spec op.chunk op.dst hdst_lt masks cur' fm'
                          sT' aT' restOps rest hwf' ⟨nextMasks, rc2, restCost, hsub, hrest⟩ hothers hfinal
                        dsimp only [col''] at hcomp1
                        omega
                      · -- Still no rank has full mask: continue inner induction with merged colors!
                        have hnone' : ∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask cur' r op.chunk) = false := by
                          intro r hr
                          by_cases hrd : r = op.dst
                          · subst hrd
                            cases hf : hasFullMask spec.numRanks (getMask cur' op.dst op.chunk)
                            · rfl
                            · exact absurd hf hfull_now
                          · dsimp only [cur']
                            rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf_c hdst_lt hchk_lt]
                            have hrf : (r == op.dst) = false := by
                              cases h : (r == op.dst)
                              · rfl
                              · exact absurd (eq_of_beq h) hrd
                            simp only [hrf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                            exact hnone_c r hr
                        have hih := ih_ops cur' sT' aT' col'' rc2 hwf' hcol_prev'' hcol_cur'' hnone' hsub
                        dsimp only [col''] at hih hcomp_pos
                        omega
                    · -- This operation is on a different chunk `op.chunk ≠ c`: chunk `c` is untouched!
                      have hne_b : (op.chunk == c) = false := by
                        cases hb : (op.chunk == c)
                        · rfl
                        · exact absurd (eq_of_beq hb) hop_c
                      have hfilt_skip : ((op :: restOps ++ flatOps rest).filter (fun o => o.chunk == c)).length =
                          ((restOps ++ flatOps rest).filter (fun o => o.chunk == c)).length := by
                        simp only [List.cons_append, List.filter_cons, hne_b, Bool.false_eq_true, ↓reduceIte]
                      rw [hfilt_skip]
                      have hsame_c : ∀ r, getMask cur' r c = getMask curMasks r c := by
                        intro r
                        dsimp only [cur']
                        rw [getMask_setMask' spec.numRanks spec.numChunks curMasks _ _ _ _ _ hwf_c hdst_lt hchk_lt]
                        have hcf : (c == op.chunk) = false := by
                          cases hb : (c == op.chunk)
                          · rfl
                          · exact absurd (eq_of_beq hb).symm hop_c
                        simp [hcf]
                      have hcol_c' : GridColOk spec.numRanks c col' cur' := by
                        intro r hr b hb hbit
                        rw [hsame_c r] at hbit
                        exact hcol_c r hr b hb hbit
                      have hnone_c' : ∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask cur' r c) = false := by
                        intro r hr
                        rw [hsame_c r]
                        exact hnone_c r hr
                      exact ih_ops cur' sT' aT' col' rc2 hwf' hcol_prev hcol_c' hnone_c' hsub
              · cases hst
          exact hinner ops masks [] [] col rc hwf hcol hcol hnone hstep
    · cases hsim

/-- Bound on round length from per-rank send port limit: each round has at most
    `spec.numRanks * spec.portLimit` valid operations. -/
private theorem stepRoundOpsMask_all_src_lt
    (spec : CommSpec) (prevMasks curMasks : MaskGrid)
    (sentT anyT : List (Nat × Nat)) (ops : List CommOp) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentT anyT ops = some (fm, rc) →
      ∀ op ∈ ops, op.src < spec.numRanks := by
  induction ops generalizing curMasks sentT anyT with
  | nil => intro _ _ _ _ hm; cases hm
  | cons op rest ih =>
    intro fm rc hs
    simp only [stepRoundOpsMask] at hs
    split at hs
    · rename_i hbnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
      rcases hbnd with ⟨⟨⟨hsrc_lt, _⟩, _⟩, _⟩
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
            · cases hsub : stepRoundOpsMask spec prevMasks _ _ _ rest with
              | none => rw [hsub] at hs; cases hs
              | some pair =>
                rcases pair with ⟨fm', rc'⟩
                intro o ho
                cases ho with
                | head => exact hsrc_lt
                | tail _ ht => exact ih _ _ _ fm' rc' hsub o ht
          | reduce =>
            rw [hkind] at hs; dsimp only at hs
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · cases hsub : stepRoundOpsMask spec prevMasks _ _ _ rest with
                | none => rw [hsub] at hs; cases hs
                | some pair =>
                  rcases pair with ⟨fm', rc'⟩
                  intro o ho
                  cases ho with
                  | head => exact hsrc_lt
                  | tail _ ht => exact ih _ _ _ fm' rc' hsub o ht
    · cases hs

private theorem round_length_le_ranks_mul_ports
    (spec : CommSpec) (ops : List CommOp)
    (hports : checkRoundPorts spec.numRanks spec.portLimit ops = true)
    (hsrc : ∀ op ∈ ops, op.src < spec.numRanks) :
    ops.length ≤ spec.numRanks * spec.portLimit := by
  have hsum_eq : ∀ (xs : List CommOp),
      (∀ op ∈ xs, op.src < spec.numRanks) →
      xs.length = sumMap (fun r => xs.countP (fun op => op.src == r)) (List.range spec.numRanks) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      have := sumMap_const 0 (List.range spec.numRanks)
      simpa using this.symm
    | cons x xs ih =>
      intro hall
      have hx := hall x (List.Mem.head _)
      have hxs := ih (fun y hy => hall y (List.Mem.tail _ hy))
      have hstep : sumMap (fun r => (x :: xs).countP (fun op => op.src == r)) (List.range spec.numRanks) =
          sumMap (fun r => if x.src == r then 1 else 0) (List.range spec.numRanks) +
          sumMap (fun r => xs.countP (fun op => op.src == r)) (List.range spec.numRanks) := by
        rw [← sumMap_add]
        congr 1; funext r
        simp only [List.countP_cons]
        cases (x.src == r) <;> simp <;> omega
      have h1 : sumMap (fun r => if x.src == r then 1 else 0) (List.range spec.numRanks) = 1 := by
        have haux : ∀ n, x.src < n → sumMap (fun r => if x.src == r then 1 else 0) (List.range n) = 1 := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ihm =>
            have hrange_sum : ∀ (l1 l2 : List Nat) (f : Nat → Nat),
                sumMap f (l1 ++ l2) = sumMap f l1 + sumMap f l2 := by
              intro l1 l2 f
              induction l1 with
              | nil => simp [sumMap]
              | cons a as iha =>
                change f a + sumMap f (as ++ l2) = (f a + sumMap f as) + sumMap f l2
                rw [iha]; omega
            rw [List.range_succ, hrange_sum]
            by_cases hxm : x.src = m
            · subst hxm
              have hleft : sumMap (fun r => if x.src == r then 1 else 0) (List.range x.src) = 0 := by
                have hzero : ∀ (l : List Nat), (∀ r ∈ l, r < x.src) →
                    sumMap (fun r => if x.src == r then 1 else 0) l = 0 := by
                  intro l hl
                  induction l with
                  | nil => rfl
                  | cons a as ihl =>
                    simp only [sumMap]
                    have ha := hl a (List.Mem.head _)
                    have hf : (x.src == a) = false := by
                      cases hb : (x.src == a)
                      · rfl
                      · have := eq_of_beq hb; omega
                    simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihl (fun z hz => hl z (List.Mem.tail _ hz))
                exact hzero _ (fun r hr => List.mem_range.mp hr)
              rw [hleft]
              simp only [sumMap, beq_self_eq_true, ↓reduceIte]
            · have hf : (x.src == m) = false := by
                cases hb : (x.src == m)
                · rfl
                · exact absurd (eq_of_beq hb) hxm
              rw [ihm (by omega)]
              simp only [sumMap, hf, Bool.false_eq_true, ↓reduceIte]
        exact haux spec.numRanks hx
      rw [hstep, h1, ← hxs, List.length_cons]
      omega
  rw [hsum_eq ops hsrc]
  simp only [checkRoundPorts, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hports
  have hle : sumMap (fun r => ops.countP (fun op => op.src == r)) (List.range spec.numRanks) ≤
      sumMap (fun _ => spec.portLimit) (List.range spec.numRanks) := by
    apply sumMap_le
    intro r hr
    have hr_lt := List.mem_range.mp hr
    rw [List.countP_eq_length_filter]
    exact (hports r hr_lt).1
  rw [sumMap_const, List.length_range, Nat.mul_comm] at hle
  exact hle

private theorem flatOps_length_le_rounds_mul_capacity
    (spec : CommSpec) (masks : MaskGrid) (rounds : List (List CommOp)) :
    ∀ fm bwCost, simCommRounds spec masks rounds = some (fm, bwCost) →
      (flatOps rounds).length ≤ rounds.length * (spec.numRanks * spec.portLimit) := by
  induction rounds generalizing masks with
  | nil =>
    intro _ _ _
    simp [flatOps]
  | cons ops rest ih =>
    intro fm bwCost hs
    simp only [simCommRounds] at hs
    split at hs
    · rename_i hports
      cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp [hstep] at hs
      | some pair =>
        rcases pair with ⟨nextMasks, rc⟩
        simp only [hstep] at hs
        cases hrest : simCommRounds spec nextMasks rest with
        | none => simp [hrest] at hs
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          have hsrc := stepRoundOpsMask_all_src_lt spec masks masks [] [] ops nextMasks rc hstep
          have h1 := round_length_le_ranks_mul_ports spec ops hports hsrc
          have h2 := ih nextMasks fm' restCost hrest
          rw [flatOps_cons, List.length_append, List.length_cons]
          have hmul : (rest.length + 1) * (spec.numRanks * spec.portLimit) =
              rest.length * (spec.numRanks * spec.portLimit) + spec.numRanks * spec.portLimit :=
            Nat.succ_mul _ _
          omega
    · cases hs

/-- **Universal Full-Mask AllReduce Lower Bound Theorem (`checkFullAllReduceLB_sound`)**:
    If `checkFullAllReduceLB spec minEdgeCost lb = true`, then EVERY valid schedule
    accepted by `checkCommSchedule spec rounds expectedCost = true` satisfies
    `lb ≤ expectedCost`. -/
theorem checkFullAllReduceLB_sound
    (spec : CommSpec)
    (minEdgeCost : Nat)
    (lb : Nat)
    (hlb : checkFullAllReduceLB spec minEdgeCost lb = true)
    (rounds : List (List CommOp))
    (expectedCost : Nat)
    (hacc : checkCommSchedule spec rounds expectedCost = true) :
    lb ≤ expectedCost := by
  unfold checkFullAllReduceLB at hlb
  dsimp only at hlb
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hlb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwf_init, _⟩, hN2⟩, hC1⟩, hpl1⟩, hedge_min⟩, hinit_bits⟩, htgt_bits⟩, hlb_le⟩ := hlb
  have ⟨_, _, _, ⟨bwCost, htc_eq, hcost_eq⟩, _⟩ :=
    checkCommSchedule_sound spec rounds expectedCost hacc
  unfold checkCommSchedule at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨_, hsim_body⟩ := hacc
  cases hsr : simCommRounds spec spec.initMasks rounds with
  | none => rw [hsr] at hsim_body; cases hsim_body
  | some pair =>
    rcases pair with ⟨finalMasks, bwCost'⟩
    rw [hsr, Bool.and_eq_true, beq_iff_eq] at hsim_body
    obtain ⟨htgt_ok, hcost_eq'⟩ := hsim_body
    have hbw_eq : bwCost = bwCost' := by omega
    subst hbw_eq
    simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt_ok
    -- 1. Every chunk c < numChunks needs ≥ 2 * (numRanks - 1) ops
    have hchunk_ge : ∀ c < spec.numChunks,
        2 * (spec.numRanks - 1) ≤ ((flatOps rounds).filter (fun op => op.chunk == c)).length := by
      intro c hc
      have hcol0 : GridColOk spec.numRanks c (fun r => r) spec.initMasks := by
        intro r hr b hb hbit
        have h := hinit_bits r hr c hc b hb
        rw [hbit] at h
        exact eq_of_beq (eq_of_beq h).symm
      have hnone0 : ∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask spec.initMasks r c) = false := by
        intro r hr
        unfold hasFullMask
        cases hall : (List.range spec.numRanks).all (fun b => Nat.testBit (getMask spec.initMasks r c) b)
        · rfl
        · exfalso
          rw [List.all_eq_true] at hall
          -- Pick another rank b ≠ r
          let b := if r = 0 then 1 else 0
          have hb_lt : b < spec.numRanks := by dsimp [b]; split <;> omega
          have hb_ne : b ≠ r := by dsimp [b]; split <;> omega
          have hbit := hall b (List.mem_range.mpr hb_lt)
          have hi := hinit_bits r hr c hc b hb_lt
          rw [hbit] at hi
          exact hb_ne (eq_of_beq (eq_of_beq hi).symm)
      have hfin_c : ∀ r < spec.numRanks, hasFullMask spec.numRanks (getMask finalMasks r c) = true := by
        intro r hr
        obtain ⟨htm_ne0, htb⟩ := htgt_bits r hr c hc
        have htm0 : getMask spec.targetMasks r c ≠ 0 := by
          intro hz; rw [hz] at htm_ne0; simp [bne] at htm_ne0
        have hfin_eq : getMask finalMasks r c = getMask spec.targetMasks r c := by
          rcases htgt_ok r hr c hc with hz | heq
          · exact absurd hz htm0
          · exact heq
        rw [hfin_eq]
        unfold hasFullMask
        rw [List.all_eq_true]
        intro b hb
        exact htb b (List.mem_range.mp hb)
      have hbound := simCommRounds_fullAllReduce_chunk_ge spec c hN2 hc finalMasks hfin_c
        rounds spec.initMasks (fun r => r) bwCost hwf_init hcol0 hnone0 hsr
      rw [numColorComps_id] at hbound
      omega
    -- 2. Sum over all chunks: 2 * (numRanks - 1) * numChunks ≤ (flatOps rounds).length
    have htotal_ops : 2 * (spec.numRanks - 1) * spec.numChunks ≤ (flatOps rounds).length := by
      have h1 : 2 * (spec.numRanks - 1) * spec.numChunks =
          sumMap (fun _ => 2 * (spec.numRanks - 1)) (List.range spec.numChunks) := by
        rw [sumMap_const, List.length_range]
      have h2 : sumMap (fun _ => 2 * (spec.numRanks - 1)) (List.range spec.numChunks) ≤
          sumMap (fun c => (flatOps rounds).countP (fun op => op.chunk == c)) (List.range spec.numChunks) := by
        apply sumMap_le
        intro c hc
        rw [List.countP_eq_length_filter]
        exact hchunk_ge c (List.mem_range.mp hc)
      have h3 := sumMap_countP_disjoint_le
        (fun c op => op.chunk == c) (List.range spec.numChunks) (range_nodup spec.numChunks)
        (fun op c1 c2 h1 h2 => (eq_of_beq h1).symm.trans (eq_of_beq h2)) (flatOps rounds)
      omega
    -- 3. Bandwidth cost ≥ minEdgeCost * (flatOps rounds).length
    have hbw_ge : minEdgeCost * (flatOps rounds).length ≤ bwCost := by
      have h := totalTransferCost_weighted_ge spec.edges [] minEdgeCost 0
        (fun e he => ⟨hedge_min e he, fun _ => by have := hedge_min e he; omega⟩)
        rounds bwCost htc_eq
      simpa using h
    -- 4. Rounds ≥ ceilDiv (2 * (numRanks - 1) * numChunks) (numRanks * portLimit)
    have hcap := flatOps_length_le_rounds_mul_capacity spec spec.initMasks rounds finalMasks bwCost hsr
    have hcap_pos : 0 < spec.numRanks * spec.portLimit := Nat.mul_pos (by omega) (by omega)
    have hrounds_ge : ceilDiv (2 * (spec.numRanks - 1) * spec.numChunks) (spec.numRanks * spec.portLimit) ≤
        rounds.length :=
      ceilDiv_le_of_le_mul hcap_pos (Nat.le_trans htotal_ops hcap)
    -- 5. Combine
    have hm1 := Nat.mul_le_mul_left minEdgeCost htotal_ops
    have hm2 := Nat.mul_le_mul_left spec.alpha hrounds_ge
    omega

-- ============================================================================
-- Concrete Certified Lower Bounds: P04-1, P04-2, P04-3, and ML048-1
-- ============================================================================

def spec_p04_1 : CommSpec :=
  { numRanks := 6, numChunks := 6,
    edges := [
      ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 2⟩,
      ⟨1, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 4, 2⟩,
      ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨2, 5, 2⟩,
      ⟨3, 4, 1⟩, ⟨3, 5, 1⟩, ⟨3, 0, 2⟩,
      ⟨4, 5, 1⟩, ⟨4, 3, 1⟩, ⟨4, 1, 2⟩,
      ⟨5, 3, 1⟩, ⟨5, 4, 1⟩, ⟨5, 2, 2⟩
    ],
    portLimit := 2, maxRounds := 9, maxTransfers := 62, alpha := 6,
    initMasks := [
      [1, 0, 0, 0, 0, 0],
      [0, 2, 0, 0, 0, 0],
      [0, 0, 4, 0, 0, 0],
      [0, 0, 0, 8, 0, 0],
      [0, 0, 0, 0, 16, 0],
      [0, 0, 0, 0, 0, 32]
    ],
    targetMasks := [
      [1, 2, 4, 8, 16, 32],
      [1, 2, 4, 8, 16, 32],
      [1, 2, 4, 8, 16, 32],
      [1, 2, 4, 8, 16, 32],
      [1, 2, 4, 8, 16, 32],
      [1, 2, 4, 8, 16, 32]
    ] }

def cert_p04_1 : WeightedIngressCutCert :=
  { islandOf := [0, 0, 0, 1, 1, 1],
    baseEdgeCost := 1,
    crossPremium := 1,
    crossWitnesses := [
      ⟨0, 3, 3, 0⟩, ⟨0, 4, 4, 0⟩, ⟨0, 5, 5, 0⟩,
      ⟨1, 0, 0, 3⟩, ⟨1, 1, 1, 3⟩, ⟨1, 2, 2, 3⟩
    ] }

theorem lb_p04_1_ok : checkWeightedIngressCutLB spec_p04_1 cert_p04_1 54 = true := rfl

theorem opt_p04_1 (rounds : List (List CommOp)) (cost : Nat)
    (h : checkCommSchedule spec_p04_1 rounds cost = true) : 54 ≤ cost :=
  checkWeightedIngressCutLB_sound spec_p04_1 cert_p04_1 54 lb_p04_1_ok rounds cost h

def spec_p04_2 : CommSpec :=
  { numRanks := 8, numChunks := 8,
    edges := [
      ⟨0, 1, 1⟩, ⟨0, 3, 1⟩, ⟨0, 4, 2⟩,
      ⟨1, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 5, 2⟩,
      ⟨2, 3, 1⟩, ⟨2, 1, 1⟩, ⟨2, 6, 2⟩,
      ⟨3, 0, 1⟩, ⟨3, 2, 1⟩, ⟨3, 7, 2⟩,
      ⟨4, 5, 1⟩, ⟨4, 7, 1⟩, ⟨4, 0, 2⟩,
      ⟨5, 6, 1⟩, ⟨5, 4, 1⟩, ⟨5, 1, 2⟩,
      ⟨6, 7, 1⟩, ⟨6, 5, 1⟩, ⟨6, 2, 2⟩,
      ⟨7, 4, 1⟩, ⟨7, 6, 1⟩, ⟨7, 3, 2⟩
    ],
    portLimit := 2, maxRounds := 9, maxTransfers := 72, alpha := 6,
    initMasks := [
      [1, 0, 0, 0, 0, 0, 0, 0],
      [0, 2, 0, 0, 0, 0, 0, 0],
      [0, 0, 4, 0, 0, 0, 0, 0],
      [0, 0, 0, 8, 0, 0, 0, 0],
      [0, 0, 0, 0, 16, 0, 0, 0],
      [0, 0, 0, 0, 0, 32, 0, 0],
      [0, 0, 0, 0, 0, 0, 64, 0],
      [0, 0, 0, 0, 0, 0, 0, 128]
    ],
    targetMasks := [
      [1, 2, 0, 8, 16, 32, 0, 128],
      [1, 2, 4, 0, 16, 32, 64, 0],
      [0, 2, 4, 8, 0, 32, 64, 128],
      [1, 0, 4, 8, 16, 0, 64, 128],
      [1, 2, 0, 8, 16, 32, 0, 128],
      [1, 2, 4, 0, 16, 32, 64, 0],
      [0, 2, 4, 8, 0, 32, 64, 128],
      [1, 0, 4, 8, 16, 0, 64, 128]
    ] }

def cert_p04_2 : WeightedIngressCutCert :=
  { islandOf := [0, 0, 0, 0, 1, 1, 1, 1],
    baseEdgeCost := 1,
    crossPremium := 1,
    crossWitnesses := [
      ⟨0, 4, 4, 0⟩, ⟨0, 5, 5, 0⟩, ⟨0, 6, 6, 1⟩, ⟨0, 7, 7, 0⟩,
      ⟨1, 0, 0, 4⟩, ⟨1, 1, 1, 4⟩, ⟨1, 2, 2, 5⟩, ⟨1, 3, 3, 4⟩
    ] }

theorem lb_p04_2_ok : checkWeightedIngressCutLB spec_p04_2 cert_p04_2 66 = true := rfl

theorem opt_p04_2 (rounds : List (List CommOp)) (cost : Nat)
    (h : checkCommSchedule spec_p04_2 rounds cost = true) : 66 ≤ cost :=
  checkWeightedIngressCutLB_sound spec_p04_2 cert_p04_2 66 lb_p04_2_ok rounds cost h

def spec_p04_3 : CommSpec :=
  { numRanks := 12, numChunks := 12,
    edges := [
      ⟨0, 1, 1⟩, ⟨0, 3, 1⟩, ⟨0, 4, 2⟩, ⟨0, 8, 2⟩,
      ⟨1, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 5, 2⟩, ⟨1, 9, 2⟩,
      ⟨2, 3, 1⟩, ⟨2, 1, 1⟩, ⟨2, 6, 2⟩, ⟨2, 10, 2⟩,
      ⟨3, 0, 1⟩, ⟨3, 2, 1⟩, ⟨3, 7, 2⟩, ⟨3, 11, 2⟩,
      ⟨4, 5, 1⟩, ⟨4, 7, 1⟩, ⟨4, 8, 2⟩, ⟨4, 0, 2⟩,
      ⟨5, 6, 1⟩, ⟨5, 4, 1⟩, ⟨5, 9, 2⟩, ⟨5, 1, 2⟩,
      ⟨6, 7, 1⟩, ⟨6, 5, 1⟩, ⟨6, 10, 2⟩, ⟨6, 2, 2⟩,
      ⟨7, 4, 1⟩, ⟨7, 6, 1⟩, ⟨7, 11, 2⟩, ⟨7, 3, 2⟩,
      ⟨8, 9, 1⟩, ⟨8, 11, 1⟩, ⟨8, 0, 2⟩, ⟨8, 4, 2⟩,
      ⟨9, 10, 1⟩, ⟨9, 8, 1⟩, ⟨9, 1, 2⟩, ⟨9, 5, 2⟩,
      ⟨10, 11, 1⟩, ⟨10, 9, 1⟩, ⟨10, 2, 2⟩, ⟨10, 6, 2⟩,
      ⟨11, 8, 1⟩, ⟨11, 10, 1⟩, ⟨11, 3, 2⟩, ⟨11, 7, 2⟩
    ],
    portLimit := 2, maxRounds := 12, maxTransfers := 128, alpha := 6,
    initMasks := [
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2048]
    ],
    targetMasks := [
      [1, 2, 0, 8, 16, 32, 0, 128, 256, 512, 0, 2048],
      [1, 2, 4, 0, 16, 32, 64, 0, 256, 512, 1024, 0],
      [0, 2, 4, 8, 0, 32, 64, 128, 0, 512, 1024, 2048],
      [1, 0, 4, 8, 16, 0, 64, 128, 256, 0, 1024, 2048],
      [1, 2, 0, 8, 16, 32, 0, 128, 256, 512, 0, 2048],
      [1, 2, 4, 0, 16, 32, 64, 0, 256, 512, 1024, 0],
      [0, 2, 4, 8, 0, 32, 64, 128, 0, 512, 1024, 2048],
      [1, 0, 4, 8, 16, 0, 64, 128, 256, 0, 1024, 2048],
      [1, 2, 0, 8, 16, 32, 0, 128, 256, 512, 0, 2048],
      [1, 2, 4, 0, 16, 32, 64, 0, 256, 512, 1024, 0],
      [0, 2, 4, 8, 0, 32, 64, 128, 0, 512, 1024, 2048],
      [1, 0, 4, 8, 16, 0, 64, 128, 256, 0, 1024, 2048]
    ] }

def cert_p04_3 : WeightedIngressCutCert :=
  { islandOf := [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2],
    baseEdgeCost := 1,
    crossPremium := 1,
    crossWitnesses := [
      ⟨0, 4, 4, 0⟩, ⟨0, 5, 5, 0⟩, ⟨0, 6, 6, 1⟩, ⟨0, 7, 7, 0⟩,
      ⟨0, 8, 8, 0⟩, ⟨0, 9, 9, 0⟩, ⟨0, 10, 10, 1⟩, ⟨0, 11, 11, 0⟩,
      ⟨1, 0, 0, 4⟩, ⟨1, 1, 1, 4⟩, ⟨1, 2, 2, 5⟩, ⟨1, 3, 3, 4⟩,
      ⟨1, 8, 8, 4⟩, ⟨1, 9, 9, 4⟩, ⟨1, 10, 10, 5⟩, ⟨1, 11, 11, 4⟩,
      ⟨2, 0, 0, 8⟩, ⟨2, 1, 1, 8⟩, ⟨2, 2, 2, 9⟩, ⟨2, 3, 3, 8⟩,
      ⟨2, 4, 4, 8⟩, ⟨2, 5, 5, 8⟩, ⟨2, 6, 6, 9⟩, ⟨2, 7, 7, 8⟩
    ] }

theorem lb_p04_3_ok : checkWeightedIngressCutLB spec_p04_3 cert_p04_3 144 = true := rfl

theorem opt_p04_3 (rounds : List (List CommOp)) (cost : Nat)
    (h : checkCommSchedule spec_p04_3 rounds cost = true) : 144 ≤ cost :=
  checkWeightedIngressCutLB_sound spec_p04_3 cert_p04_3 144 lb_p04_3_ok rounds cost h

def spec_ml048_1 : CommSpec :=
  { numRanks := 4, numChunks := 4,
    edges := [
      ⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩,
      ⟨1, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 2, 1⟩, ⟨0, 3, 1⟩,
      ⟨2, 0, 3⟩, ⟨0, 2, 3⟩
    ],
    portLimit := 1, maxRounds := 32, maxTransfers := 40, alpha := 10,
    initMasks := [
      [1, 1, 1, 1],
      [2, 2, 2, 2],
      [4, 4, 4, 4],
      [8, 8, 8, 8]
    ],
    targetMasks := [
      [15, 15, 15, 15],
      [15, 15, 15, 15],
      [15, 15, 15, 15],
      [15, 15, 15, 15]
    ] }

theorem lb_ml048_1_ok : checkFullAllReduceLB spec_ml048_1 1 84 = true := rfl

theorem opt_ml048_1 (rounds : List (List CommOp)) (cost : Nat)
    (h : checkCommSchedule spec_ml048_1 rounds cost = true) : 84 ≤ cost :=
  checkFullAllReduceLB_sound spec_ml048_1 1 84 lb_ml048_1_ok rounds cost h

end RaceToZero.Families.CommWeightedCutLowerBound
