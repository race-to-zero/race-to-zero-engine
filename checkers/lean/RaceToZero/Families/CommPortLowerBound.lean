-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.CommunicationSchedule

/-!
# Formal Communication Port & Transfer Lower Bound (`CommPortLowerBound`)

Pure core Lean 4.14.0 universal lower-bound theorems matching
`RaceToZero.Families.CommunicationSchedule.checkCommSchedule`:

For every valid collective communication schedule accepted by
`checkCommSchedule spec rounds expectedCost`:

1. **Ingress demand (`ingressNeed spec r c`)**: rank `r` requires a non-zero
   `targetMasks[r][c]` that differs from `initMasks[r][c]` (so at least one
   incoming operation `op.dst = r ∧ op.chunk = c` must occur in `rounds`).
   - `totalTransfers rounds ≥ totalIngressNeeds spec`
   - `rounds.length ≥ ceilDiv (maxIngressNeed spec) spec.portLimit`
2. **Egress demand (`egressNeed spec r c`)**: some bit `k < numRanks` of chunk
   `c` starts exclusively on rank `r` and is required by some rank `t ≠ r`
   (so at least one outgoing operation `op.src = r ∧ op.chunk = c` must occur).
   - `totalTransfers rounds ≥ totalEgressNeeds spec`
   - `rounds.length ≥ ceilDiv (maxEgressNeed spec) spec.portLimit`
3. **Combined α-β port lower bound (`commSchedule_cost_ge_portLowerBound`)**:
   Whenever every edge in `spec.edges` has cost `≥ minEdgeCost`:
   `minEdgeCost * max (totalIngressNeeds spec) (totalEgressNeeds spec) + spec.alpha * ceilDiv (max (maxIngressNeed spec) (maxEgressNeed spec)) spec.portLimit ≤ expectedCost`.
   (Certifies `P02-1..3`, `P03-1..3`, `ML085-1..3` — 9 cases!)

Scope classification: **`full_contract`** (covers ALL valid BSP schedules
accepted by `checkCommSchedule` for ANY `maxRounds` and ANY `maxTransfers`).

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO
`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace RaceToZero.Families.CommPortLowerBound

open RaceToZero.Families.CommunicationSchedule

/-- Ceiling division for natural numbers (returns `0` when divisor is `0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

/-- Sum of a `Nat`-valued function over a list. -/
def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

/-- Maximum of a `Nat`-valued function over a list (0 on empty list). -/
def maxMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => Nat.max (f x) (maxMap f xs)

/-- Ingress demand predicate: `(r, c)` has a non-zero target mask that differs
    from its initial mask (hence rank `r` must receive chunk `c` at least once). -/
def ingressNeed (spec : CommSpec) (r c : Nat) : Bool :=
  let tm := getMask spec.targetMasks r c
  (tm != 0) && (getMask spec.initMasks r c != tm)

/-- Egress demand predicate: some bit `k < numRanks` of chunk `c` begins
    exclusively on rank `r` and is needed by some distinct rank `t ≠ r`
    (hence rank `r` must send/reduce chunk `c` out at least once). -/
def egressNeed (spec : CommSpec) (r c : Nat) : Bool :=
  (List.range spec.numRanks).any (fun k =>
    Nat.testBit (getMask spec.initMasks r c) k &&
    (List.range spec.numRanks).all (fun r' =>
      (r' == r) || !Nat.testBit (getMask spec.initMasks r' c) k) &&
    (List.range spec.numRanks).any (fun t =>
      (t != r) && (getMask spec.targetMasks t c != 0) &&
      Nat.testBit (getMask spec.targetMasks t c) k))

/-- Number of chunks with ingress demand on rank `r`. -/
def rankIngressNeeds (spec : CommSpec) (r : Nat) : Nat :=
  (List.range spec.numChunks).countP (fun c => ingressNeed spec r c)

/-- Number of chunks with egress demand from rank `r`. -/
def rankEgressNeeds (spec : CommSpec) (r : Nat) : Nat :=
  (List.range spec.numChunks).countP (fun c => egressNeed spec r c)

/-- Total ingress-demanded `(rank, chunk)` pairs. -/
def totalIngressNeeds (spec : CommSpec) : Nat :=
  sumMap (rankIngressNeeds spec) (List.range spec.numRanks)

/-- Total egress-demanded `(rank, chunk)` pairs. -/
def totalEgressNeeds (spec : CommSpec) : Nat :=
  sumMap (rankEgressNeeds spec) (List.range spec.numRanks)

/-- Maximum ingress demand at any single rank. -/
def maxIngressNeed (spec : CommSpec) : Nat :=
  maxMap (rankIngressNeeds spec) (List.range spec.numRanks)

/-- Maximum egress demand at any single rank. -/
def maxEgressNeed (spec : CommSpec) : Nat :=
  maxMap (rankEgressNeeds spec) (List.range spec.numRanks)

/-- Combined bandwidth + α-port lower bound for a given minimum link cost. -/
def portLowerBound (spec : CommSpec) (minEdgeCost : Nat) : Nat :=
  minEdgeCost * Nat.max (totalIngressNeeds spec) (totalEgressNeeds spec) +
  spec.alpha * ceilDiv (Nat.max (maxIngressNeed spec) (maxEgressNeed spec)) spec.portLimit

-- ============================================================================
-- Helper Lemmas
-- ============================================================================

private theorem foldl_add_length_eq {α : Type} (xs : List (List α)) (acc : Nat) :
    xs.foldl (fun a r => a + r.length) acc = acc + sumMap List.length xs := by
  induction xs generalizing acc with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumMap, ih]
    omega

private theorem countP_eq_sumMap_ite {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = sumMap (fun x => if p x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, sumMap, ih]
    cases p x <;> simp <;> omega

private theorem sumMap_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumMap (fun x => f x + g x) xs = sumMap f xs + sumMap g xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [sumMap, ih]
    omega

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

private theorem sumMap_filter_disjoint_le {α : Type} (p : Nat → α → Bool)
    (keys : List Nat) (hnd : keys.Nodup)
    (hdisj : ∀ x k1 k2, p k1 x = true → p k2 x = true → k1 = k2)
    (xs : List α) :
    sumMap (fun k => xs.countP (p k)) keys ≤ xs.length := by
  induction xs with
  | nil =>
    have : sumMap (fun _ => 0) keys = 0 := by
      induction keys with
      | nil => rfl
      | cons _ _ ihk =>
        change 0 + sumMap (fun _ => 0) _ = 0
        simp only [Nat.zero_add]
        exact ihk (List.nodup_cons.mp hnd).2
    simpa using Nat.le_of_eq this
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

private theorem flatOps_length (rounds : List (List CommOp)) :
    (rounds.foldr List.append []).length = totalTransfers rounds := by
  unfold totalTransfers
  rw [foldl_add_length_eq]
  induction rounds with
  | nil => rfl
  | cons r rs ih =>
    simp [sumMap, ih]

private theorem exists_op_mem_flatOps {rounds : List (List CommOp)} {op : CommOp} :
    op ∈ rounds.foldr List.append [] ↔ ∃ ops ∈ rounds, op ∈ ops := by
  induction rounds with
  | nil => simp
  | cons r rs ih =>
    change op ∈ r ++ rs.foldr List.append [] ↔ ∃ ops ∈ r :: rs, op ∈ ops
    rw [List.mem_append, ih]
    constructor
    · rintro (hr | ⟨ops, hops, hop⟩)
      · exact ⟨r, List.mem_cons_self _ _, hr⟩
      · exact ⟨ops, List.mem_cons_of_mem _ hops, hop⟩
    · rintro ⟨ops, hops, hop⟩
      rw [List.mem_cons] at hops
      rcases hops with rfl | htl
      · exact Or.inl hop
      · exact Or.inr ⟨ops, htl, hop⟩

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

private theorem roundTransferCost_ge_min (edges : List CommEdge) (minEdgeCost : Nat)
    (hmin : ∀ e ∈ edges, minEdgeCost ≤ e.cost) (ops : List CommOp) :
    ∀ rc, roundTransferCost edges ops = some rc → minEdgeCost * ops.length ≤ rc := by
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
        have hce : minEdgeCost ≤ c := by
          unfold lookupEdgeCost at he
          cases hf : edges.find? (fun e => e.src == op.src && e.dst == op.dst) with
          | none => rw [hf] at he; cases he
          | some e =>
            rw [hf, Option.some.injEq] at he
            subst he
            exact hmin e (List.mem_of_find?_eq_some hf)
        have hrest := ih rc' hr
        simp only [List.length_cons, Nat.mul_succ]
        omega

private theorem totalTransferCost_ge_min (edges : List CommEdge) (minEdgeCost : Nat)
    (hmin : ∀ e ∈ edges, minEdgeCost ≤ e.cost) (rounds : List (List CommOp)) :
    ∀ bw, totalTransferCost edges rounds = some bw →
      minEdgeCost * totalTransfers rounds ≤ bw := by
  unfold totalTransfers
  rw [foldl_add_length_eq]
  induction rounds with
  | nil =>
    intro bw h
    simp only [totalTransferCost, Option.some.injEq] at h
    subst h; simp [sumMap]
  | cons r rs ih =>
    intro bw h
    simp only [totalTransferCost] at h
    cases hrc : roundTransferCost edges r with
    | none => rw [hrc] at h; cases h
    | some c =>
      rw [hrc] at h
      cases hrest : totalTransferCost edges rs with
      | none => rw [hrest] at h; cases h
      | some rc' =>
        rw [hrest, Option.some.injEq] at h
        subst h
        have h1 := roundTransferCost_ge_min edges minEdgeCost hmin r c hrc
        have h2 := ih rc' hrest
        simp only [Nat.zero_add] at h2
        simp only [sumMap, Nat.mul_add, Nat.zero_add]
        omega

private theorem setMask_ne_preserves (numRanks numChunks : Nat) (grid : MaskGrid)
    (r c r' c' m : Nat) (hdiff : r' ≠ r ∨ c' ≠ c)
    (hwf : gridWellFormed numRanks numChunks grid = true) :
    getMask (setMask grid r c m) r' c' = getMask grid r' c' := by
  have hwf_copy := hwf
  simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨hlen, hrows⟩
  unfold setMask
  cases hgr : grid[r]? with
  | none => rfl
  | some row =>
    have hset_ne : ∀ (α : Type) (xs : List α) (i j : Nat) (v : α), j ≠ i →
        (setList xs i v)[j]? = xs[j]? := by
      intro α xs; induction xs with
      | nil => intros; rfl
      | cons x xs ih =>
        intro i j v hne
        cases i with
        | zero => cases j with
          | zero => exact absurd rfl hne
          | succ _ => simp [setList]
        | succ i' => cases j with
          | zero => simp [setList]
          | succ j' =>
            simp only [setList, List.getElem?_cons_succ]
            exact ih i' j' v (by omega)
    have hgetD_ne : ∀ (xs : List Nat) (i j : Nat) (v : Nat), j ≠ i →
        (setList xs i v).getD j 0 = xs.getD j 0 := by
      intro xs; induction xs with
      | nil => intros; rfl
      | cons x xs ih =>
        intro i j v hne
        cases i with
        | zero => cases j with
          | zero => exact absurd rfl hne
          | succ _ => simp [setList]
        | succ i' => cases j with
          | zero => simp [setList]
          | succ j' =>
            simp only [setList, List.getElem?_cons_succ]
            exact ih i' j' v (by omega)
    have hgetElem?_eq : ∀ (α : Type) (xs : List α) (i : Nat) (v : α), i < xs.length →
        (setList xs i v)[i]? = some v := by
      intro α xs; induction xs with
      | nil => intro i _ h; simp at h
      | cons x xs ih =>
        intro i v hi
        cases i with
        | zero => simp [setList]
        | succ k => simp [setList]; exact ih k v (by simp at hi; omega)
    by_cases hreq : r' = r
    · subst hreq
      have hceq : c' ≠ c := by rcases hdiff with h1 | h2; exact absurd rfl h1; exact h2
      have hr_lt : r' < grid.length := by
        cases hlt : decide (r' < grid.length)
        · have : grid[r']? = none := List.getElem?_eq_none (by simp at hlt; omega)
          rw [this] at hgr; cases hgr
        · simp at hlt; exact hlt
      unfold getMask
      rw [hgetElem?_eq (List Nat) grid r' (setList row c m) hr_lt, hgr]
      exact hgetD_ne row c c' m hceq
    · unfold getMask
      rw [hset_ne (List Nat) grid r r' (setList row c m) hreq]

private theorem gridWellFormed_setMask_local (numRanks numChunks : Nat) (grid : MaskGrid)
    (r c m : Nat) (hwf : gridWellFormed numRanks numChunks grid = true) :
    gridWellFormed numRanks numChunks (setMask grid r c m) = true := by
  simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf ⊢
  rcases hwf with ⟨hlen, hrows⟩
  unfold setMask
  cases hgr : grid[r]? with
  | none => exact ⟨hlen, hrows⟩
  | some row =>
    have hset_len : ∀ {α : Type} (xs : List α) (i : Nat) (v : α),
        (setList xs i v).length = xs.length := by
      intro α xs; induction xs with
      | nil => intros; rfl
      | cons _ _ ih =>
        intro i v; cases i with
        | zero => rfl
        | succ k => simp [setList, ih]
    constructor
    · rw [hset_len, hlen]
    · intro row' hmem
      have hmem_of_get : ∀ (l : List (List Nat)) (i : Nat) (a : List Nat),
          l[i]? = some a → a ∈ l := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      have hrow_len : (setList row c m).length = numChunks := by
        rw [hset_len]; exact hrows row (hmem_of_get grid r row hgr)
      have hsub : ∀ (xs : List (List Nat)) (idx : Nat) (v : List Nat),
          v.length = numChunks → (∀ y ∈ xs, y.length = numChunks) →
          ∀ y ∈ setList xs idx v, y.length = numChunks := by
        intro xs; induction xs with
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
      exact hsub grid r (setList row c m) hrow_len hrows row' hmem

private theorem getMask_setMask_local (numRanks numChunks : Nat) (grid : MaskGrid)
    (r c m r' c' : Nat)
    (hwf : gridWellFormed numRanks numChunks grid = true)
    (hr : r < numRanks) (hc : c < numChunks) :
    getMask (setMask grid r c m) r' c' =
    if r' == r && c' == c then m else getMask grid r' c' := by
  by_cases hhit : r' = r ∧ c' = c
  · rcases hhit with ⟨rfl, rfl⟩
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
    simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf
    rcases hwf with ⟨hlen, hrows⟩
    have hr_lt : r' < grid.length := by omega
    cases hgr : grid[r']? with
    | none =>
      have : grid[r']? = some (grid[r']'hr_lt) := List.getElem?_eq_getElem hr_lt
      rw [hgr] at this; cases this
    | some row =>
      have hmem_of_get : ∀ (l : List (List Nat)) (i : Nat) (a : List Nat),
          l[i]? = some a → a ∈ l := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
          intro i a h; cases i with
          | zero => simp at h; subst h; exact List.mem_cons_self _ _
          | succ k => exact List.mem_cons_of_mem _ (ih k a (by simpa using h))
      have hc_lt : c' < row.length := by have := hrows row (hmem_of_get grid r' row hgr); omega
      have hgetElem?_eq : ∀ (α : Type) (xs : List α) (i : Nat) (v : α), i < xs.length →
          (setList xs i v)[i]? = some v := by
        intro α xs; induction xs with
        | nil => intro i _ h; simp at h
        | cons x xs ih =>
          intro i v hi
          cases i with
          | zero => simp [setList]
          | succ k => simp [setList]; exact ih k v (by simp at hi; omega)
      have hgetD_eq : ∀ (xs : List Nat) (i v : Nat), i < xs.length →
          (setList xs i v).getD i 0 = v := by
        intro xs; induction xs with
        | nil => intro i _ h; simp at h
        | cons x xs ih =>
          intro i v hi
          cases i with
          | zero => simp [setList]
          | succ k =>
            change (setList xs k v).getD k 0 = v
            exact ih k v (by simp at hi; omega)
      unfold setMask getMask
      rw [hgr, hgetElem?_eq (List Nat) grid r' (setList row c' m) hr_lt]
      exact hgetD_eq row c' m hc_lt
  · have hbf : (r' == r && c' == c) = false := by
      cases h1 : (r' == r) <;> cases h2 : (c' == c) <;> simp at h1 h2 ⊢
      exact absurd ⟨h1, h2⟩ hhit
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hdiff : r' ≠ r ∨ c' ≠ c := by
      by_cases h : r' = r
      · right; intro hc'; exact hhit ⟨h, hc'⟩
      · left; exact h
    exact setMask_ne_preserves numRanks numChunks grid r c r' c' m hdiff hwf

-- ============================================================================
-- Mask Propagation Invariants for Ingress & Egress Demands
-- ============================================================================

private theorem stepRoundOpsMask_preserves_unchanged_dst
    (spec : CommSpec) (prevMasks curMasks : MaskGrid)
    (sentTargets anyTargets : List (Nat × Nat))
    (ops : List CommOp) (r c : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks curMasks = true)
    (hno : ∀ op ∈ ops, ¬(op.dst = r ∧ op.chunk = c)) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentTargets anyTargets ops = some (fm, rc) →
      gridWellFormed spec.numRanks spec.numChunks fm = true ∧
      getMask fm r c = getMask curMasks r c := by
  induction ops generalizing curMasks sentTargets anyTargets with
  | nil =>
    intro fm rc hs
    simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, _⟩
    exact ⟨hwf, rfl⟩
  | cons op rest ih =>
    intro fm rc hs
    have hne_op : ¬(op.dst = r ∧ op.chunk = c) := hno op (List.mem_cons_self _ _)
    have hno_rest : ∀ o ∈ rest, ¬(o.dst = r ∧ o.chunk = c) :=
      fun o ho => hno o (List.mem_cons_of_mem _ ho)
    have hdiff : r ≠ op.dst ∨ c ≠ op.chunk := by
      by_cases h : r = op.dst
      · right; intro hc; exact hne_op ⟨h.symm, hc.symm⟩
      · left; exact h
    simp only [stepRoundOpsMask] at hs
    split at hs
    · cases hedge : lookupEdgeCost spec.edges op.src op.dst with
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
                rcases hs with ⟨rfl, _⟩
                have hwf' := gridWellFormed_setMask_local spec.numRanks spec.numChunks curMasks
                  op.dst op.chunk (getMask prevMasks op.src op.chunk) hwf
                obtain ⟨hwfF, hgm⟩ := ih _ _ _ hwf' hno_rest fm' rc' hsub
                rw [hgm, setMask_ne_preserves spec.numRanks spec.numChunks curMasks
                  op.dst op.chunk r c _ hdiff hwf]
                exact ⟨hwfF, rfl⟩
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
                  rcases hs with ⟨rfl, _⟩
                  have hwf' := gridWellFormed_setMask_local spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk) hwf
                  obtain ⟨hwfF, hgm⟩ := ih _ _ _ hwf' hno_rest fm' rc' hsub
                  rw [hgm, setMask_ne_preserves spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk r c _ hdiff hwf]
                  exact ⟨hwfF, rfl⟩
    · cases hs

private theorem simCommRounds_unchanged_dst
    (spec : CommSpec) (masks : MaskGrid) (rounds : List (List CommOp)) (r c : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true)
    (hno : ∀ ops ∈ rounds, ∀ op ∈ ops, ¬(op.dst = r ∧ op.chunk = c)) :
    ∀ fm bw, simCommRounds spec masks rounds = some (fm, bw) →
      getMask fm r c = getMask masks r c := by
  induction rounds generalizing masks with
  | nil =>
    intro fm bw hs
    simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, _⟩; rfl
  | cons ops rest ih =>
    intro fm bw hs
    simp only [simCommRounds] at hs
    split at hs
    · cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp only [hstep] at hs; cases hs
      | some pair =>
        rcases pair with ⟨nm, rc⟩
        simp only [hstep] at hs
        cases hrest : simCommRounds spec nm rest with
        | none => simp only [hrest] at hs; cases hs
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, _⟩
          obtain ⟨hwf', hgm1⟩ := stepRoundOpsMask_preserves_unchanged_dst spec masks masks [] [] ops r c
            hwf (hno ops (List.mem_cons_self _ _)) nm rc hstep
          have hgm2 := ih nm hwf' (fun o ho => hno o (List.mem_cons_of_mem _ ho)) fm' restCost hrest
          rw [hgm2, hgm1]
    · cases hs

private theorem stepRoundOpsMask_preserves_bit_absent
    (spec : CommSpec) (prevMasks curMasks : MaskGrid)
    (sentTargets anyTargets : List (Nat × Nat))
    (ops : List CommOp) (srcRank c bitIdx : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks curMasks = true)
    (hprev_abs : ∀ r, r ≠ srcRank → Nat.testBit (getMask prevMasks r c) bitIdx = false)
    (hcur_abs : ∀ r, r ≠ srcRank → Nat.testBit (getMask curMasks r c) bitIdx = false)
    (hno : ∀ op ∈ ops, ¬(op.src = srcRank ∧ op.chunk = c)) :
    ∀ fm rc, stepRoundOpsMask spec prevMasks curMasks sentTargets anyTargets ops = some (fm, rc) →
      gridWellFormed spec.numRanks spec.numChunks fm = true ∧
      (∀ r, r ≠ srcRank → Nat.testBit (getMask fm r c) bitIdx = false) := by
  induction ops generalizing curMasks sentTargets anyTargets with
  | nil =>
    intro fm rc hs
    simp only [stepRoundOpsMask, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, _⟩
    exact ⟨hwf, hcur_abs⟩
  | cons op rest ih =>
    intro fm rc hs
    have hne_op : ¬(op.src = srcRank ∧ op.chunk = c) := hno op (List.mem_cons_self _ _)
    have hno_rest : ∀ o ∈ rest, ¬(o.src = srcRank ∧ o.chunk = c) :=
      fun o ho => hno o (List.mem_cons_of_mem _ ho)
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
                rcases hs with ⟨rfl, _⟩
                have hwf' := gridWellFormed_setMask_local spec.numRanks spec.numChunks curMasks
                  op.dst op.chunk (getMask prevMasks op.src op.chunk) hwf
                have hcur' : ∀ r, r ≠ srcRank →
                    Nat.testBit (getMask (setMask curMasks op.dst op.chunk (getMask prevMasks op.src op.chunk)) r c) bitIdx = false := by
                  intro r hne
                  rw [getMask_setMask_local spec.numRanks spec.numChunks curMasks op.dst op.chunk _ r c hwf hdst_lt hchk_lt]
                  by_cases hhit : (r == op.dst && c == op.chunk) = true
                  · simp only [hhit, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                    have hsrc_ne : op.src ≠ srcRank := fun hs' => hne_op ⟨hs', hhit.2.symm⟩
                    rw [← hhit.2]
                    exact hprev_abs op.src hsrc_ne
                  · have hbf : (r == op.dst && c == op.chunk) = false := by
                      cases hb : (r == op.dst && c == op.chunk) <;> simp_all
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                    exact hcur_abs r hne
                exact ih _ _ _ hwf' hcur' hno_rest fm' rc' hsub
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
                  rcases hs with ⟨rfl, _⟩
                  have hwf' := gridWellFormed_setMask_local spec.numRanks spec.numChunks curMasks
                    op.dst op.chunk
                    (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk) hwf
                  have hcur' : ∀ r, r ≠ srcRank →
                      Nat.testBit (getMask (setMask curMasks op.dst op.chunk
                        (getMask curMasks op.dst op.chunk ||| getMask prevMasks op.src op.chunk)) r c) bitIdx = false := by
                    intro r hne
                    rw [getMask_setMask_local spec.numRanks spec.numChunks curMasks op.dst op.chunk _ r c hwf hdst_lt hchk_lt]
                    by_cases hhit : (r == op.dst && c == op.chunk) = true
                    · simp only [hhit, ↓reduceIte]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                      have hsrc_ne : op.src ≠ srcRank := fun hs' => hne_op ⟨hs', hhit.2.symm⟩
                      rw [Nat.testBit_or, ← hhit.1, ← hhit.2, hcur_abs r hne, hprev_abs op.src hsrc_ne]
                      rfl
                    · have hbf : (r == op.dst && c == op.chunk) = false := by
                        cases hb : (r == op.dst && c == op.chunk) <;> simp_all
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                      exact hcur_abs r hne
                  exact ih _ _ _ hwf' hcur' hno_rest fm' rc' hsub
    · cases hs

private theorem simCommRounds_bit_absent
    (spec : CommSpec) (masks : MaskGrid) (rounds : List (List CommOp))
    (srcRank c bitIdx : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks masks = true)
    (habs : ∀ r, r ≠ srcRank → Nat.testBit (getMask masks r c) bitIdx = false)
    (hno : ∀ ops ∈ rounds, ∀ op ∈ ops, ¬(op.src = srcRank ∧ op.chunk = c)) :
    ∀ fm bw, simCommRounds spec masks rounds = some (fm, bw) →
      ∀ r, r ≠ srcRank → Nat.testBit (getMask fm r c) bitIdx = false := by
  induction rounds generalizing masks with
  | nil =>
    intro fm bw hs
    simp only [simCommRounds, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, _⟩
    exact habs
  | cons ops rest ih =>
    intro fm bw hs
    simp only [simCommRounds] at hs
    split at hs
    · cases hstep : stepRoundOpsMask spec masks masks [] [] ops with
      | none => simp only [hstep] at hs; cases hs
      | some pair =>
        rcases pair with ⟨nm, rc⟩
        simp only [hstep] at hs
        cases hrest : simCommRounds spec nm rest with
        | none => simp only [hrest] at hs; cases hs
        | some pair2 =>
          rcases pair2 with ⟨fm', restCost⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, _⟩
          obtain ⟨hwf', habs'⟩ := stepRoundOpsMask_preserves_bit_absent spec masks masks [] [] ops
            srcRank c bitIdx hwf habs habs (hno ops (List.mem_cons_self _ _)) nm rc hstep
          exact ih nm hwf' habs' (fun o ho => hno o (List.mem_cons_of_mem _ ho)) fm' restCost hrest
    · cases hs

-- ============================================================================
-- Counting Lower Bounds (Transfers & Rounds)
-- ============================================================================

private theorem ingress_needs_exist_op
    (spec : CommSpec) (rounds : List (List CommOp)) (finalMasks : MaskGrid) (bw : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks spec.initMasks = true)
    (hsim : simCommRounds spec spec.initMasks rounds = some (finalMasks, bw))
    (htgt : checkTargetMasks spec finalMasks = true)
    (r c : Nat) (hc : c < spec.numChunks) (hr : r < spec.numRanks)
    (hneed : ingressNeed spec r c = true) :
    ∃ op ∈ rounds.foldr List.append [], op.dst = r ∧ op.chunk = c := by
  simp only [ingressNeed, Bool.and_eq_true, bne_iff_ne] at hneed
  rcases hneed with ⟨htm_ne0, hdiff⟩
  simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt
  have hrc := htgt r hr c hc
  have hfin_eq : getMask finalMasks r c = getMask spec.targetMasks r c := by
    rcases hrc with hz | heq
    · exact absurd hz htm_ne0
    · exact heq
  by_cases hex : ∃ ops ∈ rounds, ∃ op ∈ ops, op.dst = r ∧ op.chunk = c
  · rcases hex with ⟨ops, hops, op, hop, hpair⟩
    exact ⟨op, exists_op_mem_flatOps.mpr ⟨ops, hops, hop⟩, hpair⟩
  · exfalso
    have hno : ∀ ops ∈ rounds, ∀ op ∈ ops, ¬(op.dst = r ∧ op.chunk = c) :=
      fun ops hops op hop hp => hex ⟨ops, hops, op, hop, hp⟩
    have hsame := simCommRounds_unchanged_dst spec spec.initMasks rounds r c hwf hno finalMasks bw hsim
    rw [hfin_eq] at hsame
    exact hdiff hsame.symm

private theorem egress_needs_exist_op
    (spec : CommSpec) (rounds : List (List CommOp)) (finalMasks : MaskGrid) (bw : Nat)
    (hwf : gridWellFormed spec.numRanks spec.numChunks spec.initMasks = true)
    (hsim : simCommRounds spec spec.initMasks rounds = some (finalMasks, bw))
    (htgt : checkTargetMasks spec finalMasks = true)
    (r c : Nat) (hc : c < spec.numChunks) (_hr : r < spec.numRanks)
    (hneed : egressNeed spec r c = true) :
    ∃ op ∈ rounds.foldr List.append [], op.src = r ∧ op.chunk = c := by
  simp only [egressNeed, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hneed
  rcases hneed with ⟨k, _, ⟨⟨_, hother⟩, t, ht_lt, ⟨ht_ne, htm_ne0⟩, hbit_t⟩⟩
  have habs : ∀ r', r' ≠ r → Nat.testBit (getMask spec.initMasks r' c) k = false := by
    intro r' hne
    by_cases hlt : r' < spec.numRanks
    · rcases hother r' hlt with heq | hf
      · exact absurd heq hne
      · exact hf
    · -- Out-of-bounds rows have mask 0 by `gridWellFormed`.
      simp only [gridWellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
      have hnone : spec.initMasks[r']? = none := List.getElem?_eq_none (by omega)
      simp [getMask, hnone, Nat.zero_testBit]
  simp only [checkTargetMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at htgt
  have hfin_eq : getMask finalMasks t c = getMask spec.targetMasks t c := by
    rcases htgt t ht_lt c hc with hz | heq
    · exact absurd hz htm_ne0
    · exact heq
  by_cases hex : ∃ ops ∈ rounds, ∃ op ∈ ops, op.src = r ∧ op.chunk = c
  · rcases hex with ⟨ops, hops, op, hop, hpair⟩
    exact ⟨op, exists_op_mem_flatOps.mpr ⟨ops, hops, hop⟩, hpair⟩
  · exfalso
    have hno : ∀ ops ∈ rounds, ∀ op ∈ ops, ¬(op.src = r ∧ op.chunk = c) :=
      fun ops hops op hop hp => hex ⟨ops, hops, op, hop, hp⟩
    have hfin_abs := simCommRounds_bit_absent spec spec.initMasks rounds r c k hwf habs hno
      finalMasks bw hsim t ht_ne
    rw [hfin_eq, hbit_t] at hfin_abs
    cases hfin_abs

private theorem maxMap_le_of_all {α : Type} (f : α → Nat) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, f x ≤ b) : maxMap f xs ≤ b := by
  induction xs with
  | nil => simp [maxMap]
  | cons x xs ih =>
    simp only [maxMap]
    have hx := h x (List.mem_cons_self _ _)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact Nat.max_le.mpr ⟨hx, hxs⟩

private theorem ceilDiv_le_of_le_mul {a b k : Nat} (h : a ≤ b * k) : ceilDiv a b ≤ k := by
  unfold ceilDiv
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have hpos : 0 < b := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.succ_mul, Nat.mul_comm k b]; omega))

private theorem flat_port_count_le_mul
    (rounds : List (List CommOp)) (portLimit : Nat)
    (p : CommOp → Bool)
    (hport : ∀ ops ∈ rounds, ops.countP p ≤ portLimit) :
    (rounds.foldr List.append []).countP p ≤ portLimit * rounds.length := by
  induction rounds with
  | nil => simp
  | cons ops rest ih =>
    change (ops ++ rest.foldr List.append []).countP p ≤ portLimit * (rest.length + 1)
    rw [List.countP_append, Nat.mul_succ]
    have h1 := hport ops (List.mem_cons_self _ _)
    have h2 := ih (fun o ho => hport o (List.mem_cons_of_mem _ ho))
    omega

private theorem countP_eq_filter_length {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases p x <;> simp [ih]

-- ============================================================================
-- Master Port & Transfer Lower Bound Theorem
-- ============================================================================

/-- **Collective Communication Port & Transfer Lower Bound (`commSchedule_cost_ge_portLowerBound`)**:
    For every valid schedule accepted by `checkCommSchedule spec rounds expectedCost`,
    if every directed link in `spec.edges` has cost `≥ minEdgeCost`, then:
    `minEdgeCost * max (totalIngressNeeds spec) (totalEgressNeeds spec) + spec.alpha * ceilDiv (max (maxIngressNeed spec) (maxEgressNeed spec)) spec.portLimit ≤ expectedCost`
    (certifying `P02-1..3`, `P03-1..3`, `ML085-1..3` — 9 cases). -/
theorem commSchedule_cost_ge_portLowerBound
    (spec : CommSpec)
    (rounds : List (List CommOp))
    (expectedCost minEdgeCost : Nat)
    (hmin : ∀ e ∈ spec.edges, minEdgeCost ≤ e.cost)
    (h : checkCommSchedule spec rounds expectedCost = true) :
    portLowerBound spec minEdgeCost ≤ expectedCost := by
  have hcopy := h
  obtain ⟨_, _, hports, ⟨bw', htc, hcost'⟩, _⟩ :=
    checkCommSchedule_sound spec rounds expectedCost hcopy
  unfold checkCommSchedule at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hwf_init, _⟩, _⟩, _⟩, hsim⟩
  cases hsr : simCommRounds spec spec.initMasks rounds with
  | none => rw [hsr] at hsim; cases hsim
  | some pair =>
    rcases pair with ⟨finalMasks, bwCost⟩
    rw [hsr, Bool.and_eq_true, beq_iff_eq] at hsim
    rcases hsim with ⟨htgt, hcost⟩
    let flat := rounds.foldr List.append []
    have hflat_len : flat.length = totalTransfers rounds := flatOps_length rounds
    -- Per-rank ingress bound: `rankIngressNeeds spec r ≤ flat.countP (dst == r)`.
    have hrank_in : ∀ r ∈ List.range spec.numRanks,
        rankIngressNeeds spec r ≤ flat.countP (fun op => op.dst == r) := by
      intro r hr
      rw [List.mem_range] at hr
      unfold rankIngressNeeds
      rw [countP_eq_sumMap_ite]
      have h1 : sumMap (fun c => if ingressNeed spec r c then 1 else 0) (List.range spec.numChunks) ≤
          sumMap (fun c => flat.countP (fun op => (op.dst == r) && (op.chunk == c))) (List.range spec.numChunks) := by
        apply sumMap_le
        intro c hc
        rw [List.mem_range] at hc
        cases hn : ingressNeed spec r c
        · simp
        · simp only [↓reduceIte]
          obtain ⟨op, hop, hd, hch⟩ := ingress_needs_exist_op spec rounds finalMasks bwCost
            hwf_init hsr htgt r c hc hr hn
          exact countP_pos_of_exists ⟨op, hop, by simp [hd, hch]⟩
      have h2 := sumMap_filter_disjoint_le (fun c op => (op.dst == r) && (op.chunk == c))
        (List.range spec.numChunks) (List.nodup_range _)
        (fun op c1 c2 h1 h2 => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          omega)
        (flat.filter (fun op => op.dst == r))
      have hfilt_eq : ∀ (l : List CommOp) (c : Nat),
          (l.filter (fun op => op.dst == r)).countP (fun op => (op.dst == r) && (op.chunk == c)) =
          l.countP (fun op => (op.dst == r) && (op.chunk == c)) := by
        intro l c
        induction l with
        | nil => rfl
        | cons op rest ih =>
          simp only [List.filter_cons, List.countP_cons]
          cases hd : (op.dst == r)
          · simp [hd, ih]
          · simp only [↓reduceIte, List.countP_cons, hd, Bool.true_and, ih]
      have h2_rw : sumMap (fun c => (flat.filter (fun op => op.dst == r)).countP (fun op => (op.dst == r) && (op.chunk == c)))
            (List.range spec.numChunks) =
          sumMap (fun c => flat.countP (fun op => (op.dst == r) && (op.chunk == c)))
            (List.range spec.numChunks) := by
        congr 1; funext c; exact hfilt_eq flat c
      rw [h2_rw, ← countP_eq_filter_length] at h2
      exact Nat.le_trans h1 h2
    -- Per-rank egress bound: `rankEgressNeeds spec r ≤ flat.countP (src == r)`.
    have hrank_out : ∀ r ∈ List.range spec.numRanks,
        rankEgressNeeds spec r ≤ flat.countP (fun op => op.src == r) := by
      intro r hr
      rw [List.mem_range] at hr
      unfold rankEgressNeeds
      rw [countP_eq_sumMap_ite]
      have h1 : sumMap (fun c => if egressNeed spec r c then 1 else 0) (List.range spec.numChunks) ≤
          sumMap (fun c => flat.countP (fun op => (op.src == r) && (op.chunk == c))) (List.range spec.numChunks) := by
        apply sumMap_le
        intro c hc
        rw [List.mem_range] at hc
        cases hn : egressNeed spec r c
        · simp
        · simp only [↓reduceIte]
          obtain ⟨op, hop, hs', hch⟩ := egress_needs_exist_op spec rounds finalMasks bwCost
            hwf_init hsr htgt r c hc hr hn
          exact countP_pos_of_exists ⟨op, hop, by simp [hs', hch]⟩
      have h2 := sumMap_filter_disjoint_le (fun c op => (op.src == r) && (op.chunk == c))
        (List.range spec.numChunks) (List.nodup_range _)
        (fun op c1 c2 h1 h2 => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          omega)
        (flat.filter (fun op => op.src == r))
      have hfilt_eq : ∀ (l : List CommOp) (c : Nat),
          (l.filter (fun op => op.src == r)).countP (fun op => (op.src == r) && (op.chunk == c)) =
          l.countP (fun op => (op.src == r) && (op.chunk == c)) := by
        intro l c
        induction l with
        | nil => rfl
        | cons op rest ih =>
          simp only [List.filter_cons, List.countP_cons]
          cases hs' : (op.src == r)
          · simp [hs', ih]
          · simp only [↓reduceIte, List.countP_cons, hs', Bool.true_and, ih]
      have h2_rw : sumMap (fun c => (flat.filter (fun op => op.src == r)).countP (fun op => (op.src == r) && (op.chunk == c)))
            (List.range spec.numChunks) =
          sumMap (fun c => flat.countP (fun op => (op.src == r) && (op.chunk == c)))
            (List.range spec.numChunks) := by
        congr 1; funext c; exact hfilt_eq flat c
      rw [h2_rw, ← countP_eq_filter_length] at h2
      exact Nat.le_trans h1 h2
    -- Total transfer lower bounds.
    have htot_in : totalIngressNeeds spec ≤ totalTransfers rounds := by
      rw [← hflat_len]
      have hsum := sumMap_le _ _ (List.range spec.numRanks) hrank_in
      have hdisj := sumMap_filter_disjoint_le (fun r op => op.dst == r)
        (List.range spec.numRanks) (List.nodup_range _)
        (fun op r1 r2 h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega) flat
      exact Nat.le_trans hsum hdisj
    have htot_out : totalEgressNeeds spec ≤ totalTransfers rounds := by
      rw [← hflat_len]
      have hsum := sumMap_le _ _ (List.range spec.numRanks) hrank_out
      have hdisj := sumMap_filter_disjoint_le (fun r op => op.src == r)
        (List.range spec.numRanks) (List.nodup_range _)
        (fun op r1 r2 h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega) flat
      exact Nat.le_trans hsum hdisj
    -- Round count lower bounds via per-round port limits.
    have hmax_in : maxIngressNeed spec ≤ spec.portLimit * rounds.length := by
      apply maxMap_le_of_all
      intro r hr
      have h1 := hrank_in r hr
      rw [List.mem_range] at hr
      have h2 := flat_port_count_le_mul rounds spec.portLimit (fun op => op.dst == r) (by
        intro ops hops
        have hp := hports ops hops
        simp only [checkRoundPorts, List.all_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hp
        rw [countP_eq_filter_length]
        exact (hp r hr).2)
      exact Nat.le_trans h1 h2
    have hmax_out : maxEgressNeed spec ≤ spec.portLimit * rounds.length := by
      apply maxMap_le_of_all
      intro r hr
      have h1 := hrank_out r hr
      rw [List.mem_range] at hr
      have h2 := flat_port_count_le_mul rounds spec.portLimit (fun op => op.src == r) (by
        intro ops hops
        have hp := hports ops hops
        simp only [checkRoundPorts, List.all_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hp
        rw [countP_eq_filter_length]
        exact (hp r hr).1)
      exact Nat.le_trans h1 h2
    have hrounds_lb :
        ceilDiv (Nat.max (maxIngressNeed spec) (maxEgressNeed spec)) spec.portLimit ≤ rounds.length :=
      ceilDiv_le_of_le_mul (Nat.max_le.mpr ⟨hmax_in, hmax_out⟩)
    have hbw_lb : minEdgeCost * totalTransfers rounds ≤ bw' :=
      totalTransferCost_ge_min spec.edges minEdgeCost hmin rounds bw' htc
    have htot_lb : minEdgeCost * Nat.max (totalIngressNeeds spec) (totalEgressNeeds spec) ≤ bw' :=
      Nat.le_trans (Nat.mul_le_mul_left minEdgeCost (Nat.max_le.mpr ⟨htot_in, htot_out⟩)) hbw_lb
    have halpha_lb := Nat.mul_le_mul_left spec.alpha hrounds_lb
    unfold portLowerBound
    omega

end RaceToZero.Families.CommPortLowerBound
