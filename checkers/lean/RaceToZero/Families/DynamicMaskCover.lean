-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# XLR8 Pilot #1 (`AT04`): Dynamic Attention-Mask Tile Compiler (`DynamicMaskCover`)

Pure core Lean 4.14.0 verifier (zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only).

The specification carries ONLY compact metadata (never a pre-expanded dense mask):
packed-document ids for queries and keys, a causal flag, a moving local-window radius,
and a list of global key tokens. Lean recomputes the exact dense predicate

```
maskPred q k := q < numQ ∧ k < numK ∧ docQ[q] = docK[k] ∧ (causal → k ≤ q)
               ∧ (|q - k| ≤ windowRadius ∨ k ∈ globalK)
```

A candidate submits a list of rectangular tiles. A `full` tile asserts that every cell
of its rectangle is active; a `partial` tile lists its residual active cells explicitly
(strictly increasing row-major keys, all inside the rectangle).

`checkDynamicMaskCover_sound` proves, for EVERY `(q, k)`:
1. zero leakage: every cell covered by any tile satisfies `maskPred` (in particular,
   no full tile crosses a document boundary, the causal frontier, or the window),
2. exact coverage: `coverCount tiles q k = 1` if `maskPred q k` and `0` otherwise
   (no dropped boundary/global keys, no double counting),
3. honest cost: `tileCost = Σ h*w + (build + meta) * #tiles + partialOverhead * #partial`
   equals the claimed cost, which is bounded by `maxCost`; every tile shape is allowed.

Completeness is proved by a counting argument: pairwise rectangle-disjointness gives
`coverCount ≤ 1`, soundness gives `coverCount = 0` off the mask, and the exact equality
`Σ tileSize = Σ_{q,k} [maskPred q k]` forces `coverCount = [maskPred]` pointwise.
-/

namespace RaceToZero.Families.DynamicMaskCover

/-- Compact dynamic-mask specification (never a pre-expanded dense mask). -/
structure DynMaskSpec where
  numQ : Nat
  numK : Nat
  docQ : List Nat
  docK : List Nat
  causal : Bool
  windowRadius : Nat
  globalK : List Nat
  allowedTiles : List (Nat × Nat)
  buildCostPerTile : Nat
  metaReadCost : Nat
  partialPredOverhead : Nat
  maxTiles : Nat
  maxCost : Nat
deriving Repr

/-- One rectangular tile `[r0, r0+h) × [c0, c0+w)`; partial tiles list residual active cells. -/
structure MaskTile where
  r0 : Nat
  c0 : Nat
  h : Nat
  w : Nat
  isPartial : Bool
  residual : List (Nat × Nat)
deriving Repr

/-! ## Exact Dense Predicate from Compact Metadata -/

def maskPred (s : DynMaskSpec) (q k : Nat) : Bool :=
  decide (q < s.numQ) && decide (k < s.numK) &&
  (s.docQ.getD q 0 == s.docK.getD k 0) &&
  (!s.causal || decide (k ≤ q)) &&
  ((decide (q ≤ k + s.windowRadius) && decide (k ≤ q + s.windowRadius)) || s.globalK.contains k)

theorem maskPred_bounds {s : DynMaskSpec} {q k : Nat} (h : maskPred s q k = true) :
    q < s.numQ ∧ k < s.numK := by
  unfold maskPred at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1, of_decide_eq_true h.1.1.1.2⟩

/-! ## Tile Geometry and Coverage -/

def inRect (t : MaskTile) (q k : Nat) : Bool :=
  decide (t.r0 ≤ q) && decide (q < t.r0 + t.h) && decide (t.c0 ≤ k) && decide (k < t.c0 + t.w)

theorem inRect_iff (t : MaskTile) (q k : Nat) :
    inRect t q k = true ↔ (t.r0 ≤ q ∧ q < t.r0 + t.h) ∧ (t.c0 ≤ k ∧ k < t.c0 + t.w) := by
  unfold inRect
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
    exact ⟨⟨a, b⟩, c, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨⟨a, b⟩, c⟩, d⟩

def memCell (q k : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | p :: ps => (p.1 == q && p.2 == k) || memCell q k ps

def covers (t : MaskTile) (q k : Nat) : Bool :=
  if t.isPartial then memCell q k t.residual else inRect t q k

theorem covers_of_full {t : MaskTile} (hp : t.isPartial = false) (q k : Nat) :
    covers t q k = inRect t q k := by
  unfold covers
  rw [hp]
  rfl

theorem covers_of_partial {t : MaskTile} (hp : t.isPartial = true) (q k : Nat) :
    covers t q k = memCell q k t.residual := by
  unfold covers
  rw [hp]
  rfl

def coverCount : List MaskTile → Nat → Nat → Nat
  | [], _, _ => 0
  | t :: ts, q, k => (if covers t q k then 1 else 0) + coverCount ts q k

/-! ## Executable Per-Tile Checks -/

def allRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | s, n + 1 => f s && allRange f (s + 1) n

theorem allRange_spec (f : Nat → Bool) :
    ∀ (s n : Nat), allRange f s n = true → ∀ i, s ≤ i → i < s + n → f i = true := by
  intro s n
  induction n generalizing s with
  | zero =>
    intro _ i h1 h2
    omega
  | succ n ih =>
    intro h i h1 h2
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hi : i = s
    · subst hi
      exact h.1
    · exact ih (s + 1) h.2 i (by omega) (by omega)

def fullTileOk (spec : DynMaskSpec) (t : MaskTile) : Bool :=
  allRange (fun q => allRange (fun k => maskPred spec q k) t.c0 t.w) t.r0 t.h

theorem fullTileOk_sound {spec : DynMaskSpec} {t : MaskTile} {q k : Nat}
    (h : fullTileOk spec t = true) (hr : inRect t q k = true) : maskPred spec q k = true := by
  rw [inRect_iff] at hr
  have h1 : allRange (fun k => maskPred spec q k) t.c0 t.w = true :=
    allRange_spec _ t.r0 t.h h q hr.1.1 hr.1.2
  exact allRange_spec _ t.c0 t.w h1 k hr.2.1 hr.2.2

/-- Residual cells: strictly increasing row-major keys `q * numK + k`, inside the tile, active. -/
def residualOk (spec : DynMaskSpec) (t : MaskTile) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | lo, p :: ps =>
    decide (lo ≤ p.1 * spec.numK + p.2) && inRect t p.1 p.2 && maskPred spec p.1 p.2 &&
    residualOk spec t (p.1 * spec.numK + p.2 + 1) ps

theorem residualOk_mem {spec : DynMaskSpec} {t : MaskTile} {q k : Nat} :
    ∀ (lo : Nat) (ps : List (Nat × Nat)), residualOk spec t lo ps = true → memCell q k ps = true →
      lo ≤ q * spec.numK + k ∧ inRect t q k = true ∧ maskPred spec q k = true := by
  intro lo ps
  induction ps generalizing lo with
  | nil =>
    intro _ hm
    simp [memCell] at hm
  | cons p ps ih =>
    intro h hm
    simp only [residualOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [memCell, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨h1, h2⟩ | hm
    · subst h1
      subst h2
      exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · have hr := ih (p.1 * spec.numK + p.2 + 1) h.2 hm
      exact ⟨by omega, hr.2.1, hr.2.2⟩

def tileOk (spec : DynMaskSpec) (t : MaskTile) : Bool :=
  decide (1 ≤ t.h) && decide (1 ≤ t.w) &&
  decide (t.r0 + t.h ≤ spec.numQ) && decide (t.c0 + t.w ≤ spec.numK) &&
  spec.allowedTiles.contains (t.h, t.w) &&
  (if t.isPartial then residualOk spec t 0 t.residual else (t.residual.isEmpty && fullTileOk spec t))

theorem tileOk_parts {spec : DynMaskSpec} {t : MaskTile} (h : tileOk spec t = true) :
    1 ≤ t.h ∧ 1 ≤ t.w ∧ t.r0 + t.h ≤ spec.numQ ∧ t.c0 + t.w ≤ spec.numK ∧
    spec.allowedTiles.contains (t.h, t.w) = true := by
  unfold tileOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem tileOk_branch {spec : DynMaskSpec} {t : MaskTile} (h : tileOk spec t = true) :
    (if t.isPartial = true then residualOk spec t 0 t.residual
     else (t.residual.isEmpty && fullTileOk spec t)) = true := by
  unfold tileOk at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem covers_sound {spec : DynMaskSpec} {t : MaskTile} {q k : Nat}
    (ht : tileOk spec t = true) (hc : covers t q k = true) :
    inRect t q k = true ∧ maskPred spec q k = true := by
  have hb := tileOk_branch ht
  cases hp : t.isPartial
  · rw [covers_of_full hp] at hc
    rw [if_neg (by simp [hp])] at hb
    simp only [Bool.and_eq_true] at hb
    exact ⟨hc, fullTileOk_sound hb.2 hc⟩
  · rw [covers_of_partial hp] at hc
    rw [if_pos hp] at hb
    have hr := residualOk_mem 0 t.residual hb hc
    exact ⟨hr.2.1, hr.2.2⟩

def allTilesOk (spec : DynMaskSpec) : List MaskTile → Bool
  | [] => true
  | t :: ts => tileOk spec t && allTilesOk spec ts

theorem allTilesOk_mem {spec : DynMaskSpec} {ts : List MaskTile}
    (h : allTilesOk spec ts = true) : ∀ t ∈ ts, tileOk spec t = true := by
  induction ts with
  | nil =>
    intro t ht
    cases ht
  | cons u us ih =>
    intro t ht
    simp only [allTilesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | hm
    · exact h.1
    · exact ih h.2 t hm

theorem allTilesOk_append (spec : DynMaskSpec) (l1 l2 : List MaskTile)
    (h1 : allTilesOk spec l1 = true) (h2 : allTilesOk spec l2 = true) :
    allTilesOk spec (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons t ts ih =>
    simp only [List.cons_append, allTilesOk, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

/-! ## Pairwise Rectangle Disjointness -/

def rectDisjoint (a b : MaskTile) : Bool :=
  decide (a.r0 + a.h ≤ b.r0) || decide (b.r0 + b.h ≤ a.r0) ||
  decide (a.c0 + a.w ≤ b.c0) || decide (b.c0 + b.w ≤ a.c0)

def disjointWithAll (t : MaskTile) : List MaskTile → Bool
  | [] => true
  | u :: us => rectDisjoint t u && disjointWithAll t us

def pairwiseDisjoint : List MaskTile → Bool
  | [] => true
  | t :: ts => disjointWithAll t ts && pairwiseDisjoint ts

theorem disjointWithAll_mem {t : MaskTile} {us : List MaskTile}
    (h : disjointWithAll t us = true) : ∀ u ∈ us, rectDisjoint t u = true := by
  induction us with
  | nil =>
    intro u hu
    cases hu
  | cons v vs ih =>
    intro u hu
    simp only [disjointWithAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hm
    · exact h.1
    · exact ih h.2 u hm

theorem inRect_disjoint {t u : MaskTile} {q k : Nat}
    (hd : rectDisjoint t u = true) (ht : inRect t q k = true) : inRect u q k = false := by
  unfold rectDisjoint at hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  rw [inRect_iff] at ht
  cases hu : inRect u q k
  · rfl
  · rw [inRect_iff] at hu
    omega

/-! ## Coverage Counting Lemmas -/

theorem coverCount_zero_of_none (ts : List MaskTile) (q k : Nat)
    (h : ∀ u ∈ ts, covers u q k = false) : coverCount ts q k = 0 := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    simp only [coverCount]
    rw [h u (List.mem_cons_self u us), ih (fun v hv => h v (List.mem_cons_of_mem u hv))]
    simp

theorem coverCount_zero_of_not_mask {spec : DynMaskSpec} {ts : List MaskTile} {q k : Nat}
    (hok : allTilesOk spec ts = true) (hm : maskPred spec q k = false) :
    coverCount ts q k = 0 := by
  apply coverCount_zero_of_none
  intro u hu
  cases hcu : covers u q k
  · rfl
  · have hmask := (covers_sound (allTilesOk_mem hok u hu) hcu).2
    rw [hm] at hmask
    exact absurd hmask (by simp)

theorem coverCount_le_one (spec : DynMaskSpec) :
    ∀ (ts : List MaskTile), allTilesOk spec ts = true → pairwiseDisjoint ts = true →
      ∀ q k, coverCount ts q k ≤ 1 := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ q k
    simp [coverCount]
  | cons t us ih =>
    intro hok hpd q k
    simp only [allTilesOk, pairwiseDisjoint, Bool.and_eq_true] at hok hpd
    simp only [coverCount]
    cases hc : covers t q k
    · have := ih hok.2 hpd.2 q k
      simp
      exact this
    · have hr := (covers_sound hok.1 hc).1
      have hz : coverCount us q k = 0 := by
        apply coverCount_zero_of_none
        intro u hu
        have hd := disjointWithAll_mem hpd.1 u hu
        have hnr := inRect_disjoint hd hr
        cases hcu : covers u q k
        · rfl
        · have hin := (covers_sound (allTilesOk_mem hok.2 u hu) hcu).1
          rw [hnr] at hin
          exact absurd hin (by simp)
      rw [hz]
      simp

/-! ## Finite Natural-Number Sums -/

def finSumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumN n f + f n

theorem finSumN_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    finSumN n f = finSumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSumN]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem finSumN_zero (n : Nat) : finSumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSumN, ih]

theorem finSumN_add (n : Nat) (f g : Nat → Nat) :
    finSumN n (fun i => f i + g i) = finSumN n f + finSumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSumN, ih]
    omega

theorem finSumN_mul_left (n c : Nat) (f : Nat → Nat) :
    finSumN n (fun i => c * f i) = c * finSumN n f := by
  induction n with
  | zero => simp [finSumN]
  | succ m ih =>
    simp only [finSumN, ih, Nat.mul_add]

theorem finSumN_mul_right (n c : Nat) (f : Nat → Nat) :
    finSumN n (fun i => f i * c) = finSumN n f * c := by
  induction n with
  | zero => simp [finSumN]
  | succ m ih =>
    simp only [finSumN, ih, Nat.add_mul]

theorem finSumN_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    finSumN n f ≤ finSumN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [finSumN]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

theorem finSumN_eq_of_le {n : Nat} (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i)
    (hs : finSumN n f = finSumN n g) : ∀ i, i < n → f i = g i := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ m ih =>
    intro i hi
    simp only [finSumN] at hs
    have h1 := finSumN_le (n := m) (f := f) (g := g) (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    have hm : f m = g m := by omega
    have hsm : finSumN m f = finSumN m g := by omega
    by_cases hi' : i = m
    · subst hi'
      exact hm
    · exact ih (fun j hj => h j (by omega)) hsm i (by omega)

def intervalCount (a h n : Nat) : Nat :=
  if n ≤ a then 0 else if n ≤ a + h then n - a else h

theorem finSumN_interval_count (a h : Nat) :
    ∀ n, finSumN n (fun q => if a ≤ q ∧ q < a + h then 1 else 0) = intervalCount a h n := by
  intro n
  induction n with
  | zero =>
    unfold intervalCount
    rw [if_pos (Nat.zero_le a)]
    rfl
  | succ n ih =>
    show finSumN n (fun q => if a ≤ q ∧ q < a + h then 1 else 0) +
        (if a ≤ n ∧ n < a + h then 1 else 0) = intervalCount a h (n + 1)
    rw [ih]
    unfold intervalCount
    by_cases c1 : n + 1 ≤ a
    · rw [if_pos (show n ≤ a by omega), if_pos c1, if_neg (show ¬(a ≤ n ∧ n < a + h) by omega)]
    · rw [if_neg c1]
      by_cases c2 : n + 1 ≤ a + h
      · rw [if_pos c2, if_pos (show a ≤ n ∧ n < a + h by omega)]
        by_cases c3 : n ≤ a
        · rw [if_pos c3]
          omega
        · rw [if_neg c3, if_pos (show n ≤ a + h by omega)]
          omega
      · rw [if_neg c2, if_neg (show ¬(a ≤ n ∧ n < a + h) by omega)]
        by_cases c3 : n ≤ a
        · rw [if_pos c3]
          omega
        · rw [if_neg c3]
          by_cases c4 : n ≤ a + h
          · rw [if_pos c4]
            omega
          · rw [if_neg c4]
            omega

theorem finSumN_interval (a h n : Nat) (hn : a + h ≤ n) :
    finSumN n (fun q => if a ≤ q ∧ q < a + h then 1 else 0) = h := by
  rw [finSumN_interval_count]
  unfold intervalCount
  by_cases c1 : n ≤ a
  · rw [if_pos c1]
    omega
  · rw [if_neg c1]
    by_cases c2 : n ≤ a + h
    · rw [if_pos c2]
      omega
    · rw [if_neg c2]

/-! ## Grid Sums -/

def gridSum (nQ nK : Nat) (f : Nat → Nat → Nat) : Nat :=
  finSumN nQ (fun q => finSumN nK (fun k => f q k))

theorem gridSum_zero (nQ nK : Nat) : gridSum nQ nK (fun _ _ => 0) = 0 := by
  unfold gridSum
  rw [finSumN_congr (g := fun _ => 0) (fun q _ => finSumN_zero nK)]
  exact finSumN_zero nQ

theorem gridSum_add (nQ nK : Nat) (f g : Nat → Nat → Nat) :
    gridSum nQ nK (fun q k => f q k + g q k) = gridSum nQ nK f + gridSum nQ nK g := by
  unfold gridSum
  rw [finSumN_congr (g := fun q => finSumN nK (fun k => f q k) + finSumN nK (fun k => g q k))
    (fun q _ => finSumN_add nK (fun k => f q k) (fun k => g q k))]
  exact finSumN_add nQ _ _

theorem gridSum_box (a h b w nQ nK : Nat) (h1 : a + h ≤ nQ) (h2 : b + w ≤ nK) :
    gridSum nQ nK (fun q k => if (a ≤ q ∧ q < a + h) ∧ (b ≤ k ∧ k < b + w) then 1 else 0) = h * w := by
  unfold gridSum
  have e1 : ∀ q, finSumN nK (fun k => if (a ≤ q ∧ q < a + h) ∧ (b ≤ k ∧ k < b + w) then 1 else 0) =
      (if a ≤ q ∧ q < a + h then 1 else 0) * finSumN nK (fun k => if b ≤ k ∧ k < b + w then 1 else 0) := by
    intro q
    rw [← finSumN_mul_left]
    apply finSumN_congr
    intro k _
    by_cases hq : a ≤ q ∧ q < a + h
    · by_cases hk : b ≤ k ∧ k < b + w
      · rw [if_pos ⟨hq, hk⟩, if_pos hq, if_pos hk]
      · rw [if_neg (fun hh => hk hh.2), if_pos hq, if_neg hk]
    · rw [if_neg (fun hh => hq hh.1), if_neg hq, Nat.zero_mul]
  rw [finSumN_congr (fun q _ => e1 q), finSumN_mul_right, finSumN_interval a h nQ h1,
    finSumN_interval b w nK h2]

theorem gridSum_eq_of_le {nQ nK : Nat} (f g : Nat → Nat → Nat)
    (hle : ∀ q k, q < nQ → k < nK → f q k ≤ g q k)
    (hs : gridSum nQ nK f = gridSum nQ nK g) :
    ∀ q k, q < nQ → k < nK → f q k = g q k := by
  intro q k hq hk
  unfold gridSum at hs
  have hrow := finSumN_eq_of_le (fun q => finSumN nK (fun k => f q k))
    (fun q => finSumN nK (fun k => g q k)) (fun i hi => finSumN_le (fun j hj => hle i j hi hj)) hs q hq
  exact finSumN_eq_of_le (fun k => f q k) (fun k => g q k) (fun j hj => hle q j hq hj) hrow k hk

/-! ## Tile Sizes, Cost Accounting, and the Counting Identity -/

def tileSize (t : MaskTile) : Nat :=
  if t.isPartial then t.residual.length else t.h * t.w

def totalSize : List MaskTile → Nat
  | [] => 0
  | t :: ts => tileSize t + totalSize ts

def sumArea : List MaskTile → Nat
  | [] => 0
  | t :: ts => t.h * t.w + sumArea ts

def countPartial : List MaskTile → Nat
  | [] => 0
  | t :: ts => (if t.isPartial then 1 else 0) + countPartial ts

/-- Honest cost: `Σ h*w + (build + meta) * #tiles + partialOverhead * #partial`. -/
def tileCost (spec : DynMaskSpec) (tiles : List MaskTile) : Nat :=
  sumArea tiles + (spec.buildCostPerTile + spec.metaReadCost) * tiles.length +
  spec.partialPredOverhead * countPartial tiles

def activeCount (spec : DynMaskSpec) : Nat :=
  gridSum spec.numQ spec.numK (fun q k => if maskPred spec q k then 1 else 0)

theorem gridSum_inRect (nQ nK : Nat) (t : MaskTile) (hb1 : t.r0 + t.h ≤ nQ) (hb2 : t.c0 + t.w ≤ nK) :
    gridSum nQ nK (fun q k => if inRect t q k = true then 1 else 0) = t.h * t.w := by
  have hf : (fun q k => if inRect t q k = true then 1 else 0) =
      (fun q k => if (t.r0 ≤ q ∧ q < t.r0 + t.h) ∧ (t.c0 ≤ k ∧ k < t.c0 + t.w) then 1 else 0) := by
    funext q k
    by_cases hr : inRect t q k = true
    · rw [if_pos hr, if_pos ((inRect_iff t q k).mp hr)]
    · rw [if_neg hr, if_neg (fun hh => hr ((inRect_iff t q k).mpr hh))]
  rw [hf]
  exact gridSum_box _ _ _ _ _ _ hb1 hb2

theorem gridSum_memCell (spec : DynMaskSpec) (t : MaskTile) (nQ nK : Nat)
    (hb1 : t.r0 + t.h ≤ nQ) (hb2 : t.c0 + t.w ≤ nK) :
    ∀ (lo : Nat) (res : List (Nat × Nat)), residualOk spec t lo res = true →
      gridSum nQ nK (fun q k => if memCell q k res = true then 1 else 0) = res.length := by
  intro lo res
  induction res generalizing lo with
  | nil =>
    intro _
    have hf : (fun q k => if memCell q k ([] : List (Nat × Nat)) = true then 1 else 0) =
        (fun _ _ => 0) := by
      funext q k
      simp [memCell]
    rw [hf, gridSum_zero]
    rfl
  | cons p ps ih =>
    intro h
    have hres := h
    simp only [residualOk, Bool.and_eq_true, decide_eq_true_eq] at hres
    have hpin := (inRect_iff t p.1 p.2).mp hres.1.1.2
    have hsplit : (fun q k => if memCell q k (p :: ps) = true then 1 else 0) =
        (fun q k => (if (p.1 ≤ q ∧ q < p.1 + 1) ∧ (p.2 ≤ k ∧ k < p.2 + 1) then 1 else 0) +
          (if memCell q k ps = true then 1 else 0)) := by
      funext q k
      by_cases hh : p.1 = q ∧ p.2 = k
      · have hnot : memCell q k ps = false := by
          cases hm : memCell q k ps
          · rfl
          · have hlo := (residualOk_mem (p.1 * spec.numK + p.2 + 1) ps hres.2 hm).1
            rcases hh with ⟨h1, h2⟩
            subst h1
            subst h2
            omega
        have hmc : memCell q k (p :: ps) = true := by
          simp only [memCell, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact Or.inl hh
        rw [if_pos hmc, if_pos (show (p.1 ≤ q ∧ q < p.1 + 1) ∧ (p.2 ≤ k ∧ k < p.2 + 1) by omega), hnot]
        simp
      · have hiff : memCell q k (p :: ps) = memCell q k ps := by
          simp only [memCell]
          have hb : (p.1 == q && p.2 == k) = false := by
            cases hb : (p.1 == q && p.2 == k)
            · rfl
            · simp only [Bool.and_eq_true, beq_iff_eq] at hb
              exact absurd hb hh
          rw [hb, Bool.false_or]
        rw [hiff, if_neg (show ¬((p.1 ≤ q ∧ q < p.1 + 1) ∧ (p.2 ≤ k ∧ k < p.2 + 1)) by omega)]
        simp
    rw [hsplit, gridSum_add, gridSum_box p.1 1 p.2 1 nQ nK (by omega) (by omega),
      ih (p.1 * spec.numK + p.2 + 1) hres.2]
    simp [List.length_cons]
    omega

theorem gridSum_covers (spec : DynMaskSpec) (t : MaskTile) (ht : tileOk spec t = true) :
    gridSum spec.numQ spec.numK (fun q k => if covers t q k = true then 1 else 0) = tileSize t := by
  have hp4 := tileOk_parts ht
  have hb := tileOk_branch ht
  cases hp : t.isPartial
  · have hf : (fun q k => if covers t q k = true then 1 else 0) =
        (fun q k => if inRect t q k = true then 1 else 0) := by
      funext q k
      rw [covers_of_full hp]
    rw [hf, gridSum_inRect spec.numQ spec.numK t hp4.2.2.1 hp4.2.2.2.1]
    unfold tileSize
    rw [hp]
    rfl
  · have hf : (fun q k => if covers t q k = true then 1 else 0) =
        (fun q k => if memCell q k t.residual = true then 1 else 0) := by
      funext q k
      rw [covers_of_partial hp]
    rw [if_pos hp] at hb
    rw [hf, gridSum_memCell spec t spec.numQ spec.numK hp4.2.2.1 hp4.2.2.2.1 0 t.residual hb]
    unfold tileSize
    rw [hp]
    rfl

theorem gridSum_coverCount (spec : DynMaskSpec) :
    ∀ (ts : List MaskTile), allTilesOk spec ts = true →
      gridSum spec.numQ spec.numK (fun q k => coverCount ts q k) = totalSize ts := by
  intro ts
  induction ts with
  | nil =>
    intro _
    exact gridSum_zero spec.numQ spec.numK
  | cons t us ih =>
    intro hok
    simp only [allTilesOk, Bool.and_eq_true] at hok
    have hf : (fun q k => coverCount (t :: us) q k) =
        (fun q k => (if covers t q k = true then 1 else 0) + coverCount us q k) := rfl
    rw [hf, gridSum_add, gridSum_covers spec t hok.1, ih hok.2]
    rfl

/-! ## Complete Executable Verifier -/

def checkDynMeta (spec : DynMaskSpec) (tiles : List MaskTile) (expectedCost : Nat) : Bool :=
  decide (1 ≤ spec.numQ) && decide (1 ≤ spec.numK) &&
  (spec.docQ.length == spec.numQ) && (spec.docK.length == spec.numK) &&
  decide (tiles.length ≤ spec.maxTiles) &&
  (tileCost spec tiles == expectedCost) && decide (expectedCost ≤ spec.maxCost)

/-- Complete executable verifier for `DynamicMaskCover` (`dyn_mask_cover`). -/
def checkDynamicMaskCover (spec : DynMaskSpec) (tiles : List MaskTile) (expectedCost : Nat) : Bool :=
  checkDynMeta spec tiles expectedCost && allTilesOk spec tiles && pairwiseDisjoint tiles &&
  (totalSize tiles == activeCount spec)

theorem checkDynamicMaskCover_intro (spec : DynMaskSpec) (tiles : List MaskTile) (expectedCost : Nat)
    (hMeta : checkDynMeta spec tiles expectedCost = true)
    (hTiles : allTilesOk spec tiles = true)
    (hDisj : pairwiseDisjoint tiles = true)
    (hCount : (totalSize tiles == activeCount spec) = true) :
    checkDynamicMaskCover spec tiles expectedCost = true := by
  simp [checkDynamicMaskCover, hMeta, hTiles, hDisj, hCount]

/--
Main soundness theorem for `DynamicMaskCover`:
If `checkDynamicMaskCover spec tiles expectedCost = true`, then
- `tiles.length ≤ spec.maxTiles` and the Lean-derived `tileCost` equals the claimed
  `expectedCost ≤ spec.maxCost` (build, metadata, and partial-predicate overheads included),
- every tile has an allowed shape and lies inside the `numQ × numK` grid,
- zero leakage: every cell covered by any tile satisfies the exact dense `maskPred`,
  and every cell of every `full` tile satisfies `maskPred`,
- exact coverage: for EVERY `(q, k)`, `coverCount tiles q k = 1` iff `maskPred spec q k`,
  and `0` otherwise.
-/
theorem checkDynamicMaskCover_sound (spec : DynMaskSpec) (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec tiles expectedCost = true) :
    tiles.length ≤ spec.maxTiles ∧
    tileCost spec tiles = expectedCost ∧
    expectedCost ≤ spec.maxCost ∧
    (∀ t ∈ tiles, spec.allowedTiles.contains (t.h, t.w) = true ∧
      t.r0 + t.h ≤ spec.numQ ∧ t.c0 + t.w ≤ spec.numK) ∧
    (∀ t ∈ tiles, ∀ q k, covers t q k = true → maskPred spec q k = true) ∧
    (∀ t ∈ tiles, t.isPartial = false → ∀ q k, inRect t q k = true → maskPred spec q k = true) ∧
    (∀ q k, coverCount tiles q k = if maskPred spec q k = true then 1 else 0) := by
  unfold checkDynamicMaskCover checkDynMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hlen⟩, hcost⟩, hcmax⟩, hok⟩, hpd⟩, hsize⟩
  refine ⟨hlen, hcost, hcmax, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hp := tileOk_parts (allTilesOk_mem hok t ht)
    exact ⟨hp.2.2.2.2, hp.2.2.1, hp.2.2.2.1⟩
  · intro t ht q k hc
    exact (covers_sound (allTilesOk_mem hok t ht) hc).2
  · intro t ht hp q k hr
    have hc : covers t q k = true := by
      rw [covers_of_full hp]
      exact hr
    exact (covers_sound (allTilesOk_mem hok t ht) hc).2
  · intro q k
    by_cases hb : q < spec.numQ ∧ k < spec.numK
    · have hle : ∀ q k, q < spec.numQ → k < spec.numK →
          coverCount tiles q k ≤ (if maskPred spec q k = true then 1 else 0) := by
        intro q k _ _
        cases hm : maskPred spec q k
        · rw [coverCount_zero_of_not_mask hok hm]
          simp
        · have h1 := coverCount_le_one spec tiles hok hpd q k
          simp
          exact h1
      have hs : gridSum spec.numQ spec.numK (fun q k => coverCount tiles q k) =
          gridSum spec.numQ spec.numK (fun q k => if maskPred spec q k = true then 1 else 0) := by
        rw [gridSum_coverCount spec tiles hok]
        exact hsize
      exact gridSum_eq_of_le _ _ hle hs q k hb.1 hb.2
    · have hm : maskPred spec q k = false := by
        cases hmm : maskPred spec q k
        · rfl
        · exact absurd (maskPred_bounds hmm) hb
      rw [coverCount_zero_of_not_mask hok hm, hm]
      simp

end RaceToZero.Families.DynamicMaskCover
