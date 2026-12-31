-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.DynamicMaskCover

/-!
# Generic Exact-Rational Dual Certificate Soundness for `DynamicMaskCover`

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`;
standard axioms `{propext, Classical.choice, Quot.sound}` only).

Proves that ANY integer-scaled rational dual cell weighting `(den, weight)` with
`0 < den` satisfying:
1. `weight q k ≤ 0` on every inactive cell (`q < numQ ∧ k < numK ∧ maskPred = false`),
2. for every allowed in-bounds rectangle `R = (r0, c0, h, w)`,
   `rectWeightSum weight r0 c0 h w ≤ den * (h * w + build + meta + partialIfHasInactive R)`,
establishes the universal lower bound
`totalWeight spec weight ≤ den * expectedCost`
(and hence `lb ≤ expectedCost` whenever `den * lb ≤ totalWeight`)
for **every** valid `DynamicMaskCover` solution accepted by `checkDynamicMaskCover`.
-/

namespace RaceToZero.Families.DynamicMaskCoverDual

open RaceToZero.Families.DynamicMaskCover

/-- Finite integer sum over `0 .. n - 1`. -/
def finIntSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finIntSum n f + f n

theorem finIntSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    finIntSum n f = finIntSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finIntSum]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem finIntSum_zero (n : Nat) : finIntSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finIntSum, ih]

theorem finIntSum_add (n : Nat) (f g : Nat → Int) :
    finIntSum n (fun i => f i + g i) = finIntSum n f + finIntSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finIntSum, ih]; omega

theorem finIntSum_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    finIntSum n f ≤ finIntSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [finIntSum]
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

/-- Finite 2D integer sum over `[0, nQ) × [0, nK)`. -/
def gridIntSum (nQ nK : Nat) (f : Nat → Nat → Int) : Int :=
  finIntSum nQ (fun q => finIntSum nK (fun k => f q k))

theorem gridIntSum_zero (nQ nK : Nat) : gridIntSum nQ nK (fun _ _ => 0) = 0 := by
  unfold gridIntSum
  simp only [finIntSum_zero]

theorem gridIntSum_add (nQ nK : Nat) (f g : Nat → Nat → Int) :
    gridIntSum nQ nK (fun q k => f q k + g q k) =
      gridIntSum nQ nK f + gridIntSum nQ nK g := by
  unfold gridIntSum
  simp only [finIntSum_add]

theorem gridIntSum_le {nQ nK : Nat} {f g : Nat → Nat → Int}
    (h : ∀ q k, q < nQ → k < nK → f q k ≤ g q k) :
    gridIntSum nQ nK f ≤ gridIntSum nQ nK g := by
  apply finIntSum_le
  intro q hq
  apply finIntSum_le
  intro k hk
  exact h q k hq hk

/-- Total weight of rectangle `[r0, r0+h) × [c0, c0+w)`. -/
def rectWeightSum (weight : Nat → Nat → Int) (r0 c0 h w : Nat) : Int :=
  finIntSum h (fun dr => finIntSum w (fun dc => weight (r0 + dr) (c0 + dc)))

/-- Rewrite a rectangle sum as a full-grid masked sum (when in bounds). -/
private theorem finIntSum_range_mask (a len n : Nat) (f : Nat → Int) (hb : a + len ≤ n) :
    finIntSum n (fun i => if a ≤ i ∧ i < a + len then f i else 0) =
      finIntSum len (fun d => f (a + d)) := by
  have hsplit : ∀ m, finIntSum m (fun i => if a ≤ i ∧ i < a + len then f i else 0) =
      finIntSum (if m ≤ a then 0 else if m ≤ a + len then m - a else len) (fun d => f (a + d)) := by
    intro m
    induction m with
    | zero =>
      simp only [finIntSum, Nat.zero_le, ↓reduceIte]
    | succ k ih =>
      simp only [finIntSum, ih]
      by_cases c1 : k + 1 ≤ a
      · rw [if_pos (show k ≤ a by omega), if_pos c1, if_neg (show ¬(a ≤ k ∧ k < a + len) by omega)]
        simp [finIntSum]
      · rw [if_neg c1]
        by_cases c2 : k + 1 ≤ a + len
        · rw [if_pos c2, if_pos (show a ≤ k ∧ k < a + len by omega)]
          by_cases c3 : k ≤ a
          · rw [if_pos c3]
            have hka : k = a := by omega
            have h1 : k + 1 - a = 1 := by omega
            rw [h1]
            simp [finIntSum, hka]
          · rw [if_neg c3, if_pos (show k ≤ a + len by omega)]
            have hsub : k + 1 - a = (k - a) + 1 := by omega
            have hadd : a + (k - a) = k := by omega
            rw [hsub]
            simp only [finIntSum, hadd]
        · rw [if_neg c2, if_neg (show ¬(a ≤ k ∧ k < a + len) by omega)]
          by_cases c3 : k ≤ a
          · have hlen0 : len = 0 := by omega
            subst hlen0
            simp [c3, finIntSum]
          · rw [if_neg c3]
            by_cases c4 : k ≤ a + len
            · rw [if_pos c4]
              have hlen : k - a = len := by omega
              rw [hlen]; simp
            · rw [if_neg c4]; simp
  rw [hsplit n]
  by_cases hlen0 : len = 0
  · subst hlen0
    by_cases hle : n ≤ a <;> simp [hle, finIntSum]
  · rw [if_neg (by omega)]
    by_cases heq : n ≤ a + len
    · have hsub : n - a = len := by omega
      rw [if_pos heq, hsub]
    · rw [if_neg heq]

/-- Wait: handle `m = a + len` cleanly via `if_pos`/`if_neg` inside `gridSum_inRect_weight`. -/
theorem gridIntSum_rect_eq (nQ nK : Nat) (weight : Nat → Nat → Int) (t : MaskTile)
    (hb1 : t.r0 + t.h ≤ nQ) (hb2 : t.c0 + t.w ≤ nK) :
    gridIntSum nQ nK (fun q k => if inRect t q k = true then weight q k else 0) =
      rectWeightSum weight t.r0 t.c0 t.h t.w := by
  unfold gridIntSum rectWeightSum
  have hrow : ∀ q, finIntSum nK (fun k => if inRect t q k = true then weight q k else 0) =
      if t.r0 ≤ q ∧ q < t.r0 + t.h then
        finIntSum t.w (fun dc => weight q (t.c0 + dc))
      else 0 := by
    intro q
    by_cases hq : t.r0 ≤ q ∧ q < t.r0 + t.h
    · rw [if_pos hq]
      have hf : finIntSum nK (fun k => if inRect t q k = true then weight q k else 0) =
          finIntSum nK (fun k => if t.c0 ≤ k ∧ k < t.c0 + t.w then weight q k else 0) :=
        finIntSum_congr (fun k _ => by
          by_cases hk : t.c0 ≤ k ∧ k < t.c0 + t.w
          · rw [if_pos ((inRect_iff t q k).mpr ⟨hq, hk⟩), if_pos hk]
          · have hnr : inRect t q k = false := by
              cases h0 : inRect t q k
              · rfl
              · exact absurd ((inRect_iff t q k).mp h0).2 hk
            rw [hnr]; simp [hk])
      rw [hf]
      exact finIntSum_range_mask t.c0 t.w nK (fun k => weight q k) hb2
    · rw [if_neg hq]
      have hf : finIntSum nK (fun k => if inRect t q k = true then weight q k else 0) =
          finIntSum nK (fun _ => 0) :=
        finIntSum_congr (fun k _ => by
          have hnr : inRect t q k = false := by
            cases h0 : inRect t q k
            · rfl
            · exact absurd ((inRect_iff t q k).mp h0).1 hq
          rw [hnr]; simp)
      rw [hf, finIntSum_zero]
  have houter := finIntSum_congr (n := nQ) (fun q _ => hrow q)
  rw [houter]
  exact finIntSum_range_mask t.r0 t.h nQ (fun q => finIntSum t.w (fun dc => weight q (t.c0 + dc))) hb1

/-- Number of tile rectangles containing `(q, k)`. -/
def rectCoverCount : List MaskTile → Nat → Nat → Nat
  | [], _, _ => 0
  | t :: ts, q, k => (if inRect t q k then 1 else 0) + rectCoverCount ts q k

private theorem rectCoverCount_zero_of_disjoint (t : MaskTile) :
    ∀ (us : List MaskTile), disjointWithAll t us = true →
      ∀ q k, inRect t q k = true → rectCoverCount us q k = 0 := by
  intro us
  induction us with
  | nil => intro _ _ _ _; rfl
  | cons u us ih =>
    intro h q k ht
    simp only [disjointWithAll, Bool.and_eq_true] at h
    simp only [rectCoverCount, inRect_disjoint h.1 ht, ih h.2 q k ht]
    simp

theorem rectCoverCount_le_one :
    ∀ (ts : List MaskTile), pairwiseDisjoint ts = true →
      ∀ q k, rectCoverCount ts q k ≤ 1 := by
  intro ts
  induction ts with
  | nil => intro _ _ _; simp [rectCoverCount]
  | cons t us ih =>
    intro hpd q k
    simp only [pairwiseDisjoint, Bool.and_eq_true] at hpd
    simp only [rectCoverCount]
    cases ht : inRect t q k
    · have := ih hpd.2 q k; simp; exact this
    · rw [rectCoverCount_zero_of_disjoint t us hpd.1 q k ht]; simp

theorem coverCount_le_rectCoverCount {spec : DynMaskSpec} :
    ∀ (ts : List MaskTile), allTilesOk spec ts = true →
      ∀ q k, coverCount ts q k ≤ rectCoverCount ts q k := by
  intro ts
  induction ts with
  | nil => intro _ _ _; simp [coverCount, rectCoverCount]
  | cons t us ih =>
    intro hok q k
    simp only [allTilesOk, Bool.and_eq_true] at hok
    simp only [coverCount, rectCoverCount]
    have hrest := ih hok.2 q k
    cases hc : covers t q k
    · simp; split <;> omega
    · have hin := (covers_sound hok.1 hc).1
      simp [hin]; omega

/-- Whether any cell inside rectangle `[r0, r0+h) × [c0, c0+w)` is inactive. -/
def rectHasInactive (spec : DynMaskSpec) (r0 c0 h w : Nat) : Bool :=
  !allRange (fun q => allRange (fun k => maskPred spec q k) c0 w) r0 h

/-- Exact minimum cost of any legal tile occupying rectangle `(r0, c0, h, w)`. -/
def rectCostUpper (spec : DynMaskSpec) (r0 c0 h w : Nat) : Nat :=
  h * w + spec.buildCostPerTile + spec.metaReadCost +
  (if rectHasInactive spec r0 c0 h w then spec.partialPredOverhead else 0)

/-- Exact cost contributed by a single tile `t` to `tileCost spec tiles`. -/
def singleTileCost (spec : DynMaskSpec) (t : MaskTile) : Nat :=
  t.h * t.w + spec.buildCostPerTile + spec.metaReadCost +
  (if t.isPartial then spec.partialPredOverhead else 0)

def sumSingleTileCost (spec : DynMaskSpec) : List MaskTile → Nat
  | [] => 0
  | t :: ts => singleTileCost spec t + sumSingleTileCost spec ts

theorem sumSingleTileCost_eq_tileCost (spec : DynMaskSpec) (ts : List MaskTile) :
    sumSingleTileCost spec ts = tileCost spec ts := by
  unfold tileCost
  induction ts with
  | nil => simp [sumSingleTileCost, sumArea, countPartial]
  | cons t us ih =>
    simp only [sumSingleTileCost, singleTileCost, sumArea, countPartial, List.length_cons, ih]
    cases t.isPartial <;> simp [Nat.mul_succ, Nat.mul_add, Nat.add_mul] <;> omega

theorem rectCostUpper_le_singleTileCost (spec : DynMaskSpec) (t : MaskTile)
    (ht : tileOk spec t = true) :
    rectCostUpper spec t.r0 t.c0 t.h t.w ≤ singleTileCost spec t := by
  unfold rectCostUpper singleTileCost
  cases hp : t.isPartial
  · have hb := tileOk_branch ht
    rw [if_neg (by simp [hp])] at hb
    simp only [Bool.and_eq_true] at hb
    have hin : rectHasInactive spec t.r0 t.c0 t.h t.w = false := by
      unfold rectHasInactive fullTileOk at *
      rw [hb.2]; rfl
    simp [hin, hp]
  · simp [hp]
    split <;> omega

/-- Sum of `rectWeightSum` over a list of tiles. -/
def sumTileWeights (weight : Nat → Nat → Int) : List MaskTile → Int
  | [] => 0
  | t :: ts => rectWeightSum weight t.r0 t.c0 t.h t.w + sumTileWeights weight ts

theorem gridIntSum_weighted_rectCover (nQ nK : Nat) (weight : Nat → Nat → Int) :
    ∀ (ts : List MaskTile),
      (∀ t ∈ ts, t.r0 + t.h ≤ nQ ∧ t.c0 + t.w ≤ nK) →
      gridIntSum nQ nK (fun q k => weight q k * Int.ofNat (rectCoverCount ts q k)) =
        sumTileWeights weight ts := by
  intro ts
  induction ts with
  | nil =>
    intro _
    simp only [rectCoverCount, sumTileWeights]
    have hz : (fun q k => weight q k * Int.ofNat 0) = (fun _ _ => (0 : Int)) := by
      funext q k; simp
    rw [hz]
    exact gridIntSum_zero nQ nK
  | cons t us ih =>
    intro hb
    have hbt := hb t (List.mem_cons_self t us)
    have hbu := ih (fun u hu => hb u (List.mem_cons_of_mem t hu))
    have hf : (fun q k => weight q k * Int.ofNat (rectCoverCount (t :: us) q k)) =
        (fun q k => (if inRect t q k = true then weight q k else 0) +
          weight q k * Int.ofNat (rectCoverCount us q k)) := by
      funext q k
      simp only [rectCoverCount]
      cases inRect t q k <;> simp [Int.mul_add]
    rw [hf, gridIntSum_add, gridIntSum_rect_eq nQ nK weight t hbt.1 hbt.2, hbu]
    rfl

/-- **Generic Exact-Rational Dual Certificate Soundness Theorem for `DynamicMaskCover`**.
    Given any positive denominator `den` and integer-scaled cell weights `weight`
    that are `≤ 0` on every inactive cell and satisfy the dual rectangle inequality
    on every allowed in-bounds rectangle `(r0, c0, h, w)`, EVERY valid cover accepted
    by `checkDynamicMaskCover spec tiles expectedCost = true` obeys:
    `totalWeight ≤ Int.ofNat (den * expectedCost)`. -/
theorem checkDynMaskDualCert_sound
    (spec : DynMaskSpec)
    (den : Nat)
    (weight : Nat → Nat → Int)
    (hInactive : ∀ q k, q < spec.numQ → k < spec.numK →
      maskPred spec q k = false → weight q k ≤ 0)
    (hRect : ∀ r0 c0 h w,
      spec.allowedTiles.contains (h, w) = true →
      r0 + h ≤ spec.numQ → c0 + w ≤ spec.numK →
      rectWeightSum weight r0 c0 h w ≤ Int.ofNat (den * rectCostUpper spec r0 c0 h w))
    (tiles : List MaskTile)
    (expectedCost : Nat)
    (hacc : checkDynamicMaskCover spec tiles expectedCost = true) :
    gridIntSum spec.numQ spec.numK weight ≤ Int.ofNat (den * expectedCost) := by
  have ⟨_, hcost, _, hbounds, _, _, hcov⟩ := checkDynamicMaskCover_sound spec tiles expectedCost hacc
  have hok_pd := hacc
  unfold checkDynamicMaskCover at hok_pd
  simp only [Bool.and_eq_true] at hok_pd
  have hok : allTilesOk spec tiles = true := hok_pd.1.1.2
  have hpd : pairwiseDisjoint tiles = true := hok_pd.1.2
  -- Step 1: total weight ≤ weighted sum over tile rectangles
  have hstep1 : gridIntSum spec.numQ spec.numK weight ≤
      gridIntSum spec.numQ spec.numK (fun q k => weight q k * Int.ofNat (rectCoverCount tiles q k)) := by
    apply gridIntSum_le
    intro q k hq hk
    have hle1 : rectCoverCount tiles q k ≤ 1 := rectCoverCount_le_one tiles hpd q k
    cases hm : maskPred spec q k
    · have hw := hInactive q k hq hk hm
      have hcases : rectCoverCount tiles q k = 0 ∨ rectCoverCount tiles q k = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0]; simp; exact hw
      · rw [h1]; simp
    · have hc1 : coverCount tiles q k = 1 := by rw [hcov q k, hm]; simp
      have hge1 : 1 ≤ rectCoverCount tiles q k := by
        rw [← hc1]; exact coverCount_le_rectCoverCount tiles hok q k
      have heq1 : rectCoverCount tiles q k = 1 := by omega
      rw [heq1]; simp
  -- Step 2: rewrite weighted cover sum as sum of rectangle weight sums
  have hstep2 := gridIntSum_weighted_rectCover spec.numQ spec.numK weight tiles
    (fun t ht => ⟨(hbounds t ht).2.1, (hbounds t ht).2.2⟩)
  -- Step 3: apply dual inequality to each tile and sum
  have hstep3 : ∀ (ts : List MaskTile),
      allTilesOk spec ts = true →
      sumTileWeights weight ts ≤ Int.ofNat (den * sumSingleTileCost spec ts) := by
    intro ts
    induction ts with
    | nil => intro _; simp [sumTileWeights, sumSingleTileCost]
    | cons t us ih =>
      intro hok'
      simp only [allTilesOk, Bool.and_eq_true] at hok'
      have hp := tileOk_parts hok'.1
      have h1 := hRect t.r0 t.c0 t.h t.w hp.2.2.2.2 hp.2.2.1 hp.2.2.2.1
      have h2 := rectCostUpper_le_singleTileCost spec t hok'.1
      have h3 := ih hok'.2
      have hmul : den * rectCostUpper spec t.r0 t.c0 t.h t.w ≤ den * singleTileCost spec t :=
        Nat.mul_le_mul_left den h2
      simp only [sumTileWeights, sumSingleTileCost, Nat.mul_add, Int.ofNat_add]
      exact Int.add_le_add (Int.le_trans h1 (Int.ofNat_le.mpr hmul)) h3
  have htot := hstep3 tiles hok
  rw [sumSingleTileCost_eq_tileCost, hcost] at htot
  rw [hstep2] at hstep1
  exact Int.le_trans hstep1 htot

end RaceToZero.Families.DynamicMaskCoverDual
