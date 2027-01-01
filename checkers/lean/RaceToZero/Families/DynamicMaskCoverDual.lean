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

/-! ## Fast Kernel-Friendly Executable Dual Certificate Checker -/

/-- Lookup cell weight `(q, k)` from a dense `List (List Int)` grid (default 0). -/
def gridWeight (wGrid : List (List Int)) (q k : Nat) : Int :=
  (wGrid.getD q []).getD k 0

/-- Magnitude of negative part of an `Int` (`0` for non-negative integers). -/
def intNegMag : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

/-- Shift an `Int` by `+shift` into `Nat` (exact whenever `intNegMag x ≤ shift`). -/
def shiftVal (shift : Nat) : Int → Nat
  | Int.ofNat n => shift + n
  | Int.negSucc n => shift - (n + 1)

def rowMaxNeg : List Int → Nat
  | [] => 0
  | x :: xs => Nat.max (intNegMag x) (rowMaxNeg xs)

def gridMaxNeg : List (List Int) → Nat
  | [] => 0
  | r :: rs => Nat.max (rowMaxNeg r) (gridMaxNeg rs)

/-- Build row `q` of the `0/1` inactive-cell indicator grid (`0` if active, `1` if inactive). -/
def buildMaskRow (spec : DynMaskSpec) (q : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 => (if maskPred spec q k then 0 else 1) :: buildMaskRow spec q (k + 1) n

/-- Build the `numQ × numK` inactive-cell indicator grid. -/
def buildInactGrid (spec : DynMaskSpec) : Nat → Nat → List (List Nat)
  | _, 0 => []
  | q, n + 1 => buildMaskRow spec q 0 spec.numK :: buildInactGrid spec (q + 1) n

/-- Check row dimensions match and every inactive cell (`m ≠ 0`) has weight `≤ 0`. -/
def checkInactiveRow : List Int → List Nat → Bool
  | [], [] => true
  | w :: ws, m :: ms => (m == 0 || decide (w ≤ 0)) && checkInactiveRow ws ms
  | _, _ => false

/-- Check grid dimensions match and every inactive cell has weight `≤ 0`. -/
def checkInactiveGrid : List (List Int) → List (List Nat) → Bool
  | [], [] => true
  | wr :: wrs, mr :: mrs => checkInactiveRow wr mr && checkInactiveGrid wrs mrs
  | _, _ => false

/-- 1D prefix sums of a `List Nat` (length `xs.length + 1`, starting with `0`). -/
def prefixSum1DLoop (acc : Nat) : List Nat → List Nat
  | [] => [acc]
  | x :: xs => acc :: prefixSum1DLoop (acc + x) xs

def prefixSum1D (xs : List Nat) : List Nat :=
  prefixSum1DLoop 0 xs

def addRow : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: addRow xs ys
  | _, _ => []

/-- 2D prefix sums of a `List (List Nat)` (size `(numQ + 1) × (numK + 1)`). -/
def prefixSum2DLoop (accRow : List Nat) : List (List Nat) → List (List Nat)
  | [] => [accRow]
  | r :: rs =>
    let nextRow := addRow accRow (prefixSum1D r)
    accRow :: prefixSum2DLoop nextRow rs

def prefixSum2D (nK : Nat) (grid : List (List Nat)) : List (List Nat) :=
  prefixSum2DLoop (List.replicate (nK + 1) 0) grid

/-- Expand sorted sparse `(col, val)` entries into a dense row of length `n` (default 0). -/
def mkSparseRow : Nat → Nat → List (Nat × Int) → List Int
  | _, 0, _ => []
  | k, n + 1, (c, v) :: rest =>
    match Nat.beq k c with
    | true => v :: mkSparseRow (k + 1) n rest
    | false => 0 :: mkSparseRow (k + 1) n ((c, v) :: rest)
  | k, n + 1, [] => 0 :: mkSparseRow (k + 1) n []

/-- Expand row-grouped sparse `(row, [(col, val), ...])` entries into an `m × nK` grid. -/
def mkSparseGrid (nK : Nat) : Nat → Nat → List (Nat × List (Nat × Int)) → List (List Int)
  | _, 0, _ => []
  | q, m + 1, (r, cols) :: rest =>
    match Nat.beq q r with
    | true => mkSparseRow 0 nK cols :: mkSparseGrid nK (q + 1) m rest
    | false => List.replicate nK 0 :: mkSparseGrid nK (q + 1) m ((r, cols) :: rest)
  | q, m + 1, [] => List.replicate nK 0 :: mkSparseGrid nK (q + 1) m []

/-- Elementwise difference `b - a` of two prefix-sum rows (exact since `a ≤ b`). -/
def subRow : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (b - a) :: subRow as bs
  | _, _ => []

/-- Sequentially check all column placements `c0` in a fixed row-difference pair `(d, qd)`.
    Short-circuits on `dr ≤ dl + fullRhs` so `qd` is never forced on non-tight rectangles. -/
def checkRectsInRow (fullRhs partRhs : Nat) :
    List Nat → List Nat → List Nat → List Nat → Bool
  | dl :: dls, dr :: drs, ql :: qls, qr :: qrs =>
    match Nat.ble dr (dl + fullRhs) with
    | true => checkRectsInRow fullRhs partRhs dls drs qls qrs
    | false =>
      match Nat.beq ql qr with
      | true => false
      | false =>
        match Nat.ble dr (dl + partRhs) with
        | true => checkRectsInRow fullRhs partRhs dls drs qls qrs
        | false => false
  | _, _, _, _ => true

/-- Sequentially check all row placements `r0` for tile shape `(h, w)`. -/
def checkRectsForShape (w fullRhs partRhs : Nat) :
    List (List Nat) → List (List Nat) → List (List Nat) → List (List Nat) → Bool
  | pt :: pts, pb :: pbs, qt :: qts, qb :: qbs =>
    let d := subRow pt pb
    let qd := subRow qt qb
    match checkRectsInRow fullRhs partRhs d (d.drop w) qd (qd.drop w) with
    | true => checkRectsForShape w fullRhs partRhs pts pbs qts qbs
    | false => false
  | _, _, _, _ => true

/-- Fast kernel-friendly executable checker for an exact-rational `DynamicMaskCover` dual
    certificate `(den, wGrid, lb)`. Uses non-negative shifted `Nat` 2D prefix sums and
    sequential O(1)-per-rectangle list zippers (zero random indexing in the rectangle loop). -/
def checkDynMaskDualCert (spec : DynMaskSpec) (den : Nat) (wGrid : List (List Int)) (lb : Nat) : Bool :=
  if decide (0 < den) then
    let inactGrid := buildInactGrid spec 0 spec.numQ
    if checkInactiveGrid wGrid inactGrid then
      let shift := gridMaxNeg wGrid
      let sGrid := wGrid.map (fun row => row.map (shiftVal shift))
      let pTab := prefixSum2D spec.numK sGrid
      let qTab := prefixSum2D spec.numK inactGrid
      let totShifted := (pTab.getD spec.numQ []).getD spec.numK 0
      let lbTarget := den * lb + shift * (spec.numQ * spec.numK)
      if Nat.ble lbTarget totShifted then
        let baseOverhead := spec.buildCostPerTile + spec.metaReadCost
        let partAdd := den * spec.partialPredOverhead
        spec.allowedTiles.all (fun p =>
          let h := p.1
          let w := p.2
          let area := h * w
          let fullRhs := den * (area + baseOverhead) + shift * area
          let partRhs := fullRhs + partAdd
          checkRectsForShape w fullRhs partRhs pTab (pTab.drop h) qTab (qTab.drop h))
      else false
    else false
  else false

/-! ## Soundness Proof of `checkDynMaskDualCert` -/

private def finNatSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finNatSum n f + f n

private def gridNatSum (nQ nK : Nat) (f : Nat → Nat → Nat) : Nat :=
  finNatSum nQ (fun q => finNatSum nK (fun k => f q k))

private def rectNatSum (f : Nat → Nat → Nat) (r0 c0 h w : Nat) : Nat :=
  finNatSum h (fun dr => finNatSum w (fun dc => f (r0 + dr) (c0 + dc)))

private theorem finNatSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    finNatSum n f = finNatSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finNatSum]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem finNatSum_succ_front (n : Nat) (f : Nat → Nat) :
    finNatSum (n + 1) f = f 0 + finNatSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finNatSum]
  | succ m ih =>
    change finNatSum (m + 1) f + f (m + 1) = f 0 + (finNatSum m (fun i => f (i + 1)) + f (m + 1))
    rw [ih]
    omega

private theorem finNatSum_split (a b : Nat) (f : Nat → Nat) :
    finNatSum (a + b) f = finNatSum a f + finNatSum b (fun d => f (a + d)) := by
  induction b with
  | zero => simp [finNatSum]
  | succ m ih =>
    have heq : a + (m + 1) = (a + m) + 1 := by omega
    rw [heq]
    simp only [finNatSum, ih]
    omega

private theorem finNatSum_add (n : Nat) (f g : Nat → Nat) :
    finNatSum n (fun i => f i + g i) = finNatSum n f + finNatSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finNatSum, ih]; omega

private theorem finNatSum_const (n c : Nat) :
    finNatSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ m ih => simp only [finNatSum, ih, Nat.succ_mul]

private theorem finNatSum_eq_zero_iff (n : Nat) (f : Nat → Nat) :
    finNatSum n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => simp [finNatSum]
  | succ m ih =>
    simp only [finNatSum]
    constructor
    · intro h i hi
      have h1 : finNatSum m f = 0 := by omega
      have h2 : f m = 0 := by omega
      by_cases him : i = m
      · subst him; exact h2
      · exact ih.mp h1 i (by omega)
    · intro h
      have h1 : finNatSum m f = 0 := ih.mpr (fun i hi => h i (by omega))
      have h2 : f m = 0 := h m (by omega)
      omega

private theorem ofNat_finNatSum (n : Nat) (f : Nat → Nat) :
    Int.ofNat (finNatSum n f) = finIntSum n (fun i => Int.ofNat (f i)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finNatSum, finIntSum, ← ih]
    rfl

private theorem rectNatSum_eq_prefix (f : Nat → Nat → Nat) (r0 c0 h w : Nat) :
    gridNatSum (r0 + h) (c0 + w) f + gridNatSum r0 c0 f =
      gridNatSum (r0 + h) c0 f + gridNatSum r0 (c0 + w) f + rectNatSum f r0 c0 h w := by
  unfold gridNatSum rectNatSum
  have h1 : finNatSum (r0 + h) (fun q => finNatSum (c0 + w) (fun k => f q k)) =
      finNatSum r0 (fun q => finNatSum (c0 + w) (fun k => f q k)) +
      finNatSum h (fun dr => finNatSum (c0 + w) (fun k => f (r0 + dr) k)) :=
    finNatSum_split r0 h (fun q => finNatSum (c0 + w) (fun k => f q k))
  have h2 : finNatSum (r0 + h) (fun q => finNatSum c0 (fun k => f q k)) =
      finNatSum r0 (fun q => finNatSum c0 (fun k => f q k)) +
      finNatSum h (fun dr => finNatSum c0 (fun k => f (r0 + dr) k)) :=
    finNatSum_split r0 h (fun q => finNatSum c0 (fun k => f q k))
  have h3 : finNatSum h (fun dr => finNatSum (c0 + w) (fun k => f (r0 + dr) k)) =
      finNatSum h (fun dr => finNatSum c0 (fun k => f (r0 + dr) k)) +
      finNatSum h (fun dr => finNatSum w (fun dc => f (r0 + dr) (c0 + dc))) := by
    rw [← finNatSum_add]
    exact finNatSum_congr (fun dr _ => finNatSum_split c0 w (fun k => f (r0 + dr) k))
  rw [h1, h2, h3]
  omega

private theorem ofNat_shiftVal {shift : Nat} {x : Int} (h : intNegMag x ≤ shift) :
    Int.ofNat (shiftVal shift x) = x + Int.ofNat shift := by
  cases x with
  | ofNat n =>
    simp only [shiftVal]
    change Int.ofNat (shift + n) = Int.ofNat (n + shift)
    rw [Nat.add_comm]
  | negSucc n =>
    simp only [intNegMag] at h
    simp only [shiftVal]
    have hns : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hns]
    simp only [Int.ofNat_eq_coe]
    omega

private theorem intNegMag_getD_le_rowMaxNeg :
    ∀ (r : List Int) (k : Nat), intNegMag (r.getD k 0) ≤ rowMaxNeg r
  | [], _ => by simp [List.getD, intNegMag, rowMaxNeg]
  | x :: xs, 0 => by
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, rowMaxNeg]
    exact Nat.le_max_left _ _
  | x :: xs, k + 1 => by
    simp only [List.getD, List.getElem?_cons_succ, rowMaxNeg]
    exact Nat.le_trans (intNegMag_getD_le_rowMaxNeg xs k) (Nat.le_max_right _ _)

private theorem intNegMag_getD_le_gridMaxNeg :
    ∀ (g : List (List Int)) (q k : Nat), intNegMag ((g.getD q []).getD k 0) ≤ gridMaxNeg g
  | [], _, _ => by simp [List.getD, intNegMag, gridMaxNeg]
  | r :: rs, 0, k => by
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, gridMaxNeg]
    exact Nat.le_trans (intNegMag_getD_le_rowMaxNeg r k) (Nat.le_max_left _ _)
  | r :: rs, q + 1, k => by
    simp only [List.getD, List.getElem?_cons_succ, gridMaxNeg]
    exact Nat.le_trans (intNegMag_getD_le_gridMaxNeg rs q k) (Nat.le_max_right _ _)

private theorem getD_map {α β : Type} (f : α → β) (d1 : α) (d2 : β) (l : List α) (i : Nat)
    (hi : i < l.length) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
      exact ih j (by simp at hi; omega)

private theorem getD_drop {α : Type} (d : α) :
    ∀ (n : Nat) (l : List α) (i : Nat), (l.drop n).getD i d = l.getD (n + i) d
  | 0, l, i => by simp
  | n + 1, [], i => by simp [List.getD]
  | n + 1, _ :: xs, i => by
    simp only [List.drop_succ_cons, getD_drop d n xs i]
    have h : n + 1 + i = (n + i) + 1 := by omega
    rw [h]
    simp [List.getD]

private theorem getD_replicate_zero :
    ∀ (n k : Nat), (List.replicate n 0).getD k 0 = 0
  | 0, _ => by simp [List.getD]
  | _ + 1, 0 => by simp [List.replicate, List.getD]
  | n + 1, k + 1 => by
    simp only [List.replicate, List.getD, List.getElem?_cons_succ]
    exact getD_replicate_zero n k

private theorem buildMaskRow_length (spec : DynMaskSpec) (q : Nat) :
    ∀ (k0 n : Nat), (buildMaskRow spec q k0 n).length = n
  | _, 0 => rfl
  | k0, n + 1 => by simp [buildMaskRow, buildMaskRow_length spec q (k0 + 1) n]

private theorem buildMaskRow_getD (spec : DynMaskSpec) (q : Nat) :
    ∀ (k0 n j : Nat), j < n →
      (buildMaskRow spec q k0 n).getD j 0 = if maskPred spec q (k0 + j) then 0 else 1
  | _, 0, _, hj => by omega
  | k0, _ + 1, 0, _ => by simp [buildMaskRow, List.getD]
  | k0, n + 1, j + 1, hj => by
    simp only [buildMaskRow, List.getD, List.getElem?_cons_succ]
    have ih := buildMaskRow_getD spec q (k0 + 1) n j (by omega)
    have hadd : k0 + 1 + j = k0 + (j + 1) := by omega
    rw [hadd] at ih
    exact ih

private theorem buildInactGrid_length (spec : DynMaskSpec) :
    ∀ (q0 m : Nat), (buildInactGrid spec q0 m).length = m
  | _, 0 => rfl
  | q0, m + 1 => by simp [buildInactGrid, buildInactGrid_length spec (q0 + 1) m]

private theorem buildInactGrid_row_length (spec : DynMaskSpec) :
    ∀ (q0 m : Nat), ∀ r ∈ buildInactGrid spec q0 m, r.length = spec.numK
  | _, 0, _, hr => by cases hr
  | q0, m + 1, r, hr => by
    simp only [buildInactGrid, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact buildMaskRow_length spec q0 0 spec.numK
    · exact buildInactGrid_row_length spec (q0 + 1) m r hr'

private theorem buildInactGrid_getD (spec : DynMaskSpec) :
    ∀ (q0 m i : Nat), i < m →
      (buildInactGrid spec q0 m).getD i [] = buildMaskRow spec (q0 + i) 0 spec.numK
  | _, 0, _, hi => by omega
  | q0, _ + 1, 0, _ => by simp [buildInactGrid, List.getD]
  | q0, m + 1, i + 1, hi => by
    simp only [buildInactGrid, List.getD, List.getElem?_cons_succ]
    have ih := buildInactGrid_getD spec (q0 + 1) m i (by omega)
    have hadd : q0 + 1 + i = q0 + (i + 1) := by omega
    rw [hadd] at ih
    exact ih

private theorem checkInactiveRow_spec :
    ∀ (ws : List Int) (ms : List Nat), checkInactiveRow ws ms = true →
      ws.length = ms.length ∧ ∀ k, k < ms.length → ms.getD k 0 ≠ 0 → ws.getD k 0 ≤ 0
  | [], [], _ => ⟨rfl, fun _ hk => by simp at hk⟩
  | _ :: _, [], h => by simp [checkInactiveRow] at h
  | [], _ :: _, h => by simp [checkInactiveRow] at h
  | w :: ws, m :: ms, h => by
    simp only [checkInactiveRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have ⟨hlen, hrest⟩ := checkInactiveRow_spec ws ms h.2
    refine ⟨by simp [hlen], ?_⟩
    intro k hk hm
    cases k with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hm ⊢
      rcases h.1 with hm0 | hw
      · exact absurd hm0 hm
      · exact hw
    | succ j =>
      simp only [List.getD, List.getElem?_cons_succ] at hm ⊢
      exact hrest j (by simp at hk; omega) hm

private theorem checkInactiveGrid_spec :
    ∀ (wGrid : List (List Int)) (mGrid : List (List Nat)), checkInactiveGrid wGrid mGrid = true →
      wGrid.length = mGrid.length ∧
      (∀ q, q < mGrid.length → (wGrid.getD q []).length = (mGrid.getD q []).length) ∧
      (∀ q k, q < mGrid.length → k < (mGrid.getD q []).length →
        (mGrid.getD q []).getD k 0 ≠ 0 → (wGrid.getD q []).getD k 0 ≤ 0)
  | [], [], _ => ⟨rfl, fun _ hq => by simp at hq, fun _ _ hq => by simp at hq⟩
  | _ :: _, [], h => by simp [checkInactiveGrid] at h
  | [], _ :: _, h => by simp [checkInactiveGrid] at h
  | wr :: wrs, mr :: mrs, h => by
    simp only [checkInactiveGrid, Bool.and_eq_true] at h
    have ⟨hrlen, hrle⟩ := checkInactiveRow_spec wr mr h.1
    have ⟨hglen, hgrlen, hgle⟩ := checkInactiveGrid_spec wrs mrs h.2
    refine ⟨by simp [hglen], ?_, ?_⟩
    · intro q hq
      cases q with
      | zero => simpa [List.getD] using hrlen
      | succ j =>
        simp only [List.getD, List.getElem?_cons_succ]
        exact hgrlen j (by simp at hq; omega)
    · intro q k hq hk hm
      cases q with
      | zero =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hk hm ⊢
        exact hrle k hk hm
      | succ j =>
        simp only [List.getD, List.getElem?_cons_succ] at hk hm ⊢
        exact hgle j k (by simp at hq; omega) hk hm

private theorem prefixSum1DLoop_length (acc : Nat) :
    ∀ (xs : List Nat), (prefixSum1DLoop acc xs).length = xs.length + 1
  | [] => rfl
  | x :: xs => by simp [prefixSum1DLoop, prefixSum1DLoop_length (acc + x) xs]

private theorem getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

private theorem getD_cons_succ {α : Type} (x : α) (xs : List α) (k : Nat) (d : α) :
    (x :: xs).getD (k + 1) d = xs.getD k d := rfl

private theorem prefixSum1DLoop_getD :
    ∀ (xs : List Nat) (acc k : Nat), k ≤ xs.length →
      (prefixSum1DLoop acc xs).getD k 0 = acc + finNatSum k (fun j => xs.getD j 0)
  | [], acc, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [prefixSum1DLoop, getD_cons_zero, finNatSum]
  | x :: xs, acc, 0, _ => by
    simp [prefixSum1DLoop, getD_cons_zero, finNatSum]
  | x :: xs, acc, k + 1, hk => by
    simp only [prefixSum1DLoop, getD_cons_succ]
    have ih := prefixSum1DLoop_getD xs (acc + x) k (by simp at hk; omega)
    rw [ih, finNatSum_succ_front]
    simp only [getD_cons_zero, getD_cons_succ]
    omega

private theorem addRow_length :
    ∀ (a b : List Nat), a.length = b.length → (addRow a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons] at h
    simp [addRow, addRow_length xs ys (by omega)]

private theorem addRow_getD :
    ∀ (a b : List Nat) (k : Nat), a.length = b.length → k < a.length →
      (addRow a b).getD k 0 = a.getD k 0 + b.getD k 0
  | [], [], _, _, hk => by simp at hk
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _ => by simp [addRow, List.getD]
  | _ :: xs, _ :: ys, k + 1, h, hk => by
    simp only [List.length_cons] at h hk
    simp only [addRow, List.getD, List.getElem?_cons_succ]
    exact addRow_getD xs ys k (by omega) (by omega)

private theorem prefixSum2DLoop_length (accRow : List Nat) :
    ∀ (rows : List (List Nat)), (prefixSum2DLoop accRow rows).length = rows.length + 1
  | [] => rfl
  | r :: rs => by simp [prefixSum2DLoop, prefixSum2DLoop_length _ rs]

private theorem prefixSum2DLoop_row_length (nK : Nat) :
    ∀ (rows : List (List Nat)) (accRow : List Nat),
      accRow.length = nK + 1 →
      (∀ r ∈ rows, r.length = nK) →
      ∀ p ∈ prefixSum2DLoop accRow rows, p.length = nK + 1
  | [], accRow, hacc, _, p, hp => by
    simp only [prefixSum2DLoop, List.mem_singleton] at hp
    subst hp; exact hacc
  | r :: rs, accRow, hacc, hrows, p, hp => by
    simp only [prefixSum2DLoop, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hacc
    · have hr : r.length = nK := hrows r (List.mem_cons_self r rs)
      have h1d : (prefixSum1D r).length = nK + 1 := by
        unfold prefixSum1D; rw [prefixSum1DLoop_length, hr]
      have hnext : (addRow accRow (prefixSum1D r)).length = nK + 1 := by
        rw [addRow_length accRow (prefixSum1D r) (by omega), hacc]
      exact prefixSum2DLoop_row_length nK rs _ hnext
        (fun u hu => hrows u (List.mem_cons_of_mem r hu)) p hp'

private theorem prefixSum2DLoop_getD (nK : Nat) :
    ∀ (rows : List (List Nat)) (accRow : List Nat) (q k : Nat),
      accRow.length = nK + 1 →
      (∀ r ∈ rows, r.length = nK) →
      q ≤ rows.length → k ≤ nK →
      ((prefixSum2DLoop accRow rows).getD q []).getD k 0 =
        accRow.getD k 0 + gridNatSum q k (fun i j => (rows.getD i []).getD j 0)
  | [], accRow, q, k, _, _, hq, _ => by
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0
    simp [prefixSum2DLoop, List.getD, gridNatSum, finNatSum]
  | r :: rs, accRow, 0, k, _, _, _, _ => by
    simp [prefixSum2DLoop, List.getD, gridNatSum, finNatSum]
  | r :: rs, accRow, q + 1, k, hacc, hrows, hq, hk => by
    simp only [prefixSum2DLoop, getD_cons_succ]
    have hr : r.length = nK := hrows r (List.mem_cons_self r rs)
    have h1d : (prefixSum1D r).length = nK + 1 := by
      unfold prefixSum1D; rw [prefixSum1DLoop_length, hr]
    have hnext : (addRow accRow (prefixSum1D r)).length = nK + 1 := by
      rw [addRow_length accRow (prefixSum1D r) (by omega), hacc]
    have ih := prefixSum2DLoop_getD nK rs (addRow accRow (prefixSum1D r)) q k hnext
      (fun u hu => hrows u (List.mem_cons_of_mem r hu)) (by simp at hq; omega) hk
    rw [ih, addRow_getD accRow (prefixSum1D r) k (by omega) (by omega)]
    have hp1 := prefixSum1DLoop_getD r 0 k (by omega)
    unfold prefixSum1D
    rw [hp1]
    unfold gridNatSum
    rw [finNatSum_succ_front]
    simp only [getD_cons_zero, getD_cons_succ]
    omega

private theorem prefixSum2D_getD (nK : Nat) (rows : List (List Nat))
    (hrows : ∀ r ∈ rows, r.length = nK) (q k : Nat) (hq : q ≤ rows.length) (hk : k ≤ nK) :
    ((prefixSum2D nK rows).getD q []).getD k 0 =
      gridNatSum q k (fun i j => (rows.getD i []).getD j 0) := by
  unfold prefixSum2D
  rw [prefixSum2DLoop_getD nK rows (List.replicate (nK + 1) 0) q k
      (List.length_replicate _ _) hrows hq hk, getD_replicate_zero]
  omega

private theorem getD_mem_length {α : Type} (l : List (List α)) (i n : Nat)
    (hi : i < l.length) (hall : ∀ r ∈ l, r.length = n) :
    (l.getD i []).length = n := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact hall x (List.mem_cons_self x xs)
    | succ j =>
      simp only [List.getD, List.getElem?_cons_succ]
      exact ih j (by simp at hi; omega) (fun r hr => hall r (List.mem_cons_of_mem x hr))

private theorem subRow_length :
    ∀ (a b : List Nat), a.length = b.length → (subRow a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons] at h
    simp [subRow, subRow_length xs ys (by omega)]

private theorem subRow_getD :
    ∀ (a b : List Nat) (k : Nat), a.length = b.length → k < a.length →
      (subRow a b).getD k 0 = b.getD k 0 - a.getD k 0
  | [], [], _, _, hk => by simp at hk
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _ => by simp [subRow, List.getD]
  | _ :: xs, _ :: ys, k + 1, h, hk => by
    simp only [List.length_cons] at h hk
    simp only [subRow, List.getD, List.getElem?_cons_succ]
    exact subRow_getD xs ys k (by omega) (by omega)

private theorem gridNatSum_mono_q (f : Nat → Nat → Nat) (r0 h k : Nat) :
    gridNatSum r0 k f ≤ gridNatSum (r0 + h) k f := by
  unfold gridNatSum
  rw [finNatSum_split]
  omega

private theorem checkRectsInRow_spec (fullRhs partRhs : Nat) (hfp : fullRhs ≤ partRhs) :
    ∀ (l1 l2 m1 m2 : List Nat),
      checkRectsInRow fullRhs partRhs l1 l2 m1 m2 = true →
      ∀ c, c < l1.length → c < l2.length → c < m1.length → c < m2.length →
        l2.getD c 0 ≤
          l1.getD c 0 + (if m1.getD c 0 == m2.getD c 0 then fullRhs else partRhs)
  | [], _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _, _, _, _, h3, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h4 => by simp at h4
  | dl :: dls, dr :: drs, ql :: qls, qr :: qrs, h, c, h1, h2, h3, h4 => by
    unfold checkRectsInRow at h
    cases hb1 : Nat.ble dr (dl + fullRhs)
    · rw [hb1] at h
      cases hq : Nat.beq ql qr
      · rw [hq] at h
        cases hb2 : Nat.ble dr (dl + partRhs)
        · rw [hb2] at h; contradiction
        · rw [hb2] at h
          cases c with
          | zero =>
            simp only [getD_cons_zero]
            have hneq : (ql == qr) = false := by
              apply beq_false_of_ne
              intro heq
              subst heq
              simp [Nat.beq_refl] at hq
            simp only [hneq, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_of_ble_eq_true hb2
          | succ c' =>
            simp only [getD_cons_succ]
            simp only [List.length_cons] at h1 h2 h3 h4
            exact checkRectsInRow_spec fullRhs partRhs hfp dls drs qls qrs h c'
              (by omega) (by omega) (by omega) (by omega)
      · rw [hq] at h; contradiction
    · rw [hb1] at h
      cases c with
      | zero =>
        simp only [getD_cons_zero]
        have hle : dr ≤ dl + fullRhs := Nat.le_of_ble_eq_true hb1
        split <;> omega
      | succ c' =>
        simp only [getD_cons_succ]
        simp only [List.length_cons] at h1 h2 h3 h4
        exact checkRectsInRow_spec fullRhs partRhs hfp dls drs qls qrs h c'
          (by omega) (by omega) (by omega) (by omega)

private theorem checkRectsForShape_spec (w fullRhs partRhs : Nat) :
    ∀ (p1 p2 q1 q2 : List (List Nat)),
      checkRectsForShape w fullRhs partRhs p1 p2 q1 q2 = true →
      ∀ r, r < p1.length → r < p2.length → r < q1.length → r < q2.length →
        checkRectsInRow fullRhs partRhs
          (subRow (p1.getD r []) (p2.getD r []))
          ((subRow (p1.getD r []) (p2.getD r [])).drop w)
          (subRow (q1.getD r []) (q2.getD r []))
          ((subRow (q1.getD r []) (q2.getD r [])).drop w) = true
  | [], _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _, _, _, _, h3, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h4 => by simp at h4
  | a1 :: t1, a2 :: t2, b1 :: u1, b2 :: u2, h, r, h1, h2, h3, h4 => by
    unfold checkRectsForShape at h
    simp only [] at h
    cases hc : checkRectsInRow fullRhs partRhs (subRow a1 a2) ((subRow a1 a2).drop w)
        (subRow b1 b2) ((subRow b1 b2).drop w)
    · rw [hc] at h; contradiction
    · rw [hc] at h
      cases r with
      | zero =>
        simp only [getD_cons_zero]
        exact hc
      | succ r' =>
        simp only [getD_cons_succ]
        simp only [List.length_cons] at h1 h2 h3 h4
        exact checkRectsForShape_spec w fullRhs partRhs t1 t2 u1 u2 h r'
          (by omega) (by omega) (by omega) (by omega)

private theorem allRange_of_forall (f : Nat → Bool) :
    ∀ (s n : Nat), (∀ d, d < n → f (s + d) = true) → allRange f s n = true
  | _, 0, _ => rfl
  | s, n + 1, h => by
    simp only [allRange, Bool.and_eq_true]
    refine ⟨h 0 (by omega), allRange_of_forall f (s + 1) n (fun d hd => ?_)⟩
    have hadd : s + 1 + d = s + (d + 1) := by omega
    rw [hadd]
    exact h (d + 1) (by omega)

private theorem contains_pair_mem :
    ∀ (xs : List (Nat × Nat)) (p : Nat × Nat), xs.contains p = true → p ∈ xs
  | [], _, h => by simp [List.contains] at h
  | y :: ys, p, h => by
    simp only [List.contains, List.elem_cons] at h
    by_cases hp : (p == y) = true
    · rw [eq_of_beq hp]; exact List.mem_cons_self _ _
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem y (contains_pair_mem ys p h)

/-- **Soundness of the executable dual certificate checker `checkDynMaskDualCert`.**
    If `checkDynMaskDualCert spec den wGrid lb = true`, then EVERY valid cover accepted by
    `checkDynamicMaskCover spec tiles expectedCost = true` satisfies `lb ≤ expectedCost`. -/
theorem checkDynMaskDualCert_of_true
    (spec : DynMaskSpec) (den : Nat) (wGrid : List (List Int)) (lb : Nat)
    (hcert : checkDynMaskDualCert spec den wGrid lb = true) :
    ∀ tiles expectedCost, checkDynamicMaskCover spec tiles expectedCost = true → lb ≤ expectedCost := by
  unfold checkDynMaskDualCert at hcert
  split at hcert
  · next hden_dec =>
    have hden : 0 < den := of_decide_eq_true hden_dec
    simp only [] at hcert
    split at hcert
    · next hinact_ok =>
      split at hcert
      · next hlb_ok =>
        -- Extract properties of `inactGrid` and `wGrid`
        let inactGrid := buildInactGrid spec 0 spec.numQ
        let shift := gridMaxNeg wGrid
        let sGrid := wGrid.map (fun row => row.map (shiftVal shift))
        let pTab := prefixSum2D spec.numK sGrid
        let qTab := prefixSum2D spec.numK inactGrid
        have hinact_len : inactGrid.length = spec.numQ := buildInactGrid_length spec 0 spec.numQ
        have hinact_rlen : ∀ r ∈ inactGrid, r.length = spec.numK :=
          buildInactGrid_row_length spec 0 spec.numQ
        have hinact_entry : ∀ q k, q < spec.numQ → k < spec.numK →
            (inactGrid.getD q []).getD k 0 = if maskPred spec q k then 0 else 1 := by
          intro q k hq hk
          change ((buildInactGrid spec 0 spec.numQ).getD q []).getD k 0 = _
          rw [buildInactGrid_getD spec 0 spec.numQ q hq, buildMaskRow_getD spec (0 + q) 0 spec.numK k hk]
          simp
        have ⟨hw_len, hw_rlen_idx, hw_inact⟩ := checkInactiveGrid_spec wGrid inactGrid hinact_ok
        have hw_len' : wGrid.length = spec.numQ := by omega
        have hw_rlen_mem : ∀ r ∈ wGrid, r.length = spec.numK := by
          intro r hr
          have ⟨i, hi, hget⟩ : ∃ i, i < wGrid.length ∧ wGrid.getD i [] = r := by
            clear hw_len hw_len' hw_rlen_idx hw_inact hinact_ok hcert hlb_ok
            induction wGrid with
            | nil => cases hr
            | cons x xs ih =>
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact ⟨0, by simp, by simp [List.getD]⟩
              · obtain ⟨j, hj, hgj⟩ := ih hr'
                exact ⟨j + 1, by simp; omega, by simpa [List.getD] using hgj⟩
          rw [← hget]
          have hqi : i < inactGrid.length := by omega
          rw [hw_rlen_idx i hqi]
          exact getD_mem_length inactGrid i spec.numK hqi hinact_rlen
        have hs_len : sGrid.length = spec.numQ := by simp [sGrid, hw_len']
        have hs_rlen : ∀ r ∈ sGrid, r.length = spec.numK := by
          intro r hr
          rcases List.mem_map.mp hr with ⟨wrow, hwrow, rfl⟩
          simp [hw_rlen_mem wrow hwrow]
        have hs_entry : ∀ q k, q < spec.numQ → k < spec.numK →
            (sGrid.getD q []).getD k 0 = shiftVal shift (gridWeight wGrid q k) := by
          intro q k hq hk
          have hq1 : q < wGrid.length := by omega
          have hrow_eq : sGrid.getD q [] = (wGrid.getD q []).map (shiftVal shift) :=
            getD_map (fun row => row.map (shiftVal shift)) [] [] wGrid q hq1
          rw [hrow_eq]
          have hk1 : k < (wGrid.getD q []).length := by
            have := hw_rlen_idx q (by omega)
            have := getD_mem_length inactGrid q spec.numK (by omega) hinact_rlen
            omega
          exact getD_map (shiftVal shift) 0 0 (wGrid.getD q []) k hk1
        have hs_ofNat : ∀ q k, q < spec.numQ → k < spec.numK →
            Int.ofNat ((sGrid.getD q []).getD k 0) = gridWeight wGrid q k + Int.ofNat shift := by
          intro q k hq hk
          rw [hs_entry q k hq hk]
          exact ofNat_shiftVal (intNegMag_getD_le_gridMaxNeg wGrid q k)
        -- Condition 1: inactive cells have weight ≤ 0
        have hInactive : ∀ q k, q < spec.numQ → k < spec.numK →
            maskPred spec q k = false → gridWeight wGrid q k ≤ 0 := by
          intro q k hq hk hmp
          have hqi : q < inactGrid.length := by omega
          have hki : k < (inactGrid.getD q []).length := by
            rw [getD_mem_length inactGrid q spec.numK hqi hinact_rlen]; exact hk
          have hm1 : (inactGrid.getD q []).getD k 0 ≠ 0 := by
            rw [hinact_entry q k hq hk, hmp]; simp
          exact hw_inact q k hqi hki hm1
        -- Prefix table properties
        have hp_len : pTab.length = spec.numQ + 1 := by
          change (prefixSum2D spec.numK sGrid).length = _
          unfold prefixSum2D
          rw [prefixSum2DLoop_length, hs_len]
        have hq_len : qTab.length = spec.numQ + 1 := by
          change (prefixSum2D spec.numK inactGrid).length = _
          unfold prefixSum2D
          rw [prefixSum2DLoop_length, hinact_len]
        have hp_rlen : ∀ r ∈ pTab, r.length = spec.numK + 1 :=
          prefixSum2DLoop_row_length spec.numK sGrid (List.replicate (spec.numK + 1) 0)
            (List.length_replicate _ _) hs_rlen
        have hq_rlen : ∀ r ∈ qTab, r.length = spec.numK + 1 :=
          prefixSum2DLoop_row_length spec.numK inactGrid (List.replicate (spec.numK + 1) 0)
            (List.length_replicate _ _) hinact_rlen
        -- Condition 2: every allowed in-bounds rectangle satisfies the dual inequality
        have hRect : ∀ r0 c0 h w,
            spec.allowedTiles.contains (h, w) = true →
            r0 + h ≤ spec.numQ → c0 + w ≤ spec.numK →
            rectWeightSum (gridWeight wGrid) r0 c0 h w ≤
              Int.ofNat (den * rectCostUpper spec r0 c0 h w) := by
          intro r0 c0 h w hallow hr0 hc0
          have hmem : (h, w) ∈ spec.allowedTiles := contains_pair_mem spec.allowedTiles (h, w) hallow
          have hshape : checkRectsForShape w
              (den * (h * w + (spec.buildCostPerTile + spec.metaReadCost)) + shift * (h * w))
              (den * (h * w + (spec.buildCostPerTile + spec.metaReadCost)) + shift * (h * w) +
                den * spec.partialPredOverhead)
              pTab (pTab.drop h) qTab (qTab.drop h) = true :=
            List.all_eq_true.mp hcert (h, w) hmem
          have hr_p1 : r0 < pTab.length := by omega
          have hr_p2 : r0 < (pTab.drop h).length := by rw [List.length_drop]; omega
          have hr_q1 : r0 < qTab.length := by omega
          have hr_q2 : r0 < (qTab.drop h).length := by rw [List.length_drop]; omega
          have hrow := checkRectsForShape_spec w _ _ pTab (pTab.drop h) qTab (qTab.drop h)
            hshape r0 hr_p1 hr_p2 hr_q1 hr_q2
          rw [getD_drop [] h pTab r0, getD_drop [] h qTab r0] at hrow
          have hrow_p1_len : (pTab.getD r0 []).length = spec.numK + 1 :=
            getD_mem_length pTab r0 (spec.numK + 1) hr_p1 hp_rlen
          have hrow_p2_len : (pTab.getD (h + r0) []).length = spec.numK + 1 :=
            getD_mem_length pTab (h + r0) (spec.numK + 1) (by omega) hp_rlen
          have hrow_q1_len : (qTab.getD r0 []).length = spec.numK + 1 :=
            getD_mem_length qTab r0 (spec.numK + 1) hr_q1 hq_rlen
          have hrow_q2_len : (qTab.getD (h + r0) []).length = spec.numK + 1 :=
            getD_mem_length qTab (h + r0) (spec.numK + 1) (by omega) hq_rlen
          have hd_len : (subRow (pTab.getD r0 []) (pTab.getD (h + r0) [])).length = spec.numK + 1 := by
            rw [subRow_length _ _ (by omega), hrow_p1_len]
          have hqd_len : (subRow (qTab.getD r0 []) (qTab.getD (h + r0) [])).length = spec.numK + 1 := by
            rw [subRow_length _ _ (by omega), hrow_q1_len]
          have hcell := checkRectsInRow_spec _ _ (Nat.le_add_right _ _) _ _ _ _ hrow c0
            (by omega) (by rw [List.length_drop]; omega)
            (by omega) (by rw [List.length_drop]; omega)
          rw [getD_drop 0 w _ c0, getD_drop 0 w _ c0] at hcell
          rw [subRow_getD _ _ c0 (by omega) (by omega),
              subRow_getD _ _ (w + c0) (by omega) (by omega),
              subRow_getD _ _ c0 (by omega) (by omega),
              subRow_getD _ _ (w + c0) (by omega) (by omega)] at hcell
          have hcomm_r : h + r0 = r0 + h := Nat.add_comm h r0
          have hcomm_c : w + c0 = c0 + w := Nat.add_comm w c0
          rw [hcomm_r, hcomm_c] at hcell
          -- Substitute 2D prefix sums for `pTab` and `qTab`
          rw [prefixSum2D_getD spec.numK sGrid hs_rlen (r0 + h) (c0 + w) (by omega) hc0,
              prefixSum2D_getD spec.numK sGrid hs_rlen r0 c0 (by omega) (by omega),
              prefixSum2D_getD spec.numK sGrid hs_rlen (r0 + h) c0 (by omega) (by omega),
              prefixSum2D_getD spec.numK sGrid hs_rlen r0 (c0 + w) (by omega) hc0,
              prefixSum2D_getD spec.numK inactGrid hinact_rlen (r0 + h) (c0 + w) (by omega) hc0,
              prefixSum2D_getD spec.numK inactGrid hinact_rlen r0 c0 (by omega) (by omega),
              prefixSum2D_getD spec.numK inactGrid hinact_rlen (r0 + h) c0 (by omega) (by omega),
              prefixSum2D_getD spec.numK inactGrid hinact_rlen r0 (c0 + w) (by omega) hc0] at hcell
          have hp_mono1 := gridNatSum_mono_q (fun i j => (sGrid.getD i []).getD j 0) r0 h c0
          have hp_mono2 := gridNatSum_mono_q (fun i j => (sGrid.getD i []).getD j 0) r0 h (c0 + w)
          have hq_mono1 := gridNatSum_mono_q (fun i j => (inactGrid.getD i []).getD j 0) r0 h c0
          have hq_mono2 := gridNatSum_mono_q (fun i j => (inactGrid.getD i []).getD j 0) r0 h (c0 + w)
          have hp_rect := rectNatSum_eq_prefix (fun i j => (sGrid.getD i []).getD j 0) r0 c0 h w
          have hq_rect := rectNatSum_eq_prefix (fun i j => (inactGrid.getD i []).getD j 0) r0 c0 h w
          -- Simplify inactive-cell check
          have hinact_zero_iff :
              rectNatSum (fun i j => (inactGrid.getD i []).getD j 0) r0 c0 h w = 0 ↔
              rectHasInactive spec r0 c0 h w = false := by
            unfold rectNatSum rectHasInactive
            rw [finNatSum_eq_zero_iff]
            constructor
            · intro hz
              have hall : allRange (fun q => allRange (fun k => maskPred spec q k) c0 w) r0 h = true := by
                apply allRange_of_forall
                intro dr hdr
                apply allRange_of_forall
                intro dc hdc
                have hz2 := (finNatSum_eq_zero_iff w _).mp (hz dr hdr) dc hdc
                dsimp only at hz2
                rw [hinact_entry (r0 + dr) (c0 + dc) (by omega) (by omega)] at hz2
                cases hmp : maskPred spec (r0 + dr) (c0 + dc)
                · rw [hmp] at hz2; simp at hz2
                · rfl
              rw [hall]; rfl
            · intro hf dr hdr
              have hall : allRange (fun q => allRange (fun k => maskPred spec q k) c0 w) r0 h = true := by
                cases h0 : allRange (fun q => allRange (fun k => maskPred spec q k) c0 w) r0 h
                · rw [h0] at hf; simp at hf
                · rfl
              rw [finNatSum_eq_zero_iff]
              intro dc hdc
              have hrow_ok := allRange_spec _ r0 h hall (r0 + dr) (by omega) (by omega)
              have hmp := allRange_spec _ c0 w hrow_ok (c0 + dc) (by omega) (by omega)
              dsimp only
              rw [hinact_entry (r0 + dr) (c0 + dc) (by omega) (by omega), hmp]
              rfl
          -- Identify `rhs` with `den * rectCostUpper spec r0 c0 h w + shift * (h * w)`
          have hq_diff_eq :
              (gridNatSum (r0 + h) c0 (fun i j => (inactGrid.getD i []).getD j 0) -
                gridNatSum r0 c0 (fun i j => (inactGrid.getD i []).getD j 0) =
              gridNatSum (r0 + h) (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0) -
                gridNatSum r0 (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0)) ↔
              rectNatSum (fun i j => (inactGrid.getD i []).getD j 0) r0 c0 h w = 0 := by
            clear hcell hp_mono1 hp_mono2 hp_rect hrow hshape hcert hlb_ok hinact_ok hInactive
            omega
          have hrhs_eq :
              (if (gridNatSum (r0 + h) c0 (fun i j => (inactGrid.getD i []).getD j 0) -
                    gridNatSum r0 c0 (fun i j => (inactGrid.getD i []).getD j 0)) ==
                  (gridNatSum (r0 + h) (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0) -
                    gridNatSum r0 (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0))
               then den * (h * w + (spec.buildCostPerTile + spec.metaReadCost)) + shift * (h * w)
               else den * (h * w + (spec.buildCostPerTile + spec.metaReadCost)) + shift * (h * w) +
                 den * spec.partialPredOverhead) =
              den * rectCostUpper spec r0 c0 h w + shift * (h * w) := by
            unfold rectCostUpper
            by_cases hz : rectNatSum (fun i j => (inactGrid.getD i []).getD j 0) r0 c0 h w = 0
            · have hbeq : ((gridNatSum (r0 + h) c0 (fun i j => (inactGrid.getD i []).getD j 0) -
                    gridNatSum r0 c0 (fun i j => (inactGrid.getD i []).getD j 0)) ==
                  (gridNatSum (r0 + h) (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0) -
                    gridNatSum r0 (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0))) = true :=
                beq_iff_eq.mpr (hq_diff_eq.mpr hz)
              rw [hbeq, if_pos rfl, hinact_zero_iff.mp hz]
              simp [Nat.add_assoc]
            · have hbeq : ((gridNatSum (r0 + h) c0 (fun i j => (inactGrid.getD i []).getD j 0) -
                    gridNatSum r0 c0 (fun i j => (inactGrid.getD i []).getD j 0)) ==
                  (gridNatSum (r0 + h) (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0) -
                    gridNatSum r0 (c0 + w) (fun i j => (inactGrid.getD i []).getD j 0))) = false :=
                beq_false_of_ne (fun heq => hz (hq_diff_eq.mp heq))
              have htrue : rectHasInactive spec r0 c0 h w = true := by
                cases hri : rectHasInactive spec r0 c0 h w
                · exact absurd (hinact_zero_iff.mpr hri) hz
                · rfl
              rw [hbeq, htrue]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_add]
              omega
          rw [hrhs_eq] at hcell
          have hrect_nat :
              rectNatSum (fun i j => (sGrid.getD i []).getD j 0) r0 c0 h w ≤
                den * rectCostUpper spec r0 c0 h w + shift * (h * w) := by
            clear hrhs_eq hq_diff_eq hq_mono1 hq_mono2 hq_rect hinact_zero_iff hrow hshape hcert hlb_ok hinact_ok hInactive
            omega
          -- Unshift `rectNatSum` back to `rectWeightSum`
          have hunshift :
              Int.ofNat (rectNatSum (fun i j => (sGrid.getD i []).getD j 0) r0 c0 h w) =
                rectWeightSum (gridWeight wGrid) r0 c0 h w + Int.ofNat (shift * (h * w)) := by
            unfold rectNatSum rectWeightSum
            rw [ofNat_finNatSum]
            have hinner : finIntSum h (fun dr => Int.ofNat (finNatSum w (fun dc => (sGrid.getD (r0 + dr) []).getD (c0 + dc) 0))) =
                finIntSum h (fun dr => finIntSum w (fun dc => gridWeight wGrid (r0 + dr) (c0 + dc)) +
                  Int.ofNat (w * shift)) := by
              apply finIntSum_congr
              intro dr hdr
              rw [ofNat_finNatSum]
              have hrow_eq : finIntSum w (fun dc => Int.ofNat ((sGrid.getD (r0 + dr) []).getD (c0 + dc) 0)) =
                  finIntSum w (fun dc => gridWeight wGrid (r0 + dr) (c0 + dc) + Int.ofNat shift) :=
                finIntSum_congr (fun dc hdc => hs_ofNat (r0 + dr) (c0 + dc) (by omega) (by omega))
              rw [hrow_eq, finIntSum_add]
              have hconst : finIntSum w (fun _ => Int.ofNat shift) = Int.ofNat (w * shift) := by
                rw [← ofNat_finNatSum, finNatSum_const]
              rw [hconst]
            rw [hinner, finIntSum_add]
            have hconst2 : finIntSum h (fun _ => Int.ofNat (w * shift)) = Int.ofNat (shift * (h * w)) := by
              rw [← ofNat_finNatSum, finNatSum_const]
              congr 1
              rw [Nat.mul_comm shift (h * w), Nat.mul_assoc]
            rw [hconst2]
          have hle_int : Int.ofNat (rectNatSum (fun i j => (sGrid.getD i []).getD j 0) r0 c0 h w) ≤
              Int.ofNat (den * rectCostUpper spec r0 c0 h w + shift * (h * w)) := Int.ofNat_le.mpr hrect_nat
          rw [hunshift] at hle_int
          have hadd_eq : Int.ofNat (den * rectCostUpper spec r0 c0 h w + shift * (h * w)) =
              Int.ofNat (den * rectCostUpper spec r0 c0 h w) + Int.ofNat (shift * (h * w)) := rfl
          rw [hadd_eq] at hle_int
          omega
        -- Condition 3: total weight ≥ den * lb
        have htot_lb : Int.ofNat (den * lb) ≤ gridIntSum spec.numQ spec.numK (gridWeight wGrid) := by
          have hble : den * lb + shift * (spec.numQ * spec.numK) ≤ (pTab.getD spec.numQ []).getD spec.numK 0 :=
            Nat.le_of_ble_eq_true hlb_ok
          rw [prefixSum2D_getD spec.numK sGrid hs_rlen spec.numQ spec.numK (by omega) (Nat.le_refl _)] at hble
          have hunshift_tot :
              Int.ofNat (gridNatSum spec.numQ spec.numK (fun i j => (sGrid.getD i []).getD j 0)) =
                gridIntSum spec.numQ spec.numK (gridWeight wGrid) + Int.ofNat (shift * (spec.numQ * spec.numK)) := by
            unfold gridNatSum gridIntSum
            rw [ofNat_finNatSum]
            have hinner : finIntSum spec.numQ (fun q => Int.ofNat (finNatSum spec.numK (fun k => (sGrid.getD q []).getD k 0))) =
                finIntSum spec.numQ (fun q => finIntSum spec.numK (fun k => gridWeight wGrid q k) +
                  Int.ofNat (spec.numK * shift)) := by
              apply finIntSum_congr
              intro q hq
              rw [ofNat_finNatSum]
              have hrow_eq : finIntSum spec.numK (fun k => Int.ofNat ((sGrid.getD q []).getD k 0)) =
                  finIntSum spec.numK (fun k => gridWeight wGrid q k + Int.ofNat shift) :=
                finIntSum_congr (fun k hk => hs_ofNat q k hq hk)
              rw [hrow_eq, finIntSum_add]
              have hconst : finIntSum spec.numK (fun _ => Int.ofNat shift) = Int.ofNat (spec.numK * shift) := by
                rw [← ofNat_finNatSum, finNatSum_const]
              rw [hconst]
            rw [hinner, finIntSum_add]
            have hconst2 : finIntSum spec.numQ (fun _ => Int.ofNat (spec.numK * shift)) =
                Int.ofNat (shift * (spec.numQ * spec.numK)) := by
              rw [← ofNat_finNatSum, finNatSum_const]
              congr 1
              rw [Nat.mul_comm shift (spec.numQ * spec.numK), Nat.mul_assoc]
            rw [hconst2]
          have hle_int : Int.ofNat (den * lb + shift * (spec.numQ * spec.numK)) ≤
              Int.ofNat (gridNatSum spec.numQ spec.numK (fun i j => (sGrid.getD i []).getD j 0)) := Int.ofNat_le.mpr hble
          rw [hunshift_tot] at hle_int
          have hadd_eq : Int.ofNat (den * lb + shift * (spec.numQ * spec.numK)) =
              Int.ofNat (den * lb) + Int.ofNat (shift * (spec.numQ * spec.numK)) := rfl
          rw [hadd_eq] at hle_int
          omega
        -- Combine with `checkDynMaskDualCert_sound`
        intro tiles expectedCost hacc
        have hdual := checkDynMaskDualCert_sound spec den (gridWeight wGrid) hInactive hRect tiles expectedCost hacc
        have hmul_int : Int.ofNat (den * lb) ≤ Int.ofNat (den * expectedCost) :=
          Int.le_trans htot_lb hdual
        have hmul_nat : den * lb ≤ den * expectedCost := Int.ofNat_le.mp hmul_int
        exact Nat.le_of_mul_le_mul_left hmul_nat hden
      · contradiction
    · contradiction
  · contradiction

end RaceToZero.Families.DynamicMaskCoverDual
