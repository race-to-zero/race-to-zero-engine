-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Coupled N:M Channel Permutation & Pruning Masks (`NMChannelPermMask`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for coupled
Transformer channel permutations `P` and hardware `N:M` (`2:4`, `4:8`, `2:8`)
block-sparse pruning masks minimizing exact integer pruned saliency loss
(Wanda / NVIDIA Ampere, Hopper & Blackwell Sparse Tensor Cores).

Given `numLayers` coupled weight matrices (e.g., `{W_q, W_k, W_v}` or `{W_up, W_gate}`),
each with non-negative integer saliency matrix `S[l][r][c] : Nat` of width `dIn`,
a candidate plan provides:
- ONE shared channel permutation `perm : List Nat` on `0 .. dIn - 1` (coupled across
  all layers so activation permutation cancels at zero runtime overhead),
- Binary pruning masks `masks : List (List (List Bool))` for every coupled layer `l`
  and row `r`.

`checkNMChannelPermMask_sound` proves ALL invariants:
1. Exact bijection of `perm` on `0 .. dIn - 1` (both injectivity and surjectivity).
2. Exact hardware `N:M` block-sparsity legality: every coupled layer `l`, every row `r`,
   and every `M`-element block `b < dIn / mBlock` has popcount `≤ nKeep`.
3. Exact pruned saliency loss accounting (minimization):
   `claimedLoss = ∑_l ∑_r ∑_{c < dIn} S[l][r][perm[c]] * (if mask[l][r][c] then 0 else 1)`
   and `claimedLoss ≤ maxLoss`.
-/

namespace RaceToZero.Families.NMChannelPermMask

/-- Specification of a coupled `N:M` channel-permutation pruning instance. -/
structure NMChannelPermSpec where
  nKeep : Nat
  mBlock : Nat
  dIn : Nat
  layers : List (List (List Nat))
  maxLoss : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate shared channel permutation and per-layer binary `N:M` masks. -/
structure NMChannelPermPlan where
  perm : List Nat
  masks : List (List (List Bool))
  deriving Repr, BEq, DecidableEq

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

/-- Check that `perm` is a bijection on `0 .. n - 1` via explicit range, injectivity,
    and surjectivity witness check. -/
def checkBijection (n : Nat) (perm : List Nat) : Bool :=
  let arr := perm.toArray
  (perm.length == n) &&
  allNat n (fun i => decide (arr.getD i 0 < n)) &&
  allNat n (fun i =>
    allNat n (fun j =>
      if i == j then true else decide (arr.getD i 0 ≠ arr.getD j 0))) &&
  allNat n (fun y =>
    (List.range n).any (fun i => arr.getD i 0 == y))

/-- Count kept (`true`) entries in the `mBlock`-wide slice starting at `offset`. -/
def blockPopcountAux (rowMask : Array Bool) (offset : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    blockPopcountAux rowMask offset k + (if rowMask.getD (offset + k) false then 1 else 0)

def blockPopcount (rowMask : List Bool) (offset mBlock : Nat) : Nat :=
  blockPopcountAux rowMask.toArray offset mBlock

/-- Check that every `mBlock`-wide block of `rowMask` has popcount `≤ nKeep`. -/
def checkRowMask (nKeep mBlock dIn : Nat) (rowMask : List Bool) : Bool :=
  (rowMask.length == dIn) &&
  allNat (dIn / mBlock) (fun b =>
    decide (blockPopcount rowMask (b * mBlock) mBlock ≤ nKeep))

/-- Exact pruned saliency loss of a single row under `perm` and `rowMask`. -/
def rowPrunedLossAux (sRow : Array Nat) (permArr : Array Nat) (mRow : Array Bool) : Nat → Nat
  | 0 => 0
  | c + 1 =>
    let rest := rowPrunedLossAux sRow permArr mRow c
    if mRow.getD c false then rest
    else rest + sRow.getD (permArr.getD c 0) 0

def rowPrunedLoss (dIn : Nat) (sRow : List Nat) (perm : List Nat) (mRow : List Bool) : Nat :=
  rowPrunedLossAux sRow.toArray perm.toArray mRow.toArray dIn

/-- Exact pruned saliency loss of a single layer. -/
def layerPrunedLoss (dIn : Nat) (sLayer : List (List Nat)) (perm : List Nat)
    (mLayer : List (List Bool)) : Nat :=
  (sLayer.zip mLayer).foldl (fun acc pair =>
    acc + rowPrunedLoss dIn pair.1 perm pair.2) 0

/-- Total exact pruned saliency loss across all coupled layers. -/
def totalPrunedLoss (spec : NMChannelPermSpec) (plan : NMChannelPermPlan) : Nat :=
  (spec.layers.zip plan.masks).foldl (fun acc pair =>
    acc + layerPrunedLoss spec.dIn pair.1 plan.perm pair.2) 0

/-- Executable pure-core verifier for `NMChannelPermMask`. -/
def checkNMChannelPermMask
    (spec : NMChannelPermSpec)
    (plan : NMChannelPermPlan)
    (claimedLoss : Nat) : Bool :=
  decide (0 < spec.nKeep) &&
  decide (spec.nKeep ≤ spec.mBlock) &&
  decide (0 < spec.dIn) &&
  (spec.dIn % spec.mBlock == 0) &&
  decide (0 < spec.layers.length) &&
  spec.layers.all (fun layer =>
    decide (0 < layer.length) &&
    layer.all (fun row => row.length == spec.dIn)) &&
  checkBijection spec.dIn plan.perm &&
  (plan.masks.length == spec.layers.length) &&
  allNat spec.layers.length (fun l =>
    let sLayer := spec.layers.getD l []
    let mLayer := plan.masks.getD l []
    (mLayer.length == sLayer.length) &&
    allNat sLayer.length (fun r =>
      checkRowMask spec.nKeep spec.mBlock spec.dIn (mLayer.getD r []))) &&
  (totalPrunedLoss spec plan == claimedLoss) &&
  decide (claimedLoss ≤ spec.maxLoss)

/--
**Master Soundness Theorem (`checkNMChannelPermMask_sound`):**
Whenever `checkNMChannelPermMask spec plan claimedLoss = true`, ALL of the following hold:
1. Valid `N:M` specification (`0 < nKeep ≤ mBlock`, `0 < dIn`, `dIn % mBlock = 0`,
   nonempty coupled layers).
2. Exact bijection of `plan.perm` on `0 .. spec.dIn - 1`:
   - `plan.perm.length = spec.dIn`,
   - Range: `∀ i < dIn, perm[i] < dIn`,
   - Injectivity: `∀ i j < dIn, perm[i] = perm[j] → i = j`,
   - Surjectivity: `∀ y < dIn, ∃ i < dIn, perm[i] = y`.
3. Exact coupled-layer `N:M` block-sparsity legality:
   `plan.masks.length = spec.layers.length`, every layer has matching row count,
   every mask row has length `dIn`, and every `M`-element block `b < dIn / mBlock`
   has `blockPopcount ≤ nKeep`.
4. Exact pruned saliency loss accounting:
   `claimedLoss = totalPrunedLoss spec plan` and `claimedLoss ≤ spec.maxLoss`.
-/
theorem checkNMChannelPermMask_sound
    (spec : NMChannelPermSpec)
    (plan : NMChannelPermPlan)
    (claimedLoss : Nat)
    (h : checkNMChannelPermMask spec plan claimedLoss = true) :
    0 < spec.nKeep ∧
    spec.nKeep ≤ spec.mBlock ∧
    0 < spec.dIn ∧
    spec.dIn % spec.mBlock = 0 ∧
    0 < spec.layers.length ∧
    plan.perm.length = spec.dIn ∧
    (∀ i, i < spec.dIn → plan.perm.toArray.getD i 0 < spec.dIn) ∧
    (∀ i j, i < spec.dIn → j < spec.dIn →
      plan.perm.toArray.getD i 0 = plan.perm.toArray.getD j 0 → i = j) ∧
    (∀ y, y < spec.dIn → ∃ i, i < spec.dIn ∧ plan.perm.toArray.getD i 0 = y) ∧
    plan.masks.length = spec.layers.length ∧
    (∀ l, l < spec.layers.length →
      (plan.masks.getD l []).length = (spec.layers.getD l []).length ∧
      ∀ r, r < (spec.layers.getD l []).length →
        ((plan.masks.getD l []).getD r []).length = spec.dIn ∧
        ∀ b, b < spec.dIn / spec.mBlock →
          blockPopcount ((plan.masks.getD l []).getD r []) (b * spec.mBlock) spec.mBlock ≤ spec.nKeep) ∧
    claimedLoss = totalPrunedLoss spec plan ∧
    claimedLoss ≤ spec.maxLoss := by
  unfold checkNMChannelPermMask at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNpos, hNleM⟩, hDpos⟩, hDiv⟩, hLpos⟩, _⟩, hBij⟩, hMLen⟩, hMasksOk⟩, hLossEq⟩, hLossMax⟩
  unfold checkBijection at hBij
  dsimp only at hBij
  simp only [Bool.and_eq_true, beq_iff_eq] at hBij
  rcases hBij with ⟨⟨⟨hPLen, hPRange⟩, hPInj⟩, hPSurj⟩
  refine ⟨hNpos, hNleM, hDpos, hDiv, hLpos, hPLen, ?_, ?_, ?_, hMLen, ?_, hLossEq.symm, hLossMax⟩
  · intro i hi
    exact of_decide_eq_true (allNat_sound spec.dIn _ hPRange i hi)
  · intro i j hi hj heq
    by_cases hij : i = j
    · exact hij
    · have h1 := allNat_sound spec.dIn _ hPInj i hi
      have h2 := allNat_sound spec.dIn _ h1 j hj
      simp only [hij, ↓reduceIte, decide_eq_true_eq] at h2
      exact False.elim (h2 heq)
  · intro y hy
    have h1 := allNat_sound spec.dIn _ hPSurj y hy
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at h1
    exact h1
  · intro l hl
    have hlOk := allNat_sound spec.layers.length _ hMasksOk l hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hlOk
    refine ⟨hlOk.1, ?_⟩
    intro r hr
    have hrOk := allNat_sound (spec.layers.getD l []).length _ hlOk.2 r hr
    unfold checkRowMask at hrOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hrOk
    refine ⟨hrOk.1, ?_⟩
    intro b hb
    exact of_decide_eq_true (allNat_sound (spec.dIn / spec.mBlock) _ hrOk.2 b hb)

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 2:4 pruning on 2 coupled layers with `dIn = 8`: channels 0,1,2,3 are all heavy in block 0,
    while channels 4,5,6,7 are light in block 1. Swapping channels 2,3 with 4,5 eliminates
    nearly all pruning loss! -/
private def exNMSpec : NMChannelPermSpec :=
  { nKeep := 2
    mBlock := 4
    dIn := 8
    layers := [
      [[90, 85, 80, 75, 5, 4, 3, 2]],
      [[88, 84, 78, 72, 6, 5, 2, 1]]
    ]
    maxLoss := 400 }

/-- Identity permutation `[0..7]`: forced to drop `{80,75}` and `{78,72}` plus `{3,2}` and `{2,1}` -> loss = 313. -/
private def exNMBase : NMChannelPermPlan :=
  { perm := [0, 1, 2, 3, 4, 5, 6, 7]
    masks := [
      [[true, true, false, false, true, true, false, false]],
      [[true, true, false, false, true, true, false, false]]
    ] }

/-- Permuted `[0, 1, 4, 5, 2, 3, 6, 7]`: keeps ALL heavy channels `{0,1,2,3}`! Loss = 5+4+3+2 + 6+5+2+1 = 28! -/
private def exNMOpt : NMChannelPermPlan :=
  { perm := [0, 1, 4, 5, 2, 3, 6, 7]
    masks := [
      [[true, true, false, false, true, true, false, false]],
      [[true, true, false, false, true, true, false, false]]
    ] }

/-- Invalid: non-bijective perm `[0, 0, 4, 5, 2, 3, 6, 7]`. -/
private def exNMBadPerm : NMChannelPermPlan :=
  { perm := [0, 0, 4, 5, 2, 3, 6, 7]
    masks := exNMOpt.masks }

/-- Invalid: 3 nonzeros in block 0 (violates 2:4). -/
private def exNMBadMask : NMChannelPermPlan :=
  { perm := [0, 1, 2, 3, 4, 5, 6, 7]
    masks := [
      [[true, true, true, false, true, false, false, false]],
      [[true, true, false, false, true, true, false, false]]
    ] }

theorem ex_nm_base_verified : checkNMChannelPermMask exNMSpec exNMBase 313 = true := by decide
theorem ex_nm_opt_verified : checkNMChannelPermMask exNMSpec exNMOpt 28 = true := by decide
theorem ex_nm_badperm_rejected : checkNMChannelPermMask exNMSpec exNMBadPerm 28 = false := by decide
theorem ex_nm_badmask_rejected : checkNMChannelPermMask exNMSpec exNMBadMask 233 = false := by decide

end RaceToZero.Families.NMChannelPermMask
