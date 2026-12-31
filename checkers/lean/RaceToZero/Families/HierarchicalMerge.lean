-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Hierarchical Online-Softmax Merging Trees (`HierarchicalMerge`)

Pure core Lean 4.14.0 verifier (zero imports, zero Mathlib, zero `sorry`,
zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
modeling **ML115** weighted associative `(m, l, O)` online-softmax merging trees
across `n` heterogeneous shards (Ring / Flash-Decoding split-KV reduction DAGs).

## Exact Algebraic Representation

An online-softmax summary state `(m, l, o)` at integer base `base ≥ 2` stores:
- `isEmpty : Bool` — `true` represents the neutral identity element `(-∞, 0, 0)`.
- `maxLogit : Int` — running maximum logit `m = max_i s_i`.
- `scaleExp : Nat` — exact common denominator exponent so that the true rescaled
  partition sum is `l / base^scaleExp` and the true rescaled weighted value
  accumulator is `o / base^scaleExp`.
- `l : Nat` — exact numerator of the rescaled partition sum `∑ exp(s_i - m)`.
- `o : Int` — exact numerator of the rescaled value accumulator `∑ exp(s_i - m) * v_i`.

Because the denominator exponent `scaleExp` is tracked explicitly, merging two
states `(m₁, l₁, o₁)` and `(m₂, l₂, o₂)` requires **zero division** and **zero
floating-point rounding**, and is proved unconditionally:
- identity (`mergeState_empty_left`, `mergeState_empty_right`),
- commutative (`mergeState_comm`),
- associative (`mergeState_assoc`),
- congruence with respect to `StateEq` (`mergeState_congr`).

## Cost Model & Shard-Coverage Guarantees

For each internal merge node `MergeTree.node dev L R`:
- Cross-shard transfer penalty: `crossShardPenalty devL dev * wL + crossShardPenalty devR dev * wR`
  (zero when source and destination devices match).
- Explicit rescaling cost: `rescaleCostPerUnit * |mL - mR|` (when both children are non-empty).
- Base merge & weighted combine cost: `mergeBaseCost + weightCostFactor * (wL + wR)`.

Exact coverage guarantees that `leavesOf t` is a permutation of `List.range n`
(every shard index `0..n-1` appears **exactly once**: zero dropped shards,
zero duplicated shards), and by commutativity + associativity every valid tree
yields a state `StateEq`-equivalent to the sequential left-fold reference.

## Scope Disclaimer

This verifier establishes exact algebraic tree-merge equivalence, shard coverage,
weight conservation, and discrete merge/transfer cost accounting. Floating-point
`exp` rounding error bounds, hardware warp scheduling, and wall-clock latency
remain outside this pure-core algebraic contract.
-/

namespace RaceToZero.Families.HierarchicalMerge

-- ============================================================================
-- Online-softmax summary state (m, l, o) with exact denominator exponent
-- ============================================================================

/-- Exact online-softmax summary state `(m, l, o)` with explicit denominator exponent `scaleExp`.
    When `isEmpty = true`, the state represents the merge identity `(-∞, 0, 0)`. -/
structure OnlineState where
  isEmpty  : Bool
  maxLogit : Int
  scaleExp : Nat
  l        : Nat
  o        : Int
  deriving Repr, BEq, DecidableEq

/-- Neutral identity state `(-∞, 0, 0)` for online-softmax merging. -/
def OnlineState.empty : OnlineState :=
  { isEmpty := true, maxLogit := 0, scaleExp := 0, l := 0, o := 0 }

/-- Construct a single non-empty shard summary state. -/
def OnlineState.singleton (m : Int) (scaleExp : Nat) (l : Nat) (o : Int) : OnlineState :=
  { isEmpty := false, maxLogit := m, scaleExp := scaleExp, l := l, o := o }

/-- Semantic equivalence of two online-softmax states at exponential base `base`.
    Two empty states are equivalent; two non-empty states are equivalent iff they
    have the same running maximum `maxLogit` and equal cross-multiplied `(l, o)`
    numerators under base `base`. -/
def StateEq (base : Nat) (a b : OnlineState) : Prop :=
  if a.isEmpty then
    b.isEmpty = true
  else
    b.isEmpty = false ∧
    a.maxLogit = b.maxLogit ∧
    a.l * base ^ b.scaleExp = b.l * base ^ a.scaleExp ∧
    a.o * Int.ofNat (base ^ b.scaleExp) = b.o * Int.ofNat (base ^ a.scaleExp)

/-- Decidable boolean test for `StateEq`. -/
def stateEqBool (base : Nat) (a b : OnlineState) : Bool :=
  if a.isEmpty then
    b.isEmpty
  else
    (!b.isEmpty) &&
    (a.maxLogit == b.maxLogit) &&
    (a.l * base ^ b.scaleExp == b.l * base ^ a.scaleExp) &&
    (a.o * Int.ofNat (base ^ b.scaleExp) == b.o * Int.ofNat (base ^ a.scaleExp))

theorem stateEqBool_iff (base : Nat) (a b : OnlineState) :
    stateEqBool base a b = true ↔ StateEq base a b := by
  unfold stateEqBool StateEq
  by_cases ha : a.isEmpty
  · simp [ha]
  · simp [ha, Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem pow_pos_of_pos {base k : Nat} (hb : 0 < base) : 0 < base ^ k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

private theorem ofNat_pow_ne_zero {base k : Nat} (hb : 0 < base) :
    Int.ofNat (base ^ k) ≠ 0 := by
  intro hz
  have h0 : base ^ k = 0 := Int.ofNat.inj hz
  have hp : 0 < base ^ k := pow_pos_of_pos hb
  omega

theorem StateEq_refl (base : Nat) (a : OnlineState) : StateEq base a a := by
  unfold StateEq
  by_cases ha : a.isEmpty
  · simp [ha]
  · simp [ha]

theorem StateEq_symm (base : Nat) {a b : OnlineState} (h : StateEq base a b) :
    StateEq base b a := by
  unfold StateEq at h ⊢
  by_cases ha : a.isEmpty
  · simp only [ha, ↓reduceIte] at h
    simp [h, ha]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ⟨hb, hm, hl, ho⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have haf : a.isEmpty = false := by cases he : a.isEmpty <;> simp_all
    exact ⟨haf, hm.symm, hl.symm, ho.symm⟩

theorem StateEq_trans {base : Nat} (hb : 0 < base) {a b c : OnlineState}
    (hab : StateEq base a b) (hbc : StateEq base b c) : StateEq base a c := by
  unfold StateEq at hab hbc ⊢
  by_cases ha : a.isEmpty
  · simp only [ha, ↓reduceIte] at hab ⊢
    simp only [hab, ↓reduceIte] at hbc
    exact hbc
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hab ⊢
    rcases hab with ⟨hbf, hmab, hlab, hoab⟩
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hbc
    rcases hbc with ⟨hcf, hmbc, hlbc, hobc⟩
    refine ⟨hcf, hmab.trans hmbc, ?_, ?_⟩
    · have hbp : 0 < base ^ b.scaleExp := pow_pos_of_pos hb
      have h1 : a.l * base ^ b.scaleExp * base ^ c.scaleExp =
                b.l * base ^ a.scaleExp * base ^ c.scaleExp :=
        congrArg (· * base ^ c.scaleExp) hlab
      have h2 : b.l * base ^ c.scaleExp * base ^ a.scaleExp =
                c.l * base ^ b.scaleExp * base ^ a.scaleExp :=
        congrArg (· * base ^ a.scaleExp) hlbc
      have hmid : b.l * base ^ a.scaleExp * base ^ c.scaleExp =
                  b.l * base ^ c.scaleExp * base ^ a.scaleExp := by
        rw [Nat.mul_assoc, Nat.mul_comm (base ^ a.scaleExp) (base ^ c.scaleExp), ← Nat.mul_assoc]
      have h3 : a.l * base ^ b.scaleExp * base ^ c.scaleExp =
                c.l * base ^ b.scaleExp * base ^ a.scaleExp :=
        h1.trans (hmid.trans h2)
      have hlhs : a.l * base ^ b.scaleExp * base ^ c.scaleExp =
                  (a.l * base ^ c.scaleExp) * base ^ b.scaleExp := by
        rw [Nat.mul_assoc, Nat.mul_comm (base ^ b.scaleExp) (base ^ c.scaleExp), ← Nat.mul_assoc]
      have hrhs : c.l * base ^ b.scaleExp * base ^ a.scaleExp =
                  (c.l * base ^ a.scaleExp) * base ^ b.scaleExp := by
        rw [Nat.mul_assoc, Nat.mul_comm (base ^ b.scaleExp) (base ^ a.scaleExp), ← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right hbp (hlhs.symm.trans (h3.trans hrhs))
    · have hbp : Int.ofNat (base ^ b.scaleExp) ≠ 0 := ofNat_pow_ne_zero hb
      have h1 : a.o * Int.ofNat (base ^ b.scaleExp) * Int.ofNat (base ^ c.scaleExp) =
                b.o * Int.ofNat (base ^ a.scaleExp) * Int.ofNat (base ^ c.scaleExp) :=
        congrArg (· * Int.ofNat (base ^ c.scaleExp)) hoab
      have h2 : b.o * Int.ofNat (base ^ c.scaleExp) * Int.ofNat (base ^ a.scaleExp) =
                c.o * Int.ofNat (base ^ b.scaleExp) * Int.ofNat (base ^ a.scaleExp) :=
        congrArg (· * Int.ofNat (base ^ a.scaleExp)) hobc
      have hmid : b.o * Int.ofNat (base ^ a.scaleExp) * Int.ofNat (base ^ c.scaleExp) =
                  b.o * Int.ofNat (base ^ c.scaleExp) * Int.ofNat (base ^ a.scaleExp) := by
        rw [Int.mul_assoc,
            Int.mul_comm (Int.ofNat (base ^ a.scaleExp)) (Int.ofNat (base ^ c.scaleExp)),
            ← Int.mul_assoc]
      have h3 : a.o * Int.ofNat (base ^ b.scaleExp) * Int.ofNat (base ^ c.scaleExp) =
                c.o * Int.ofNat (base ^ b.scaleExp) * Int.ofNat (base ^ a.scaleExp) :=
        h1.trans (hmid.trans h2)
      have hlhs : a.o * Int.ofNat (base ^ b.scaleExp) * Int.ofNat (base ^ c.scaleExp) =
                  (a.o * Int.ofNat (base ^ c.scaleExp)) * Int.ofNat (base ^ b.scaleExp) := by
        rw [Int.mul_assoc,
            Int.mul_comm (Int.ofNat (base ^ b.scaleExp)) (Int.ofNat (base ^ c.scaleExp)),
            ← Int.mul_assoc]
      have hrhs : c.o * Int.ofNat (base ^ b.scaleExp) * Int.ofNat (base ^ a.scaleExp) =
                  (c.o * Int.ofNat (base ^ a.scaleExp)) * Int.ofNat (base ^ b.scaleExp) := by
        rw [Int.mul_assoc,
            Int.mul_comm (Int.ofNat (base ^ b.scaleExp)) (Int.ofNat (base ^ a.scaleExp)),
            ← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right hbp (hlhs.symm.trans (h3.trans hrhs))

-- ============================================================================
-- Exact online-softmax merge operator
-- ============================================================================

/-- Exact integer merge of two online-softmax summary states `(m, l, o)` under base `base`.
    Rescales each child by `base^(m - m_i)` via exact common denominator exponent `e`. -/
def mergeState (base : Nat) (a b : OnlineState) : OnlineState :=
  if a.isEmpty then
    b
  else if b.isEmpty then
    a
  else
    let m  := max a.maxLogit b.maxLogit
    let da := (m - a.maxLogit).toNat
    let db := (m - b.maxLogit).toNat
    let ea := a.scaleExp + da
    let eb := b.scaleExp + db
    let e  := max ea eb
    let pa := e - ea
    let pb := e - eb
    let wa := base ^ pa
    let wb := base ^ pb
    { isEmpty  := false
      maxLogit := m
      scaleExp := e
      l        := a.l * wa + b.l * wb
      o        := a.o * Int.ofNat wa + b.o * Int.ofNat wb }

/-- Exact rescaling shift between two states (`0` if either child is empty). -/
def rescaleShift (a b : OnlineState) : Nat :=
  if a.isEmpty || b.isEmpty then 0 else (a.maxLogit - b.maxLogit).natAbs

/-- Unscaled integer exponent of the LSB of a non-empty state: `m - scaleExp`. -/
private def lsbExp (a : OnlineState) : Int :=
  a.maxLogit - Int.ofNat a.scaleExp

/-- Fundamental invariant: `mergeState` preserves `isEmpty = false` on non-empty inputs. -/
private theorem mergeState_nonempty (base : Nat) (a b : OnlineState)
    (ha : a.isEmpty = false) (hb : b.isEmpty = false) :
    (mergeState base a b).isEmpty = false := by
  simp [mergeState, ha, hb]

/-- `mergeState` left identity (exact equality). -/
theorem mergeState_empty_left (base : Nat) (a : OnlineState) :
    mergeState base OnlineState.empty a = a := by
  simp [mergeState, OnlineState.empty]

/-- `mergeState` right identity (semantic equivalence under `StateEq`). -/
theorem mergeState_empty_right (base : Nat) (a : OnlineState) :
    StateEq base (mergeState base a OnlineState.empty) a := by
  unfold mergeState OnlineState.empty
  by_cases ha : a.isEmpty
  · simp [ha, StateEq]
  · simp [ha, StateEq_refl]

/-- `mergeState` is unconditionally commutative (semantic equivalence under `StateEq`). -/
theorem mergeState_comm (base : Nat) (a b : OnlineState) :
    StateEq base (mergeState base a b) (mergeState base b a) := by
  by_cases ha : a.isEmpty
  · by_cases hb : b.isEmpty
    · simp [mergeState, ha, hb, StateEq]
    · simp [mergeState, ha, hb, StateEq_refl]
  · by_cases hb : b.isEmpty
    · simp [mergeState, ha, hb, StateEq_refl]
    · have haf : a.isEmpty = false := by cases h : a.isEmpty <;> simp_all
      have hbf : b.isEmpty = false := by cases h : b.isEmpty <;> simp_all
      unfold mergeState
      simp only [haf, hbf, Bool.false_eq_true, ↓reduceIte, StateEq]
      have hmax : max a.maxLogit b.maxLogit = max b.maxLogit a.maxLogit :=
        Int.max_comm a.maxLogit b.maxLogit
      have he :
          max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
              (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) =
          max (b.scaleExp + (max b.maxLogit a.maxLogit - b.maxLogit).toNat)
              (a.scaleExp + (max b.maxLogit a.maxLogit - a.maxLogit).toNat) := by
        rw [hmax, Nat.max_comm]
      refine ⟨True.intro, hmax, ?_, ?_⟩
      · dsimp only
        rw [hmax, ← hmax]
        rw [he]
        rw [Nat.add_comm (a.l * _)]
        simp [hmax]
      · dsimp only
        rw [hmax, ← hmax]
        rw [he]
        rw [Int.add_comm (a.o * _)]
        simp [hmax]

/-- Exact characterization of a non-empty `mergeState` output scaled by any common
    exponent `E ≤ lsbExp a` and `E ≤ lsbExp b`. -/
private theorem mergeState_pad_add_eq (a b : OnlineState) (E : Int)
    (hEa : E ≤ lsbExp a) (hEb : E ≤ lsbExp b) :
    let m  := max a.maxLogit b.maxLogit
    let da := (m - a.maxLogit).toNat
    let db := (m - b.maxLogit).toNat
    let ea := a.scaleExp + da
    let eb := b.scaleExp + db
    let e  := max ea eb
    let er := (m - Int.ofNat e - E).toNat
    (e - ea) + er = (lsbExp a - E).toNat ∧
    (e - eb) + er = (lsbExp b - E).toNat := by
  unfold lsbExp at hEa hEb ⊢
  dsimp only
  simp only [Int.ofNat_eq_coe] at hEa hEb ⊢
  have hda : ((max a.maxLogit b.maxLogit - a.maxLogit).toNat : Int) =
             max a.maxLogit b.maxLogit - a.maxLogit :=
    Int.toNat_of_nonneg (by omega)
  have hdb : ((max a.maxLogit b.maxLogit - b.maxLogit).toNat : Int) =
             max a.maxLogit b.maxLogit - b.maxLogit :=
    Int.toNat_of_nonneg (by omega)
  have hle_a : a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat ≤
               max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
                   (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) :=
    Nat.le_max_left _ _
  have hle_b : b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat ≤
               max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
                   (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) :=
    Nat.le_max_right _ _
  have h_e_val :
      ((max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
            (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) : Nat) : Int) =
      max ((a.scaleExp : Int) + (max a.maxLogit b.maxLogit - a.maxLogit))
          ((b.scaleExp : Int) + (max a.maxLogit b.maxLogit - b.maxLogit)) := by
    by_cases hcmp :
        a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat ≤
        b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat
    · rw [Nat.max_eq_right hcmp, Int.natCast_add, hdb]
      have hcmp' : (a.scaleExp : Int) + (max a.maxLogit b.maxLogit - a.maxLogit) ≤
                   (b.scaleExp : Int) + (max a.maxLogit b.maxLogit - b.maxLogit) := by
        have h1 : ((a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat : Nat) : Int) ≤
                  ((b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat : Nat) : Int) :=
          Int.ofNat_le.mpr hcmp
        rw [Int.natCast_add, hda, Int.natCast_add, hdb] at h1
        exact h1
      rw [Int.max_eq_right hcmp']
    · rw [Nat.max_eq_left (by omega), Int.natCast_add, hda]
      have hcmp' : (b.scaleExp : Int) + (max a.maxLogit b.maxLogit - b.maxLogit) ≤
                   (a.scaleExp : Int) + (max a.maxLogit b.maxLogit - a.maxLogit) := by
        have h1 : ((b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat : Nat) : Int) ≤
                  ((a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat : Nat) : Int) :=
          Int.ofNat_le.mpr (by omega)
        rw [Int.natCast_add, hdb, Int.natCast_add, hda] at h1
        exact h1
      rw [Int.max_eq_left hcmp']
  have he_le : E ≤ max a.maxLogit b.maxLogit -
      ((max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
            (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) : Nat) : Int) := by
    rw [h_e_val]; omega
  have her : ((max a.maxLogit b.maxLogit -
      ((max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
            (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) : Nat) : Int) - E).toNat : Int) =
      max a.maxLogit b.maxLogit -
      ((max (a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat)
            (b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat) : Nat) : Int) - E :=
    Int.toNat_of_nonneg (by omega)
  constructor
  · apply Int.ofNat.inj
    have hsub := Int.ofNat_sub hle_a
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [Int.natCast_add, hsub, Int.natCast_add, hda, her,
        Int.toNat_of_nonneg (by omega : 0 ≤ a.maxLogit - (a.scaleExp : Int) - E)]
    omega
  · apply Int.ofNat.inj
    have hsub := Int.ofNat_sub hle_b
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [Int.natCast_add, hsub, Int.natCast_add, hdb, her,
        Int.toNat_of_nonneg (by omega : 0 ≤ b.maxLogit - (b.scaleExp : Int) - E)]
    omega

private theorem mergeState_scaled_l (base : Nat) (a b : OnlineState)
    (ha : a.isEmpty = false) (hb : b.isEmpty = false)
    (E : Int) (hEa : E ≤ lsbExp a) (hEb : E ≤ lsbExp b) :
    let r := mergeState base a b
    r.l * base ^ (lsbExp r - E).toNat =
      a.l * base ^ (lsbExp a - E).toNat + b.l * base ^ (lsbExp b - E).toNat := by
  have ⟨hpa_add, hpb_add⟩ := mergeState_pad_add_eq a b E hEa hEb
  dsimp only [mergeState, lsbExp] at hpa_add hpb_add ⊢
  simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
  have aux_nat : ∀ (la lb : Nat) (pa pb er ka kb : Nat),
      pa + er = ka → pb + er = kb →
      (la * base ^ pa + lb * base ^ pb) * base ^ er = la * base ^ ka + lb * base ^ kb := by
    intro la lb pa pb er ka kb h1 h2
    calc
      (la * base ^ pa + lb * base ^ pb) * base ^ er
          = la * base ^ pa * base ^ er + lb * base ^ pb * base ^ er := Nat.add_mul _ _ _
      _ = la * (base ^ pa * base ^ er) + lb * (base ^ pb * base ^ er) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = la * base ^ (pa + er) + lb * base ^ (pb + er) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ = la * base ^ ka + lb * base ^ kb := by rw [h1, h2]
  exact aux_nat a.l b.l _ _ _ _ _ hpa_add hpb_add

private theorem mergeState_scaled_o (base : Nat) (a b : OnlineState)
    (ha : a.isEmpty = false) (hb : b.isEmpty = false)
    (E : Int) (hEa : E ≤ lsbExp a) (hEb : E ≤ lsbExp b) :
    let r := mergeState base a b
    r.o * Int.ofNat (base ^ (lsbExp r - E).toNat) =
      a.o * Int.ofNat (base ^ (lsbExp a - E).toNat) +
      b.o * Int.ofNat (base ^ (lsbExp b - E).toNat) := by
  have ⟨hpa_add, hpb_add⟩ := mergeState_pad_add_eq a b E hEa hEb
  dsimp only [mergeState, lsbExp] at hpa_add hpb_add ⊢
  simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
  have aux_int : ∀ (oa ob : Int) (pa pb er ka kb : Nat),
      pa + er = ka → pb + er = kb →
      (oa * Int.ofNat (base ^ pa) + ob * Int.ofNat (base ^ pb)) * Int.ofNat (base ^ er) =
      oa * Int.ofNat (base ^ ka) + ob * Int.ofNat (base ^ kb) := by
    intro oa ob pa pb er ka kb h1 h2
    calc
      (oa * Int.ofNat (base ^ pa) + ob * Int.ofNat (base ^ pb)) * Int.ofNat (base ^ er)
          = oa * Int.ofNat (base ^ pa) * Int.ofNat (base ^ er) +
            ob * Int.ofNat (base ^ pb) * Int.ofNat (base ^ er) := Int.add_mul _ _ _
      _ = oa * (Int.ofNat (base ^ pa) * Int.ofNat (base ^ er)) +
          ob * (Int.ofNat (base ^ pb) * Int.ofNat (base ^ er)) := by
            rw [Int.mul_assoc, Int.mul_assoc]
      _ = oa * Int.ofNat (base ^ pa * base ^ er) + ob * Int.ofNat (base ^ pb * base ^ er) := by
            simp only [Int.ofNat_eq_coe, ← Int.natCast_mul]
      _ = oa * Int.ofNat (base ^ (pa + er)) + ob * Int.ofNat (base ^ (pb + er)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ = oa * Int.ofNat (base ^ ka) + ob * Int.ofNat (base ^ kb) := by rw [h1, h2]
  exact aux_int a.o b.o _ _ _ _ _ hpa_add hpb_add

/-- LSB exponent invariant for non-empty merges. -/
private theorem lsbExp_merge (base : Nat) (a b : OnlineState)
    (ha : a.isEmpty = false) (hb : b.isEmpty = false) :
    lsbExp (mergeState base a b) = min (lsbExp a) (lsbExp b) := by
  dsimp only [mergeState, lsbExp]
  simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_coe]
  have hda : ((max a.maxLogit b.maxLogit - a.maxLogit).toNat : Int) =
             max a.maxLogit b.maxLogit - a.maxLogit := Int.toNat_of_nonneg (by omega)
  have hdb : ((max a.maxLogit b.maxLogit - b.maxLogit).toNat : Int) =
             max a.maxLogit b.maxLogit - b.maxLogit := Int.toNat_of_nonneg (by omega)
  have hea : ((a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat : Nat) : Int) =
             (a.scaleExp : Int) + (max a.maxLogit b.maxLogit - a.maxLogit) := by
    rw [Int.natCast_add, hda]
  have heb : ((b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat : Nat) : Int) =
             (b.scaleExp : Int) + (max a.maxLogit b.maxLogit - b.maxLogit) := by
    rw [Int.natCast_add, hdb]
  by_cases hcmp :
      a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat ≤
      b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat
  · rw [Nat.max_eq_right hcmp, heb]
    have h1 : ((a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat : Nat) : Int) ≤
              ((b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat : Nat) : Int) :=
      Int.ofNat_le.mpr hcmp
    rw [hea, heb] at h1
    omega
  · rw [Nat.max_eq_left (by omega), hea]
    have h1 : ((b.scaleExp + (max a.maxLogit b.maxLogit - b.maxLogit).toNat : Nat) : Int) ≤
              ((a.scaleExp + (max a.maxLogit b.maxLogit - a.maxLogit).toNat : Nat) : Int) :=
      Int.ofNat_le.mpr (by omega)
    rw [hea, heb] at h1
    omega

/-- Equal `maxLogit` and equal `lsbExp` implies equal `scaleExp`. -/
private theorem scaleExp_eq_of_max_lsb {x y : OnlineState}
    (hm : x.maxLogit = y.maxLogit) (hl : lsbExp x = lsbExp y) :
    x.scaleExp = y.scaleExp := by
  unfold lsbExp at hl
  simp only [Int.ofNat_eq_coe] at hl
  omega

/-- `mergeState` is unconditionally associative (semantic equivalence under `StateEq`). -/
theorem mergeState_assoc (base : Nat) (a b c : OnlineState) :
    StateEq base (mergeState base (mergeState base a b) c)
                 (mergeState base a (mergeState base b c)) := by
  by_cases ha : a.isEmpty
  · simp [mergeState, ha, StateEq_refl]
  · by_cases hb : b.isEmpty
    · simp [mergeState, ha, hb, StateEq_refl]
    · by_cases hc : c.isEmpty
      · simp [mergeState, ha, hb, hc, StateEq_refl]
      · have haf : a.isEmpty = false := by cases h : a.isEmpty <;> simp_all
        have hbf : b.isEmpty = false := by cases h : b.isEmpty <;> simp_all
        have hcf : c.isEmpty = false := by cases h : c.isEmpty <;> simp_all
        let ab := mergeState base a b
        let bc := mergeState base b c
        let lhs := mergeState base ab c
        let rhs := mergeState base a bc
        have habf : ab.isEmpty = false := mergeState_nonempty base a b haf hbf
        have hbcf : bc.isEmpty = false := mergeState_nonempty base b c hbf hcf
        have hlhsf : lhs.isEmpty = false := mergeState_nonempty base ab c habf hcf
        have hrhsf : rhs.isEmpty = false := mergeState_nonempty base a bc haf hbcf
        have hm_lhs : lhs.maxLogit = max (max a.maxLogit b.maxLogit) c.maxLogit := by
          simp [lhs, ab, mergeState, haf, hbf, hcf]
        have hm_rhs : rhs.maxLogit = max a.maxLogit (max b.maxLogit c.maxLogit) := by
          simp [rhs, bc, mergeState, haf, hbf, hcf]
        have hm : lhs.maxLogit = rhs.maxLogit := by
          rw [hm_lhs, hm_rhs]; omega
        have he_lhs : lsbExp lhs = min (min (lsbExp a) (lsbExp b)) (lsbExp c) := by
          rw [show lsbExp lhs = min (lsbExp ab) (lsbExp c) from lsbExp_merge base ab c habf hcf]
          rw [show lsbExp ab = min (lsbExp a) (lsbExp b) from lsbExp_merge base a b haf hbf]
        have he_rhs : lsbExp rhs = min (lsbExp a) (min (lsbExp b) (lsbExp c)) := by
          rw [show lsbExp rhs = min (lsbExp a) (lsbExp bc) from lsbExp_merge base a bc haf hbcf]
          rw [show lsbExp bc = min (lsbExp b) (lsbExp c) from lsbExp_merge base b c hbf hcf]
        have hlsb : lsbExp lhs = lsbExp rhs := by
          rw [he_lhs, he_rhs]; omega
        have hsc : lhs.scaleExp = rhs.scaleExp := scaleExp_eq_of_max_lsb hm hlsb
        let E := lsbExp lhs
        have hEa : E ≤ lsbExp a := by omega
        have hEb : E ≤ lsbExp b := by omega
        have hEc : E ≤ lsbExp c := by omega
        have hEab : E ≤ lsbExp ab := by
          rw [show lsbExp ab = min (lsbExp a) (lsbExp b) from lsbExp_merge base a b haf hbf]; omega
        have hEbc : E ≤ lsbExp bc := by
          rw [show lsbExp bc = min (lsbExp b) (lsbExp c) from lsbExp_merge base b c hbf hcf]; omega
        have h_l_eq : lhs.l = rhs.l := by
          have hl1 := mergeState_scaled_l base ab c habf hcf E hEab hEc
          have hl2 := mergeState_scaled_l base a b haf hbf E hEa hEb
          have hr1 := mergeState_scaled_l base a bc haf hbcf E hEa hEbc
          have hr2 := mergeState_scaled_l base b c hbf hcf E hEb hEc
          have hsub_l : (lsbExp lhs - E).toNat = 0 := by omega
          have hsub_r : (lsbExp rhs - E).toNat = 0 := by omega
          change lhs.l * base ^ (lsbExp lhs - E).toNat =
                 ab.l * base ^ (lsbExp ab - E).toNat + c.l * base ^ (lsbExp c - E).toNat at hl1
          change ab.l * base ^ (lsbExp ab - E).toNat =
                 a.l * base ^ (lsbExp a - E).toNat + b.l * base ^ (lsbExp b - E).toNat at hl2
          change rhs.l * base ^ (lsbExp rhs - E).toNat =
                 a.l * base ^ (lsbExp a - E).toNat + bc.l * base ^ (lsbExp bc - E).toNat at hr1
          change bc.l * base ^ (lsbExp bc - E).toNat =
                 b.l * base ^ (lsbExp b - E).toNat + c.l * base ^ (lsbExp c - E).toNat at hr2
          rw [hsub_l] at hl1
          rw [hsub_r] at hr1
          simp only [Nat.pow_zero, Nat.mul_one] at hl1 hr1
          rw [hl1, hl2, hr1, hr2, Nat.add_assoc]
        have h_o_eq : lhs.o = rhs.o := by
          have ho1 := mergeState_scaled_o base ab c habf hcf E hEab hEc
          have ho2 := mergeState_scaled_o base a b haf hbf E hEa hEb
          have hr1 := mergeState_scaled_o base a bc haf hbcf E hEa hEbc
          have hr2 := mergeState_scaled_o base b c hbf hcf E hEb hEc
          have hsub_l : (lsbExp lhs - E).toNat = 0 := by omega
          have hsub_r : (lsbExp rhs - E).toNat = 0 := by omega
          change lhs.o * Int.ofNat (base ^ (lsbExp lhs - E).toNat) =
                 ab.o * Int.ofNat (base ^ (lsbExp ab - E).toNat) +
                 c.o * Int.ofNat (base ^ (lsbExp c - E).toNat) at ho1
          change ab.o * Int.ofNat (base ^ (lsbExp ab - E).toNat) =
                 a.o * Int.ofNat (base ^ (lsbExp a - E).toNat) +
                 b.o * Int.ofNat (base ^ (lsbExp b - E).toNat) at ho2
          change rhs.o * Int.ofNat (base ^ (lsbExp rhs - E).toNat) =
                 a.o * Int.ofNat (base ^ (lsbExp a - E).toNat) +
                 bc.o * Int.ofNat (base ^ (lsbExp bc - E).toNat) at hr1
          change bc.o * Int.ofNat (base ^ (lsbExp bc - E).toNat) =
                 b.o * Int.ofNat (base ^ (lsbExp b - E).toNat) +
                 c.o * Int.ofNat (base ^ (lsbExp c - E).toNat) at hr2
          rw [hsub_l] at ho1
          rw [hsub_r] at hr1
          simp only [Nat.pow_zero, show Int.ofNat 1 = (1 : Int) from rfl, Int.mul_one] at ho1 hr1
          rw [ho1, ho2, hr1, hr2, Int.add_assoc]
        unfold StateEq
        change (if lhs.isEmpty then rhs.isEmpty = true else
          rhs.isEmpty = false ∧ lhs.maxLogit = rhs.maxLogit ∧
          lhs.l * base ^ rhs.scaleExp = rhs.l * base ^ lhs.scaleExp ∧
          lhs.o * Int.ofNat (base ^ rhs.scaleExp) = rhs.o * Int.ofNat (base ^ lhs.scaleExp))
        simp only [hlhsf, hrhsf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, hm, by rw [h_l_eq, hsc], by rw [h_o_eq, hsc]⟩

/-- Congruence of `mergeState` with respect to `StateEq` (for `base > 0`). -/
theorem mergeState_congr {base : Nat} (hb_pos : 0 < base)
    {a a' b b' : OnlineState}
    (ha : StateEq base a a') (hb : StateEq base b b') :
    StateEq base (mergeState base a b) (mergeState base a' b') := by
  by_cases hae : a.isEmpty
  · have hae' : a'.isEmpty = true := by unfold StateEq at ha; simpa [hae] using ha
    simp [mergeState, hae, hae', hb]
  · have haf : a.isEmpty = false := by cases h : a.isEmpty <;> simp_all
    unfold StateEq at ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte] at ha
    rcases ha with ⟨haf', hma, hla, hoa⟩
    by_cases hbe : b.isEmpty
    · have hbe' : b'.isEmpty = true := by unfold StateEq at hb; simpa [hbe] using hb
      unfold mergeState StateEq
      simp only [haf, haf', hbe, hbe', Bool.false_eq_true, ↓reduceIte]
      exact ⟨True.intro, hma, hla, hoa⟩
    · have hbf : b.isEmpty = false := by cases h : b.isEmpty <;> simp_all
      unfold StateEq at hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hb
      rcases hb with ⟨hbf', hmb, hlb, hob⟩
      let r1 := mergeState base a b
      let r2 := mergeState base a' b'
      have hr1f : r1.isEmpty = false := mergeState_nonempty base a b haf hbf
      have hr2f : r2.isEmpty = false := mergeState_nonempty base a' b' haf' hbf'
      have hmr1 : r1.maxLogit = max a.maxLogit b.maxLogit := by simp [r1, mergeState, haf, hbf]
      have hmr2 : r2.maxLogit = max a'.maxLogit b'.maxLogit := by simp [r2, mergeState, haf', hbf']
      have hm : r1.maxLogit = r2.maxLogit := by rw [hmr1, hmr2, hma, hmb]
      let E := min (min (lsbExp a) (lsbExp a')) (min (lsbExp b) (lsbExp b'))
      have hEa : E ≤ lsbExp a := by omega
      have hEa' : E ≤ lsbExp a' := by omega
      have hEb : E ≤ lsbExp b := by omega
      have hEb' : E ≤ lsbExp b' := by omega
      have hlr1 : lsbExp r1 = min (lsbExp a) (lsbExp b) := lsbExp_merge base a b haf hbf
      have hlr2 : lsbExp r2 = min (lsbExp a') (lsbExp b') := lsbExp_merge base a' b' haf' hbf'
      have hpa_eq : ∀ (x y : OnlineState), x.maxLogit = y.maxLogit →
          E ≤ lsbExp x → E ≤ lsbExp y →
          x.l * base ^ y.scaleExp = y.l * base ^ x.scaleExp →
          x.l * base ^ (lsbExp x - E).toNat = y.l * base ^ (lsbExp y - E).toNat := by
        intro x y hmxy hEx hEy hxy
        have h1 : (lsbExp x - E).toNat + x.scaleExp = (lsbExp y - E).toNat + y.scaleExp := by
          unfold lsbExp at hEx hEy ⊢
          simp only [Int.ofNat_eq_coe] at hEx hEy ⊢
          apply Int.ofNat.inj
          simp only [Int.ofNat_eq_coe]
          rw [Int.natCast_add, Int.natCast_add,
              Int.toNat_of_nonneg (by omega : 0 ≤ x.maxLogit - (x.scaleExp : Int) - E),
              Int.toNat_of_nonneg (by omega : 0 ≤ y.maxLogit - (y.scaleExp : Int) - E)]
          omega
        have hpos : 0 < base ^ (x.scaleExp + y.scaleExp) := pow_pos_of_pos hb_pos
        apply Nat.eq_of_mul_eq_mul_right hpos
        have aux_l : ∀ (lx ly : Nat) (sx sy kx ky : Nat),
            kx + sx = ky + sy →
            lx * base ^ sy = ly * base ^ sx →
            lx * base ^ kx * base ^ (sx + sy) = ly * base ^ ky * base ^ (sx + sy) := by
          intro lx ly sx sy kx ky hsum hrel
          have hpow : base ^ kx * base ^ sx = base ^ ky * base ^ sy := by
            rw [← Nat.pow_add, ← Nat.pow_add, hsum]
          have nat_mul4 : ∀ (p q r s : Nat), p * q * (r * s) = p * s * (q * r) := by
            intro p q r s; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [Nat.pow_add, nat_mul4, hrel, hpow,
              nat_mul4 ly (base ^ sx) (base ^ ky) (base ^ sy)]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        exact aux_l x.l y.l x.scaleExp y.scaleExp (lsbExp x - E).toNat (lsbExp y - E).toNat h1 hxy
      have hpo_eq : ∀ (x y : OnlineState), x.maxLogit = y.maxLogit →
          E ≤ lsbExp x → E ≤ lsbExp y →
          x.o * Int.ofNat (base ^ y.scaleExp) = y.o * Int.ofNat (base ^ x.scaleExp) →
          x.o * Int.ofNat (base ^ (lsbExp x - E).toNat) =
          y.o * Int.ofNat (base ^ (lsbExp y - E).toNat) := by
        intro x y hmxy hEx hEy hxy
        have h1 : (lsbExp x - E).toNat + x.scaleExp = (lsbExp y - E).toNat + y.scaleExp := by
          unfold lsbExp at hEx hEy ⊢
          simp only [Int.ofNat_eq_coe] at hEx hEy ⊢
          apply Int.ofNat.inj
          simp only [Int.ofNat_eq_coe]
          rw [Int.natCast_add, Int.natCast_add,
              Int.toNat_of_nonneg (by omega : 0 ≤ x.maxLogit - (x.scaleExp : Int) - E),
              Int.toNat_of_nonneg (by omega : 0 ≤ y.maxLogit - (y.scaleExp : Int) - E)]
          omega
        have hpos : Int.ofNat (base ^ (x.scaleExp + y.scaleExp)) ≠ 0 := ofNat_pow_ne_zero hb_pos
        apply Int.eq_of_mul_eq_mul_right hpos
        have aux_o : ∀ (ox oy : Int) (sx sy kx ky : Nat),
            kx + sx = ky + sy →
            ox * Int.ofNat (base ^ sy) = oy * Int.ofNat (base ^ sx) →
            ox * Int.ofNat (base ^ kx) * Int.ofNat (base ^ (sx + sy)) =
            oy * Int.ofNat (base ^ ky) * Int.ofNat (base ^ (sx + sy)) := by
          intro ox oy sx sy kx ky hsum hrel
          have hpow : base ^ kx * base ^ sx = base ^ ky * base ^ sy := by
            rw [← Nat.pow_add, ← Nat.pow_add, hsum]
          have int_mul4 : ∀ (p q r s : Int), p * q * (r * s) = p * s * (q * r) := by
            intro p q r s; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          simp only [Int.ofNat_eq_coe] at hrel ⊢
          rw [Nat.pow_add, Int.natCast_mul, int_mul4, hrel,
              ← Int.natCast_mul, hpow, Int.natCast_mul,
              int_mul4 oy (↑(base ^ sx)) (↑(base ^ ky)) (↑(base ^ sy))]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        exact aux_o x.o y.o x.scaleExp y.scaleExp (lsbExp x - E).toNat (lsbExp y - E).toNat h1 hxy
      have he12 : (lsbExp r1 - E).toNat + r1.scaleExp = (lsbExp r2 - E).toNat + r2.scaleExp := by
        have h1_nn : 0 ≤ lsbExp r1 - E := by omega
        have h2_nn : 0 ≤ lsbExp r2 - E := by omega
        have hl1 : lsbExp r1 = r1.maxLogit - (r1.scaleExp : Int) := rfl
        have hl2 : lsbExp r2 = r2.maxLogit - (r2.scaleExp : Int) := rfl
        apply Int.ofNat.inj
        simp only [Int.ofNat_eq_coe]
        rw [Int.natCast_add, Int.natCast_add,
            Int.toNat_of_nonneg h1_nn, Int.toNat_of_nonneg h2_nn]
        omega
      let k1 := (lsbExp r1 - E).toNat
      let k2 := (lsbExp r2 - E).toNat
      have h_l_cancel : r1.l * base ^ r2.scaleExp = r2.l * base ^ r1.scaleExp := by
        have hs1 := mergeState_scaled_l base a b haf hbf E hEa hEb
        have hs2 := mergeState_scaled_l base a' b' haf' hbf' E hEa' hEb'
        have ha_s := hpa_eq a a' hma hEa hEa' hla
        have hb_s := hpa_eq b b' hmb hEb hEb' hlb
        have hcommon : r1.l * base ^ k1 = r2.l * base ^ k2 := by
          change r1.l * base ^ k1 = a.l * base ^ (lsbExp a - E).toNat + b.l * base ^ (lsbExp b - E).toNat at hs1
          change r2.l * base ^ k2 = a'.l * base ^ (lsbExp a' - E).toNat + b'.l * base ^ (lsbExp b' - E).toNat at hs2
          rw [hs1, hs2, ha_s, hb_s]
        have hpos : 0 < base ^ (k1 + k2) := pow_pos_of_pos hb_pos
        apply Nat.eq_of_mul_eq_mul_right hpos
        have aux_l2 : ∀ (l1 l2 s1 s2 a1 a2 : Nat),
            a1 + s1 = a2 + s2 →
            l1 * base ^ a1 = l2 * base ^ a2 →
            l1 * base ^ s2 * base ^ (a1 + a2) = l2 * base ^ s1 * base ^ (a1 + a2) := by
          intro l1 l2 s1 s2 a1 a2 hsum hrel
          have hpow : base ^ a2 * base ^ s2 = base ^ a1 * base ^ s1 := by
            rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm a2 s2, Nat.add_comm a1 s1,
                Nat.add_comm s2 a2, Nat.add_comm s1 a1, hsum]
          have nat_mul4 : ∀ (p q r s : Nat), p * q * (r * s) = p * r * (s * q) := by
            intro p q r s; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [Nat.pow_add, nat_mul4, hrel, hpow]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        exact aux_l2 r1.l r2.l r1.scaleExp r2.scaleExp k1 k2 he12 hcommon
      have h_o_cancel :
          r1.o * Int.ofNat (base ^ r2.scaleExp) = r2.o * Int.ofNat (base ^ r1.scaleExp) := by
        have hs1 := mergeState_scaled_o base a b haf hbf E hEa hEb
        have hs2 := mergeState_scaled_o base a' b' haf' hbf' E hEa' hEb'
        have ha_s := hpo_eq a a' hma hEa hEa' hoa
        have hb_s := hpo_eq b b' hmb hEb hEb' hob
        have hcommon :
            r1.o * Int.ofNat (base ^ k1) = r2.o * Int.ofNat (base ^ k2) := by
          change r1.o * Int.ofNat (base ^ k1) =
            a.o * Int.ofNat (base ^ (lsbExp a - E).toNat) + b.o * Int.ofNat (base ^ (lsbExp b - E).toNat) at hs1
          change r2.o * Int.ofNat (base ^ k2) =
            a'.o * Int.ofNat (base ^ (lsbExp a' - E).toNat) + b'.o * Int.ofNat (base ^ (lsbExp b' - E).toNat) at hs2
          rw [hs1, hs2, ha_s, hb_s]
        have hpos : Int.ofNat (base ^ (k1 + k2)) ≠ 0 := ofNat_pow_ne_zero hb_pos
        apply Int.eq_of_mul_eq_mul_right hpos
        have aux_o2 : ∀ (o1 o2 : Int) (s1 s2 a1 a2 : Nat),
            a1 + s1 = a2 + s2 →
            o1 * Int.ofNat (base ^ a1) = o2 * Int.ofNat (base ^ a2) →
            o1 * Int.ofNat (base ^ s2) * Int.ofNat (base ^ (a1 + a2)) =
            o2 * Int.ofNat (base ^ s1) * Int.ofNat (base ^ (a1 + a2)) := by
          intro o1 o2 s1 s2 a1 a2 hsum hrel
          have hpow : base ^ a2 * base ^ s2 = base ^ a1 * base ^ s1 := by
            rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm a2 s2, Nat.add_comm a1 s1,
                Nat.add_comm s2 a2, Nat.add_comm s1 a1, hsum]
          have int_mul4 : ∀ (p q r s : Int), p * q * (r * s) = p * r * (s * q) := by
            intro p q r s; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          simp only [Int.ofNat_eq_coe] at hrel ⊢
          rw [Nat.pow_add, Int.natCast_mul, int_mul4, hrel,
              ← Int.natCast_mul, hpow, Int.natCast_mul]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        exact aux_o2 r1.o r2.o r1.scaleExp r2.scaleExp k1 k2 he12 hcommon
      unfold StateEq
      change (if r1.isEmpty then r2.isEmpty = true else
        r2.isEmpty = false ∧ r1.maxLogit = r2.maxLogit ∧
        r1.l * base ^ r2.scaleExp = r2.l * base ^ r1.scaleExp ∧
        r1.o * Int.ofNat (base ^ r2.scaleExp) = r2.o * Int.ofNat (base ^ r1.scaleExp))
      simp only [hr1f, hr2f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨True.intro, hm, h_l_cancel, h_o_cancel⟩

-- ============================================================================
-- List folding invariance under permutations (zero Mathlib)
-- ============================================================================

/-- Fold a list of online-softmax states using `mergeState base`. -/
def foldMerge (base : Nat) (states : List OnlineState) : OnlineState :=
  states.foldl (mergeState base) OnlineState.empty

private theorem foldl_merge_shift {base : Nat} (hb_pos : 0 < base)
    (init : OnlineState) (xs : List OnlineState) :
    StateEq base (xs.foldl (mergeState base) init)
                 (mergeState base init (xs.foldl (mergeState base) OnlineState.empty)) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    exact StateEq_symm base (mergeState_empty_right base init)
  | cons x rest ih =>
    simp only [List.foldl_cons, mergeState_empty_left]
    have h1 := ih (mergeState base init x)
    have h2 := ih x
    have h3 : StateEq base
        (mergeState base (mergeState base init x) (rest.foldl (mergeState base) OnlineState.empty))
        (mergeState base init (mergeState base x (rest.foldl (mergeState base) OnlineState.empty))) :=
      mergeState_assoc base init x _
    have h4 : StateEq base
        (mergeState base init (mergeState base x (rest.foldl (mergeState base) OnlineState.empty)))
        (mergeState base init (rest.foldl (mergeState base) x)) :=
      mergeState_congr hb_pos (StateEq_refl base init) (StateEq_symm base h2)
    exact StateEq_trans hb_pos h1 (StateEq_trans hb_pos h3 h4)

theorem foldMerge_append {base : Nat} (hb_pos : 0 < base)
    (xs ys : List OnlineState) :
    StateEq base (foldMerge base (xs ++ ys))
                 (mergeState base (foldMerge base xs) (foldMerge base ys)) := by
  unfold foldMerge
  rw [List.foldl_append]
  exact foldl_merge_shift hb_pos _ ys

theorem foldMerge_perm {base : Nat} (hb_pos : 0 < base)
    {xs ys : List OnlineState} (h : xs.Perm ys) :
    StateEq base (foldMerge base xs) (foldMerge base ys) := by
  induction h with
  | nil => exact StateEq_refl base _
  | @cons x l1 l2 _ ih =>
    have h1 := foldMerge_append hb_pos [x] l1
    have h2 := foldMerge_append hb_pos [x] l2
    simp only [List.singleton_append] at h1 h2
    have hmid := mergeState_congr hb_pos (StateEq_refl base (foldMerge base [x])) ih
    exact StateEq_trans hb_pos h1 (StateEq_trans hb_pos hmid (StateEq_symm base h2))
  | swap x y zs =>
    have h1 := foldMerge_append hb_pos [y, x] zs
    have h2 := foldMerge_append hb_pos [x, y] zs
    have hxy : StateEq base (foldMerge base [y, x]) (foldMerge base [x, y]) := by
      simp only [foldMerge, List.foldl_cons, List.foldl_nil, mergeState_empty_left]
      exact mergeState_comm base y x
    have hmid := mergeState_congr hb_pos hxy (StateEq_refl base (foldMerge base zs))
    simpa only [List.cons_append, List.nil_append] using
      StateEq_trans hb_pos h1 (StateEq_trans hb_pos hmid (StateEq_symm base h2))
  | trans _ _ ih1 ih2 => exact StateEq_trans hb_pos ih1 ih2

-- ============================================================================
-- Heterogeneous shard merging tree model (ML115)
-- ============================================================================

/-- Specification of one KV / attention shard in a heterogeneous merge problem. -/
structure ShardSpec where
  shardId  : Nat
  weight   : Nat
  deviceId : Nat
  state    : OnlineState
  deriving Repr, BEq, DecidableEq

/-- Specification of an **ML115** hierarchical online-softmax merging problem. -/
structure MergeTreeSpec where
  /-- Number of input shards `n`. -/
  numShards          : Nat
  /-- Exponential base (`≥ 2`, e.g. `2` for exact dyadic online-softmax model). -/
  base               : Nat
  /-- Heterogeneous shard descriptors (length `numShards`). -/
  shards             : List ShardSpec
  /-- Cross-device transfer penalty per unit shard weight (`0` if `src = dst`). -/
  crossShardPenalty  : Nat → Nat → Nat
  /-- Fixed cost charged per internal merge operation. -/
  mergeBaseCost      : Nat
  /-- Rescaling cost per unit exponent shift `|mL - mR|` during merge. -/
  rescaleCostPerUnit : Nat
  /-- Weight-proportional combine cost multiplying `wL + wR` at each merge. -/
  weightCostFactor   : Nat

/-- Binary hierarchical online-softmax reduction tree placed on heterogeneous devices. -/
inductive MergeTree where
  | leaf (shardIdx : Nat)
  | node (deviceId : Nat) (left right : MergeTree)
  deriving Repr, BEq, DecidableEq

/-- Ordered list of shard leaf indices visited by a merge tree. -/
def leavesOf : MergeTree → List Nat
  | .leaf i => [i]
  | .node _ l r => leavesOf l ++ leavesOf r

/-- Evaluation result of a merge tree node. -/
structure TreeEval where
  deviceId : Nat
  weight   : Nat
  cost     : Nat
  state    : OnlineState
  deriving Repr, BEq, DecidableEq

/-- Lookup shard descriptor safely (returns empty zero-weight shard if out of bounds). -/
def getShard (spec : MergeTreeSpec) (idx : Nat) : ShardSpec :=
  spec.shards.getD idx
    { shardId := idx, weight := 0, deviceId := 0, state := OnlineState.empty }

/-- Compute the transfer penalty incurred moving a child of `(srcDev, w)` to `dstDev`. -/
def transferCost (spec : MergeTreeSpec) (srcDev dstDev w : Nat) : Nat :=
  if srcDev == dstDev then 0 else spec.crossShardPenalty srcDev dstDev * w

/-- Evaluate a `MergeTree` bottom-up: device, total weight, exact total cost, and exact `(m,l,o)` state. -/
def evalTree (spec : MergeTreeSpec) : MergeTree → TreeEval
  | .leaf i =>
    let sh := getShard spec i
    { deviceId := sh.deviceId, weight := sh.weight, cost := 0, state := sh.state }
  | .node dev l r =>
    let el := evalTree spec l
    let er := evalTree spec r
    let xferL := transferCost spec el.deviceId dev el.weight
    let xferR := transferCost spec er.deviceId dev er.weight
    let shift := rescaleShift el.state er.state
    let mergeCost :=
      spec.mergeBaseCost +
      spec.rescaleCostPerUnit * shift +
      spec.weightCostFactor * (el.weight + er.weight)
    { deviceId := dev
      weight   := el.weight + er.weight
      cost     := el.cost + er.cost + xferL + xferR + mergeCost
      state    := mergeState spec.base el.state er.state }

/-- Reference sequential left-fold `(m, l, o)` state across shards `0..n-1`. -/
def referenceFoldState (spec : MergeTreeSpec) : OnlineState :=
  foldMerge spec.base ((List.range spec.numShards).map (fun i => (getShard spec i).state))

/-- Total weight of all input shards `0..n-1`. -/
def totalShardWeight (spec : MergeTreeSpec) : Nat :=
  ((List.range spec.numShards).map (fun i => (getShard spec i).weight)).sum

/-- Tree evaluation state equals `foldMerge` over the tree's leaf sequence. -/
theorem evalTree_state_eq_foldMerge {spec : MergeTreeSpec} (hb_pos : 0 < spec.base)
    (t : MergeTree) :
    StateEq spec.base (evalTree spec t).state
      (foldMerge spec.base ((leavesOf t).map (fun i => (getShard spec i).state))) := by
  induction t with
  | leaf i =>
    simp [evalTree, leavesOf, foldMerge, mergeState_empty_left, StateEq_refl]
  | node dev l r ihl ihr =>
    simp only [evalTree, leavesOf, List.map_append]
    have happ := foldMerge_append hb_pos
      ((leavesOf l).map (fun i => (getShard spec i).state))
      ((leavesOf r).map (fun i => (getShard spec i).state))
    have hcongr := mergeState_congr hb_pos ihl ihr
    exact StateEq_trans hb_pos hcongr (StateEq_symm spec.base happ)

private theorem nat_sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem nat_perm_sum_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y zs => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_count_eq_one {xs : List Nat} (hnd : xs.Nodup) {x : Nat} (hm : x ∈ xs) :
    xs.count x = 1 := by
  induction xs with
  | nil => simp at hm
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hm
    simp only [List.count_cons]
    rcases hm with hxa | hxr
    · subst hxa
      have hc0 : rest.count x = 0 := List.count_eq_zero.mpr hnd.1
      simp [hc0]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hxr)
      have hb : (a == x) = false := beq_false_of_ne (Ne.symm hne)
      rw [hb]
      simp [ih hnd.2 hxr]

/-- Tree evaluation weight equals the sum of shard weights across its leaves. -/
theorem evalTree_weight_eq_sum (spec : MergeTreeSpec) (t : MergeTree) :
    (evalTree spec t).weight = ((leavesOf t).map (fun i => (getShard spec i).weight)).sum := by
  induction t with
  | leaf i => simp [evalTree, leavesOf]
  | node dev l r ihl ihr =>
    simp [evalTree, leavesOf, List.map_append, nat_sum_append, ihl, ihr]

-- ============================================================================
-- Exact shard coverage check (bijection / permutation of 0..n-1)
-- ============================================================================

/-- Check whether every shard index `0..n-1` appears **exactly once** in `leaves`. -/
def isExactShardCover (n : Nat) (leaves : List Nat) : Bool :=
  (leaves.length == n) &&
  (List.range n).all (fun i => leaves.count i == 1)

theorem isExactShardCover_sound (n : Nat) (leaves : List Nat)
    (h : isExactShardCover n leaves = true) :
    leaves.length = n ∧ ∀ i, i < n → leaves.count i = 1 := by
  simp only [isExactShardCover, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  exact h

private theorem count_zero_of_out_of_range (n : Nat) (leaves : List Nat)
    (hlen : leaves.length = n)
    (hall : ∀ i, i < n → leaves.count i = 1) :
    ∀ x, n ≤ x → leaves.count x = 0 := by
  have hsum_range : ∀ k, k ≤ n → ((List.range k).map (fun i => leaves.count i)).sum = k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, nat_sum_append, ih (by omega)]
      simp [hall k hk]
  have hcount_filter : ∀ (xs : List Nat) (S : List Nat),
      S.Nodup → (xs.filter (fun y => S.elem y)).length = (S.map (fun i => xs.count i)).sum := by
    intro xs S hnd
    induction S with
    | nil => simp
    | cons a rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rw [← ih hnd.2]
      clear ih
      have hnot_a : rest.elem a = false := by
        cases hb : rest.elem a with
        | false => rfl
        | true => exact False.elim (hnd.1 (List.elem_iff.mp hb))
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        have hf_cons : ∀ (z : Nat), (a :: rest).elem z = ((z == a) || rest.elem z) := by
          intro z
          by_cases hza : z = a
          · subst hza; simp [List.elem_cons]
          · have hb : (z == a) = false := beq_false_of_ne hza
            simp [List.elem_cons, hza, hb]
        have hf_lhs : ((y :: ys).filter (fun z => (a :: rest).elem z)).length =
            (if ((y == a) || rest.elem y) then 1 else 0) +
            (ys.filter (fun z => (a :: rest).elem z)).length := by
          rw [List.filter_cons, hf_cons y]
          cases ((y == a) || rest.elem y) <;> simp [Nat.add_comm]
        have hf_rhs : ((y :: ys).filter (fun z => rest.elem z)).length =
            (if rest.elem y then 1 else 0) +
            (ys.filter (fun z => rest.elem z)).length := by
          rw [List.filter_cons]
          cases rest.elem y <;> simp [Nat.add_comm]
        rw [hf_lhs, hf_rhs, List.count_cons, ihy]
        by_cases hya : y = a
        · subst hya
          rw [hnot_a]
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
          omega
        · have hne : (y == a) = false := beq_false_of_ne hya
          have hne' : (a == y) = false := beq_false_of_ne (Ne.symm hya)
          simp [hne, hne']; omega
  have hnd_range : (List.range n).Nodup := List.nodup_range n
  have hfilt_len : (leaves.filter (fun y => (List.range n).elem y)).length = n := by
    rw [hcount_filter leaves (List.range n) hnd_range]
    exact hsum_range n (Nat.le_refl n)
  have hfilt_eq : leaves.filter (fun y => (List.range n).elem y) = leaves := by
    have haux : ∀ (xs : List Nat) (p : Nat → Bool),
        (xs.filter p).length = xs.length → xs.filter p = xs := by
      intro xs p hl
      induction xs with
      | nil => rfl
      | cons z zs ihz =>
        simp only [List.filter_cons] at hl ⊢
        cases hp : p z with
        | true =>
          simp only [hp, ↓reduceIte, List.length_cons] at hl ⊢
          congr 1
          exact ihz (by omega)
        | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hl
          have hle := List.length_filter_le p zs
          omega
    exact haux leaves _ (by rw [hfilt_len, hlen])
  intro x hx
  have hnot_in : x ∉ leaves := by
    intro hmem
    have hmem_f : x ∈ leaves.filter (fun y => (List.range n).elem y) := by
      rw [hfilt_eq]; exact hmem
    have hp := (List.mem_filter.mp hmem_f).2
    have hmr := List.elem_iff.mp hp
    have hlt := List.mem_range.mp hmr
    omega
  exact List.count_eq_zero.mpr hnot_in

/-- Any exact shard cover of `0..n-1` is a true `List.Perm` of `List.range n`. -/
theorem isExactShardCover_perm (n : Nat) (leaves : List Nat)
    (h : isExactShardCover n leaves = true) :
    leaves.Perm (List.range n) := by
  have ⟨hlen, hall⟩ := isExactShardCover_sound n leaves h
  have hout := count_zero_of_out_of_range n leaves hlen hall
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x < n
  · rw [hall x hx]
    exact (nodup_count_eq_one (List.nodup_range n) (List.mem_range.mpr hx)).symm
  · rw [hout x (by omega)]
    have hnot : x ∉ List.range n := by
      intro hm; exact hx (List.mem_range.mp hm)
    exact (List.count_eq_zero.mpr hnot).symm

-- ============================================================================
-- Main executable verifier & soundness theorem
-- ============================================================================

/-- Executable pure-core verifier for an **ML115** hierarchical online-softmax merge tree.
    Checks:
    1. non-empty valid spec (`numShards > 0`, `shards.length = numShards`, `base ≥ 2`),
    2. exact shard coverage (`leavesOf t` covers every shard `0..n-1` exactly once),
    3. exact cost equality `(evalTree spec t).cost = claimedCost`,
    4. exact online-softmax equivalence `StateEq spec.base (evalTree spec t).state claimedState`,
    5. explicit associativity/commutativity witness match against `referenceFoldState spec`. -/
def checkHierarchicalMerge
    (spec : MergeTreeSpec)
    (t : MergeTree)
    (claimedCost : Nat)
    (claimedState : OnlineState) : Bool :=
  let ev := evalTree spec t
  decide (0 < spec.numShards) &&
  decide (spec.shards.length = spec.numShards) &&
  decide (2 ≤ spec.base) &&
  isExactShardCover spec.numShards (leavesOf t) &&
  (ev.cost == claimedCost) &&
  stateEqBool spec.base ev.state claimedState &&
  stateEqBool spec.base ev.state (referenceFoldState spec)

/--
Main soundness theorem for `HierarchicalMerge`:
If `checkHierarchicalMerge spec t claimedCost claimedState = true`, then:
1. `0 < spec.numShards`, `spec.shards.length = spec.numShards`, and `2 ≤ spec.base`,
2. Exact shard coverage: `(leavesOf t).length = spec.numShards` and every shard `i < n`
   appears **exactly once** (zero dropped shards, zero duplicated shards),
3. `(leavesOf t).Perm (List.range spec.numShards)`,
4. Exact cost equality: `(evalTree spec t).cost = claimedCost`,
5. Exact weight conservation: `(evalTree spec t).weight = totalShardWeight spec`,
6. Exact online-softmax equivalence: `StateEq spec.base (evalTree spec t).state claimedState`
   AND `StateEq spec.base (evalTree spec t).state (referenceFoldState spec)`.
-/
theorem checkHierarchicalMerge_sound
    (spec : MergeTreeSpec)
    (t : MergeTree)
    (claimedCost : Nat)
    (claimedState : OnlineState)
    (h : checkHierarchicalMerge spec t claimedCost claimedState = true) :
    0 < spec.numShards ∧
    spec.shards.length = spec.numShards ∧
    2 ≤ spec.base ∧
    (leavesOf t).length = spec.numShards ∧
    (∀ i, i < spec.numShards → (leavesOf t).count i = 1) ∧
    (leavesOf t).Perm (List.range spec.numShards) ∧
    (evalTree spec t).cost = claimedCost ∧
    (evalTree spec t).weight = totalShardWeight spec ∧
    StateEq spec.base (evalTree spec t).state claimedState ∧
    StateEq spec.base (evalTree spec t).state (referenceFoldState spec) := by
  simp only [checkHierarchicalMerge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hn, hlen⟩, hb⟩, hcov⟩, hcost⟩, hst_c⟩, _⟩
  have hb_pos : 0 < spec.base := by omega
  have hcov_s := isExactShardCover_sound spec.numShards (leavesOf t) hcov
  have hperm : (leavesOf t).Perm (List.range spec.numShards) :=
    isExactShardCover_perm spec.numShards (leavesOf t) hcov
  have hweight : (evalTree spec t).weight = totalShardWeight spec := by
    rw [evalTree_weight_eq_sum]
    unfold totalShardWeight
    exact nat_perm_sum_eq (hperm.map (fun i => (getShard spec i).weight))
  have href : StateEq spec.base (evalTree spec t).state (referenceFoldState spec) := by
    have h1 := evalTree_state_eq_foldMerge hb_pos t
    have h2 : foldMerge spec.base ((leavesOf t).map (fun i => (getShard spec i).state)) |>
              (fun s => StateEq spec.base s (referenceFoldState spec)) := by
      unfold referenceFoldState
      exact foldMerge_perm hb_pos (hperm.map (fun i => (getShard spec i).state))
    exact StateEq_trans hb_pos h1 h2
  exact ⟨hn, hlen, hb, hcov_s.1, hcov_s.2, hperm, hcost, hweight,
    (stateEqBool_iff _ _ _).mp hst_c, href⟩

-- ============================================================================
-- Kernel-verified positive & negative ML115 smoke tests
-- ============================================================================

private def exPenalty (src dst : Nat) : Nat :=
  if src == dst then 0 else if (src < 2 && dst < 2) || (2 ≤ src && 2 ≤ dst) then 1 else 4

private def exShards : List ShardSpec :=
  [ { shardId := 0, weight := 4,  deviceId := 0, state := OnlineState.singleton 3 0 5 12 },
    { shardId := 1, weight := 6,  deviceId := 1, state := OnlineState.singleton 1 0 3 7 },
    { shardId := 2, weight := 12, deviceId := 2, state := OnlineState.singleton 4 0 2 9 },
    { shardId := 3, weight := 12, deviceId := 3, state := OnlineState.singleton 2 0 4 11 } ]

private def exSpec : MergeTreeSpec :=
  { numShards          := 4
    base               := 2
    shards             := exShards
    crossShardPenalty  := exPenalty
    mergeBaseCost      := 2
    rescaleCostPerUnit := 3
    weightCostFactor   := 1 }

/-- Naive sequential left-deep chain placed on device `0` (incurs expensive inter-rack transfers). -/
private def exNaiveTree : MergeTree :=
  .node 0 (.node 0 (.node 0 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)

/-- Locality-aware balanced hierarchical tree (merges `(0,1)` on dev `0`, `(2,3)` on dev `2`, then root on the heavier rack dev `2`). -/
private def exHierTree : MergeTree :=
  .node 2 (.node 0 (.leaf 0) (.leaf 1)) (.node 2 (.leaf 2) (.leaf 3))

/-- Exact merged `(m, l, o)` state for `exSpec` (expected reference). -/
private def exFinalState : OnlineState := (evalTree exSpec exNaiveTree).state

/-- Invalid tree dropping shard `3`. -/
private def exDroppedTree : MergeTree :=
  .node 0 (.leaf 0) (.node 1 (.leaf 1) (.leaf 2))

/-- Invalid tree duplicating shard `2` and dropping shard `3`. -/
private def exDupTree : MergeTree :=
  .node 0 (.node 0 (.leaf 0) (.leaf 1)) (.node 2 (.leaf 2) (.leaf 2))

/-- Corrupted claimed state (wrong `o` accumulator). -/
private def exCorruptedState : OnlineState :=
  { exFinalState with o := exFinalState.o + 1 }

theorem ex_naive_tree_verified :
    checkHierarchicalMerge exSpec exNaiveTree (evalTree exSpec exNaiveTree).cost exFinalState = true := by
  decide

theorem ex_hier_tree_verified :
    checkHierarchicalMerge exSpec exHierTree (evalTree exSpec exHierTree).cost exFinalState = true := by
  decide

theorem ex_hier_strictly_cheaper :
    (evalTree exSpec exHierTree).cost < (evalTree exSpec exNaiveTree).cost := by
  decide

theorem ex_dropped_shard_rejected :
    checkHierarchicalMerge exSpec exDroppedTree (evalTree exSpec exDroppedTree).cost exFinalState = false := by
  decide

theorem ex_duplicate_shard_rejected :
    checkHierarchicalMerge exSpec exDupTree (evalTree exSpec exDupTree).cost exFinalState = false := by
  decide

theorem ex_wrong_cost_rejected :
    checkHierarchicalMerge exSpec exHierTree ((evalTree exSpec exHierTree).cost - 1) exFinalState = false := by
  decide

theorem ex_corrupted_state_rejected :
    checkHierarchicalMerge exSpec exHierTree (evalTree exSpec exHierTree).cost exCorruptedState = false := by
  decide

end RaceToZero.Families.HierarchicalMerge
