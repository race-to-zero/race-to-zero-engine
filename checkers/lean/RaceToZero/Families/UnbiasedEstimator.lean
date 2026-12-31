-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Finite Exact Rational Unbiased Estimators (`UnbiasedEstimator`)

**STRICT SCOPE WARNING:**
This module proves **finite discrete exact rational normalisation, exact coordinate-wise
unbiasedness, exact second-moment / trace variance bounds, and charged expected work bounds**
for sampled gradient estimators (including Horvitz-Thompson, stratified sampling without
replacement, and control-variate estimators).
It **NEVER** proves floating-point rounding accuracy, Monte Carlo concentration bounds,
infinite-support measurability, or end-to-end training convergence.

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only).
-/

namespace RaceToZero.Families.UnbiasedEstimator

-- ============================================================================
-- Exact rational arithmetic over `Q := { num : Int, den : Nat }` with `den > 0`
-- ============================================================================

/-- Exact rational number represented as `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving Repr

namespace Q

/-- Canonical zero `0 / 1`. -/
def zero : Q := { num := 0, den := 1, den_pos := by decide }

/-- Canonical one `1 / 1`. -/
def one : Q := { num := 1, den := 1, den_pos := by decide }

/-- Embed an integer `z` as `z / 1`. -/
def ofInt (z : Int) : Q := { num := z, den := 1, den_pos := by decide }

/-- Embed a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : Q := { num := Int.ofNat n, den := 1, den_pos := by decide }

/-- Exact negation. -/
def neg (a : Q) : Q :=
  { num := -a.num, den := a.den, den_pos := a.den_pos }

/-- Exact addition. -/
def add (a b : Q) : Q :=
  { num := a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact subtraction. -/
def sub (a b : Q) : Q :=
  { num := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact multiplication. -/
def mul (a b : Q) : Q :=
  { num := a.num * b.num
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact division by a strictly positive rational. -/
def divPos (a b : Q) (hb : b.num > 0) : Q :=
  { num := a.num * Int.ofNat b.den
    den := a.den * b.num.toNat
    den_pos := Nat.mul_pos a.den_pos (by omega) }

/-- Exact square `a * a`. -/
def sq (a : Q) : Q := mul a a

/-- Boolean equality test `a.num * b.den == b.num * a.den`. -/
def eq (a b : Q) : Bool :=
  a.num * Int.ofNat b.den == b.num * Int.ofNat a.den

/-- Propositional exact equality `a.num * b.den = b.num * a.den`. -/
def Eq (a b : Q) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/-- Boolean ordering test `a <= b`. -/
def le (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

/-- Propositional exact ordering `a <= b`. -/
def Le (a b : Q) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

/-- Boolean strict ordering test `a < b`. -/
def lt (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

/-- Propositional strict ordering `a < b`. -/
def Lt (a b : Q) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

/-- Exact sum of a list of rationals. -/
def sum : List Q → Q
  | [] => zero
  | x :: xs => add x (sum xs)

theorem eq_iff (a b : Q) : eq a b = true ↔ Eq a b := by
  simp [eq, Eq]

theorem le_iff (a b : Q) : le a b = true ↔ Le a b := by
  simp [le, Le]

theorem lt_iff (a b : Q) : lt a b = true ↔ Lt a b := by
  simp [lt, Lt]

theorem lt_imp_le {a b : Q} (h : Lt a b) : Le a b := by
  unfold Lt at h
  unfold Le
  omega

theorem eq_refl (a : Q) : Eq a a := rfl

theorem eq_symm {a b : Q} (h : Eq a b) : Eq b a := h.symm

private theorem int_mul_right_cancel {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  exact Int.eq_of_mul_eq_mul_right hz h

private theorem ofNat_pos_ne_zero {n : Nat} (hn : n > 0) : Int.ofNat n ≠ 0 := by
  intro h
  have : n = 0 := Int.ofNat.inj h
  omega

private theorem ofNat_pos_gt_zero {n : Nat} (hn : n > 0) : (0 : Int) < Int.ofNat n := by
  exact Int.ofNat_lt.mpr hn

theorem eq_trans {a b c : Q} (hab : Eq a b) (hbc : Eq b c) : Eq a c := by
  unfold Eq at hab hbc ⊢
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den =
            b.num * Int.ofNat a.den * Int.ofNat c.den := congrArg (· * Int.ofNat c.den) hab
  have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den =
            c.num * Int.ofNat b.den * Int.ofNat a.den := congrArg (· * Int.ofNat a.den) hbc
  have hmid : b.num * Int.ofNat a.den * Int.ofNat c.den =
              b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
  have h3 : a.num * Int.ofNat b.den * Int.ofNat c.den =
            c.num * Int.ofNat b.den * Int.ofNat a.den := h1.trans (hmid.trans h2)
  have hlhs : a.num * Int.ofNat b.den * Int.ofNat c.den =
              (a.num * Int.ofNat c.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den), ← Int.mul_assoc]
  have hrhs : c.num * Int.ofNat b.den * Int.ofNat a.den =
              (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
  exact int_mul_right_cancel (ofNat_pos_ne_zero b.den_pos) (hlhs.symm.trans (h3.trans hrhs))

theorem le_refl (a : Q) : Le a a := Int.le_refl _

theorem le_of_eq {a b : Q} (h : Eq a b) : Le a b := by
  unfold Eq at h
  unfold Le
  omega

theorem add_zero_eq (a : Q) : Eq (add a zero) a := by
  unfold Eq add zero
  simp

theorem zero_add_eq (a : Q) : Eq (add zero a) a := by
  unfold Eq add zero
  simp

theorem add_comm_eq (a b : Q) : Eq (add a b) (add b a) := by
  unfold Eq add
  dsimp only
  rw [Nat.mul_comm b.den a.den, Int.add_comm]

theorem mul_comm_eq (a b : Q) : Eq (mul a b) (mul b a) := by
  unfold Eq mul
  dsimp only
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem sub_self_eq_zero (a : Q) : Eq (sub a a) zero := by
  unfold Eq sub zero
  simp

private theorem ofNat_mul_int (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n :=
  (Int.ofNat_mul m n).symm

theorem sq_nonneg (a : Q) : Le zero (sq a) := by
  unfold Le zero sq mul
  dsimp only
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
  cases a.num with
  | ofNat n =>
    have : Int.ofNat n * Int.ofNat n = Int.ofNat (n * n) := (ofNat_mul_int n n).symm
    rw [this]
    exact Int.ofNat_nonneg _
  | negSucc n =>
    have hneg : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_eq, Int.neg_mul_neg, Int.ofNat_mul]
    rw [hneg]
    exact Int.ofNat_nonneg _

theorem ofNat_mul_pos {a b : Nat} (ha : a > 0) (hb : b > 0) :
    (0 : Int) < Int.ofNat (a * b) :=
  ofNat_pos_gt_zero (Nat.mul_pos ha hb)

theorem divPos_mul_cancel (a b : Q) (hb : b.num > 0) :
    Eq (mul b (divPos a b hb)) a := by
  unfold Eq mul divPos
  dsimp only
  have hbn : Int.ofNat b.num.toNat = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb)
  have h1 : b.num * (a.num * Int.ofNat b.den) * Int.ofNat a.den =
            a.num * (Int.ofNat b.den * (Int.ofNat a.den * b.num)) := by
    rw [Int.mul_comm b.num (a.num * Int.ofNat b.den)]
    rw [Int.mul_assoc (a.num * Int.ofNat b.den) b.num (Int.ofNat a.den)]
    rw [Int.mul_comm b.num (Int.ofNat a.den)]
    rw [Int.mul_assoc a.num (Int.ofNat b.den) (Int.ofNat a.den * b.num)]
  have h2 : Int.ofNat (b.den * (a.den * b.num.toNat)) =
            Int.ofNat b.den * (Int.ofNat a.den * b.num) := by
    rw [ofNat_mul_int, ofNat_mul_int, hbn]
  rw [h2, h1]

theorem eq_congr_add_left {a b c : Q} (h : Eq a b) : Eq (add a c) (add b c) := by
  unfold Eq at h ⊢
  unfold add
  dsimp only
  have h1 : (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat c.den) =
            (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat c.den) :=
    congrArg (· * (Int.ofNat c.den * Int.ofNat c.den)) h
  have hmul_b : Int.ofNat (b.den * c.den) = Int.ofNat b.den * Int.ofNat c.den :=
    (Int.ofNat_mul b.den c.den).symm
  have hmul_a : Int.ofNat (a.den * c.den) = Int.ofNat a.den * Int.ofNat c.den :=
    (Int.ofNat_mul a.den c.den).symm
  rw [hmul_b, hmul_a]
  have hl : (a.num * Int.ofNat c.den + c.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat c.den) =
            (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat c.den) +
            c.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.add_mul]
    congr 1
    · simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat b.den) (Int.ofNat c.den)]
    · simp only [Int.mul_assoc]
  have hr : (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) =
            (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat c.den) +
            c.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.add_mul]
    congr 1
    · simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat a.den) (Int.ofNat c.den)]
    · simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat a.den) (Int.ofNat c.den)]
  exact hl.trans ((congrArg (· + c.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) h1).trans hr.symm)

theorem sum_map_zero {α : Type} (xs : List α) : Eq (sum (xs.map (fun _ => zero))) zero := by
  induction xs with
  | nil => exact eq_refl zero
  | cons _ rest ih =>
    simp only [List.map_cons, sum]
    have h1 : Eq (add zero (sum (rest.map (fun _ => zero)))) (sum (rest.map (fun _ => zero))) :=
      zero_add_eq _
    exact eq_trans h1 ih

theorem sum_map_const_mul {α : Type} (c : Q) (f : α → Q) (xs : List α) :
    Eq (sum (xs.map (fun x => mul (f x) c))) (mul (sum (xs.map f)) c) := by
  induction xs with
  | nil =>
    unfold sum mul zero Eq
    simp
  | cons x rest ih =>
    simp only [List.map_cons, sum]
    have hstep : Eq (add (mul (f x) c) (sum (rest.map (fun y => mul (f y) c))))
                    (add (mul (f x) c) (mul (sum (rest.map f)) c)) := by
      have hcomm1 := add_comm_eq (mul (f x) c) (sum (rest.map (fun y => mul (f y) c)))
      have hcongr := eq_congr_add_left (c := mul (f x) c) ih
      have hcomm2 := add_comm_eq (mul (sum (rest.map f)) c) (mul (f x) c)
      exact eq_trans hcomm1 (eq_trans hcongr hcomm2)
    have hdist : Eq (add (mul (f x) c) (mul (sum (rest.map f)) c))
                    (mul (add (f x) (sum (rest.map f))) c) := by
      unfold Eq add mul
      dsimp only
      have h1 : Int.ofNat ((sum (rest.map f)).den * c.den) =
                Int.ofNat (sum (rest.map f)).den * Int.ofNat c.den :=
        ofNat_mul_int _ _
      have h2 : Int.ofNat ((f x).den * c.den) =
                Int.ofNat (f x).den * Int.ofNat c.den :=
        ofNat_mul_int _ _
      have h3 : Int.ofNat ((f x).den * (sum (rest.map f)).den * c.den) =
                Int.ofNat (f x).den * Int.ofNat (sum (rest.map f)).den * Int.ofNat c.den := by
        rw [ofNat_mul_int, ofNat_mul_int]
      have h4 : Int.ofNat ((f x).den * c.den * ((sum (rest.map f)).den * c.den)) =
                Int.ofNat (f x).den * Int.ofNat c.den * (Int.ofNat (sum (rest.map f)).den * Int.ofNat c.den) := by
        rw [ofNat_mul_int, ofNat_mul_int, ofNat_mul_int]
      rw [h1, h2, h3, h4, Int.add_mul, Int.add_mul, Int.add_mul]
      congr 1
      · simp only [Int.mul_assoc]
        congr 1
        rw [Int.mul_left_comm c.num (Int.ofNat (sum (rest.map f)).den)]
        congr 1
        rw [Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat (f x).den)]
      · simp only [Int.mul_assoc]
        congr 1
        rw [Int.mul_left_comm c.num (Int.ofNat (f x).den)]
        congr 1
        rw [Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat (f x).den)]
    exact eq_trans hstep hdist

end Q

-- ============================================================================
-- Finite discrete sampling estimator model
-- ============================================================================

/-- Single discrete outcome `o_j` in a finite-support gradient estimator. -/
structure SampleOutcome where
  /-- Exact rational probability `p_j` (required `> 0`). -/
  prob : Q
  /-- Boolean mask indicating which coordinates `i ∈ 0..n-1` are actively read in outcome `o_j`. -/
  activeMask : List Bool
  /-- Emitted estimator value `w_{j,i}` for each coordinate `i ∈ 0..n-1`. -/
  weights : List Q
  /-- Charged selection / sampling cost for outcome `o_j`. -/
  selCost : Q
  /-- Charged read / arithmetic cost for active coordinates in outcome `o_j`. -/
  readCost : Q
  deriving Repr

/-- Immutable problem specification for a finite exact rational unbiased estimator. -/
structure EstimatorSpec where
  /-- Number of gradient coordinates `n`. -/
  numCoords : Nat
  /-- True target gradient vector `g = [g_0, ..., g_{n-1}]`. -/
  targetGrad : List Q
  /-- Fixed probability-table / proposal / control overhead charged in every outcome. -/
  probOverhead : Q
  /-- Maximum admissible exact total trace variance `E[||W - g||_2^2] <= epsSq`. -/
  epsSq : Q
  /-- Maximum admissible charged expected work. -/
  maxExpectedWork : Q
  /-- Minimum charged read cost per active coordinate (rejects uncharged reads). -/
  minReadPerActive : Q
  /-- Minimum charged selection cost per outcome (rejects negative cost credits). -/
  minSelCost : Q
  /-- Minimum charged overhead per nonzero control-variate coordinate (rejects uncharged control). -/
  minControlPerCoord : Q
  deriving Repr

/-- Count active (`true`) entries in a coordinate mask. -/
def activeCount (mask : List Bool) : Nat :=
  mask.foldl (fun acc b => if b then acc + 1 else acc) 0

/-- Count nonzero rational entries in a vector (e.g., control variate anchor). -/
def nonzeroCount (xs : List Q) : Nat :=
  xs.foldl (fun acc q => if Q.eq q Q.zero then acc else acc + 1) 0

/-- Total probability mass `∑_j p_j`. -/
def probSum (outcomes : List SampleOutcome) : Q :=
  Q.sum (outcomes.map (fun o => o.prob))

/-- Inclusion probability `π_i = ∑_{j : mask_j[i] = true} p_j`. -/
def inclusionProb (outcomes : List SampleOutcome) (i : Nat) : Q :=
  Q.sum (outcomes.map (fun o => if o.activeMask.getD i false then o.prob else Q.zero))

/-- Exact expectation on coordinate `i`: `E[W_i] = ∑_j p_j * w_{j,i}`. -/
def expectedCoord (outcomes : List SampleOutcome) (i : Nat) : Q :=
  Q.sum (outcomes.map (fun o => Q.mul o.prob (o.weights.getD i Q.zero)))

/-- Squared L2 error of one outcome relative to `targetGrad`: `∑_i (w_{j,i} - g_i)^2`. -/
def outcomeSqErr (numCoords : Nat) (targetGrad : List Q) (o : SampleOutcome) : Q :=
  Q.sum ((List.range numCoords).map (fun i =>
    let d := Q.sub (o.weights.getD i Q.zero) (targetGrad.getD i Q.zero)
    Q.sq d))

/-- Exact total trace variance / second central moment: `∑_j p_j * ∑_i (w_{j,i} - g_i)^2`. -/
def totalVariance (outcomes : List SampleOutcome) (numCoords : Nat) (targetGrad : List Q) : Q :=
  Q.sum (outcomes.map (fun o => Q.mul o.prob (outcomeSqErr numCoords targetGrad o)))

/-- Total charged work of outcome `o`: `selCost + probOverhead + readCost`. -/
def outcomeWork (probOverhead : Q) (o : SampleOutcome) : Q :=
  Q.add (Q.add o.selCost probOverhead) o.readCost

/-- Exact charged expected work: `∑_j p_j * (selCost_j + probOverhead + readCost_j)`. -/
def expectedWork (probOverhead : Q) (outcomes : List SampleOutcome) : Q :=
  Q.sum (outcomes.map (fun o => Q.mul o.prob (outcomeWork probOverhead o)))

/-- Check that every outcome has exact length, strictly positive probability,
    charged selection/read costs, and emits only the fixed `control` anchor on
    inactive coordinates (preventing hidden uncharged oracle reads). -/
def checkOutcomeValid (spec : EstimatorSpec) (control : List Q) (o : SampleOutcome) : Bool :=
  (o.activeMask.length == spec.numCoords) &&
  (o.weights.length == spec.numCoords) &&
  Q.lt Q.zero o.prob &&
  Q.le spec.minSelCost o.selCost &&
  Q.le (Q.mul spec.minReadPerActive (Q.ofNat (activeCount o.activeMask))) o.readCost &&
  (List.range spec.numCoords).all (fun i =>
    if o.activeMask.getD i false then true
    else Q.eq (o.weights.getD i Q.zero) (control.getD i Q.zero))

/-- Full decidable verifier for a finite exact rational unbiased gradient estimator.
    `control` is the fixed outcome-independent control-variate anchor vector (all zeros for
    Horvitz-Thompson / stratified sampling without control variates). -/
def checkUnbiasedEstimator
    (spec : EstimatorSpec)
    (control : List Q)
    (outcomes : List SampleOutcome) : Bool :=
  (!outcomes.isEmpty) &&
  (spec.targetGrad.length == spec.numCoords) &&
  (control.length == spec.numCoords) &&
  Q.le Q.zero spec.probOverhead &&
  Q.le Q.zero spec.epsSq &&
  Q.le Q.zero spec.maxExpectedWork &&
  Q.le Q.zero spec.minReadPerActive &&
  Q.le Q.zero spec.minSelCost &&
  Q.le Q.zero spec.minControlPerCoord &&
  Q.le (Q.mul spec.minControlPerCoord (Q.ofNat (nonzeroCount control))) spec.probOverhead &&
  outcomes.all (checkOutcomeValid spec control) &&
  Q.eq (probSum outcomes) Q.one &&
  (List.range spec.numCoords).all (fun i =>
    Q.eq (expectedCoord outcomes i) (spec.targetGrad.getD i Q.zero)) &&
  Q.le (totalVariance outcomes spec.numCoords spec.targetGrad) spec.epsSq &&
  Q.le (expectedWork spec.probOverhead outcomes) spec.maxExpectedWork

/-- Check the Horvitz-Thompson inverse-probability weighting structure on every
    coordinate `i` and outcome `j`:
    - `g_i ≠ 0 ⇒ π_i > 0`
    - if `mask_j[i] = true`, then `π_i * w_{j,i} = g_i` (exact form of `w_{j,i} = g_i / π_i`)
    - if `mask_j[i] = false`, then `w_{j,i} = 0`. -/
def checkHorvitzThompsonWeights
    (numCoords : Nat)
    (targetGrad : List Q)
    (outcomes : List SampleOutcome) : Bool :=
  (List.range numCoords).all (fun i =>
    let gi := targetGrad.getD i Q.zero
    let pi := inclusionProb outcomes i
    let posOk := if Q.eq gi Q.zero then true else Q.lt Q.zero pi
    let wOk := outcomes.all (fun o =>
      if o.activeMask.getD i false then
        Q.eq (Q.mul pi (o.weights.getD i Q.zero)) gi
      else
        Q.eq (o.weights.getD i Q.zero) Q.zero)
    posOk && wOk)

/-- Specialized decidable verifier for Horvitz-Thompson estimators (zero control variate). -/
def checkHorvitzThompson
    (spec : EstimatorSpec)
    (outcomes : List SampleOutcome) : Bool :=
  let zeroControl := (List.range spec.numCoords).map (fun _ => Q.zero)
  checkHorvitzThompsonWeights spec.numCoords spec.targetGrad outcomes &&
  checkUnbiasedEstimator spec zeroControl outcomes

-- ============================================================================
-- Soundness theorems (pure core Lean 4.14.0, standard axioms only)
-- ============================================================================

/-- Unpacked guarantees proved by `checkOutcomeValid = true`. -/
theorem checkOutcomeValid_sound
    (spec : EstimatorSpec) (control : List Q) (o : SampleOutcome)
    (h : checkOutcomeValid spec control o = true) :
    o.activeMask.length = spec.numCoords ∧
    o.weights.length = spec.numCoords ∧
    Q.Lt Q.zero o.prob ∧
    Q.Le Q.zero o.prob ∧
    Q.Le spec.minSelCost o.selCost ∧
    Q.Le (Q.mul spec.minReadPerActive (Q.ofNat (activeCount o.activeMask))) o.readCost ∧
    (∀ i, i < spec.numCoords →
      o.activeMask.getD i false = false →
      Q.Eq (o.weights.getD i Q.zero) (control.getD i Q.zero)) := by
  simp only [checkOutcomeValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨hml, hwl⟩, hpos_b⟩, hsel_b⟩, hread_b⟩, hctrl⟩
  have hpos : Q.Lt Q.zero o.prob := (Q.lt_iff _ _).mp hpos_b
  refine ⟨hml, hwl, hpos, Q.lt_imp_le hpos, (Q.le_iff _ _).mp hsel_b,
    (Q.le_iff _ _).mp hread_b, ?_⟩
  intro i hi hfalse
  have hci := hctrl i hi
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hci
  exact (Q.eq_iff _ _).mp hci

/-- Main soundness theorem for `checkUnbiasedEstimator`:
    a passing candidate satisfies:
    1. non-empty finite support with strictly positive (hence non-negative) probabilities,
    2. exact normalisation `∑_j p_j = 1`,
    3. exact unbiasedness `∑_j p_j * w_{j,i} = g_i` for every coordinate `i < n`,
    4. exact second-moment / trace variance bound `∑_j p_j * ∑_i (w_{j,i} - g_i)^2 ≤ epsSq`,
    5. exact charged expected work bound `∑_j p_j * (selCost_j + probOverhead + readCost_j) ≤ maxExpectedWork`,
    6. per-outcome read/selection cost lower bounds, control-cost charge, and no hidden inactive reads.

    NOTE: Scope is strictly finite exact rational arithmetic. Does NOT prove floating-point
    rounding or end-to-end training convergence. -/
theorem checkUnbiasedEstimator_sound
    (spec : EstimatorSpec)
    (control : List Q)
    (outcomes : List SampleOutcome)
    (h : checkUnbiasedEstimator spec control outcomes = true) :
    outcomes ≠ [] ∧
    Q.Eq (probSum outcomes) Q.one ∧
    (∀ o ∈ outcomes, Q.Lt Q.zero o.prob ∧ Q.Le Q.zero o.prob) ∧
    (∀ i, i < spec.numCoords → Q.Eq (expectedCoord outcomes i) (spec.targetGrad.getD i Q.zero)) ∧
    Q.Le (totalVariance outcomes spec.numCoords spec.targetGrad) spec.epsSq ∧
    Q.Le (expectedWork spec.probOverhead outcomes) spec.maxExpectedWork ∧
    Q.Le (Q.mul spec.minControlPerCoord (Q.ofNat (nonzeroCount control))) spec.probOverhead ∧
    (∀ o ∈ outcomes,
      Q.Le spec.minSelCost o.selCost ∧
      Q.Le (Q.mul spec.minReadPerActive (Q.ofNat (activeCount o.activeMask))) o.readCost ∧
      (∀ i, i < spec.numCoords →
        o.activeMask.getD i false = false →
        Q.Eq (o.weights.getD i Q.zero) (control.getD i Q.zero))) := by
  simp only [checkUnbiasedEstimator, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne_b, _htl⟩, _hcl⟩, _hpoh⟩, _heps⟩, _hmw⟩, _hmr⟩, _hms⟩, _hmc⟩,
    hctrl_cost_b⟩, houts⟩, hnorm_b⟩, hunb⟩, hvar_b⟩, hwork_b⟩
  have hne : outcomes ≠ [] := by
    intro hemp
    subst hemp
    simp at hne_b
  refine ⟨hne, (Q.eq_iff _ _).mp hnorm_b, ?_, ?_, (Q.le_iff _ _).mp hvar_b,
    (Q.le_iff _ _).mp hwork_b, (Q.le_iff _ _).mp hctrl_cost_b, ?_⟩
  · intro o ho
    have hv := checkOutcomeValid_sound spec control o (houts o ho)
    exact ⟨hv.2.2.1, hv.2.2.2.1⟩
  · intro i hi
    exact (Q.eq_iff _ _).mp (hunb i hi)
  · intro o ho
    have hv := checkOutcomeValid_sound spec control o (houts o ho)
    exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩

/-- Soundness theorem for Horvitz-Thompson estimators: combines inverse-probability
    support completeness (`g_i ≠ 0 ⇒ π_i > 0`) and exact weighting `π_i * w_{j,i} = g_i`
    on active coordinates with every guarantee of `checkUnbiasedEstimator_sound`. -/
theorem checkHorvitzThompson_sound
    (spec : EstimatorSpec)
    (outcomes : List SampleOutcome)
    (h : checkHorvitzThompson spec outcomes = true) :
    outcomes ≠ [] ∧
    Q.Eq (probSum outcomes) Q.one ∧
    (∀ o ∈ outcomes, Q.Lt Q.zero o.prob ∧ Q.Le Q.zero o.prob) ∧
    (∀ i, i < spec.numCoords →
      (¬ Q.Eq (spec.targetGrad.getD i Q.zero) Q.zero → Q.Lt Q.zero (inclusionProb outcomes i)) ∧
      Q.Eq (expectedCoord outcomes i) (spec.targetGrad.getD i Q.zero)) ∧
    Q.Le (totalVariance outcomes spec.numCoords spec.targetGrad) spec.epsSq ∧
    Q.Le (expectedWork spec.probOverhead outcomes) spec.maxExpectedWork := by
  simp only [checkHorvitzThompson, Bool.and_eq_true] at h
  rcases h with ⟨hht, hub⟩
  have hsound := checkUnbiasedEstimator_sound spec
    ((List.range spec.numCoords).map (fun _ => Q.zero)) outcomes hub
  simp only [checkHorvitzThompsonWeights, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hht
  refine ⟨hsound.1, hsound.2.1, hsound.2.2.1, ?_, hsound.2.2.2.2.1, hsound.2.2.2.2.2.1⟩
  intro i hi
  refine ⟨?_, hsound.2.2.2.1 i hi⟩
  intro hnz
  have hpos_b := (hht i hi).1
  have hgb : Q.eq (spec.targetGrad.getD i Q.zero) Q.zero = false := by
    cases hb : Q.eq (spec.targetGrad.getD i Q.zero) Q.zero with
    | false => rfl
    | true => exact False.elim (hnz ((Q.eq_iff _ _).mp hb))
  simp only [hgb, Bool.false_eq_true, ↓reduceIte] at hpos_b
  exact (Q.lt_iff _ _).mp hpos_b

-- ============================================================================
-- Small kernel-checked smoke examples (acceptance & rejection)
-- ============================================================================

private def exHalf : Q := { num := 1, den := 2, den_pos := by decide }
private def exTwo : Q := Q.ofInt 2
private def exFour : Q := Q.ofInt 4

private def exSpec2 : EstimatorSpec :=
  { numCoords := 2
    targetGrad := [exTwo, exTwo]
    probOverhead := Q.ofInt 1
    epsSq := Q.ofInt 8
    maxExpectedWork := Q.ofInt 10
    minReadPerActive := Q.ofInt 1
    minSelCost := Q.ofInt 1
    minControlPerCoord := Q.ofInt 1 }

private def exHTValid : List SampleOutcome :=
  [ { prob := exHalf, activeMask := [true, false], weights := [exFour, Q.zero],
      selCost := Q.ofInt 1, readCost := Q.ofInt 1 },
    { prob := exHalf, activeMask := [false, true], weights := [Q.zero, exFour],
      selCost := Q.ofInt 1, readCost := Q.ofInt 1 } ]

private def exHTBiased : List SampleOutcome :=
  [ { prob := exHalf, activeMask := [true, false], weights := [exTwo, Q.zero],
      selCost := Q.ofInt 1, readCost := Q.ofInt 1 },
    { prob := exHalf, activeMask := [false, true], weights := [Q.zero, exFour],
      selCost := Q.ofInt 1, readCost := Q.ofInt 1 } ]

private def exHTUncharged : List SampleOutcome :=
  [ { prob := exHalf, activeMask := [true, false], weights := [exFour, Q.zero],
      selCost := Q.ofInt 1, readCost := Q.zero },
    { prob := exHalf, activeMask := [false, true], weights := [Q.zero, exFour],
      selCost := Q.ofInt 1, readCost := Q.zero } ]

/-- Kernel-checked acceptance of a valid 2-coordinate Horvitz-Thompson estimator
    (expected work = 3, exact variance = 8, exact unbiasedness on both coords). -/
theorem ex_ht_valid_accepted : checkHorvitzThompson exSpec2 exHTValid = true := by decide

/-- Kernel-checked rejection of a biased estimator. -/
theorem ex_ht_biased_rejected : checkHorvitzThompson exSpec2 exHTBiased = false := by decide

/-- Kernel-checked rejection of an uncharged read oracle. -/
theorem ex_ht_uncharged_rejected : checkHorvitzThompson exSpec2 exHTUncharged = false := by decide

end RaceToZero.Families.UnbiasedEstimator
