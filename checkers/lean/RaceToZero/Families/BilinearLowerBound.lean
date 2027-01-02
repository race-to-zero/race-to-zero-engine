-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.BilinearTensor
import RaceToZero.Families.ArithmeticLowerBound

/-!
# Formal Full-Space Bilinear Tensor Rank Lower Bounds (`BilinearLowerBound`)

Pure core Lean 4.14.0 declarative certificate checker proving exact full-space
bilinear tensor rank lower bounds `rank(T) ≥ r` over `Int` (matching
`RaceToZero.Families.BilinearTensor.BilinSpec` and `checkBilinearTensor`).

Method: Matrix flattening (mode-A, mode-B, or mode-C) + invertible `r × r`
minor certificate `(rowIndices, colIndices, submatrix, leftInv, detScale)`
satisfying:
1. every entry of `submatrix` equals the corresponding tensor entry
   `targetCoeff spec.entries a b c` under the chosen flattening mode,
2. `detScale ≠ 0`, and
3. `leftInv * submatrix = detScale · I_r`.

Soundness (`checkBilinearMinorCert_sound`): ANY valid rank-`R` bilinear
decomposition `terms : List BilinTerm` accepted by `checkBilinearTensor`
(for ANY positive integer scale `denom ≥ 1`, ANY `maxRank`, ANY `maxAddOps`,
ANY `maxCoeffAbs`, ANY `maxDenom`) satisfies `r ≤ R`! In particular, no
decomposition of rank `< r` can exist over the full bilinear decomposition space.

Scope classification: **`full_contract`** (full bilinear tensor decomposition
space over `Int` / `ℚ`).

ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, standard
axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace RaceToZero.Families.BilinearLowerBound

open RaceToZero.Families.BilinearTensor
open RaceToZero.Families.ArithmeticLowerBound

/-- Which unfolding (matricization) of the 3-order tensor `T ∈ ℤ^{nA × nB × nC}` is used. -/
inductive FlattenMode where
  | modeA  -- rows: `a < nA`, cols: `(b, c)` with `b < nB, c < nC`
  | modeB  -- rows: `b < nB`, cols: `(a, c)` with `a < nA, c < nC`
  | modeC  -- rows: `c < nC`, cols: `(a, b)` with `a < nA, b < nB`
  deriving Repr, BEq, DecidableEq

/-- Declarative invertible-minor certificate for a tensor flattening:
    - `mode`: flattening mode (`modeA`, `modeB`, or `modeC`)
    - `rowIndices`: `r` row indices along the unfolded mode
    - `colIndices`: `r` column index pairs along the two remaining modes
    - `submatrix`: explicit `r × r` integer matrix `M` (verified entrywise against `spec.entries`)
    - `leftInv`: `r × r` integer adjugate / left-inverse witness `A`
    - `detScale`: nonzero integer scale `d ≠ 0` such that `A * M = d · I_r`. -/
structure FlatMinorCert where
  mode : FlattenMode
  rowIndices : List Nat
  colIndices : List (Nat × Nat)
  submatrix : List (List Int)
  leftInv : List (List Int)
  detScale : Int
  deriving Repr, BEq, DecidableEq

/-- Map `(mode, rowIdx, (c1, c2))` to tensor coordinates `(a, b, c)`. -/
def flatCoords (mode : FlattenMode) (rowIdx : Nat) (colPair : Nat × Nat) : Nat × Nat × Nat :=
  match mode with
  | .modeA => (rowIdx, colPair.1, colPair.2)
  | .modeB => (colPair.1, rowIdx, colPair.2)
  | .modeC => (colPair.1, colPair.2, rowIdx)

/-- Check that `(mode, rowIdx, colPair)` maps strictly inside `[0, nA) × [0, nB) × [0, nC)`. -/
def flatCoordsInBounds (spec : BilinSpec) (mode : FlattenMode) (rowIdx : Nat) (colPair : Nat × Nat) : Bool :=
  let (a, b, c) := flatCoords mode rowIdx colPair
  decide (a < spec.nA) && decide (b < spec.nB) && decide (c < spec.nC)

/-- Left factor contributed by rank-1 term `t` at `(mode, rowIdx)`. -/
def termLeftFactor (mode : FlattenMode) (t : BilinTerm) (rowIdx : Nat) : Int :=
  match mode with
  | .modeA => coeffSparse t.u rowIdx
  | .modeB => coeffSparse t.v rowIdx
  | .modeC => coeffSparse t.w rowIdx

/-- Right factor contributed by rank-1 term `t` at `(mode, colPair)`. -/
def termRightFactor (mode : FlattenMode) (t : BilinTerm) (colPair : Nat × Nat) : Int :=
  match mode with
  | .modeA => coeffSparse t.v colPair.1 * coeffSparse t.w colPair.2
  | .modeB => coeffSparse t.u colPair.1 * coeffSparse t.w colPair.2
  | .modeC => coeffSparse t.u colPair.1 * coeffSparse t.v colPair.2

/-- Default empty rank-1 term for safe `List.getD`. -/
private def emptyTerm : BilinTerm := { u := [], v := [], w := [] }

/-- Lookup matrix entry `(i, j)` in row-major `List (List Int)` (0 if out of bounds). -/
def matEntry (m : List (List Int)) (i j : Nat) : Int :=
  (m.getD i []).getD j 0

/-- Exact factorization of one rank-1 term under any flattening mode. -/
private theorem termFactor_mul (mode : FlattenMode) (t : BilinTerm) (rowIdx : Nat) (colPair : Nat × Nat) :
    let (a, b, c) := flatCoords mode rowIdx colPair
    termLeftFactor mode t rowIdx * termRightFactor mode t colPair =
      coeffSparse t.w c * (coeffSparse t.u a * coeffSparse t.v b) := by
  cases mode with
  | modeA =>
    simp only [flatCoords, termLeftFactor, termRightFactor]
    rw [← Int.mul_assoc (coeffSparse t.u rowIdx), Int.mul_comm (coeffSparse t.u rowIdx * coeffSparse t.v colPair.1)]
  | modeB =>
    simp only [flatCoords, termLeftFactor, termRightFactor]
    rw [Int.mul_comm (coeffSparse t.u colPair.1) (coeffSparse t.w colPair.2),
        ← Int.mul_assoc,
        Int.mul_comm (coeffSparse t.v rowIdx) (coeffSparse t.w colPair.2),
        Int.mul_assoc,
        Int.mul_comm (coeffSparse t.v rowIdx) (coeffSparse t.u colPair.1)]
  | modeC =>
    simp only [flatCoords, termLeftFactor, termRightFactor]

private theorem finSum_eq_termsCoeff (mode : FlattenMode) (terms : List BilinTerm)
    (rowIdx : Nat) (colPair : Nat × Nat) :
    let (a, b, c) := flatCoords mode rowIdx colPair
    RaceToZero.Families.ArithmeticLowerBound.finSum terms.length
      (fun t => termLeftFactor mode (terms.getD t emptyTerm) rowIdx *
                termRightFactor mode (terms.getD t emptyTerm) colPair) =
      termsCoeff terms a b c := by
  induction terms with
  | nil =>
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum, termsCoeff]
  | cons hd rest ih =>
    have hsplit : ∀ (k : Nat) (f : Nat → Int),
        RaceToZero.Families.ArithmeticLowerBound.finSum (k + 1) f =
        f 0 + RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => f (t + 1)) := by
      intro k f
      induction k with
      | zero => simp [RaceToZero.Families.ArithmeticLowerBound.finSum]
      | succ m ihm =>
        change RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) f + f (m + 1) =
          f 0 + (RaceToZero.Families.ArithmeticLowerBound.finSum m (fun t => f (t + 1)) + f (m + 1))
        rw [ihm]
        omega
    change RaceToZero.Families.ArithmeticLowerBound.finSum (rest.length + 1)
      (fun t => termLeftFactor mode ((hd :: rest).getD t emptyTerm) rowIdx *
                termRightFactor mode ((hd :: rest).getD t emptyTerm) colPair) =
      termsCoeff (hd :: rest) (flatCoords mode rowIdx colPair).1
        (flatCoords mode rowIdx colPair).2.1 (flatCoords mode rowIdx colPair).2.2
    rw [hsplit]
    have h0 : termLeftFactor mode ((hd :: rest).getD 0 emptyTerm) rowIdx *
              termRightFactor mode ((hd :: rest).getD 0 emptyTerm) colPair =
              coeffSparse hd.w (flatCoords mode rowIdx colPair).2.2 *
                (coeffSparse hd.u (flatCoords mode rowIdx colPair).1 *
                 coeffSparse hd.v (flatCoords mode rowIdx colPair).2.1) := by
      simpa [List.getD] using termFactor_mul mode hd rowIdx colPair
    rw [h0]
    have hrest : RaceToZero.Families.ArithmeticLowerBound.finSum rest.length
        (fun t => termLeftFactor mode ((hd :: rest).getD (t + 1) emptyTerm) rowIdx *
                  termRightFactor mode ((hd :: rest).getD (t + 1) emptyTerm) colPair) =
        termsCoeff rest (flatCoords mode rowIdx colPair).1
          (flatCoords mode rowIdx colPair).2.1 (flatCoords mode rowIdx colPair).2.2 := by
      simpa [List.getD] using ih
    rw [hrest]
    rfl

private theorem finSum_congr' (k : Nat) (f g : Nat → Int)
    (h : ∀ t, t < k → f t = g t) :
    RaceToZero.Families.ArithmeticLowerBound.finSum k f =
    RaceToZero.Families.ArithmeticLowerBound.finSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum]
    rw [ih (fun t ht => h t (by omega)), h m (by omega)]

private theorem finSum_mul_left' (k : Nat) (c : Int) (f : Nat → Int) :
    RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => c * f t) =
    c * RaceToZero.Families.ArithmeticLowerBound.finSum k f := by
  induction k with
  | zero => simp [RaceToZero.Families.ArithmeticLowerBound.finSum]
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, ih, Int.mul_add]

private theorem finSum_mul_right' (k : Nat) (f : Nat → Int) (c : Int) :
    RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => f t * c) =
    RaceToZero.Families.ArithmeticLowerBound.finSum k f * c := by
  induction k with
  | zero => simp [RaceToZero.Families.ArithmeticLowerBound.finSum]
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, ih, Int.add_mul]

private theorem finSum_swap' (r k : Nat) (f : Nat → Nat → Int) :
    RaceToZero.Families.ArithmeticLowerBound.finSum r
      (fun u => RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => f u t)) =
    RaceToZero.Families.ArithmeticLowerBound.finSum k
      (fun t => RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u => f u t)) := by
  induction r with
  | zero =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum]
    have hz : ∀ n, RaceToZero.Families.ArithmeticLowerBound.finSum n (fun _ => (0 : Int)) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm => simp [RaceToZero.Families.ArithmeticLowerBound.finSum, ihm]
    exact (hz k).symm
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, ih]
    have hadd : ∀ n (a b : Nat → Int),
        RaceToZero.Families.ArithmeticLowerBound.finSum n (fun t => a t + b t) =
        RaceToZero.Families.ArithmeticLowerBound.finSum n a +
        RaceToZero.Families.ArithmeticLowerBound.finSum n b := by
      intro n a b; induction n with
      | zero => rfl
      | succ l ihl => simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, ihl]; omega
    exact (hadd k _ _).symm

private theorem int_mul_ne_zero' {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have habs := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_zero] at habs
  have ha' : a.natAbs ≠ 0 := fun hz => ha (Int.natAbs_eq_zero.mp hz)
  have hb' : b.natAbs ≠ 0 := fun hz => hb (Int.natAbs_eq_zero.mp hz)
  rcases Nat.mul_eq_zero.mp habs with h1 | h2
  · exact ha' h1
  · exact hb' h2

/-- Decidable pure-core verifier for a `FlatMinorCert` claiming `rank(T) ≥ r`.
    Verifies:
    1. `rowIndices`, `colIndices`, `submatrix`, and `leftInv` all have shape `r` / `r × r`,
    2. `detScale ≠ 0`,
    3. every `(rowIndices[i], colIndices[j])` maps inside `[0, nA) × [0, nB) × [0, nC)`,
    4. `submatrix[i][j] = targetCoeff spec.entries a b c` for every `i, j < r`, and
    5. `(leftInv * submatrix)[i][j] = if i = j then detScale else 0` for every `i, j < r`. -/
def checkBilinearMinorCert (spec : BilinSpec) (cert : FlatMinorCert) (r : Nat) : Bool :=
  (cert.rowIndices.length == r) &&
  (cert.colIndices.length == r) &&
  (cert.submatrix.length == r) &&
  (cert.leftInv.length == r) &&
  decide (cert.detScale ≠ 0) &&
  cert.submatrix.all (fun row => row.length == r) &&
  cert.leftInv.all (fun row => row.length == r) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      let ri := cert.rowIndices.getD i 0
      let cj := cert.colIndices.getD j (0, 0)
      let (a, b, c) := flatCoords cert.mode ri cj
      flatCoordsInBounds spec cert.mode ri cj &&
      (matEntry cert.submatrix i j == targetCoeff spec.entries a b c))) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      let s := RaceToZero.Families.ArithmeticLowerBound.finSum r
        (fun u => matEntry cert.leftInv i u * matEntry cert.submatrix u j)
      s == (if i == j then cert.detScale else 0)))

/-- **Core Rank Lower-Bound Theorem (`rank_ge_of_termsCoeff`)**:
    If `checkBilinearMinorCert spec cert r = true`, then ANY list of bilinear
    rank-1 terms `terms` realizing `Int.ofNat denom * targetCoeff spec.entries`
    for any `denom ≥ 1` MUST have length `terms.length ≥ r`. -/
theorem rank_ge_of_termsCoeff
    (spec : BilinSpec)
    (cert : FlatMinorCert)
    (r denom : Nat)
    (terms : List BilinTerm)
    (hcert : checkBilinearMinorCert spec cert r = true)
    (hdenom : 1 ≤ denom)
    (hreal : ∀ a b c, a < spec.nA → b < spec.nB → c < spec.nC →
      termsCoeff terms a b c = Int.ofNat denom * targetCoeff spec.entries a b c) :
    r ≤ terms.length := by
  simp only [checkBilinearMinorCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdet⟩, _⟩, _⟩, hsub⟩, hinv⟩
  let A : Nat → Nat → Int := fun i t =>
    RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
      matEntry cert.leftInv i u *
      termLeftFactor cert.mode (terms.getD t emptyTerm) (cert.rowIndices.getD u 0))
  let B : Nat → Nat → Int := fun t j =>
    termRightFactor cert.mode (terms.getD t emptyTerm) (cert.colIndices.getD j (0, 0))
  have hD' : Int.ofNat denom * cert.detScale ≠ 0 := by
    have hdnz : Int.ofNat denom ≠ 0 := by
      intro h; have := congrArg Int.toNat h; simp at this; omega
    exact int_mul_ne_zero' hdnz hdet
  have hAB : ∀ i j, i < r → j < r →
      RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t => A i t * B t j) =
      if i = j then Int.ofNat denom * cert.detScale else 0 := by
    intro i j hi hj
    have hswap :
        RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t => A i t * B t j) =
        RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
          matEntry cert.leftInv i u *
          RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t =>
            termLeftFactor cert.mode (terms.getD t emptyTerm) (cert.rowIndices.getD u 0) *
            termRightFactor cert.mode (terms.getD t emptyTerm) (cert.colIndices.getD j (0, 0)))) := by
      calc
        RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t => A i t * B t j)
            = RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t =>
                RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
                  (matEntry cert.leftInv i u *
                    termLeftFactor cert.mode (terms.getD t emptyTerm) (cert.rowIndices.getD u 0)) *
                  B t j)) := by
              apply finSum_congr'
              intro t _
              exact (finSum_mul_right' r _ (B t j)).symm
        _ = RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
                RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t =>
                  (matEntry cert.leftInv i u *
                    termLeftFactor cert.mode (terms.getD t emptyTerm) (cert.rowIndices.getD u 0)) *
                  B t j)) :=
              (finSum_swap' r terms.length _).symm
        _ = RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
                matEntry cert.leftInv i u *
                RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t =>
                  termLeftFactor cert.mode (terms.getD t emptyTerm) (cert.rowIndices.getD u 0) *
                  termRightFactor cert.mode (terms.getD t emptyTerm) (cert.colIndices.getD j (0, 0)))) := by
              apply finSum_congr'
              intro u _
              rw [← finSum_mul_left']
              apply finSum_congr'
              intro t _
              rw [Int.mul_assoc]
    rw [hswap]
    have hpull :
        RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
          matEntry cert.leftInv i u *
          RaceToZero.Families.ArithmeticLowerBound.finSum terms.length (fun t =>
            termLeftFactor cert.mode (terms.getD t emptyTerm) (cert.rowIndices.getD u 0) *
            termRightFactor cert.mode (terms.getD t emptyTerm) (cert.colIndices.getD j (0, 0)))) =
        Int.ofNat denom *
        RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
          matEntry cert.leftInv i u * matEntry cert.submatrix u j) := by
      rw [← finSum_mul_left']
      apply finSum_congr'
      intro u hu
      have hfac := finSum_eq_termsCoeff cert.mode terms (cert.rowIndices.getD u 0) (cert.colIndices.getD j (0, 0))
      dsimp only at hfac
      rw [hfac]
      have hsu := hsub u hu j hj
      simp only [flatCoordsInBounds, Bool.and_eq_true, decide_eq_true_eq] at hsu
      rcases hsu with ⟨⟨⟨ha, hb⟩, hc⟩, hmat_eq⟩
      rw [hreal _ _ _ ha hb hc, ← hmat_eq]
      rw [← Int.mul_assoc (matEntry cert.leftInv i u) (Int.ofNat denom),
          Int.mul_comm (matEntry cert.leftInv i u) (Int.ofNat denom),
          Int.mul_assoc]
    rw [hpull]
    have hij_inv := hinv i hi j hj
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte] at hij_inv ⊢
      rw [hij_inv]
    · have hbij : (i == j) = false := by
        cases h' : (i == j)
        · rfl
        · exact absurd (eq_of_beq h') hij
      simp only [hbij, Bool.false_eq_true, ↓reduceIte, hij] at hij_inv ⊢
      rw [hij_inv, Int.mul_zero]
  exact int_matrix_rank_le r terms.length A B (Int.ofNat denom * cert.detScale) hD' hAB

/-- **Master Full-Space Soundness Theorem (`checkBilinearMinorCert_sound`)**:
    If `checkBilinearMinorCert spec cert r = true`, then NO valid bilinear
    decomposition `terms` accepted by `checkBilinearTensor` for `spec` (under
    ANY positive scale denominator `denom ≥ 1`, ANY `maxRank`, ANY `maxAddOps`,
    ANY `maxCoeffAbs`, ANY `maxDenom`) can achieve rank `< r`!
    Equivalently, `r ≤ terms.length ∧ r ≤ expectedRank` (and `terms.length < r → False`). -/
theorem checkBilinearMinorCert_sound
    (spec : BilinSpec)
    (cert : FlatMinorCert)
    (r : Nat)
    (hcert : checkBilinearMinorCert spec cert r = true) :
    ∀ (denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps : Nat)
      (terms : List BilinTerm),
      checkBilinearTensor
        { spec with
          maxRank := maxRank
          maxAddOps := maxAddOps
          maxCoeffAbs := maxCoeffAbs
          maxDenom := maxDenom }
        denom terms expectedRank expectedAddOps = true →
      r ≤ terms.length ∧ r ≤ expectedRank := by
  intro denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps terms hchk
  let spec' : BilinSpec :=
    { spec with
      maxRank := maxRank
      maxAddOps := maxAddOps
      maxCoeffAbs := maxCoeffAbs
      maxDenom := maxDenom }
  change checkBilinearTensor spec' denom terms expectedRank expectedAddOps = true at hchk
  simp only [checkBilinearTensor, checkBilinMeta, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hD1⟩, _⟩, hEnt⟩, hTval⟩, hRank⟩, _⟩, _⟩, _⟩, hSlices⟩
  have hTlt : termsIndicesLt spec'.nA spec'.nB terms = true := allTermsValid_implies_lt hTval
  have hreal : ∀ a b c, a < spec.nA → b < spec.nB → c < spec.nC →
      termsCoeff terms a b c = Int.ofNat denom * targetCoeff spec.entries a b c := by
    intro a b c ha hb hc
    have hmem : c ∈ List.range spec'.nC := List.mem_range.mpr hc
    have hSc : checkSlice spec' denom terms c = true := checkSlicesList_mem hSlices hmem
    exact checkSlice_sound spec' denom terms c hTlt hEnt hSc a b ha hb
  have hlb := rank_ge_of_termsCoeff spec cert r denom terms hcert hD1 hreal
  exact ⟨hlb, by omega⟩

/-- Contradiction corollary: any valid bilinear decomposition of `spec` with rank `< r`
    is impossible when `checkBilinearMinorCert spec cert r = true`. -/
theorem checkBilinearMinorCert_no_lt_rank
    (spec : BilinSpec)
    (cert : FlatMinorCert)
    (r denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps : Nat)
    (terms : List BilinTerm)
    (hcert : checkBilinearMinorCert spec cert r = true)
    (hchk : checkBilinearTensor
      { spec with
        maxRank := maxRank
        maxAddOps := maxAddOps
        maxCoeffAbs := maxCoeffAbs
        maxDenom := maxDenom }
      denom terms expectedRank expectedAddOps = true)
    (hlt : terms.length < r) :
    False := by
  have hlb := (checkBilinearMinorCert_sound spec cert r hcert
    denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps terms hchk).1
  omega

-- ============================================================================
-- Part B: Iterated Support-Disjoint Block Substitution (`checkBilinearSubstitutionCert`)
-- ============================================================================

/-- Abstract rank-`R` integer bilinear decomposition realizing `spec.entries`
    (scaled by nonzero integer `D`) on a coordinate domain `domA × domB × domC`. -/
structure BilinDecomp (spec : BilinSpec) (domA domB domC : Nat → Prop) where
  R : Nat
  U : Nat → Nat → Int
  V : Nat → Nat → Int
  W : Nat → Nat → Int
  D : Int
  hD : D ≠ 0
  hreal : ∀ a b c, domA a → domB b → domC c →
    RaceToZero.Families.ArithmeticLowerBound.finSum R (fun t => U t a * V t b * W t c) =
      D * targetCoeff spec.entries a b c

private theorem finSum_zero' (k : Nat) (f : Nat → Int)
    (h : ∀ t, t < k → f t = 0) :
    RaceToZero.Families.ArithmeticLowerBound.finSum k f = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum]
    rw [ih (fun t ht => h t (by omega)), h m (by omega)]
    omega

private theorem finSum_add' (k : Nat) (f g : Nat → Int) :
    RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => f t + g t) =
    RaceToZero.Families.ArithmeticLowerBound.finSum k f +
    RaceToZero.Families.ArithmeticLowerBound.finSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, ih]
    omega

private theorem finSum_sub' (k : Nat) (f g : Nat → Int) :
    RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => f t - g t) =
    RaceToZero.Families.ArithmeticLowerBound.finSum k f -
    RaceToZero.Families.ArithmeticLowerBound.finSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, ih]
    omega

private theorem finSum_exists_ne_zero' (k : Nat) (f : Nat → Int)
    (h : RaceToZero.Families.ArithmeticLowerBound.finSum k f ≠ 0) :
    ∃ t, t < k ∧ f t ≠ 0 := by
  induction k with
  | zero => simp [RaceToZero.Families.ArithmeticLowerBound.finSum] at h
  | succ m ih =>
    simp only [RaceToZero.Families.ArithmeticLowerBound.finSum] at h
    by_cases hm : f m = 0
    · rw [hm, Int.add_zero] at h
      obtain ⟨t, ht, hft⟩ := ih h
      exact ⟨t, by omega, hft⟩
    · exact ⟨m, by omega, hm⟩

private theorem finSum_skipIdx' (k p : Nat) (hp : p < k + 1) (f : Nat → Int) :
    RaceToZero.Families.ArithmeticLowerBound.finSum (k + 1) f =
    f p + RaceToZero.Families.ArithmeticLowerBound.finSum k (fun t => f (skipIdx p t)) := by
  induction k generalizing p with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum]
  | succ m ih =>
    by_cases hlast : p = m + 1
    · subst hlast
      have hcongr :
          RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun t => f (skipIdx (m + 1) t)) =
          RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) f := by
        apply finSum_congr'
        intro t ht
        unfold skipIdx
        simp [ht]
      change RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) f + f (m + 1) =
        f (m + 1) + RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun t => f (skipIdx (m + 1) t))
      rw [hcongr]
      omega
    · have hp' : p < m + 1 := by omega
      have hstep := ih p hp'
      have hskip_last : skipIdx p m = m + 1 := by
        unfold skipIdx
        have hnot : ¬ (m < p) := by omega
        simp [hnot]
      have hsplit :
          RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun t => f (skipIdx p t)) =
          RaceToZero.Families.ArithmeticLowerBound.finSum m (fun t => f (skipIdx p t)) + f (m + 1) := by
        simp only [RaceToZero.Families.ArithmeticLowerBound.finSum, hskip_last]
      calc
        RaceToZero.Families.ArithmeticLowerBound.finSum (m + 2) f =
            RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) f + f (m + 1) := rfl
        _ = (f p + RaceToZero.Families.ArithmeticLowerBound.finSum m (fun t => f (skipIdx p t))) + f (m + 1) := by
              rw [hstep]
        _ = f p + (RaceToZero.Families.ArithmeticLowerBound.finSum m (fun t => f (skipIdx p t)) + f (m + 1)) := by
              omega
        _ = f p + RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun t => f (skipIdx p t)) := by
              rw [← hsplit]

/-- **Core Fraction-Free Mode-A Row-Elimination Lemma (`elim_rows_modeA`)**:
    Given `k` linear combinations `X : k × R` of mode-A slices that:
    1. satisfy `X * Y = D1 · I_k` (`D1 ≠ 0`) on some witness matrix `Y : R × k`, and
    2. vanish identically on `domB' × domC'` (`∑_t X i t * V t b * W t c = 0`),
    eliminating `k` pivot terms fraction-free yields a valid decomposition of rank
    `R' = d.R - k` realizing `spec.entries` on `domA' × domB' × domC'` with nonzero scale. -/
private theorem elim_rows_modeA
    (spec : BilinSpec)
    (domA' domB' domC' : Nat → Prop)
    (k : Nat) :
    ∀ (d : BilinDecomp spec domA' domB' domC')
      (X Y : Nat → Nat → Int) (D1 : Int),
      D1 ≠ 0 →
      (∀ i j, i < k → j < k →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          if i = j then D1 else 0) →
      (∀ i b c, i < k → domB' b → domC' c →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * d.V t b * d.W t c) = 0) →
      ∃ (d' : BilinDecomp spec domA' domB' domC'), d'.R + k = d.R := by
  induction k with
  | zero =>
    intro d _ _ _ _ _ _
    exact ⟨d, by omega⟩
  | succ m ih =>
    intro d X Y D1 hD1 hXY hvan
    cases hR : d.R with
    | zero =>
      have h00 := hXY 0 0 (by omega) (by omega)
      rw [hR] at h00
      simp [RaceToZero.Families.ArithmeticLowerBound.finSum] at h00
      exact absurd h00.symm hD1
    | succ R' =>
      have h00 := hXY 0 0 (by omega) (by omega)
      rw [hR] at h00
      simp only [↓reduceIte] at h00
      have hne0 : RaceToZero.Families.ArithmeticLowerBound.finSum (R' + 1) (fun t => X 0 t * Y t 0) ≠ 0 := by
        rw [h00]; exact hD1
      obtain ⟨p, hp, hprod⟩ := finSum_exists_ne_zero' (R' + 1) (fun t => X 0 t * Y t 0) hne0
      let a := X 0 p
      have ha : a ≠ 0 := by
        intro hz
        have : X 0 p * Y p 0 = 0 := by change a * Y p 0 = 0; rw [hz, Int.zero_mul]
        exact hprod this
      let U1 : Nat → Nat → Int := fun t α =>
        a * d.U (skipIdx p t) α - d.U p α * X 0 (skipIdx p t)
      let V1 : Nat → Nat → Int := fun t β => d.V (skipIdx p t) β
      let W1 : Nat → Nat → Int := fun t γ => d.W (skipIdx p t) γ
      have hD_new : a * d.D ≠ 0 := int_mul_ne_zero' ha d.hD
      have hcancel_sum : ∀ (F : Nat → Int) (target : Int) (β γ : Nat),
          domB' β → domC' γ →
          RaceToZero.Families.ArithmeticLowerBound.finSum (R' + 1) (fun t => F t * d.V t β * d.W t γ) = target →
          RaceToZero.Families.ArithmeticLowerBound.finSum R' (fun t =>
            (a * F (skipIdx p t) - F p * X 0 (skipIdx p t)) * V1 t β * W1 t γ) = a * target := by
        intro F target β γ hβ hγ hFsum
        have hexp :
            (fun t => (a * F (skipIdx p t) - F p * X 0 (skipIdx p t)) * V1 t β * W1 t γ) =
            (fun t =>
              a * (F (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ) -
              F p * (X 0 (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ)) := by
          funext t
          simp only [V1, W1]
          rw [Int.sub_mul, Int.sub_mul]
          have h1 : a * F (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ =
              a * (F (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          have h2 : F p * X 0 (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ =
              F p * (X 0 (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          rw [h1, h2]
        rw [hexp, finSum_sub', finSum_mul_left', finSum_mul_left']
        have hsk1 := finSum_skipIdx' R' p hp (fun t => F t * d.V t β * d.W t γ)
        have hsk0 := finSum_skipIdx' R' p hp (fun t => X 0 t * d.V t β * d.W t γ)
        have hvan0 := hvan 0 β γ (by omega) hβ hγ
        rw [hR] at hvan0
        have hs1 : RaceToZero.Families.ArithmeticLowerBound.finSum R'
            (fun t => F (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ) =
            target - F p * d.V p β * d.W p γ := by omega
        have hs0 : RaceToZero.Families.ArithmeticLowerBound.finSum R'
            (fun t => X 0 (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ) =
            -(a * d.V p β * d.W p γ) := by
          change RaceToZero.Families.ArithmeticLowerBound.finSum (R' + 1)
            (fun t => X 0 t * d.V t β * d.W t γ) =
            a * d.V p β * d.W p γ +
            RaceToZero.Families.ArithmeticLowerBound.finSum R'
              (fun t => X 0 (skipIdx p t) * d.V (skipIdx p t) β * d.W (skipIdx p t) γ) at hsk0
          omega
        rw [hs1, hs0, Int.mul_sub, Int.mul_neg, Int.sub_neg]
        have hcomm : a * (F p * d.V p β * d.W p γ) = F p * (a * d.V p β * d.W p γ) := by
          rw [← Int.mul_assoc a (F p * d.V p β) (d.W p γ), ← Int.mul_assoc a (F p) (d.V p β),
              Int.mul_comm a (F p), Int.mul_assoc (F p) a (d.V p β),
              Int.mul_assoc (F p) (a * d.V p β) (d.W p γ)]
        omega
      let d1 : BilinDecomp spec domA' domB' domC' := {
        R := R'
        U := U1
        V := V1
        W := W1
        D := a * d.D
        hD := hD_new
        hreal := by
          intro α β γ hα hβ hγ
          have hbase := d.hreal α β γ hα hβ hγ
          rw [hR] at hbase
          have hc := hcancel_sum (fun t => d.U t α) (d.D * targetCoeff spec.entries α β γ) β γ hβ hγ hbase
          rw [← Int.mul_assoc] at hc
          exact hc
      }
      let X1 : Nat → Nat → Int := fun i t =>
        a * X (i + 1) (skipIdx p t) - X (i + 1) p * X 0 (skipIdx p t)
      let Y1 : Nat → Nat → Int := fun t j => Y (skipIdx p t) (j + 1)
      have hD1' : a * D1 ≠ 0 := int_mul_ne_zero' ha hD1
      have hXY1 : ∀ i j, i < m → j < m →
          RaceToZero.Families.ArithmeticLowerBound.finSum R' (fun t => X1 i t * Y1 t j) =
            if i = j then a * D1 else 0 := by
        intro i j hi hj
        have hexp : (fun t => X1 i t * Y1 t j) =
            (fun t =>
              a * (X (i + 1) (skipIdx p t) * Y (skipIdx p t) (j + 1)) -
              X (i + 1) p * (X 0 (skipIdx p t) * Y (skipIdx p t) (j + 1))) := by
          funext t
          simp only [X1, Y1, Int.sub_mul, Int.mul_assoc]
        rw [hexp, finSum_sub', finSum_mul_left', finSum_mul_left']
        have hfull1 := hXY (i + 1) (j + 1) (by omega) (by omega)
        rw [hR] at hfull1
        have hsk1 := finSum_skipIdx' R' p hp (fun t => X (i + 1) t * Y t (j + 1))
        have hs1 : RaceToZero.Families.ArithmeticLowerBound.finSum R'
            (fun t => X (i + 1) (skipIdx p t) * Y (skipIdx p t) (j + 1)) =
            (if i + 1 = j + 1 then D1 else 0) - X (i + 1) p * Y p (j + 1) := by omega
        have hfull0 := hXY 0 (j + 1) (by omega) (by omega)
        rw [hR] at hfull0
        have h0ne : ¬ (0 = j + 1) := by omega
        simp only [h0ne, ↓reduceIte] at hfull0
        have hsk0 := finSum_skipIdx' R' p hp (fun t => X 0 t * Y t (j + 1))
        have hs0 : RaceToZero.Families.ArithmeticLowerBound.finSum R'
            (fun t => X 0 (skipIdx p t) * Y (skipIdx p t) (j + 1)) =
            -(a * Y p (j + 1)) := by
          change RaceToZero.Families.ArithmeticLowerBound.finSum (R' + 1)
            (fun t => X 0 t * Y t (j + 1)) =
            a * Y p (j + 1) +
            RaceToZero.Families.ArithmeticLowerBound.finSum R'
              (fun t => X 0 (skipIdx p t) * Y (skipIdx p t) (j + 1)) at hsk0
          omega
        rw [hs1, hs0, Int.mul_sub, Int.mul_neg, Int.sub_neg]
        have hcomm : a * (X (i + 1) p * Y p (j + 1)) = X (i + 1) p * (a * Y p (j + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm a (X (i + 1) p), Int.mul_assoc]
        have hres : a * (if i + 1 = j + 1 then D1 else 0) - a * (X (i + 1) p * Y p (j + 1)) +
            X (i + 1) p * (a * Y p (j + 1)) = a * (if i + 1 = j + 1 then D1 else 0) := by omega
        rw [hres]
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : ¬ (i + 1 = j + 1) := by omega
          simp [hij, hij']
      have hvan1 : ∀ i β γ, i < m → domB' β → domC' γ →
          RaceToZero.Families.ArithmeticLowerBound.finSum R' (fun t => X1 i t * V1 t β * W1 t γ) = 0 := by
        intro i β γ hi hβ hγ
        have hvi := hvan (i + 1) β γ (by omega) hβ hγ
        rw [hR] at hvi
        have hc := hcancel_sum (fun t => X (i + 1) t) 0 β γ hβ hγ hvi
        rw [Int.mul_zero] at hc
        exact hc
      obtain ⟨d', hd'⟩ := ih d1 X1 Y1 (a * D1) hD1' hXY1 hvan1
      change d'.R + m = R' at hd'
      exact ⟨d', by omega⟩

/-- Mode-B specialization of `elim_rows_modeA` by swapping `(U, V)`. -/
private theorem elim_rows_modeB
    (spec : BilinSpec)
    (domA' domB' domC' : Nat → Prop)
    (k : Nat)
    (d : BilinDecomp spec domA' domB' domC')
    (X Y : Nat → Nat → Int) (D1 : Int)
    (hD1 : D1 ≠ 0)
    (hXY : ∀ i j, i < k → j < k →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
        if i = j then D1 else 0)
    (hvan : ∀ i a c, i < k → domA' a → domC' c →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * X i t * d.W t c) = 0) :
    ∃ (d' : BilinDecomp spec domA' domB' domC'), d'.R + k = d.R := by
  -- Permute `(U, V, W)` to `(V, U, W)` over a swapped target spec helper
  -- Directly re-use `elim_rows_modeA` on a transposed `BilinSpec`? Even simpler:
  -- define the swapped spec whose entries have `(b, a, c)`.
  let specB : BilinSpec := {
    spec with
    nA := spec.nB
    nB := spec.nA
    entries := spec.entries.map (fun e => { e with a := e.b, b := e.a })
  }
  have htc : ∀ a b c, targetCoeff specB.entries b a c = targetCoeff spec.entries a b c := by
    intro a b c
    change targetCoeff (spec.entries.map (fun e => { e with a := e.b, b := e.a })) b a c =
      targetCoeff spec.entries a b c
    induction spec.entries with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, targetCoeff]
      rw [ih]
      by_cases ha : e.a = a <;> by_cases hb : e.b = b <;> by_cases hc : e.c = c <;>
        simp [ha, hb, hc]
  let dB : BilinDecomp specB domB' domA' domC' := {
    R := d.R
    U := d.V
    V := d.U
    W := d.W
    D := d.D
    hD := d.hD
    hreal := by
      intro b a c hb ha hc
      rw [htc a b c, ← d.hreal a b c ha hb hc]
      apply finSum_congr'
      intro t _
      rw [Int.mul_comm (d.V t b) (d.U t a)]
  }
  have hvanB : ∀ i a c, i < k → domA' a → domC' c →
      RaceToZero.Families.ArithmeticLowerBound.finSum dB.R (fun t => X i t * dB.V t a * dB.W t c) = 0 := by
    intro i a c hi ha hc
    rw [← hvan i a c hi ha hc]
    apply finSum_congr'
    intro t _
    rw [Int.mul_comm (X i t) (d.U t a)]
  obtain ⟨dB', hdB'⟩ := elim_rows_modeA specB domB' domA' domC' k dB X Y D1 hD1 hXY hvanB
  refine ⟨{
    R := dB'.R
    U := dB'.V
    V := dB'.U
    W := dB'.W
    D := dB'.D
    hD := dB'.hD
    hreal := by
      intro a b c ha hb hc
      rw [← htc a b c, ← dB'.hreal b a c hb ha hc]
      apply finSum_congr'
      intro t _
      rw [Int.mul_comm (dB'.V t a) (dB'.U t b)]
  }, hdB'⟩

/-- Mode-C specialization of `elim_rows_modeA` by cycling `(U, V, W)` to `(W, U, V)`. -/
private theorem elim_rows_modeC
    (spec : BilinSpec)
    (domA' domB' domC' : Nat → Prop)
    (k : Nat)
    (d : BilinDecomp spec domA' domB' domC')
    (X Y : Nat → Nat → Int) (D1 : Int)
    (hD1 : D1 ≠ 0)
    (hXY : ∀ i j, i < k → j < k →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
        if i = j then D1 else 0)
    (hvan : ∀ i a b, i < k → domA' a → domB' b →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * d.V t b * X i t) = 0) :
    ∃ (d' : BilinDecomp spec domA' domB' domC'), d'.R + k = d.R := by
  let specC : BilinSpec := {
    spec with
    nA := spec.nC
    nB := spec.nA
    nC := spec.nB
    entries := spec.entries.map (fun e => { e with a := e.c, b := e.a, c := e.b })
  }
  have htc : ∀ a b c, targetCoeff specC.entries c a b = targetCoeff spec.entries a b c := by
    intro a b c
    change targetCoeff (spec.entries.map (fun e => { e with a := e.c, b := e.a, c := e.b })) c a b =
      targetCoeff spec.entries a b c
    induction spec.entries with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, targetCoeff]
      rw [ih]
      by_cases ha : e.a = a <;> by_cases hb : e.b = b <;> by_cases hc : e.c = c <;>
        simp [ha, hb, hc]
  let dC : BilinDecomp specC domC' domA' domB' := {
    R := d.R
    U := d.W
    V := d.U
    W := d.V
    D := d.D
    hD := d.hD
    hreal := by
      intro c a b hc ha hb
      rw [htc a b c, ← d.hreal a b c ha hb hc]
      apply finSum_congr'
      intro t _
      rw [Int.mul_assoc (d.W t c) (d.U t a) (d.V t b),
          Int.mul_comm (d.W t c) (d.U t a * d.V t b)]
  }
  have hvanC : ∀ i a b, i < k → domA' a → domB' b →
      RaceToZero.Families.ArithmeticLowerBound.finSum dC.R (fun t => X i t * dC.V t a * dC.W t b) = 0 := by
    intro i a b hi ha hb
    rw [← hvan i a b hi ha hb]
    apply finSum_congr'
    intro t _
    rw [Int.mul_assoc (X i t) (d.U t a) (d.V t b),
        Int.mul_comm (X i t) (d.U t a * d.V t b)]
  obtain ⟨dC', hdC'⟩ := elim_rows_modeA specC domC' domA' domB' k dC X Y D1 hD1 hXY hvanC
  refine ⟨{
    R := dC'.R
    U := dC'.V
    V := dC'.W
    W := dC'.U
    D := dC'.D
    hD := dC'.hD
    hreal := by
      intro a b c ha hb hc
      rw [← htc a b c, ← dC'.hreal c a b hc ha hb]
      apply finSum_congr'
      intro t _
      rw [Int.mul_assoc (dC'.U t c) (dC'.V t a) (dC'.W t b),
          Int.mul_comm (dC'.U t c) (dC'.V t a * dC'.W t b)]
  }, hdC'⟩

/-- One support-disjoint block-elimination step in a substitution chain:
    eliminates `k = elimRows.length` linearly independent slices in `mode`
    (certified by `leftInv * submatrix = detScale · I_k`, `detScale ≠ 0` inside
    the current active box) whose entries vanish identically on the next
    residual coordinate box `(nextA, nextB, nextC)`. -/
structure SubstElimStep where
  mode : FlattenMode
  elimRows : List Nat
  witnessCols : List (Nat × Nat)
  submatrix : List (List Int)
  leftInv : List (List Int)
  detScale : Int
  nextA : List Nat
  nextB : List Nat
  nextC : List Nat
  deriving Repr, BEq, DecidableEq

/-- Multi-step support-disjoint block-elimination certificate ending in a
    residual `FlatMinorCert` on the surviving coordinate box. -/
structure BilinSubstitutionCert where
  steps : List SubstElimStep
  finalMinor : FlatMinorCert
  finalRank : Nat
  deriving Repr, BEq, DecidableEq

private theorem contains_iff_mem' (xs : List Nat) (a : Nat) :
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

/-- Check that `(mode, rowIdx, colPair)` maps inside `(curA, curB, curC)`. -/
def flatCoordsInBox (curA curB curC : List Nat) (mode : FlattenMode)
    (rowIdx : Nat) (colPair : Nat × Nat) : Bool :=
  let (a, b, c) := flatCoords mode rowIdx colPair
  curA.contains a && curB.contains b && curC.contains c

/-- Check one `SubstElimStep` from `(curA, curB, curC)` to `(step.nextA, step.nextB, step.nextC)`. -/
def checkSubstElimStep (spec : BilinSpec) (curA curB curC : List Nat) (step : SubstElimStep) : Bool :=
  let k := step.elimRows.length
  (step.witnessCols.length == k) &&
  (step.submatrix.length == k) &&
  (step.leftInv.length == k) &&
  decide (step.detScale ≠ 0) &&
  step.submatrix.all (fun row => row.length == k) &&
  step.leftInv.all (fun row => row.length == k) &&
  step.nextA.all (fun a => curA.contains a) &&
  step.nextB.all (fun b => curB.contains b) &&
  step.nextC.all (fun c => curC.contains c) &&
  (List.range k).all (fun i =>
    (List.range k).all (fun j =>
      let ri := step.elimRows.getD i 0
      let cj := step.witnessCols.getD j (0, 0)
      let (a, b, c) := flatCoords step.mode ri cj
      flatCoordsInBox curA curB curC step.mode ri cj &&
      (matEntry step.submatrix i j == targetCoeff spec.entries a b c))) &&
  (List.range k).all (fun i =>
    (List.range k).all (fun j =>
      let s := RaceToZero.Families.ArithmeticLowerBound.finSum k
        (fun u => matEntry step.leftInv i u * matEntry step.submatrix u j)
      s == (if i == j then step.detScale else 0))) &&
  match step.mode with
  | .modeA =>
    step.elimRows.all (fun a =>
      curA.contains a &&
      step.nextB.all (fun b => step.nextC.all (fun c => targetCoeff spec.entries a b c == 0)))
  | .modeB =>
    step.elimRows.all (fun b =>
      curB.contains b &&
      step.nextA.all (fun a => step.nextC.all (fun c => targetCoeff spec.entries a b c == 0)))
  | .modeC =>
    step.elimRows.all (fun c =>
      curC.contains c &&
      step.nextA.all (fun a => step.nextB.all (fun b => targetCoeff spec.entries a b c == 0)))

/-- Total rank eliminated across a list of `SubstElimStep`s. -/
def substElimTotal : List SubstElimStep → Nat
  | [] => 0
  | s :: rest => s.elimRows.length + substElimTotal rest

/-- Check a sequence of elimination steps starting from `(curA, curB, curC)`,
    returning the final surviving box `(finalA, finalB, finalC)` if valid. -/
def runSubstSteps (spec : BilinSpec) (curA curB curC : List Nat) :
    List SubstElimStep → Option (List Nat × List Nat × List Nat)
  | [] => some (curA, curB, curC)
  | step :: rest =>
    if checkSubstElimStep spec curA curB curC step then
      runSubstSteps spec step.nextA step.nextB step.nextC rest
    else none

/-- Check that `cert : FlatMinorCert` is a valid rank-`r` minor inside box `(boxA, boxB, boxC)`. -/
def checkBilinearMinorInBox (spec : BilinSpec) (boxA boxB boxC : List Nat)
    (cert : FlatMinorCert) (r : Nat) : Bool :=
  (cert.rowIndices.length == r) &&
  (cert.colIndices.length == r) &&
  (cert.submatrix.length == r) &&
  (cert.leftInv.length == r) &&
  decide (cert.detScale ≠ 0) &&
  cert.submatrix.all (fun row => row.length == r) &&
  cert.leftInv.all (fun row => row.length == r) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      let ri := cert.rowIndices.getD i 0
      let cj := cert.colIndices.getD j (0, 0)
      let (a, b, c) := flatCoords cert.mode ri cj
      flatCoordsInBox boxA boxB boxC cert.mode ri cj &&
      (matEntry cert.submatrix i j == targetCoeff spec.entries a b c))) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      let s := RaceToZero.Families.ArithmeticLowerBound.finSum r
        (fun u => matEntry cert.leftInv i u * matEntry cert.submatrix u j)
      s == (if i == j then cert.detScale else 0)))

/-- **Decidable Verifier for Iterated Support-Disjoint Block Substitution
    (`checkBilinearSubstitutionCert`)**:
    Verifies `cert.steps` starting from `[0..nA) × [0..nB) × [0..nC)`, verifies
    `cert.finalMinor` of rank `cert.finalRank` on the surviving box, and checks
    `expectedLB ≤ substElimTotal cert.steps + cert.finalRank`. -/
def checkBilinearSubstitutionCert (spec : BilinSpec) (cert : BilinSubstitutionCert)
    (expectedLB : Nat) : Bool :=
  match runSubstSteps spec (List.range spec.nA) (List.range spec.nB) (List.range spec.nC) cert.steps with
  | none => false
  | some (fA, fB, fC) =>
    checkBilinearMinorInBox spec fA fB fC cert.finalMinor cert.finalRank &&
    decide (expectedLB ≤ substElimTotal cert.steps + cert.finalRank)

private theorem getD_mem_of_lt {α : Type} (xs : List α) (i : Nat) (dflt : α) (hi : i < xs.length) :
    xs.getD i dflt ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => exact List.mem_cons_self _ _
    | succ m =>
      simp only [List.length_cons] at hi
      exact List.mem_cons_of_mem _ (ih m (by omega))

/-- Soundness of one verified `SubstElimStep` on a `BilinDecomp`. -/
private theorem substElimStep_sound
    (spec : BilinSpec)
    (curA curB curC : List Nat)
    (step : SubstElimStep)
    (hstep : checkSubstElimStep spec curA curB curC step = true)
    (d : BilinDecomp spec (fun a => a ∈ curA) (fun b => b ∈ curB) (fun c => c ∈ curC)) :
    ∃ (d' : BilinDecomp spec (fun a => a ∈ step.nextA) (fun b => b ∈ step.nextB) (fun c => c ∈ step.nextC)),
      d'.R + step.elimRows.length = d.R := by
  simp only [checkSubstElimStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hstep
  rcases hstep with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hdet⟩, _⟩, _⟩, hsubA_b⟩, hsubB_b⟩, hsubC_b⟩, hsub⟩, hinv⟩, hvan_b⟩
  have hsubA : ∀ a, a ∈ step.nextA → a ∈ curA := fun a ha => (contains_iff_mem' _ _).mp (hsubA_b a ha)
  have hsubB : ∀ b, b ∈ step.nextB → b ∈ curB := fun b hb => (contains_iff_mem' _ _).mp (hsubB_b b hb)
  have hsubC : ∀ c, c ∈ step.nextC → c ∈ curC := fun c hc => (contains_iff_mem' _ _).mp (hsubC_b c hc)
  let dWeak : BilinDecomp spec (fun a => a ∈ step.nextA) (fun b => b ∈ step.nextB) (fun c => c ∈ step.nextC) := {
    R := d.R
    U := d.U
    V := d.V
    W := d.W
    D := d.D
    hD := d.hD
    hreal := fun a b c ha hb hc => d.hreal a b c (hsubA a ha) (hsubB b hb) (hsubC c hc)
  }
  let k := step.elimRows.length
  have hD1 : d.D * step.detScale ≠ 0 := int_mul_ne_zero' d.hD hdet
  cases hmode : step.mode with
  | modeA =>
    rw [hmode] at hsub hvan_b
    simp only [List.all_eq_true] at hvan_b
    let X : Nat → Nat → Int := fun i t =>
      RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
        matEntry step.leftInv i u * d.U t (step.elimRows.getD u 0))
    let Y : Nat → Nat → Int := fun t j =>
      let cj := step.witnessCols.getD j (0, 0)
      d.V t cj.1 * d.W t cj.2
    have hXY : ∀ i j, i < k → j < k →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          if i = j then d.D * step.detScale else 0 := by
      intro i j hi hj
      have hswap :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.elimRows.getD u 0) * d.V t (step.witnessCols.getD j (0, 0)).1 *
              d.W t (step.witnessCols.getD j (0, 0)).2)) := by
        calc
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j)
              = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                    (matEntry step.leftInv i u * d.U t (step.elimRows.getD u 0)) * Y t j)) := by
                apply finSum_congr'; intro t _; exact (finSum_mul_right' k _ (Y t j)).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    (matEntry step.leftInv i u * d.U t (step.elimRows.getD u 0)) * Y t j)) :=
                (finSum_swap' k d.R _).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  matEntry step.leftInv i u *
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    d.U t (step.elimRows.getD u 0) * d.V t (step.witnessCols.getD j (0, 0)).1 *
                    d.W t (step.witnessCols.getD j (0, 0)).2)) := by
                apply finSum_congr'; intro u _
                rw [← finSum_mul_left']
                apply finSum_congr'; intro t _
                simp only [Y]
                rw [Int.mul_assoc, Int.mul_assoc]
      rw [hswap]
      have hpull :
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.elimRows.getD u 0) * d.V t (step.witnessCols.getD j (0, 0)).1 *
              d.W t (step.witnessCols.getD j (0, 0)).2)) =
          d.D * RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u * matEntry step.submatrix u j) := by
        rw [← finSum_mul_left']
        apply finSum_congr'; intro u hu
        have hsu := hsub u hu j hj
        simp only [flatCoords, flatCoordsInBox, Bool.and_eq_true] at hsu
        rcases hsu with ⟨⟨⟨ha, hb⟩, hc⟩, hmat⟩
        rw [d.hreal _ _ _ ((contains_iff_mem' _ _).mp ha) ((contains_iff_mem' _ _).mp hb) ((contains_iff_mem' _ _).mp hc),
            ← hmat, ← Int.mul_assoc, Int.mul_comm (matEntry step.leftInv i u) d.D, Int.mul_assoc]
      rw [hpull]
      have hij_inv := hinv i hi j hj
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte] at hij_inv ⊢; rw [hij_inv]
      · have hbij : (i == j) = false := by
          cases h' : (i == j) with
          | false => rfl
          | true => exact absurd (eq_of_beq h') hij
        simp only [hbij, Bool.false_eq_true, ↓reduceIte, hij] at hij_inv ⊢; rw [hij_inv, Int.mul_zero]
    have hvan : ∀ i b c, i < k → b ∈ step.nextB → c ∈ step.nextC →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * d.V t b * d.W t c) = 0 := by
      intro i b c hi hb hc
      have hswap :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * d.V t b * d.W t c) =
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.elimRows.getD u 0) * d.V t b * d.W t c)) := by
        calc
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * d.V t b * d.W t c)
              = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                    (matEntry step.leftInv i u * d.U t (step.elimRows.getD u 0)) * (d.V t b * d.W t c))) := by
                apply finSum_congr'; intro t _
                rw [Int.mul_assoc (X i t) (d.V t b) (d.W t c)]
                exact (finSum_mul_right' k _ (d.V t b * d.W t c)).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    (matEntry step.leftInv i u * d.U t (step.elimRows.getD u 0)) * (d.V t b * d.W t c))) :=
                (finSum_swap' k d.R _).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  matEntry step.leftInv i u *
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    d.U t (step.elimRows.getD u 0) * d.V t b * d.W t c)) := by
                apply finSum_congr'; intro u _
                rw [← finSum_mul_left']
                apply finSum_congr'; intro t _
                rw [Int.mul_assoc, Int.mul_assoc]
      rw [hswap]
      apply finSum_zero'
      intro u hu
      have hmem : step.elimRows.getD u 0 ∈ step.elimRows := getD_mem_of_lt step.elimRows u 0 hu
      have hv := hvan_b (step.elimRows.getD u 0) hmem
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
      have ha_cur : step.elimRows.getD u 0 ∈ curA := (contains_iff_mem' _ _).mp hv.1
      have hvb := hv.2 b hb
      simp only [List.all_eq_true, beq_iff_eq] at hvb
      have htz : targetCoeff spec.entries (step.elimRows.getD u 0) b c = 0 := hvb c hc
      rw [d.hreal _ b c ha_cur (hsubB b hb) (hsubC c hc), htz, Int.mul_zero, Int.mul_zero]
    exact elim_rows_modeA spec _ _ _ k dWeak X Y (d.D * step.detScale) hD1 hXY hvan
  | modeB =>
    rw [hmode] at hsub hvan_b
    simp only [List.all_eq_true] at hvan_b
    let X : Nat → Nat → Int := fun i t =>
      RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
        matEntry step.leftInv i u * d.V t (step.elimRows.getD u 0))
    let Y : Nat → Nat → Int := fun t j =>
      let cj := step.witnessCols.getD j (0, 0)
      d.U t cj.1 * d.W t cj.2
    have hXY : ∀ i j, i < k → j < k →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          if i = j then d.D * step.detScale else 0 := by
      intro i j hi hj
      have hswap :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.elimRows.getD u 0) *
              d.W t (step.witnessCols.getD j (0, 0)).2)) := by
        calc
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j)
              = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                    (matEntry step.leftInv i u * d.V t (step.elimRows.getD u 0)) * Y t j)) := by
                apply finSum_congr'; intro t _; exact (finSum_mul_right' k _ (Y t j)).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    (matEntry step.leftInv i u * d.V t (step.elimRows.getD u 0)) * Y t j)) :=
                (finSum_swap' k d.R _).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  matEntry step.leftInv i u *
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.elimRows.getD u 0) *
                    d.W t (step.witnessCols.getD j (0, 0)).2)) := by
                apply finSum_congr'; intro u _
                rw [← finSum_mul_left']
                apply finSum_congr'; intro t _
                simp only [Y]
                have hrw : matEntry step.leftInv i u * d.V t (step.elimRows.getD u 0) *
                    (d.U t (step.witnessCols.getD j (0, 0)).1 * d.W t (step.witnessCols.getD j (0, 0)).2) =
                    matEntry step.leftInv i u *
                    (d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.elimRows.getD u 0) *
                     d.W t (step.witnessCols.getD j (0, 0)).2) := by
                  rw [Int.mul_assoc (matEntry step.leftInv i u)]
                  congr 1
                  rw [← Int.mul_assoc (d.V t _), Int.mul_comm (d.V t _) (d.U t _)]
                exact hrw
      rw [hswap]
      have hpull :
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.elimRows.getD u 0) *
              d.W t (step.witnessCols.getD j (0, 0)).2)) =
          d.D * RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u * matEntry step.submatrix u j) := by
        rw [← finSum_mul_left']
        apply finSum_congr'; intro u hu
        have hsu := hsub u hu j hj
        simp only [flatCoords, flatCoordsInBox, Bool.and_eq_true] at hsu
        rcases hsu with ⟨⟨⟨ha, hb⟩, hc⟩, hmat⟩
        rw [d.hreal _ _ _ ((contains_iff_mem' _ _).mp ha) ((contains_iff_mem' _ _).mp hb) ((contains_iff_mem' _ _).mp hc),
            ← hmat, ← Int.mul_assoc, Int.mul_comm (matEntry step.leftInv i u) d.D, Int.mul_assoc]
      rw [hpull]
      have hij_inv := hinv i hi j hj
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte] at hij_inv ⊢; rw [hij_inv]
      · have hbij : (i == j) = false := by
          cases h' : (i == j) with
          | false => rfl
          | true => exact absurd (eq_of_beq h') hij
        simp only [hbij, Bool.false_eq_true, ↓reduceIte, hij] at hij_inv ⊢; rw [hij_inv, Int.mul_zero]
    have hvan : ∀ i a c, i < k → a ∈ step.nextA → c ∈ step.nextC →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * X i t * d.W t c) = 0 := by
      intro i a c hi ha hc
      have hswap :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * X i t * d.W t c) =
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t a * d.V t (step.elimRows.getD u 0) * d.W t c)) := by
        calc
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * X i t * d.W t c)
              = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                    (matEntry step.leftInv i u * d.V t (step.elimRows.getD u 0)) * (d.U t a * d.W t c))) := by
                apply finSum_congr'; intro t _
                have hrw : d.U t a * X i t * d.W t c = X i t * (d.U t a * d.W t c) := by
                  rw [Int.mul_comm (d.U t a) (X i t), Int.mul_assoc]
                rw [hrw]
                exact (finSum_mul_right' k _ (d.U t a * d.W t c)).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    (matEntry step.leftInv i u * d.V t (step.elimRows.getD u 0)) * (d.U t a * d.W t c))) :=
                (finSum_swap' k d.R _).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  matEntry step.leftInv i u *
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    d.U t a * d.V t (step.elimRows.getD u 0) * d.W t c)) := by
                apply finSum_congr'; intro u _
                rw [← finSum_mul_left']
                apply finSum_congr'; intro t _
                rw [Int.mul_assoc (matEntry step.leftInv i u)]
                congr 1
                rw [← Int.mul_assoc (d.V t _), Int.mul_comm (d.V t _) (d.U t a)]
      rw [hswap]
      apply finSum_zero'
      intro u hu
      have hmem : step.elimRows.getD u 0 ∈ step.elimRows := getD_mem_of_lt step.elimRows u 0 hu
      have hv := hvan_b (step.elimRows.getD u 0) hmem
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
      have hb_cur : step.elimRows.getD u 0 ∈ curB := (contains_iff_mem' _ _).mp hv.1
      have hva := hv.2 a ha
      simp only [List.all_eq_true, beq_iff_eq] at hva
      have htz : targetCoeff spec.entries a (step.elimRows.getD u 0) c = 0 := hva c hc
      rw [d.hreal a _ c (hsubA a ha) hb_cur (hsubC c hc), htz, Int.mul_zero, Int.mul_zero]
    exact elim_rows_modeB spec _ _ _ k dWeak X Y (d.D * step.detScale) hD1 hXY hvan
  | modeC =>
    rw [hmode] at hsub hvan_b
    simp only [List.all_eq_true] at hvan_b
    let X : Nat → Nat → Int := fun i t =>
      RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
        matEntry step.leftInv i u * d.W t (step.elimRows.getD u 0))
    let Y : Nat → Nat → Int := fun t j =>
      let cj := step.witnessCols.getD j (0, 0)
      d.U t cj.1 * d.V t cj.2
    have hXY : ∀ i j, i < k → j < k →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          if i = j then d.D * step.detScale else 0 := by
      intro i j hi hj
      have hswap :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j) =
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.witnessCols.getD j (0, 0)).2 *
              d.W t (step.elimRows.getD u 0))) := by
        calc
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => X i t * Y t j)
              = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                    (matEntry step.leftInv i u * d.W t (step.elimRows.getD u 0)) * Y t j)) := by
                apply finSum_congr'; intro t _; exact (finSum_mul_right' k _ (Y t j)).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    (matEntry step.leftInv i u * d.W t (step.elimRows.getD u 0)) * Y t j)) :=
                (finSum_swap' k d.R _).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  matEntry step.leftInv i u *
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.witnessCols.getD j (0, 0)).2 *
                    d.W t (step.elimRows.getD u 0))) := by
                apply finSum_congr'; intro u _
                rw [← finSum_mul_left']
                apply finSum_congr'; intro t _
                simp only [Y]
                rw [Int.mul_assoc, Int.mul_comm (d.W t _) (d.U t _ * d.V t _)]
      rw [hswap]
      have hpull :
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t (step.witnessCols.getD j (0, 0)).1 * d.V t (step.witnessCols.getD j (0, 0)).2 *
              d.W t (step.elimRows.getD u 0))) =
          d.D * RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u * matEntry step.submatrix u j) := by
        rw [← finSum_mul_left']
        apply finSum_congr'; intro u hu
        have hsu := hsub u hu j hj
        simp only [flatCoords, flatCoordsInBox, Bool.and_eq_true] at hsu
        rcases hsu with ⟨⟨⟨ha, hb⟩, hc⟩, hmat⟩
        rw [d.hreal _ _ _ ((contains_iff_mem' _ _).mp ha) ((contains_iff_mem' _ _).mp hb) ((contains_iff_mem' _ _).mp hc),
            ← hmat, ← Int.mul_assoc, Int.mul_comm (matEntry step.leftInv i u) d.D, Int.mul_assoc]
      rw [hpull]
      have hij_inv := hinv i hi j hj
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte] at hij_inv ⊢; rw [hij_inv]
      · have hbij : (i == j) = false := by
          cases h' : (i == j) with
          | false => rfl
          | true => exact absurd (eq_of_beq h') hij
        simp only [hbij, Bool.false_eq_true, ↓reduceIte, hij] at hij_inv ⊢; rw [hij_inv, Int.mul_zero]
    have hvan : ∀ i a b, i < k → a ∈ step.nextA → b ∈ step.nextB →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * d.V t b * X i t) = 0 := by
      intro i a b hi ha hb
      have hswap :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * d.V t b * X i t) =
          RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
            matEntry step.leftInv i u *
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
              d.U t a * d.V t b * d.W t (step.elimRows.getD u 0))) := by
        calc
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t a * d.V t b * X i t)
              = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                    (matEntry step.leftInv i u * d.W t (step.elimRows.getD u 0)) * (d.U t a * d.V t b))) := by
                apply finSum_congr'; intro t _
                rw [Int.mul_comm (d.U t a * d.V t b) (X i t)]
                exact (finSum_mul_right' k _ (d.U t a * d.V t b)).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    (matEntry step.leftInv i u * d.W t (step.elimRows.getD u 0)) * (d.U t a * d.V t b))) :=
                (finSum_swap' k d.R _).symm
          _ = RaceToZero.Families.ArithmeticLowerBound.finSum k (fun u =>
                  matEntry step.leftInv i u *
                  RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    d.U t a * d.V t b * d.W t (step.elimRows.getD u 0))) := by
                apply finSum_congr'; intro u _
                rw [← finSum_mul_left']
                apply finSum_congr'; intro t _
                rw [Int.mul_assoc, Int.mul_comm (d.W t _) (d.U t a * d.V t b)]
      rw [hswap]
      apply finSum_zero'
      intro u hu
      have hmem : step.elimRows.getD u 0 ∈ step.elimRows := getD_mem_of_lt step.elimRows u 0 hu
      have hv := hvan_b (step.elimRows.getD u 0) hmem
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
      have hc_cur : step.elimRows.getD u 0 ∈ curC := (contains_iff_mem' _ _).mp hv.1
      have hva := hv.2 a ha
      simp only [List.all_eq_true, beq_iff_eq] at hva
      have htz : targetCoeff spec.entries a b (step.elimRows.getD u 0) = 0 := hva b hb
      rw [d.hreal a b _ (hsubA a ha) (hsubB b hb) hc_cur, htz, Int.mul_zero, Int.mul_zero]
    exact elim_rows_modeC spec _ _ _ k dWeak X Y (d.D * step.detScale) hD1 hXY hvan

/-- Soundness of a multi-step elimination chain `runSubstSteps`. -/
private theorem runSubstSteps_sound
    (spec : BilinSpec)
    (steps : List SubstElimStep) :
    ∀ (curA curB curC fA fB fC : List Nat),
      runSubstSteps spec curA curB curC steps = some (fA, fB, fC) →
      ∀ (d : BilinDecomp spec (fun a => a ∈ curA) (fun b => b ∈ curB) (fun c => c ∈ curC)),
        ∃ (d' : BilinDecomp spec (fun a => a ∈ fA) (fun b => b ∈ fB) (fun c => c ∈ fC)),
          d'.R + substElimTotal steps = d.R := by
  induction steps with
  | nil =>
    intro curA curB curC fA fB fC hrun d
    simp only [runSubstSteps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    exact ⟨d, by simp [substElimTotal]⟩
  | cons step rest ih =>
    intro curA curB curC fA fB fC hrun d
    simp only [runSubstSteps] at hrun
    cases hc : checkSubstElimStep spec curA curB curC step with
    | false => rw [hc] at hrun; cases hrun
    | true =>
      simp only [hc, ↓reduceIte] at hrun
      obtain ⟨d1, hd1⟩ := substElimStep_sound spec curA curB curC step hc d
      obtain ⟨d2, hd2⟩ := ih step.nextA step.nextB step.nextC fA fB fC hrun d1
      exact ⟨d2, by simp only [substElimTotal]; omega⟩

/-- Rank lower bound of a `FlatMinorCert` inside a surviving box on an abstract `BilinDecomp`. -/
private theorem minorInBox_sound
    (spec : BilinSpec)
    (boxA boxB boxC : List Nat)
    (cert : FlatMinorCert)
    (r : Nat)
    (hcert : checkBilinearMinorInBox spec boxA boxB boxC cert r = true)
    (d : BilinDecomp spec (fun a => a ∈ boxA) (fun b => b ∈ boxB) (fun c => c ∈ boxC)) :
    r ≤ d.R := by
  simp only [checkBilinearMinorInBox, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdet⟩, _⟩, _⟩, hsub⟩, hinv⟩
  let leftF : Nat → Nat → Int := fun t rowIdx =>
    match cert.mode with
    | .modeA => d.U t rowIdx
    | .modeB => d.V t rowIdx
    | .modeC => d.W t rowIdx
  let rightF : Nat → Nat × Nat → Int := fun t colPair =>
    match cert.mode with
    | .modeA => d.V t colPair.1 * d.W t colPair.2
    | .modeB => d.U t colPair.1 * d.W t colPair.2
    | .modeC => d.U t colPair.1 * d.V t colPair.2
  have hmul_eq : ∀ t rowIdx colPair,
      let (a, b, c) := flatCoords cert.mode rowIdx colPair
      leftF t rowIdx * rightF t colPair = d.U t a * d.V t b * d.W t c := by
    intro t rowIdx colPair
    cases hm : cert.mode with
    | modeA => simp only [flatCoords, leftF, rightF, hm]; rw [← Int.mul_assoc]
    | modeB =>
      simp only [flatCoords, leftF, rightF, hm]
      rw [← Int.mul_assoc, Int.mul_comm (d.V t rowIdx) (d.U t colPair.1)]
    | modeC =>
      simp only [flatCoords, leftF, rightF, hm]
      rw [Int.mul_comm (d.W t rowIdx) (d.U t colPair.1 * d.V t colPair.2)]
  let A : Nat → Nat → Int := fun i t =>
    RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
      matEntry cert.leftInv i u * leftF t (cert.rowIndices.getD u 0))
  let B : Nat → Nat → Int := fun t j => rightF t (cert.colIndices.getD j (0, 0))
  have hD' : d.D * cert.detScale ≠ 0 := int_mul_ne_zero' d.hD hdet
  have hAB : ∀ i j, i < r → j < r →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => A i t * B t j) =
      if i = j then d.D * cert.detScale else 0 := by
    intro i j hi hj
    have hswap :
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => A i t * B t j) =
        RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
          matEntry cert.leftInv i u *
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
            leftF t (cert.rowIndices.getD u 0) * rightF t (cert.colIndices.getD j (0, 0)))) := by
      calc
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => A i t * B t j)
            = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
                  (matEntry cert.leftInv i u * leftF t (cert.rowIndices.getD u 0)) * B t j)) := by
              apply finSum_congr'; intro t _; exact (finSum_mul_right' r _ (B t j)).symm
        _ = RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
                RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  (matEntry cert.leftInv i u * leftF t (cert.rowIndices.getD u 0)) * B t j)) :=
              (finSum_swap' r d.R _).symm
        _ = RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
                matEntry cert.leftInv i u *
                RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                  leftF t (cert.rowIndices.getD u 0) * rightF t (cert.colIndices.getD j (0, 0)))) := by
              apply finSum_congr'; intro u _
              rw [← finSum_mul_left']
              apply finSum_congr'; intro t _
              rw [Int.mul_assoc]
    rw [hswap]
    have hpull :
        RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
          matEntry cert.leftInv i u *
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
            leftF t (cert.rowIndices.getD u 0) * rightF t (cert.colIndices.getD j (0, 0)))) =
        d.D * RaceToZero.Families.ArithmeticLowerBound.finSum r (fun u =>
          matEntry cert.leftInv i u * matEntry cert.submatrix u j) := by
      rw [← finSum_mul_left']
      apply finSum_congr'; intro u hu
      have hsu := hsub u hu j hj
      simp only [flatCoordsInBox, Bool.and_eq_true] at hsu
      rcases hsu with ⟨⟨⟨ha, hb⟩, hc⟩, hmat⟩
      have heqSum :
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
            leftF t (cert.rowIndices.getD u 0) * rightF t (cert.colIndices.getD j (0, 0))) =
          RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
            let (a, b, c) := flatCoords cert.mode (cert.rowIndices.getD u 0) (cert.colIndices.getD j (0, 0))
            d.U t a * d.V t b * d.W t c) := by
        apply finSum_congr'; intro t _
        exact hmul_eq t (cert.rowIndices.getD u 0) (cert.colIndices.getD j (0, 0))
      rw [heqSum]
      dsimp only
      rw [d.hreal _ _ _ ((contains_iff_mem' _ _).mp ha) ((contains_iff_mem' _ _).mp hb) ((contains_iff_mem' _ _).mp hc),
          ← hmat, ← Int.mul_assoc, Int.mul_comm (matEntry cert.leftInv i u) d.D, Int.mul_assoc]
    rw [hpull]
    have hij_inv := hinv i hi j hj
    by_cases hij : i = j
    · subst hij; simp only [beq_self_eq_true, ↓reduceIte] at hij_inv ⊢; rw [hij_inv]
    · have hbij : (i == j) = false := by
        cases h' : (i == j) with
        | false => rfl
        | true => exact absurd (eq_of_beq h') hij
      simp only [hbij, Bool.false_eq_true, ↓reduceIte, hij] at hij_inv ⊢; rw [hij_inv, Int.mul_zero]
  exact int_matrix_rank_le r d.R A B (d.D * cert.detScale) hD' hAB

/-- Convert a verified `checkBilinearTensor` list of terms into an initial `BilinDecomp`
    over `[0..nA) × [0..nB) × [0..nC)`. -/
private theorem decomp_of_checkBilinearTensor
    (spec : BilinSpec)
    (denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps : Nat)
    (terms : List BilinTerm)
    (hchk : checkBilinearTensor
      { spec with
        maxRank := maxRank
        maxAddOps := maxAddOps
        maxCoeffAbs := maxCoeffAbs
        maxDenom := maxDenom }
      denom terms expectedRank expectedAddOps = true) :
    ∃ (d : BilinDecomp spec (fun a => a ∈ List.range spec.nA)
                            (fun b => b ∈ List.range spec.nB)
                            (fun c => c ∈ List.range spec.nC)),
      d.R = terms.length ∧ expectedRank = terms.length := by
  let spec' : BilinSpec :=
    { spec with
      maxRank := maxRank
      maxAddOps := maxAddOps
      maxCoeffAbs := maxCoeffAbs
      maxDenom := maxDenom }
  change checkBilinearTensor spec' denom terms expectedRank expectedAddOps = true at hchk
  simp only [checkBilinearTensor, checkBilinMeta, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hD1⟩, _⟩, hEnt⟩, hTval⟩, hRank⟩, _⟩, _⟩, _⟩, hSlices⟩
  have hTlt : termsIndicesLt spec'.nA spec'.nB terms = true := allTermsValid_implies_lt hTval
  have hdnz : Int.ofNat denom ≠ 0 := by
    intro h; have := congrArg Int.toNat h; simp at this; omega
  refine ⟨{
    R := terms.length
    U := fun t a => coeffSparse (terms.getD t emptyTerm).u a
    V := fun t b => coeffSparse (terms.getD t emptyTerm).v b
    W := fun t c => coeffSparse (terms.getD t emptyTerm).w c
    D := Int.ofNat denom
    hD := hdnz
    hreal := by
      intro a b c ha hb hc
      rw [List.mem_range] at ha hb hc
      have hmem : c ∈ List.range spec'.nC := List.mem_range.mpr hc
      have hSc : checkSlice spec' denom terms c = true := checkSlicesList_mem hSlices hmem
      have htc := checkSlice_sound spec' denom terms c hTlt hEnt hSc a b ha hb
      have hfac := finSum_eq_termsCoeff .modeA terms a (b, c)
      dsimp only [flatCoords, termLeftFactor, termRightFactor] at hfac
      rw [← htc, ← hfac]
      apply finSum_congr'; intro t _
      rw [Int.mul_assoc]
  }, rfl, hRank.symm⟩

/-- **Master Soundness Theorem (`checkBilinearSubstitutionCert_sound`)**:
    If `checkBilinearSubstitutionCert spec cert expectedLB = true`, then ANY valid
    bilinear decomposition `terms` accepted by `checkBilinearTensor` for `spec`
    (under ANY positive scale `denom ≥ 1` and ANY resource limits) satisfies
    `expectedLB ≤ terms.length ∧ expectedLB ≤ expectedRank`. -/
theorem checkBilinearSubstitutionCert_sound
    (spec : BilinSpec)
    (cert : BilinSubstitutionCert)
    (expectedLB : Nat)
    (hcert : checkBilinearSubstitutionCert spec cert expectedLB = true) :
    ∀ (denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps : Nat)
      (terms : List BilinTerm),
      checkBilinearTensor
        { spec with
          maxRank := maxRank
          maxAddOps := maxAddOps
          maxCoeffAbs := maxCoeffAbs
          maxDenom := maxDenom }
        denom terms expectedRank expectedAddOps = true →
      expectedLB ≤ terms.length ∧ expectedLB ≤ expectedRank := by
  unfold checkBilinearSubstitutionCert at hcert
  cases hrun : runSubstSteps spec (List.range spec.nA) (List.range spec.nB) (List.range spec.nC) cert.steps with
  | none => rw [hrun] at hcert; cases hcert
  | some finalBox =>
    rcases finalBox with ⟨fA, fB, fC⟩
    rw [hrun] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨hminor, hlb⟩
    intro denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps terms hchk
    obtain ⟨d0, hd0R, hExpR⟩ := decomp_of_checkBilinearTensor spec denom maxRank maxAddOps
      maxCoeffAbs maxDenom expectedRank expectedAddOps terms hchk
    obtain ⟨df, hdf⟩ := runSubstSteps_sound spec cert.steps _ _ _ fA fB fC hrun d0
    have hfin := minorInBox_sound spec fA fB fC cert.finalMinor cert.finalRank hminor df
    exact ⟨by omega, by omega⟩

-- ============================================================================
-- Part C: Exact Quotient-Rank & Hopcroft-Kerr / Winograd `<2,2,2> ≥ 7` Theorem
-- (`checkBilinearQuotientRankCert` & `checkBilinearQuotientRankCert_sound`)
-- ============================================================================

private theorem skipIdx_lt {p t k : Nat} (_hp : p < k + 1) (ht : t < k) :
    skipIdx p t < k + 1 := by
  unfold skipIdx; split <;> omega

private theorem skipIdx_ne {p t : Nat} : skipIdx p t ≠ p := by
  unfold skipIdx; split <;> omega

private theorem skipIdx_inj {p t1 t2 : Nat} (h : skipIdx p t1 = skipIdx p t2) : t1 = t2 := by
  unfold skipIdx at h
  split at h <;> split at h <;> omega

/-- **Fraction-Free Basis & Dual-Basis Extraction (`exists_basis_and_dual`)**:
    If `U` (`r × R`) and `B` (`R × r`) satisfy `U * B = D · I_r` (`D ≠ 0`),
    then there exist `r` pairwise distinct column indices `piv : Nat → Nat` (`< R`),
    an `r × r` integer dual matrix `Adj : Nat → Nat → Int`, and `Δ ≠ 0` such that
    `∑_{k < r} Adj i k * U k (piv j) = if i = j then Δ else 0`. -/
private theorem exists_basis_and_dual (r : Nat) :
    ∀ (R : Nat) (U B : Nat → Nat → Int) (D : Int),
      D ≠ 0 →
      (∀ i j, i < r → j < r →
        RaceToZero.Families.ArithmeticLowerBound.finSum R (fun t => U i t * B t j) =
          if i = j then D else 0) →
      ∃ (piv : Nat → Nat) (Adj : Nat → Nat → Int) (Δ : Int),
        Δ ≠ 0 ∧
        (∀ i, i < r → piv i < R) ∧
        (∀ i j, i < r → j < r → piv i = piv j → i = j) ∧
        (∀ i j, i < r → j < r →
          RaceToZero.Families.ArithmeticLowerBound.finSum r (fun k => Adj i k * U k (piv j)) =
            if i = j then Δ else 0) := by
  induction r with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨fun _ => 0, fun _ _ => 0, 1, by omega, fun _ h => by omega, fun _ _ h => by omega, fun _ _ h => by omega⟩
  | succ m ih =>
    intro R U B D hD hUB
    cases R with
    | zero =>
      have h00 := hUB 0 0 (by omega) (by omega)
      simp [RaceToZero.Families.ArithmeticLowerBound.finSum] at h00
      exact absurd h00.symm hD
    | succ R' =>
      have h00 := hUB 0 0 (by omega) (by omega)
      simp only [↓reduceIte] at h00
      have hne0 : RaceToZero.Families.ArithmeticLowerBound.finSum (R' + 1) (fun t => U 0 t * B t 0) ≠ 0 := by
        rw [h00]; exact hD
      obtain ⟨p, hp, hprod⟩ := finSum_exists_ne_zero' (R' + 1) (fun t => U 0 t * B t 0) hne0
      let a := U 0 p
      have ha : a ≠ 0 := by
        intro hz
        have : U 0 p * B p 0 = 0 := by change a * B p 0 = 0; rw [hz, Int.zero_mul]
        exact hprod this
      let U' : Nat → Nat → Int := fun i t => a * U (i + 1) (skipIdx p t) - U (i + 1) p * U 0 (skipIdx p t)
      let B' : Nat → Nat → Int := fun t j => B (skipIdx p t) (j + 1)
      have hD' : a * D ≠ 0 := int_mul_ne_zero' ha hD
      have hUB' : ∀ i j, i < m → j < m →
          RaceToZero.Families.ArithmeticLowerBound.finSum R' (fun t => U' i t * B' t j) =
            if i = j then a * D else 0 := by
        intro i j hi hj
        have hexp : (fun t => U' i t * B' t j) =
            (fun t => a * (U (i + 1) (skipIdx p t) * B (skipIdx p t) (j + 1)) -
                      U (i + 1) p * (U 0 (skipIdx p t) * B (skipIdx p t) (j + 1))) := by
          funext t; simp only [U', B', Int.sub_mul, Int.mul_assoc]
        rw [hexp, finSum_sub', finSum_mul_left', finSum_mul_left']
        have hfull1 := hUB (i + 1) (j + 1) (by omega) (by omega)
        have hsk1 := finSum_skipIdx' R' p hp (fun t => U (i + 1) t * B t (j + 1))
        have hs1 : RaceToZero.Families.ArithmeticLowerBound.finSum R'
            (fun t => U (i + 1) (skipIdx p t) * B (skipIdx p t) (j + 1)) =
            (if i + 1 = j + 1 then D else 0) - U (i + 1) p * B p (j + 1) := by omega
        have hfull0 := hUB 0 (j + 1) (by omega) (by omega)
        have h0ne : ¬ (0 = j + 1) := by omega
        simp only [h0ne, ↓reduceIte] at hfull0
        have hsk0 := finSum_skipIdx' R' p hp (fun t => U 0 t * B t (j + 1))
        have hs0 : RaceToZero.Families.ArithmeticLowerBound.finSum R'
            (fun t => U 0 (skipIdx p t) * B (skipIdx p t) (j + 1)) = -(a * B p (j + 1)) := by
          change RaceToZero.Families.ArithmeticLowerBound.finSum (R' + 1)
            (fun t => U 0 t * B t (j + 1)) =
            a * B p (j + 1) +
            RaceToZero.Families.ArithmeticLowerBound.finSum R'
              (fun t => U 0 (skipIdx p t) * B (skipIdx p t) (j + 1)) at hsk0
          omega
        rw [hs1, hs0, Int.mul_sub, Int.mul_neg, Int.sub_neg]
        have hcomm : a * (U (i + 1) p * B p (j + 1)) = U (i + 1) p * (a * B p (j + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm a (U (i + 1) p), Int.mul_assoc]
        have hres : a * (if i + 1 = j + 1 then D else 0) - a * (U (i + 1) p * B p (j + 1)) +
            U (i + 1) p * (a * B p (j + 1)) = a * (if i + 1 = j + 1 then D else 0) := by omega
        rw [hres]
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : ¬ (i + 1 = j + 1) := by omega
          simp [hij, hij']
      obtain ⟨piv', Adj', Δ', hΔ', hpivLt, hpivInj, hDual'⟩ := ih R' U' B' (a * D) hD' hUB'
      let piv : Nat → Nat := fun j => match j with | 0 => p | j' + 1 => skipIdx p (piv' j')
      -- Rows `1..m` of intermediate dual matrix `L`:
      let Lrow : Nat → Nat → Int := fun i k =>
        match k with
        | 0 => -(RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U (u + 1) p))
        | u + 1 => a * Adj' i u
      have hsplit_sum : ∀ (f : Nat → Int),
          RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) f =
          f 0 + RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => f (u + 1)) := by
        intro f
        have h := finSum_skipIdx' m 0 (by omega) f
        have hsk : (fun u => f (skipIdx 0 u)) = (fun u => f (u + 1)) := by
          funext u; unfold skipIdx; simp
        rw [hsk] at h
        exact h
      have hLrow_p : ∀ i, i < m →
          RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow i k * U k p) = 0 := by
        intro i hi
        rw [hsplit_sum]
        simp only [Lrow]
        have h1 : RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => a * Adj' i u * U (u + 1) p) =
            a * RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U (u + 1) p) := by
          rw [← finSum_mul_left']
          apply finSum_congr'; intro u _; rw [Int.mul_assoc]
        rw [h1]
        have hcomm : -(RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U (u + 1) p)) * U 0 p =
            -(a * RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U (u + 1) p)) := by
          change -(RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U (u + 1) p)) * a = _
          rw [Int.neg_mul, Int.mul_comm]
        rw [hcomm]; omega
      have hLrow_succ : ∀ i j, i < m → j < m →
          RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow i k * U k (skipIdx p (piv' j))) =
            if i = j then Δ' else 0 := by
        intro i j hi hj
        rw [hsplit_sum]
        simp only [Lrow]
        have htarget := hDual' i j hi hj
        have hrew :
            RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U' u (piv' j)) =
            RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => a * Adj' i u * U (u + 1) (skipIdx p (piv' j))) -
            (RaceToZero.Families.ArithmeticLowerBound.finSum m (fun u => Adj' i u * U (u + 1) p)) * U 0 (skipIdx p (piv' j)) := by
          have hexp : (fun u => Adj' i u * U' u (piv' j)) =
              (fun u => a * Adj' i u * U (u + 1) (skipIdx p (piv' j)) -
                        (Adj' i u * U (u + 1) p) * U 0 (skipIdx p (piv' j))) := by
            funext u
            simp only [U', Int.mul_sub]
            have h1 : Adj' i u * (a * U (u + 1) (skipIdx p (piv' j))) =
                a * Adj' i u * U (u + 1) (skipIdx p (piv' j)) := by
              rw [← Int.mul_assoc, Int.mul_comm (Adj' i u) a]
            have h2 : Adj' i u * (U (u + 1) p * U 0 (skipIdx p (piv' j))) =
                Adj' i u * U (u + 1) p * U 0 (skipIdx p (piv' j)) := by
              rw [← Int.mul_assoc]
            rw [h1, h2]
          rw [hexp, finSum_sub', finSum_mul_right']
        rw [hrew] at htarget
        rw [Int.neg_mul]
        omega
      let Adj : Nat → Nat → Int := fun i k =>
        match i with
        | 0 => (if k = 0 then Δ' else 0) -
               RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s => U 0 (skipIdx p (piv' s)) * Lrow s k)
        | i' + 1 => a * Lrow i' k
      refine ⟨piv, Adj, a * Δ', int_mul_ne_zero' ha hΔ', ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hp
        | succ i' => exact skipIdx_lt hp (hpivLt i' (by omega))
      · intro i j hi hj heq
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' => exact absurd heq.symm skipIdx_ne
        | succ i' =>
          cases j with
          | zero => exact absurd heq skipIdx_ne
          | succ j' =>
            have h1 := skipIdx_inj heq
            have h2 := hpivInj i' j' (by omega) (by omega) h1
            omega
      · intro i j hi hj
        cases i with
        | zero =>
          have hsub_exp :
              RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Adj 0 k * U k (piv j)) =
              Δ' * U 0 (piv j) -
              RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                U 0 (skipIdx p (piv' s)) *
                RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow s k * U k (piv j))) := by
            have h1 : (fun k => Adj 0 k * U k (piv j)) =
                (fun k => (if k = 0 then Δ' else 0) * U k (piv j) -
                  (RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s => U 0 (skipIdx p (piv' s)) * Lrow s k)) * U k (piv j)) := by
              funext k; simp only [Adj, Int.sub_mul]
            rw [h1, finSum_sub']
            have hfirst : RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1)
                (fun k => (if k = 0 then Δ' else 0) * U k (piv j)) = Δ' * U 0 (piv j) := by
              rw [hsplit_sum]
              simp only [↓reduceIte]
              have hz : RaceToZero.Families.ArithmeticLowerBound.finSum m
                  (fun u => (if u + 1 = 0 then Δ' else 0) * U (u + 1) (piv j)) = 0 := by
                apply finSum_zero'; intro u _; simp
              rw [hz]; omega
            have hsec :
                RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k =>
                  (RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s => U 0 (skipIdx p (piv' s)) * Lrow s k)) * U k (piv j)) =
                RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                  U 0 (skipIdx p (piv' s)) *
                  RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow s k * U k (piv j))) := by
              calc
                RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k =>
                    (RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s => U 0 (skipIdx p (piv' s)) * Lrow s k)) * U k (piv j))
                    = RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k =>
                        RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                          (U 0 (skipIdx p (piv' s)) * Lrow s k) * U k (piv j))) := by
                      apply finSum_congr'; intro k _; exact (finSum_mul_right' m _ (U k (piv j))).symm
                _ = RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                        RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k =>
                          (U 0 (skipIdx p (piv' s)) * Lrow s k) * U k (piv j))) :=
                      (finSum_swap' m (m + 1) _).symm
                _ = RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                        U 0 (skipIdx p (piv' s)) *
                        RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow s k * U k (piv j))) := by
                      apply finSum_congr'; intro s _
                      rw [← finSum_mul_left']
                      apply finSum_congr'; intro k _
                      rw [Int.mul_assoc]
            rw [hfirst, hsec]
          rw [hsub_exp]
          cases j with
          | zero =>
            simp only [piv, ↓reduceIte]
            have hz : RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                U 0 (skipIdx p (piv' s)) *
                RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow s k * U k p)) = 0 := by
              apply finSum_zero'; intro s hs
              rw [hLrow_p s hs, Int.mul_zero]
            rw [hz, Int.sub_zero]
            change Δ' * a = a * Δ'
            exact Int.mul_comm Δ' a
          | succ j' =>
            simp only [piv, show ¬ (0 = j' + 1) from by omega, ↓reduceIte]
            have hsingle : RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                U 0 (skipIdx p (piv' s)) *
                RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow s k * U k (skipIdx p (piv' j')))) =
                U 0 (skipIdx p (piv' j')) * Δ' := by
              have hc : RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                  U 0 (skipIdx p (piv' s)) *
                  RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow s k * U k (skipIdx p (piv' j')))) =
                  RaceToZero.Families.ArithmeticLowerBound.finSum m (fun s =>
                    if s = j' then U 0 (skipIdx p (piv' j')) * Δ' else 0) := by
                apply finSum_congr'; intro s hs
                rw [hLrow_succ s j' hs (by omega)]
                by_cases hsj : s = j'
                · subst hsj; simp
                · simp [hsj]
              rw [hc]
              -- Evaluate delta sum over `m` with `j' < m`
              have hdelta : ∀ (n idx : Nat) (v : Int), idx < n →
                  RaceToZero.Families.ArithmeticLowerBound.finSum n (fun s => if s = idx then v else 0) = v := by
                intro n idx v hidx
                induction n with
                | zero => omega
                | succ l ihl =>
                  simp only [RaceToZero.Families.ArithmeticLowerBound.finSum]
                  by_cases he : l = idx
                  · subst he
                    have hz : RaceToZero.Families.ArithmeticLowerBound.finSum l (fun s => if s = l then v else 0) = 0 := by
                      apply finSum_zero'; intro s hs
                      have hne : ¬ (s = l) := by omega
                      simp only [hne, ↓reduceIte]
                    rw [hz]; simp
                  · have hne : ¬ (l = idx) := he
                    simp only [hne, ↓reduceIte, Int.add_zero]
                    exact ihl (by omega)
              exact hdelta m j' _ (by omega)
            rw [hsingle, Int.mul_comm Δ' (U 0 (skipIdx p (piv' j')))]
            omega
        | succ i' =>
          have hpull : RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Adj (i' + 1) k * U k (piv j)) =
              a * RaceToZero.Families.ArithmeticLowerBound.finSum (m + 1) (fun k => Lrow i' k * U k (piv j)) := by
            rw [← finSum_mul_left']
            apply finSum_congr'; intro k _
            simp only [Adj, Int.mul_assoc]
          rw [hpull]
          cases j with
          | zero =>
            simp only [piv, show ¬ (i' + 1 = 0) from by omega, ↓reduceIte]
            rw [hLrow_p i' (by omega), Int.mul_zero]
          | succ j' =>
            simp only [piv]
            rw [hLrow_succ i' j' (by omega) (by omega)]
            by_cases hij : i' = j'
            · subst hij; simp
            · have : ¬ (i' + 1 = j' + 1) := by omega
              simp [hij, this]

/-- Target tensor entry for `<2,2,2>` matrix multiplication over `4 × 4 × 4`. -/
def matMul222Target (i j k : Nat) : Int :=
  if (i == 0 && j == 0 && k == 0) ||
     (i == 1 && j == 2 && k == 0) ||
     (i == 0 && j == 1 && k == 1) ||
     (i == 1 && j == 3 && k == 1) ||
     (i == 2 && j == 0 && k == 2) ||
     (i == 3 && j == 2 && k == 2) ||
     (i == 2 && j == 1 && k == 3) ||
     (i == 3 && j == 3 && k == 3) then 1 else 0

private abbrev Vec4 := Int × Int × Int × Int

private def det2v (x : Vec4) : Int := x.1 * x.2.2.2 - x.2.1 * x.2.2.1

private def bilinDet2v (x y : Vec4) : Int :=
  x.1 * y.2.2.2 + y.1 * x.2.2.2 - x.2.1 * y.2.2.1 - y.2.1 * x.2.2.1

private theorem det2v_lincomb (α β : Int) (x y : Vec4) :
    det2v (α * x.1 + β * y.1, α * x.2.1 + β * y.2.1, α * x.2.2.1 + β * y.2.2.1, α * x.2.2.2 + β * y.2.2.2) =
    α * α * det2v x + β * β * det2v y + α * β * bilinDet2v x y := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  simp only [det2v, bilinDet2v]
  have h1 : (α * x0 + β * y0) * (α * x3 + β * y3) =
      α * α * (x0 * x3) + β * β * (y0 * y3) + α * β * (x0 * y3 + y0 * x3) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : α * x0 * (α * x3) = α * α * (x0 * x3) := by
      rw [Int.mul_assoc α x0, ← Int.mul_assoc x0 α, Int.mul_comm x0 α, Int.mul_assoc α x0, ← Int.mul_assoc α α]
    have e2 : β * y0 * (β * y3) = β * β * (y0 * y3) := by
      rw [Int.mul_assoc β y0, ← Int.mul_assoc y0 β, Int.mul_comm y0 β, Int.mul_assoc β y0, ← Int.mul_assoc β β]
    have e3 : α * x0 * (β * y3) = α * β * (x0 * y3) := by
      rw [Int.mul_assoc α x0, ← Int.mul_assoc x0 β, Int.mul_comm x0 β, Int.mul_assoc β x0, ← Int.mul_assoc α β]
    have e4 : β * y0 * (α * x3) = α * β * (y0 * x3) := by
      rw [Int.mul_assoc β y0, ← Int.mul_assoc y0 α, Int.mul_comm y0 α, Int.mul_assoc α y0, ← Int.mul_assoc β α, Int.mul_comm β α]
    rw [e1, e2, e3, e4]; omega
  have h2 : (α * x1 + β * y1) * (α * x2 + β * y2) =
      α * α * (x1 * x2) + β * β * (y1 * y2) + α * β * (x1 * y2 + y1 * x2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : α * x1 * (α * x2) = α * α * (x1 * x2) := by
      rw [Int.mul_assoc α x1, ← Int.mul_assoc x1 α, Int.mul_comm x1 α, Int.mul_assoc α x1, ← Int.mul_assoc α α]
    have e2 : β * y1 * (β * y2) = β * β * (y1 * y2) := by
      rw [Int.mul_assoc β y1, ← Int.mul_assoc y1 β, Int.mul_comm y1 β, Int.mul_assoc β y1, ← Int.mul_assoc β β]
    have e3 : α * x1 * (β * y2) = α * β * (x1 * y2) := by
      rw [Int.mul_assoc α x1, ← Int.mul_assoc x1 β, Int.mul_comm x1 β, Int.mul_assoc β x1, ← Int.mul_assoc α β]
    have e4 : β * y1 * (α * x2) = α * β * (y1 * x2) := by
      rw [Int.mul_assoc β y1, ← Int.mul_assoc y1 α, Int.mul_comm y1 α, Int.mul_assoc α y1, ← Int.mul_assoc β α, Int.mul_comm β α]
    rw [e1, e2, e3, e4]; omega
  rw [h1, h2, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
  omega

/-- Any nonzero `2 × 2` integer matrix with `det = 0` factors fraction-free as `s * A = p q^T`. -/
private theorem rank1_factor_int (x : Vec4)
    (hne : x.1 ≠ 0 ∨ x.2.1 ≠ 0 ∨ x.2.2.1 ≠ 0 ∨ x.2.2.2 ≠ 0)
    (hdet : det2v x = 0) :
    ∃ (s p0 p1 q0 q1 : Int),
      s ≠ 0 ∧ (p0 ≠ 0 ∨ p1 ≠ 0) ∧ (q0 ≠ 0 ∨ q1 ≠ 0) ∧
      s * x.1 = p0 * q0 ∧ s * x.2.1 = p0 * q1 ∧
      s * x.2.2.1 = p1 * q0 ∧ s * x.2.2.2 = p1 * q1 := by
  rcases x with ⟨a, b, c, d⟩
  simp only [det2v] at hdet
  have had : a * d = b * c := by omega
  rcases hne with ha | hb | hc | hd
  · exact ⟨a, a, c, a, b, ha, Or.inl ha, Or.inl ha, rfl, rfl, Int.mul_comm a c, by rw [had, Int.mul_comm]⟩
  · exact ⟨b, b, d, a, b, hb, Or.inl hb, Or.inr hb, rfl, rfl, by rw [← had, Int.mul_comm d a], Int.mul_comm b d⟩
  · exact ⟨c, a, c, c, d, hc, Or.inr hc, Or.inl hc, Int.mul_comm c a, by rw [Int.mul_comm c b, ← had], rfl, rfl⟩
  · exact ⟨d, b, d, c, d, hd, Or.inr hd, Or.inr hd, by rw [Int.mul_comm d a, had], Int.mul_comm d b, rfl, rfl⟩

/-- Cauchy-Binet identity for `bilinDet2v` of two rank-1 integer matrices `s1 * X = p1 q1^T`
    and `s2 * Y = p2 q2^T`: `s1 * s2 * bilinDet2v X Y = (p1 × p2) * (q1 × q2)`! -/
private theorem bilinDet_rank1_eq
    (x y : Vec4) (s1 s2 p10 p11 q10 q11 p20 p21 q20 q21 : Int)
    (hx0 : s1 * x.1 = p10 * q10) (hx1 : s1 * x.2.1 = p10 * q11)
    (hx2 : s1 * x.2.2.1 = p11 * q10) (hx3 : s1 * x.2.2.2 = p11 * q11)
    (hy0 : s2 * y.1 = p20 * q20) (hy1 : s2 * y.2.1 = p20 * q21)
    (hy2 : s2 * y.2.2.1 = p21 * q20) (hy3 : s2 * y.2.2.2 = p21 * q21) :
    s1 * s2 * bilinDet2v x y = (p10 * p21 - p11 * p20) * (q10 * q21 - q11 * q20) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  dsimp only at hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
  simp only [bilinDet2v]
  have hmul : ∀ (a b c d : Int), (s1 * s2) * (a * b) = (s1 * a) * (s2 * b) := by
    intro a b _ _
    rw [Int.mul_assoc s1 s2, ← Int.mul_assoc s2 a, Int.mul_comm s2 a, Int.mul_assoc s1 a, Int.mul_assoc]
  have hmul' : ∀ (a b : Int), (s1 * s2) * (b * a) = (s1 * a) * (s2 * b) := by
    intro a b
    rw [Int.mul_comm b a]
    exact hmul a b 0 0
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
  rw [hmul x0 y3 0 0, hmul' x3 y0, hmul x1 y2 0 0, hmul' x2 y1]
  rw [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
  -- Expand RHS: `(p10 * p21 - p11 * p20) * (q10 * q21 - q11 * q20)`
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have rearrange : ∀ (a b c d : Int), (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    rw [Int.mul_assoc a b, ← Int.mul_assoc b c, Int.mul_comm b c, Int.mul_assoc a c, Int.mul_assoc]
  have r1 : p10 * q10 * (p21 * q21) = p10 * p21 * (q10 * q21) := rearrange p10 q10 p21 q21
  have r2 : p11 * q11 * (p20 * q20) = p11 * p20 * (q11 * q20) := rearrange p11 q11 p20 q20
  have r3 : p10 * q11 * (p21 * q20) = p10 * p21 * (q11 * q20) := by
    rw [rearrange p10 q11 p21 q20, Int.mul_comm q11 q20]
  have r4 : p11 * q10 * (p20 * q21) = p11 * p20 * (q10 * q21) := by
    rw [rearrange p11 q10 p20 q21, Int.mul_comm q10 q21]
  rw [r1, r2, r3, r4]
  omega

/-- Cramer/cross-product identity in `ℤ^2`: `(q2 × q3) q1 + (q3 × q1) q2 + (q1 × q2) q3 = 0`. -/
private theorem cross_jacobi_2d (a0 a1 b0 b1 c0 c1 : Int) :
    (b0 * c1 - b1 * c0) * a0 + (c0 * a1 - c1 * a0) * b0 + (a0 * b1 - a1 * b0) * c0 = 0 ∧
    (b0 * c1 - b1 * c0) * a1 + (c0 * a1 - c1 * a0) * b1 + (a0 * b1 - a1 * b0) * c1 = 0 := by
  have swap3 : ∀ x y z : Int, x * y * z = z * x * y := by
    intro x y z; rw [Int.mul_comm (x * y) z, ← Int.mul_assoc]
  constructor
  · rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have e1 : b0 * c1 * a0 = c1 * a0 * b0 := by rw [Int.mul_comm b0 c1, Int.mul_assoc, Int.mul_comm b0 a0, ← Int.mul_assoc, Int.mul_comm c1 a0, Int.mul_comm a0 c1]
    have e2 : b1 * c0 * a0 = a0 * b1 * c0 := by rw [Int.mul_comm (b1 * c0) a0, ← Int.mul_assoc]
    have e3 : c0 * a1 * b0 = a1 * b0 * c0 := by rw [Int.mul_assoc, Int.mul_comm c0 (a1 * b0)]
    rw [e1, e2, e3]; omega
  · rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have e1 : b0 * c1 * a1 = a1 * b0 * c1 := by rw [Int.mul_comm (b0 * c1) a1, ← Int.mul_assoc]
    have e2 : b1 * c0 * a1 = c0 * a1 * b1 := by rw [Int.mul_comm b1 c0, Int.mul_assoc, Int.mul_comm b1 a1, ← Int.mul_assoc]
    have e3 : c1 * a0 * b1 = a0 * b1 * c1 := by rw [Int.mul_assoc, Int.mul_comm c1 (a0 * b1)]
    rw [e1, e2, e3]; omega

/-- Restricting a `finSum R` to only indices satisfying a predicate `P` (using a filtered list
    of active indices) preserves the sum when all excluded indices contribute `0`. -/
private theorem finSum_eq_filtered (R : Nat) (P : Nat → Bool) (f : Nat → Int)
    (hzero : ∀ t, t < R → P t = false → f t = 0) :
    let act := (List.range R).filter P
    RaceToZero.Families.ArithmeticLowerBound.finSum R f =
      RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun i => f (act.getD i 0)) := by
  -- Helper: `finSum l.length (fun i => f (l.getD i 0))` equals `listSum l f`.
  let listSum : List Nat → Int := fun l => l.foldl (fun acc t => acc + f t) 0
  have hfold_eq : ∀ (l : List Nat) (init : Int),
      l.foldl (fun acc t => acc + f t) init =
      init + RaceToZero.Families.ArithmeticLowerBound.finSum l.length (fun i => f (l.getD i 0)) := by
    intro l
    induction l with
    | nil => intro init; simp [RaceToZero.Families.ArithmeticLowerBound.finSum]
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (init + f hd)]
      have hsplit : RaceToZero.Families.ArithmeticLowerBound.finSum (tl.length + 1)
          (fun i => f ((hd :: tl).getD i 0)) =
          f hd + RaceToZero.Families.ArithmeticLowerBound.finSum tl.length (fun i => f (tl.getD i 0)) := by
        have h := finSum_skipIdx' tl.length 0 (by omega) (fun i => f ((hd :: tl).getD i 0))
        have hsk : (fun i => f ((hd :: tl).getD (skipIdx 0 i) 0)) = (fun i => f (tl.getD i 0)) := by
          funext i; unfold skipIdx; simp [List.getD]
        rw [hsk] at h
        simpa [List.getD] using h
      rw [hsplit]; omega
  have hrange : ∀ (n : Nat),
      (∀ t, t < n → P t = false → f t = 0) →
      RaceToZero.Families.ArithmeticLowerBound.finSum n f =
      ((List.range n).filter P).foldl (fun acc t => acc + f t) 0 := by
    intro n
    induction n with
    | zero => intro _; simp [RaceToZero.Families.ArithmeticLowerBound.finSum]
    | succ m ih =>
      intro hz
      have hrm : List.range (m + 1) = List.range m ++ [m] := List.range_succ m
      rw [hrm, List.filter_append, List.foldl_append]
      simp only [RaceToZero.Families.ArithmeticLowerBound.finSum]
      rw [ih (fun t ht hp => hz t (by omega) hp)]
      cases hPm : P m with
      | true =>
        simp [List.filter, hPm]
      | false =>
        have hfm : f m = 0 := hz m (by omega) hPm
        simp [List.filter, hPm, hfm]
  dsimp only
  rw [hrange R hzero, hfold_eq, Int.zero_add]

/-- Count of `t < R` where `P t = false` plus count where `P t = true` equals `R`. -/
private theorem filter_len_add_not (l : List Nat) (P : Nat → Bool) :
    (l.filter P).length + (l.filter (fun x => !(P x))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases h : P x <;> simp [List.filter, h] <;> omega

/-- If 3 pairwise distinct elements `< R` satisfy `Q`, then `((List.range R).filter Q).length ≥ 3`. -/
private theorem filter_range_ge_3 (R t1 t2 t3 : Nat) (Q : Nat → Bool)
    (ht1 : t1 < R) (ht2 : t2 < R) (ht3 : t3 < R)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hq1 : Q t1 = true) (hq2 : Q t2 = true) (hq3 : Q t3 = true) :
    3 ≤ ((List.range R).filter Q).length := by
  have hlen_sub : ∀ (l : List Nat) (a b c : Nat),
      a ∈ l → b ∈ l → c ∈ l → a ≠ b → a ≠ c → b ≠ c → 3 ≤ l.length := by
    intro l a b c ha hb hc hab hac hbc
    have h2 : ∀ (l' : List Nat) (x y : Nat), x ∈ l' → y ∈ l' → x ≠ y → 2 ≤ l'.length := by
      intro l' x y hx hy hxy
      cases l' with
      | nil => cases hx
      | cons hd tl =>
        cases tl with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        | cons _ _ => simp
    cases l with
    | nil => cases ha
    | cons hd tl =>
      simp only [List.mem_cons] at ha hb hc
      rcases ha with rfl | ha'
      · rcases hb with rfl | hb'
        · exact absurd rfl hab
        · rcases hc with rfl | hc'
          · exact absurd rfl hac
          · have := h2 tl b c hb' hc' hbc; simp; omega
      · rcases hb with rfl | hb'
        · rcases hc with rfl | hc'
          · exact absurd rfl hbc
          · have := h2 tl a c ha' hc' hac; simp; omega
        · rcases hc with rfl | hc'
          · have := h2 tl a b ha' hb' hab; simp; omega
          · -- All three in `tl`: use `a ∈ tl`, `b ∈ tl`, `c ∈ tl` -> at least 2 in `tl` -> 3 in `hd :: tl`!
            have := h2 tl a b ha' hb' hab; simp; omega
  have hm1 : t1 ∈ (List.range R).filter Q := List.mem_filter.mpr ⟨List.mem_range.mpr ht1, hq1⟩
  have hm2 : t2 ∈ (List.range R).filter Q := List.mem_filter.mpr ⟨List.mem_range.mpr ht2, hq2⟩
  have hm3 : t3 ∈ (List.range R).filter Q := List.mem_filter.mpr ⟨List.mem_range.mpr ht3, hq3⟩
  exact hlen_sub _ t1 t2 t3 hm1 hm2 hm3 h12 h13 h23

/-- Explicit `L'(x) * M(x) = det2(x) · I_4` identity for `<2,2,2>` (proved standalone for fast elaboration). -/
private theorem lmat222_mul_eq (x0 x1 x2 x3 : Int) (i k : Nat) (hi : i < 4) (hk : k < 4) :
    let L' : Nat → Nat → Int := fun r j =>
      match r, j with
      | 0, 0 => x3  | 0, 2 => -x2
      | 1, 1 => x3  | 1, 3 => -x2
      | 2, 0 => -x1 | 2, 2 => x0
      | 3, 1 => -x1 | 3, 3 => x0
      | _, _ => 0
    RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
      L' i j * (x0 * matMul222Target 0 j k + x1 * matMul222Target 1 j k +
                x2 * matMul222Target 2 j k + x3 * matMul222Target 3 j k)) =
      if i = k then x0 * x3 - x1 * x2 else 0 := by
  dsimp only
  match i, k with
  | 0, 0 | 1, 1 =>
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum, matMul222Target]
    rw [Int.mul_comm x3 x0, Int.mul_comm x2 x1]; omega
  | 2, 2 | 3, 3 =>
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum, matMul222Target]; omega
  | 0, 2 | 1, 3 =>
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum, matMul222Target]
    rw [Int.mul_comm x3 x2]; omega
  | 2, 0 | 3, 1 =>
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum, matMul222Target]
    rw [Int.mul_comm x1 x0]; omega
  | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 2 =>
    simp [RaceToZero.Families.ArithmeticLowerBound.finSum, matMul222Target]

private theorem fin4_four_distinct : ∀ (a b c e x : Fin 4),
    a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e → x ≠ a →
    x = b ∨ x = c ∨ x = e := by decide

private theorem nat4_four_distinct (a b c e x : Nat)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (he : e < 4) (hx : x < 4)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (hxa : x ≠ a) :
    x = b ∨ x = c ∨ x = e := by
  have h := fin4_four_distinct ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ ⟨x, hx⟩
    (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h)) (fun h => hae (congrArg Fin.val h))
    (fun h => hbc (congrArg Fin.val h)) (fun h => hbe (congrArg Fin.val h)) (fun h => hce (congrArg Fin.val h))
    (fun h => hxa (congrArg Fin.val h))
  rcases h with h1 | h2 | h3
  · exact Or.inl (congrArg Fin.val h1)
  · exact Or.inr (Or.inl (congrArg Fin.val h2))
  · exact Or.inr (Or.inr (congrArg Fin.val h3))

private theorem int_mul4_a (a b c d : Int) : a * (b * c * d) = b * (a * d * c) := by
  rw [Int.mul_assoc b c d, Int.mul_comm c d, ← Int.mul_assoc b d c,
      ← Int.mul_assoc a (b * d) c, ← Int.mul_assoc a b d, Int.mul_comm a b,
      Int.mul_assoc b a d, Int.mul_assoc b (a * d) c]

private theorem int_mul4_b (a b c d e f : Int) (h : a * b = c * d) :
    a * (b * e * f) = c * (d * f * e) := by
  rw [← Int.mul_assoc a (b * e) f, ← Int.mul_assoc a b e, h,
      Int.mul_assoc c d e, Int.mul_assoc c (d * e) f, Int.mul_assoc d e f,
      Int.mul_comm e f, ← Int.mul_assoc d f e]

private theorem int_mul4_c (a b c d : Int) : a * (b * (c * d)) = c * (b * a * d) := by
  rw [← Int.mul_assoc a b (c * d), ← Int.mul_assoc (a * b) c d,
      Int.mul_comm (a * b) c, Int.mul_comm a b, Int.mul_assoc c (b * a) d]

private theorem int_mul4_d (a b c d e f : Int) (h : a * b = c * d) :
    a * (e * (b * f)) = c * (e * d * f) := by
  rw [← Int.mul_assoc a e (b * f), Int.mul_comm a e, Int.mul_assoc e a (b * f),
      ← Int.mul_assoc a b f, h, ← Int.mul_assoc e (c * d) f,
      ← Int.mul_assoc e c d, Int.mul_comm e c, Int.mul_assoc c e d, Int.mul_assoc c (e * d) f]

private theorem int_solve_2x2_r (r0 r1 a0 a1 b0 b1 : Int)
    (h1 : r0 * a0 + r1 * a1 = 0) (h2 : r0 * b0 + r1 * b1 = 0) :
    r0 * (a0 * b1 - a1 * b0) = 0 ∧ r1 * (a0 * b1 - a1 * b0) = 0 := by
  constructor
  · have h : (r0 * a0 + r1 * a1) * b1 - (r0 * b0 + r1 * b1) * a1 = 0 := by rw [h1, h2]; omega
    rw [Int.add_mul, Int.add_mul] at h
    have e1 : r1 * a1 * b1 = r1 * b1 * a1 := by rw [Int.mul_assoc r1, Int.mul_comm a1 b1, ← Int.mul_assoc r1]
    have e2 : r0 * a0 * b1 = r0 * (a0 * b1) := Int.mul_assoc r0 a0 b1
    have e3 : r0 * b0 * a1 = r0 * (a1 * b0) := by rw [Int.mul_assoc r0, Int.mul_comm b0 a1]
    rw [e1, e2, e3] at h
    rw [Int.mul_sub]; omega
  · have h : (r0 * b0 + r1 * b1) * a0 - (r0 * a0 + r1 * a1) * b0 = 0 := by rw [h1, h2]; omega
    rw [Int.add_mul, Int.add_mul] at h
    have e1 : r0 * b0 * a0 = r0 * a0 * b0 := by rw [Int.mul_assoc r0, Int.mul_comm b0 a0, ← Int.mul_assoc r0]
    have e2 : r1 * b1 * a0 = r1 * (a0 * b1) := by rw [Int.mul_assoc r1, Int.mul_comm b1 a0]
    have e3 : r1 * a1 * b0 = r1 * (a1 * b0) := Int.mul_assoc r1 a1 b0
    rw [e1, e2, e3] at h
    rw [Int.mul_sub]; omega

private theorem int_solve_2x2_c (c0 c1 a0 a1 b0 b1 : Int)
    (h1 : a0 * c0 + a1 * c1 = 0) (h2 : b0 * c0 + b1 * c1 = 0) :
    (a0 * b1 - a1 * b0) * c0 = 0 ∧ (a0 * b1 - a1 * b0) * c1 = 0 := by
  have h := int_solve_2x2_r c0 c1 a0 a1 b0 b1
    (by rw [Int.mul_comm c0 a0, Int.mul_comm c1 a1]; exact h1)
    (by rw [Int.mul_comm c0 b0, Int.mul_comm c1 b1]; exact h2)
  exact ⟨by rw [Int.mul_comm]; exact h.1, by rw [Int.mul_comm]; exact h.2⟩

private theorem int_cross_symm {a0 a1 b0 b1 : Int} (h : a0 * b1 - a1 * b0 = 0) :
    b0 * a1 - b1 * a0 = 0 := by
  rw [Int.mul_comm b0 a1, Int.mul_comm b1 a0]; omega

private theorem exists_not_in_4 (a b c e : Nat) :
    ∃ p4, p4 < 5 ∧ p4 ≠ a ∧ p4 ≠ b ∧ p4 ≠ c ∧ p4 ≠ e := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c ∧ 0 ≠ e
  · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2⟩
  · by_cases h1 : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c ∧ 1 ≠ e
    · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    · by_cases h2 : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c ∧ 2 ≠ e
      · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
      · by_cases h3 : 3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c ∧ 3 ≠ e
        · exact ⟨3, by omega, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
        · by_cases h4 : 4 ≠ a ∧ 4 ≠ b ∧ 4 ≠ c ∧ 4 ≠ e
          · exact ⟨4, by omega, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
          · omega

/-- **Core Constructive Hopcroft-Kerr / Winograd Theorem (`matMul222_rank_ge_7`)**:
    Any integer bilinear decomposition `d` realizing a nonzero scalar multiple
    `scale * ⟨2, 2, 2⟩` on 4 indices each in `domA, domB, domC` MUST have rank
    `7 ≤ d.R`! Proved completely fraction-free over `Int` (ZERO Mathlib, ZERO `sorry`). -/
private theorem matMul222_rank_ge_7
    (spec : BilinSpec)
    (domA domB domC : Nat → Prop)
    (d : BilinDecomp spec domA domB domC)
    (a00 a01 a10 a11 b00 b01 b10 b11 c00 c01 c10 c11 : Nat)
    (scale : Int) (hscale : scale ≠ 0)
    (ha00 : domA a00) (ha01 : domA a01) (ha10 : domA a10) (ha11 : domA a11)
    (hb00 : domB b00) (hb01 : domB b01) (hb10 : domB b10) (hb11 : domB b11)
    (hc00 : domC c00) (hc01 : domC c01) (hc10 : domC c10) (hc11 : domC c11)
    (h222 : ∀ (i j k : Nat), i < 4 → j < 4 → k < 4 →
      let a := match i with | 0 => a00 | 1 => a01 | 2 => a10 | _ => a11
      let b := match j with | 0 => b00 | 1 => b01 | 2 => b10 | _ => b11
      let c := match k with | 0 => c00 | 1 => c01 | 2 => c10 | _ => c11
      targetCoeff spec.entries a b c = scale * matMul222Target i j k) :
    7 ≤ d.R := by
  apply Classical.byContradiction; intro hlt7
  have hle6 : d.R ≤ 6 := by omega
  let S : Int := d.D * scale
  have hS : S ≠ 0 := int_mul_ne_zero' d.hD hscale
  let uAt : Nat → Nat → Int := fun i t =>
    match i with
    | 0 => d.U t a00
    | 1 => d.U t a01
    | 2 => d.U t a10
    | _ => d.U t a11
  let vAt : Nat → Nat → Int := fun j t =>
    match j with
    | 0 => d.V t b00
    | 1 => d.V t b01
    | 2 => d.V t b10
    | _ => d.V t b11
  let wAt : Nat → Nat → Int := fun k t =>
    match k with
    | 0 => d.W t c00
    | 1 => d.W t c01
    | 2 => d.W t c10
    | _ => d.W t c11
  have hT : ∀ i j k, i < 4 → j < 4 → k < 4 →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => uAt i t * vAt j t * wAt k t) =
        S * matMul222Target i j k := by
    intro i j k hi hj hk
    have hm := h222 i j k hi hj hk
    dsimp only at hm
    let ai := match i with | 0 => a00 | 1 => a01 | 2 => a10 | _ => a11
    let bj := match j with | 0 => b00 | 1 => b01 | 2 => b10 | _ => b11
    let ck := match k with | 0 => c00 | 1 => c01 | 2 => c10 | _ => c11
    have hdomA : domA ai := by
      simp only [ai]; match i with | 0 => exact ha00 | 1 => exact ha01 | 2 => exact ha10 | 3 => exact ha11
    have hdomB : domB bj := by
      simp only [bj]; match j with | 0 => exact hb00 | 1 => exact hb01 | 2 => exact hb10 | 3 => exact hb11
    have hdomC : domC ck := by
      simp only [ck]; match k with | 0 => exact hc00 | 1 => exact hc01 | 2 => exact hc10 | 3 => exact hc11
    have hr := d.hreal ai bj ck hdomA hdomB hdomC
    change RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => d.U t ai * d.V t bj * d.W t ck) =
      d.D * targetCoeff spec.entries ai bj ck at hr
    change targetCoeff spec.entries ai bj ck = scale * matMul222Target i j k at hm
    rw [hm, ← Int.mul_assoc] at hr
    have heq : (fun t => uAt i t * vAt j t * wAt k t) = (fun t => d.U t ai * d.V t bj * d.W t ck) := by
      funext t
      have hu : uAt i t = d.U t ai := by simp only [ai]; match i with | 0 | 1 | 2 | 3 => rfl
      have hv : vAt j t = d.V t bj := by simp only [bj]; match j with | 0 | 1 | 2 | 3 => rfl
      have hw : wAt k t = d.W t ck := by simp only [ck]; match k with | 0 | 1 | 2 | 3 => rfl
      rw [hu, hv, hw]
    rw [heq]; exact hr
  let inner4 : Vec4 → Nat → Int := fun x t =>
    x.1 * uAt 0 t + x.2.1 * uAt 1 t + x.2.2.1 * uAt 2 t + x.2.2.2 * uAt 3 t
  -- Exact evaluation of `∑_t inner4 x t * vAt j t * wAt k t`:
  have hM : ∀ (x : Vec4) (j k : Nat), j < 4 → k < 4 →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => inner4 x t * vAt j t * wAt k t) =
        S * (x.1 * matMul222Target 0 j k + x.2.1 * matMul222Target 1 j k +
             x.2.2.1 * matMul222Target 2 j k + x.2.2.2 * matMul222Target 3 j k) := by
    intro x j k hj hk
    have hexp : (fun t => inner4 x t * vAt j t * wAt k t) =
        (fun t => ((x.1 * (uAt 0 t * vAt j t * wAt k t) + x.2.1 * (uAt 1 t * vAt j t * wAt k t)) +
                   x.2.2.1 * (uAt 2 t * vAt j t * wAt k t)) + x.2.2.2 * (uAt 3 t * vAt j t * wAt k t)) := by
      funext t
      simp only [inner4, Int.add_mul]
      repeat rw [Int.mul_assoc]
    rw [hexp, finSum_add', finSum_add', finSum_add',
        finSum_mul_left', finSum_mul_left', finSum_mul_left', finSum_mul_left',
        hT 0 j k (by omega) hj hk, hT 1 j k (by omega) hj hk,
        hT 2 j k (by omega) hj hk, hT 3 j k (by omega) hj hk]
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    have c1 : x.1 * (S * matMul222Target 0 j k) = S * (x.1 * matMul222Target 0 j k) := by
      rw [← Int.mul_assoc, Int.mul_comm x.1 S, Int.mul_assoc]
    have c2 : x.2.1 * (S * matMul222Target 1 j k) = S * (x.2.1 * matMul222Target 1 j k) := by
      rw [← Int.mul_assoc, Int.mul_comm x.2.1 S, Int.mul_assoc]
    have c3 : x.2.2.1 * (S * matMul222Target 2 j k) = S * (x.2.2.1 * matMul222Target 2 j k) := by
      rw [← Int.mul_assoc, Int.mul_comm x.2.2.1 S, Int.mul_assoc]
    have c4 : x.2.2.2 * (S * matMul222Target 3 j k) = S * (x.2.2.2 * matMul222Target 3 j k) := by
      rw [← Int.mul_assoc, Int.mul_comm x.2.2.2 S, Int.mul_assoc]
    rw [c1, c2, c3, c4]
  -- **Fact 1**: If `det2v x ≠ 0`, at least 4 terms satisfy `inner4 x t ≠ 0`.
  -- Contrapositively (since `d.R ≤ 6`), no 3 distinct indices `< d.R` can satisfy `inner4 x t = 0`!
  have hFact1 : ∀ (x : Vec4) (t1 t2 t3 : Nat),
      t1 < d.R → t2 < d.R → t3 < d.R →
      t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      inner4 x t1 = 0 → inner4 x t2 = 0 → inner4 x t3 = 0 →
      det2v x = 0 := by
    intro x t1 t2 t3 ht1 ht2 ht3 h12 h13 h23 hz1 hz2 hz3
    apply Classical.byContradiction; intro hdet
    let P : Nat → Bool := fun t => decide (inner4 x t ≠ 0)
    let act := (List.range d.R).filter P
    have h4 : 4 ≤ act.length := by
      let L : Nat → Nat → Int := fun i j =>
        match i, j with
        | 0, 0 => x.2.2.2 | 0, 2 => -x.2.1
        | 1, 1 => x.2.2.2 | 1, 3 => -x.2.1
        | 2, 0 => -x.2.2.1 | 2, 2 => x.1
        | 3, 1 => -x.2.2.1 | 3, 3 => x.1
        | _, _ => 0
      -- Wait: check `L * M(x)`:
      -- `M(x)[0,0]=x0, M(x)[0,2]=x2, M(x)[2,0]=x1, M(x)[2,2]=x3`,
      -- `M(x)[1,1]=x0, M(x)[1,3]=x2, M(x)[3,1]=x1, M(x)[3,3]=x3`.
      -- Row 0 of `L`: `(x3, 0, -x2, 0)` dotted with col 0 `(x0, 0, x1, 0)` -> `x3*x0 - x2*x1 = det2v x`,
      -- dotted with col 2 `(x2, 0, x3, 0)` -> `x3*x2 - x2*x3 = 0`!
      -- Wait: `M(x)[0,0]=x0`, `M(x)[2,0]=x1`, `M(x)[0,2]=x2`, `M(x)[2,2]=x3`!
      -- Check: `matMul222Target 0 0 0 = 1`, `matMul222Target 1 2 0 = 1` -> `M[j=2, k=0] = x1`!
      -- `matMul222Target 2 0 2 = 1` -> `M[j=0, k=2] = x2`, `matMul222Target 3 2 2 = 1` -> `M[j=2, k=2] = x3`!
      -- So `L` multiplies on the LEFT of `M[j, k]` (indexed by row `j`, col `k`):
      -- `(L * M)[0, 0] = L[0,0]*M[0,0] + L[0,2]*M[2,0] = x3*x0 + (-x2)*x1 = det2v x`!
      -- `(L * M)[0, 2] = L[0,0]*M[0,2] + L[0,2]*M[2,2] = x3*x2 + (-x2)*x3 = 0`!
      -- `(L * M)[2, 0] = L[2,0]*M[0,0] + L[2,2]*M[2,0] = (-x1)*x0 + x0*x1 = 0`!
      -- `(L * M)[2, 2] = L[2,0]*M[0,2] + L[2,2]*M[2,2] = (-x1)*x2 + x0*x3 = det2v x`!
      let L' : Nat → Nat → Int := fun i j =>
        match i, j with
        | 0, 0 => x.2.2.2 | 0, 2 => -x.2.2.1
        | 1, 1 => x.2.2.2 | 1, 3 => -x.2.2.1
        | 2, 0 => -x.2.1  | 2, 2 => x.1
        | 3, 1 => -x.2.1  | 3, 3 => x.1
        | _, _ => 0
      let A : Nat → Nat → Int := fun i idx =>
        let t := act.getD idx 0
        inner4 x t * RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j => L' i j * vAt j t)
      let B : Nat → Nat → Int := fun idx k => wAt k (act.getD idx 0)
      have hAB : ∀ i k, i < 4 → k < 4 →
          RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A i idx * B idx k) =
            if i = k then S * det2v x else 0 := by
        intro i k hi hk
        let f : Nat → Int := fun t =>
          (inner4 x t * RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j => L' i j * vAt j t)) * wAt k t
        have hf_eq : RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A i idx * B idx k) =
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R f := by
          exact (finSum_eq_filtered d.R P f (fun t _ hPf => by
            have hz : inner4 x t = 0 := by
              simp only [P, decide_eq_false_iff_not, Decidable.not_not] at hPf; exact hPf
            simp [f, hz])).symm
        rw [hf_eq]
        have hswap : RaceToZero.Families.ArithmeticLowerBound.finSum d.R f =
            RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
              L' i j * RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => inner4 x t * vAt j t * wAt k t)) := by
          calc
            RaceToZero.Families.ArithmeticLowerBound.finSum d.R f
                = RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                    RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
                      (inner4 x t * (L' i j * vAt j t)) * wAt k t)) := by
                  apply finSum_congr'; intro t _
                  simp only [f]
                  rw [← finSum_mul_left' 4 (inner4 x t), ← finSum_mul_right' 4 _ (wAt k t)]
            _ = RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
                    RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t =>
                      (inner4 x t * (L' i j * vAt j t)) * wAt k t)) :=
                  (finSum_swap' 4 d.R _).symm
            _ = RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
                    L' i j * RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => inner4 x t * vAt j t * wAt k t)) := by
                  apply finSum_congr'; intro j _
                  rw [← finSum_mul_left']
                  apply finSum_congr'; intro t _
                  rw [← Int.mul_assoc (inner4 x t), Int.mul_comm (inner4 x t) (L' i j), Int.mul_assoc (L' i j), Int.mul_assoc (L' i j)]
        rw [hswap]
        have hval : RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
              L' i j * RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => inner4 x t * vAt j t * wAt k t)) =
            S * RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
              L' i j * (x.1 * matMul222Target 0 j k + x.2.1 * matMul222Target 1 j k +
                        x.2.2.1 * matMul222Target 2 j k + x.2.2.2 * matMul222Target 3 j k)) := by
          rw [← finSum_mul_left']
          apply finSum_congr'; intro j hj
          rw [hM x j k hj hk, ← Int.mul_assoc, Int.mul_comm (L' i j) S, Int.mul_assoc]
        rw [hval]
        rcases x with ⟨x0, x1, x2, x3⟩
        have hcheck := lmat222_mul_eq x0 x1 x2 x3 i k hi hk
        dsimp only at hcheck
        change S * RaceToZero.Families.ArithmeticLowerBound.finSum 4 (fun j =>
          L' i j * (x0 * matMul222Target 0 j k + x1 * matMul222Target 1 j k +
                    x2 * matMul222Target 2 j k + x3 * matMul222Target 3 j k)) =
          if i = k then S * det2v (x0, x1, x2, x3) else 0
        rw [hcheck]
        by_cases hik : i = k <;> simp [hik, det2v]
      exact int_matrix_rank_le 4 act.length A B (S * det2v x) (int_mul_ne_zero' hS hdet) hAB
    have hge3 : 3 ≤ ((List.range d.R).filter (fun t => !(P t))).length :=
      filter_range_ge_3 d.R t1 t2 t3 (fun t => !(P t)) ht1 ht2 ht3 h12 h13 h23
        (by simp [P, hz1]) (by simp [P, hz2]) (by simp [P, hz3])
    have htot := filter_len_add_not (List.range d.R) P
    rw [List.length_range] at htot
    change 4 ≤ ((List.range d.R).filter P).length at h4
    omega
  -- **Fact 2 (Row-plane bound)**: If `(p0, p1) ≠ (0, 0)`, no 3 distinct indices `< d.R` can
  -- simultaneously satisfy `p0 * u00 + p1 * u10 = 0 ∧ p0 * u01 + p1 * u11 = 0`!
  have hFact2 : ∀ (p0 p1 : Int) (t1 t2 t3 : Nat),
      (p0 ≠ 0 ∨ p1 ≠ 0) →
      t1 < d.R → t2 < d.R → t3 < d.R →
      t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      (p0 * uAt 0 t1 + p1 * uAt 2 t1 = 0 ∧ p0 * uAt 1 t1 + p1 * uAt 3 t1 = 0) →
      (p0 * uAt 0 t2 + p1 * uAt 2 t2 = 0 ∧ p0 * uAt 1 t2 + p1 * uAt 3 t2 = 0) →
      (p0 * uAt 0 t3 + p1 * uAt 2 t3 = 0 ∧ p0 * uAt 1 t3 + p1 * uAt 3 t3 = 0) →
      False := by
    intro p0 p1 t1 t2 t3 hp ht1 ht2 ht3 h12 h13 h23 hr1 hr2 hr3
    let P : Nat → Bool := fun t =>
      decide (p0 * uAt 0 t + p1 * uAt 2 t ≠ 0 ∨ p0 * uAt 1 t + p1 * uAt 3 t ≠ 0)
    let act := (List.range d.R).filter P
    have h4 : 4 ≤ act.length := by
      -- Pick `c_row = 0` if `p0 ≠ 0`, else `c_row = 2` (when `p1 ≠ 0`).
      rcases hp with hp0 | hp1
      · let colB : Nat → Nat → Int := fun col t =>
          match col with
          | 0 => (p0 * uAt 0 t + p1 * uAt 2 t) * wAt 0 t
          | 1 => (p0 * uAt 0 t + p1 * uAt 2 t) * wAt 1 t
          | 2 => (p0 * uAt 1 t + p1 * uAt 3 t) * wAt 0 t
          | _ => (p0 * uAt 1 t + p1 * uAt 3 t) * wAt 1 t
        let A : Nat → Nat → Int := fun j idx => vAt j (act.getD idx 0)
        let B : Nat → Nat → Int := fun idx col => colB col (act.getD idx 0)
        have hAB : ∀ j col, j < 4 → col < 4 →
            RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A j idx * B idx col) =
              if j = col then S * p0 else 0 := by
          intro j col hj hcol
          have hf_eq : RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A j idx * B idx col) =
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => vAt j t * colB col t) := by
            exact (finSum_eq_filtered d.R P (fun t => vAt j t * colB col t) (fun t _ hPf => by
              simp only [P, decide_eq_false_iff_not, not_or, Decidable.not_not] at hPf
              match col, hcol with
              | 0, _ | 1, _ => simp only [colB, hPf.1, Int.zero_mul, Int.mul_zero]
              | 2, _ | 3, _ => simp only [colB, hPf.2, Int.zero_mul, Int.mul_zero])).symm
          rw [hf_eq]
          have hpair : ∀ (i1 i2 k : Nat), i1 < 4 → i2 < 4 → k < 4 →
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R
                (fun t => vAt j t * ((p0 * uAt i1 t + p1 * uAt i2 t) * wAt k t)) =
              S * (p0 * matMul222Target i1 j k + p1 * matMul222Target i2 j k) := by
            intro i1 i2 k hi1 hi2 hk
            have hexp : (fun t => vAt j t * ((p0 * uAt i1 t + p1 * uAt i2 t) * wAt k t)) =
                (fun t => p0 * (uAt i1 t * vAt j t * wAt k t) + p1 * (uAt i2 t * vAt j t * wAt k t)) := by
              funext t
              rw [Int.add_mul, Int.mul_add]
              have e1 : vAt j t * (p0 * uAt i1 t * wAt k t) = p0 * (uAt i1 t * vAt j t * wAt k t) := by
                rw [← Int.mul_assoc, Int.mul_comm (vAt j t) (p0 * uAt i1 t), Int.mul_assoc p0, Int.mul_assoc p0]
              have e2 : vAt j t * (p1 * uAt i2 t * wAt k t) = p1 * (uAt i2 t * vAt j t * wAt k t) := by
                rw [← Int.mul_assoc, Int.mul_comm (vAt j t) (p1 * uAt i2 t), Int.mul_assoc p1, Int.mul_assoc p1]
              rw [e1, e2]
            rw [hexp, finSum_add', finSum_mul_left', finSum_mul_left',
                hT i1 j k hi1 hj hk, hT i2 j k hi2 hj hk, Int.mul_add]
            have c1 : p0 * (S * matMul222Target i1 j k) = S * (p0 * matMul222Target i1 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm p0 S, Int.mul_assoc]
            have c2 : p1 * (S * matMul222Target i2 j k) = S * (p1 * matMul222Target i2 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm p1 S, Int.mul_assoc]
            rw [c1, c2]
          match col, hcol with
          | 0, _ => simp only [colB]; rw [hpair 0 2 0 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 1, _ => simp only [colB]; rw [hpair 0 2 1 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 2, _ => simp only [colB]; rw [hpair 1 3 0 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 3, _ => simp only [colB]; rw [hpair 1 3 1 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
        exact int_matrix_rank_le 4 act.length A B (S * p0) (int_mul_ne_zero' hS hp0) hAB
      · let colB : Nat → Nat → Int := fun col t =>
          match col with
          | 0 => (p0 * uAt 0 t + p1 * uAt 2 t) * wAt 2 t
          | 1 => (p0 * uAt 0 t + p1 * uAt 2 t) * wAt 3 t
          | 2 => (p0 * uAt 1 t + p1 * uAt 3 t) * wAt 2 t
          | _ => (p0 * uAt 1 t + p1 * uAt 3 t) * wAt 3 t
        let A : Nat → Nat → Int := fun j idx => vAt j (act.getD idx 0)
        let B : Nat → Nat → Int := fun idx col => colB col (act.getD idx 0)
        have hAB : ∀ j col, j < 4 → col < 4 →
            RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A j idx * B idx col) =
              if j = col then S * p1 else 0 := by
          intro j col hj hcol
          have hf_eq : RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A j idx * B idx col) =
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => vAt j t * colB col t) := by
            exact (finSum_eq_filtered d.R P (fun t => vAt j t * colB col t) (fun t _ hPf => by
              simp only [P, decide_eq_false_iff_not, not_or, Decidable.not_not] at hPf
              match col, hcol with
              | 0, _ | 1, _ => simp only [colB, hPf.1, Int.zero_mul, Int.mul_zero]
              | 2, _ | 3, _ => simp only [colB, hPf.2, Int.zero_mul, Int.mul_zero])).symm
          rw [hf_eq]
          have hpair : ∀ (i1 i2 k : Nat), i1 < 4 → i2 < 4 → k < 4 →
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R
                (fun t => vAt j t * ((p0 * uAt i1 t + p1 * uAt i2 t) * wAt k t)) =
              S * (p0 * matMul222Target i1 j k + p1 * matMul222Target i2 j k) := by
            intro i1 i2 k hi1 hi2 hk
            have hexp : (fun t => vAt j t * ((p0 * uAt i1 t + p1 * uAt i2 t) * wAt k t)) =
                (fun t => p0 * (uAt i1 t * vAt j t * wAt k t) + p1 * (uAt i2 t * vAt j t * wAt k t)) := by
              funext t
              rw [Int.add_mul, Int.mul_add]
              have e1 : vAt j t * (p0 * uAt i1 t * wAt k t) = p0 * (uAt i1 t * vAt j t * wAt k t) := by
                rw [← Int.mul_assoc, Int.mul_comm (vAt j t) (p0 * uAt i1 t), Int.mul_assoc p0, Int.mul_assoc p0]
              have e2 : vAt j t * (p1 * uAt i2 t * wAt k t) = p1 * (uAt i2 t * vAt j t * wAt k t) := by
                rw [← Int.mul_assoc, Int.mul_comm (vAt j t) (p1 * uAt i2 t), Int.mul_assoc p1, Int.mul_assoc p1]
              rw [e1, e2]
            rw [hexp, finSum_add', finSum_mul_left', finSum_mul_left',
                hT i1 j k hi1 hj hk, hT i2 j k hi2 hj hk, Int.mul_add]
            have c1 : p0 * (S * matMul222Target i1 j k) = S * (p0 * matMul222Target i1 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm p0 S, Int.mul_assoc]
            have c2 : p1 * (S * matMul222Target i2 j k) = S * (p1 * matMul222Target i2 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm p1 S, Int.mul_assoc]
            rw [c1, c2]
          match col, hcol with
          | 0, _ => simp only [colB]; rw [hpair 0 2 2 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 1, _ => simp only [colB]; rw [hpair 0 2 3 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 2, _ => simp only [colB]; rw [hpair 1 3 2 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 3, _ => simp only [colB]; rw [hpair 1 3 3 (by omega) (by omega) (by omega)]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
        exact int_matrix_rank_le 4 act.length A B (S * p1) (int_mul_ne_zero' hS hp1) hAB
    have hge3 : 3 ≤ ((List.range d.R).filter (fun t => !(P t))).length :=
      filter_range_ge_3 d.R t1 t2 t3 (fun t => !(P t)) ht1 ht2 ht3 h12 h13 h23
        (by simp [P, hr1.1, hr1.2]) (by simp [P, hr2.1, hr2.2]) (by simp [P, hr3.1, hr3.2])
    have htot := filter_len_add_not (List.range d.R) P
    rw [List.length_range] at htot
    change 4 ≤ ((List.range d.R).filter P).length at h4
    omega
  -- **Fact 3 (Column-plane bound)**: If `(q0, q1) ≠ (0, 0)`, no 3 distinct indices `< d.R` can
  -- simultaneously satisfy `q0 * u00 + q1 * u01 = 0 ∧ q0 * u10 + q1 * u11 = 0`!
  have hFact3 : ∀ (q0 q1 : Int) (t1 t2 t3 : Nat),
      (q0 ≠ 0 ∨ q1 ≠ 0) →
      t1 < d.R → t2 < d.R → t3 < d.R →
      t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      (q0 * uAt 0 t1 + q1 * uAt 1 t1 = 0 ∧ q0 * uAt 2 t1 + q1 * uAt 3 t1 = 0) →
      (q0 * uAt 0 t2 + q1 * uAt 1 t2 = 0 ∧ q0 * uAt 2 t2 + q1 * uAt 3 t2 = 0) →
      (q0 * uAt 0 t3 + q1 * uAt 1 t3 = 0 ∧ q0 * uAt 2 t3 + q1 * uAt 3 t3 = 0) →
      False := by
    intro q0 q1 t1 t2 t3 hq ht1 ht2 ht3 h12 h13 h23 hc1 hc2 hc3
    let P : Nat → Bool := fun t =>
      decide (q0 * uAt 0 t + q1 * uAt 1 t ≠ 0 ∨ q0 * uAt 2 t + q1 * uAt 3 t ≠ 0)
    let act := (List.range d.R).filter P
    have h4 : 4 ≤ act.length := by
      rcases hq with hq0 | hq1
      · let colB : Nat → Nat → Int := fun col t =>
          match col with
          | 0 => (q0 * uAt 0 t + q1 * uAt 1 t) * vAt 0 t
          | 1 => (q0 * uAt 0 t + q1 * uAt 1 t) * vAt 1 t
          | 2 => (q0 * uAt 2 t + q1 * uAt 3 t) * vAt 0 t
          | _ => (q0 * uAt 2 t + q1 * uAt 3 t) * vAt 1 t
        let A : Nat → Nat → Int := fun k idx => wAt k (act.getD idx 0)
        let B : Nat → Nat → Int := fun idx col => colB col (act.getD idx 0)
        have hAB : ∀ k col, k < 4 → col < 4 →
            RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A k idx * B idx col) =
              if k = col then S * q0 else 0 := by
          intro k col hk hcol
          have hf_eq : RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A k idx * B idx col) =
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => wAt k t * colB col t) := by
            exact (finSum_eq_filtered d.R P (fun t => wAt k t * colB col t) (fun t _ hPf => by
              simp only [P, decide_eq_false_iff_not, not_or, Decidable.not_not] at hPf
              match col, hcol with
              | 0, _ | 1, _ => simp only [colB, hPf.1, Int.zero_mul, Int.mul_zero]
              | 2, _ | 3, _ => simp only [colB, hPf.2, Int.zero_mul, Int.mul_zero])).symm
          rw [hf_eq]
          have hpair : ∀ (i1 i2 j : Nat), i1 < 4 → i2 < 4 → j < 4 →
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R
                (fun t => wAt k t * ((q0 * uAt i1 t + q1 * uAt i2 t) * vAt j t)) =
              S * (q0 * matMul222Target i1 j k + q1 * matMul222Target i2 j k) := by
            intro i1 i2 j hi1 hi2 hj
            have hexp : (fun t => wAt k t * ((q0 * uAt i1 t + q1 * uAt i2 t) * vAt j t)) =
                (fun t => q0 * (uAt i1 t * vAt j t * wAt k t) + q1 * (uAt i2 t * vAt j t * wAt k t)) := by
              funext t
              rw [Int.add_mul, Int.mul_add]
              have e1 : wAt k t * (q0 * uAt i1 t * vAt j t) = q0 * (uAt i1 t * vAt j t * wAt k t) := by
                rw [Int.mul_comm (wAt k t), Int.mul_assoc q0, Int.mul_assoc q0]
              have e2 : wAt k t * (q1 * uAt i2 t * vAt j t) = q1 * (uAt i2 t * vAt j t * wAt k t) := by
                rw [Int.mul_comm (wAt k t), Int.mul_assoc q1, Int.mul_assoc q1]
              rw [e1, e2]
            rw [hexp, finSum_add', finSum_mul_left', finSum_mul_left',
                hT i1 j k hi1 hj hk, hT i2 j k hi2 hj hk, Int.mul_add]
            have c1 : q0 * (S * matMul222Target i1 j k) = S * (q0 * matMul222Target i1 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm q0 S, Int.mul_assoc]
            have c2 : q1 * (S * matMul222Target i2 j k) = S * (q1 * matMul222Target i2 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm q1 S, Int.mul_assoc]
            rw [c1, c2]
          match col, hcol with
          | 0, _ => simp only [colB]; rw [hpair 0 1 0 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 1, _ => simp only [colB]; rw [hpair 0 1 1 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 2, _ => simp only [colB]; rw [hpair 2 3 0 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 3, _ => simp only [colB]; rw [hpair 2 3 1 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
        exact int_matrix_rank_le 4 act.length A B (S * q0) (int_mul_ne_zero' hS hq0) hAB
      · let colB : Nat → Nat → Int := fun col t =>
          match col with
          | 0 => (q0 * uAt 0 t + q1 * uAt 1 t) * vAt 2 t
          | 1 => (q0 * uAt 0 t + q1 * uAt 1 t) * vAt 3 t
          | 2 => (q0 * uAt 2 t + q1 * uAt 3 t) * vAt 2 t
          | _ => (q0 * uAt 2 t + q1 * uAt 3 t) * vAt 3 t
        let A : Nat → Nat → Int := fun k idx => wAt k (act.getD idx 0)
        let B : Nat → Nat → Int := fun idx col => colB col (act.getD idx 0)
        have hAB : ∀ k col, k < 4 → col < 4 →
            RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A k idx * B idx col) =
              if k = col then S * q1 else 0 := by
          intro k col hk hcol
          have hf_eq : RaceToZero.Families.ArithmeticLowerBound.finSum act.length (fun idx => A k idx * B idx col) =
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => wAt k t * colB col t) := by
            exact (finSum_eq_filtered d.R P (fun t => wAt k t * colB col t) (fun t _ hPf => by
              simp only [P, decide_eq_false_iff_not, not_or, Decidable.not_not] at hPf
              match col, hcol with
              | 0, _ | 1, _ => simp only [colB, hPf.1, Int.zero_mul, Int.mul_zero]
              | 2, _ | 3, _ => simp only [colB, hPf.2, Int.zero_mul, Int.mul_zero])).symm
          rw [hf_eq]
          have hpair : ∀ (i1 i2 j : Nat), i1 < 4 → i2 < 4 → j < 4 →
              RaceToZero.Families.ArithmeticLowerBound.finSum d.R
                (fun t => wAt k t * ((q0 * uAt i1 t + q1 * uAt i2 t) * vAt j t)) =
              S * (q0 * matMul222Target i1 j k + q1 * matMul222Target i2 j k) := by
            intro i1 i2 j hi1 hi2 hj
            have hexp : (fun t => wAt k t * ((q0 * uAt i1 t + q1 * uAt i2 t) * vAt j t)) =
                (fun t => q0 * (uAt i1 t * vAt j t * wAt k t) + q1 * (uAt i2 t * vAt j t * wAt k t)) := by
              funext t
              rw [Int.add_mul, Int.mul_add]
              have e1 : wAt k t * (q0 * uAt i1 t * vAt j t) = q0 * (uAt i1 t * vAt j t * wAt k t) := by
                rw [Int.mul_comm (wAt k t), Int.mul_assoc q0, Int.mul_assoc q0]
              have e2 : wAt k t * (q1 * uAt i2 t * vAt j t) = q1 * (uAt i2 t * vAt j t * wAt k t) := by
                rw [Int.mul_comm (wAt k t), Int.mul_assoc q1, Int.mul_assoc q1]
              rw [e1, e2]
            rw [hexp, finSum_add', finSum_mul_left', finSum_mul_left',
                hT i1 j k hi1 hj hk, hT i2 j k hi2 hj hk, Int.mul_add]
            have c1 : q0 * (S * matMul222Target i1 j k) = S * (q0 * matMul222Target i1 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm q0 S, Int.mul_assoc]
            have c2 : q1 * (S * matMul222Target i2 j k) = S * (q1 * matMul222Target i2 j k) := by
              rw [← Int.mul_assoc, Int.mul_comm q1 S, Int.mul_assoc]
            rw [c1, c2]
          match col, hcol with
          | 0, _ => simp only [colB]; rw [hpair 0 1 2 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 1, _ => simp only [colB]; rw [hpair 0 1 3 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 2, _ => simp only [colB]; rw [hpair 2 3 2 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
          | 3, _ => simp only [colB]; rw [hpair 2 3 3 (by omega) (by omega) (by omega)]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [matMul222Target]
        exact int_matrix_rank_le 4 act.length A B (S * q1) (int_mul_ne_zero' hS hq1) hAB
    have hge3 : 3 ≤ ((List.range d.R).filter (fun t => !(P t))).length :=
      filter_range_ge_3 d.R t1 t2 t3 (fun t => !(P t)) ht1 ht2 ht3 h12 h13 h23
        (by simp [P, hc1.1, hc1.2]) (by simp [P, hc2.1, hc2.2]) (by simp [P, hc3.1, hc3.2])
    have htot := filter_len_add_not (List.range d.R) P
    rw [List.length_range] at htot
    change 4 ≤ ((List.range d.R).filter P).length at h4
    omega
  -- Extract 4 pivot columns `piv 0..3 < d.R` and exact integer dual basis `Adj 0..3` (`Δ ≠ 0`)!
  let Bmat : Nat → Nat → Int := fun t j =>
    match j with
    | 0 => vAt 0 t * wAt 0 t
    | 1 => vAt 2 t * wAt 0 t
    | 2 => vAt 0 t * wAt 2 t
    | _ => vAt 2 t * wAt 2 t
  have hUB : ∀ i j, i < 4 → j < 4 →
      RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => uAt i t * Bmat t j) =
        if i = j then S else 0 := by
    intro i j hi hj
    have heq : ∀ (jv kv : Nat), jv < 4 → kv < 4 →
        RaceToZero.Families.ArithmeticLowerBound.finSum d.R (fun t => uAt i t * (vAt jv t * wAt kv t)) =
          S * matMul222Target i jv kv := by
      intro jv kv hjv hkv
      rw [← hT i jv kv hi hjv hkv]
      apply finSum_congr'; intro t _; rw [Int.mul_assoc]
    match j with
    | 0 => rw [heq 0 0 (by omega) (by omega)]; match i with | 0 | 1 | 2 | 3 => simp [matMul222Target]
    | 1 => rw [heq 2 0 (by omega) (by omega)]; match i with | 0 | 1 | 2 | 3 => simp [matMul222Target]
    | 2 => rw [heq 0 2 (by omega) (by omega)]; match i with | 0 | 1 | 2 | 3 => simp [matMul222Target]
    | 3 => rw [heq 2 2 (by omega) (by omega)]; match i with | 0 | 1 | 2 | 3 => simp [matMul222Target]
  have hRge4 : 4 ≤ d.R := int_matrix_rank_le 4 d.R uAt Bmat S hS hUB
  obtain ⟨piv, Adj, Δ, hΔ, hpivLt, hpivInj, hDual⟩ := exists_basis_and_dual 4 d.R uAt Bmat S hS hUB
  let Avec : Nat → Vec4 := fun i => (Adj i 0, Adj i 1, Adj i 2, Adj i 3)
  have hinner_piv : ∀ i j, i < 4 → j < 4 → inner4 (Avec i) (piv j) = if i = j then Δ else 0 := by
    intro i j hi hj
    simpa [inner4, Avec, RaceToZero.Families.ArithmeticLowerBound.finSum] using hDual i j hi hj
  -- **Case 1: `d.R = 4`** -> `Avec 0` vanishes at `piv 1, piv 2, piv 3`, leaving at most 1 nonzero term,
  -- but ANY nonzero `Vec4` gives `M(Avec 0)` of rank ≥ 2!
  by_cases hR4 : d.R = 4
  · have hA0ne : (Avec 0).1 ≠ 0 ∨ (Avec 0).2.1 ≠ 0 ∨ (Avec 0).2.2.1 ≠ 0 ∨ (Avec 0).2.2.2 ≠ 0 := by
      apply Classical.byContradiction; intro hall
      simp only [not_or, Decidable.not_not] at hall
      have h00 := hinner_piv 0 0 (by omega) (by omega)
      simp only [inner4, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, Int.zero_mul, Int.add_zero, ↓reduceIte] at h00
      exact hΔ h00.symm
    -- Every `t < 4` with `t ≠ piv 0` must be in `{piv 1, piv 2, piv 3}`, so `inner4 (Avec 0) t = 0`!
    have honly : ∀ t, t < d.R → t ≠ piv 0 → inner4 (Avec 0) t = 0 := by
      intro t ht hne0
      have h12 : piv 1 ≠ piv 2 := fun h => by have := hpivInj 1 2 (by omega) (by omega) h; omega
      have h13 : piv 1 ≠ piv 3 := fun h => by have := hpivInj 1 3 (by omega) (by omega) h; omega
      have h23 : piv 2 ≠ piv 3 := fun h => by have := hpivInj 2 3 (by omega) (by omega) h; omega
      have h01 : piv 0 ≠ piv 1 := fun h => by have := hpivInj 0 1 (by omega) (by omega) h; omega
      have h02 : piv 0 ≠ piv 2 := fun h => by have := hpivInj 0 2 (by omega) (by omega) h; omega
      have h03 : piv 0 ≠ piv 3 := fun h => by have := hpivInj 0 3 (by omega) (by omega) h; omega
      have hp0 : piv 0 < 4 := by have := hpivLt 0 (by omega); omega
      have hp1 : piv 1 < 4 := by have := hpivLt 1 (by omega); omega
      have hp2 : piv 2 < 4 := by have := hpivLt 2 (by omega); omega
      have hp3 : piv 3 < 4 := by have := hpivLt 3 (by omega); omega
      have ht4 : t < 4 := by omega
      have hmem : t = piv 1 ∨ t = piv 2 ∨ t = piv 3 :=
        nat4_four_distinct (piv 0) (piv 1) (piv 2) (piv 3) t hp0 hp1 hp2 hp3 ht4 h01 h02 h03 h12 h13 h23 hne0
      rcases hmem with rfl | rfl | rfl
      · have h := hinner_piv 0 1 (by omega) (by omega); simp only [show ¬ (0 = 1) from by omega, ↓reduceIte] at h; exact h
      · have h := hinner_piv 0 2 (by omega) (by omega); simp only [show ¬ (0 = 2) from by omega, ↓reduceIte] at h; exact h
      · have h := hinner_piv 0 3 (by omega) (by omega); simp only [show ¬ (0 = 3) from by omega, ↓reduceIte] at h; exact h
    -- Therefore `M(Avec 0)[j, k] = inner4 (Avec 0) (piv 0) * vAt j (piv 0) * wAt k (piv 0)` has rank ≤ 1!
    have hrank1 : ∀ j k, j < 4 → k < 4 →
        S * ((Avec 0).1 * matMul222Target 0 j k + (Avec 0).2.1 * matMul222Target 1 j k +
             (Avec 0).2.2.1 * matMul222Target 2 j k + (Avec 0).2.2.2 * matMul222Target 3 j k) =
        (inner4 (Avec 0) (piv 0) * vAt j (piv 0)) * wAt k (piv 0) := by
      intro j k hj hk
      rw [← hM (Avec 0) j k hj hk]
      have hsk := finSum_skipIdx' 3 (piv 0) (by have := hpivLt 0 (by omega); omega)
        (fun t => inner4 (Avec 0) t * vAt j t * wAt k t)
      rw [hR4, hsk]
      have hz : RaceToZero.Families.ArithmeticLowerBound.finSum 3
          (fun t => inner4 (Avec 0) (skipIdx (piv 0) t) * vAt j (skipIdx (piv 0) t) * wAt k (skipIdx (piv 0) t)) = 0 := by
        apply finSum_zero'; intro t ht
        have hlt : skipIdx (piv 0) t < d.R := by
          have := @skipIdx_lt (piv 0) t 3 (by have := hpivLt 0 (by omega); omega) ht; omega
        rw [honly _ hlt skipIdx_ne, Int.zero_mul, Int.zero_mul]
      rw [hz, Int.add_zero]
    -- Any nonzero entry `x_idx` of `Avec 0` gives a `2 × 2` diagonal submatrix `S * x_idx * I_2`!
    have hno2 : ∀ (j0 j1 k0 k1 : Nat) (c : Int),
        j0 < 4 → j1 < 4 → k0 < 4 → k1 < 4 → c ≠ 0 →
        S * ((Avec 0).1 * matMul222Target 0 j0 k0 + (Avec 0).2.1 * matMul222Target 1 j0 k0 +
             (Avec 0).2.2.1 * matMul222Target 2 j0 k0 + (Avec 0).2.2.2 * matMul222Target 3 j0 k0) = S * c →
        S * ((Avec 0).1 * matMul222Target 0 j1 k1 + (Avec 0).2.1 * matMul222Target 1 j1 k1 +
             (Avec 0).2.2.1 * matMul222Target 2 j1 k1 + (Avec 0).2.2.2 * matMul222Target 3 j1 k1) = S * c →
        S * ((Avec 0).1 * matMul222Target 0 j0 k1 + (Avec 0).2.1 * matMul222Target 1 j0 k1 +
             (Avec 0).2.2.1 * matMul222Target 2 j0 k1 + (Avec 0).2.2.2 * matMul222Target 3 j0 k1) = 0 →
        False := by
      intro j0 j1 k0 k1 c hj0 hj1 hk0 hk1 hc h00 h11 h01
      rw [hrank1 j0 k0 hj0 hk0] at h00
      rw [hrank1 j1 k1 hj1 hk1] at h11
      rw [hrank1 j0 k1 hj0 hk1] at h01
      have hsc : S * c ≠ 0 := int_mul_ne_zero' hS hc
      have hprod : (S * c) * (S * c) = 0 := by
        have hstep : (S * c) * (S * c) =
            (inner4 (Avec 0) (piv 0) * vAt j0 (piv 0) * wAt k0 (piv 0)) *
            (inner4 (Avec 0) (piv 0) * vAt j1 (piv 0) * wAt k1 (piv 0)) := by
          rw [h00, h11]
        have h4c : ∀ a b c d : Int, (a * b) * (c * d) = (a * d) * (c * b) := by
          intro a b c d
          rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
              Int.mul_assoc c b d, Int.mul_comm b d, ← Int.mul_assoc c d b,
              Int.mul_comm c d, Int.mul_assoc d c b, ← Int.mul_assoc a d (c * b)]
        rw [hstep, h4c, h01, Int.zero_mul]
      exact int_mul_ne_zero' hsc hsc hprod
    have hEval : ∀ (a0 a1 a2 a3 : Int) (j k : Nat),
        (j = 0 ∧ k = 0 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a0) ∧
        (j = 1 ∧ k = 1 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a0) ∧
        (j = 0 ∧ k = 1 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = 0) ∧
        (j = 2 ∧ k = 0 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a1) ∧
        (j = 3 ∧ k = 1 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a1) ∧
        (j = 2 ∧ k = 1 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = 0) ∧
        (j = 0 ∧ k = 2 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a2) ∧
        (j = 1 ∧ k = 3 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a2) ∧
        (j = 0 ∧ k = 3 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = 0) ∧
        (j = 2 ∧ k = 2 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a3) ∧
        (j = 3 ∧ k = 3 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = S * a3) ∧
        (j = 2 ∧ k = 3 → S * (a0 * matMul222Target 0 j k + a1 * matMul222Target 1 j k + a2 * matMul222Target 2 j k + a3 * matMul222Target 3 j k) = 0) := by
      intro a0 a1 a2 a3 j k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rintro ⟨rfl, rfl⟩; simp [matMul222Target])
    rcases hA0ne with h0 | h1 | h2 | h3
    · exact hno2 0 1 0 1 (Avec 0).1 (by omega) (by omega) (by omega) (by omega) h0
        ((hEval _ _ _ _ 0 0).1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 1 1).2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 0 1).2.2.1 ⟨rfl, rfl⟩)
    · exact hno2 2 3 0 1 (Avec 0).2.1 (by omega) (by omega) (by omega) (by omega) h1
        ((hEval _ _ _ _ 2 0).2.2.2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 3 1).2.2.2.2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 2 1).2.2.2.2.2.1 ⟨rfl, rfl⟩)
    · exact hno2 0 1 2 3 (Avec 0).2.2.1 (by omega) (by omega) (by omega) (by omega) h2
        ((hEval _ _ _ _ 0 2).2.2.2.2.2.2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 1 3).2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 0 3).2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
    · exact hno2 2 3 2 3 (Avec 0).2.2.2 (by omega) (by omega) (by omega) (by omega) h3
        ((hEval _ _ _ _ 2 2).2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 3 3).2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩) ((hEval _ _ _ _ 2 3).2.2.2.2.2.2.2.2.2.2.2 ⟨rfl, rfl⟩)
  -- **Case 2: `5 ≤ d.R ≤ 6`** -> pick a 5th index `p4 < d.R` distinct from `piv 0..3`!
  · have hRge5 : 5 ≤ d.R := by omega
    have hex_p4 : ∃ p4, p4 < d.R ∧ p4 ≠ piv 0 ∧ p4 ≠ piv 1 ∧ p4 ≠ piv 2 ∧ p4 ≠ piv 3 := by
      obtain ⟨p4, hp4, h0, h1, h2, h3⟩ := exists_not_in_4 (piv 0) (piv 1) (piv 2) (piv 3)
      exact ⟨p4, by omega, h0, h1, h2, h3⟩
    obtain ⟨p4, hp4Lt, hp4_0, hp4_1, hp4_2, hp4_3⟩ := hex_p4
    have hp4_ne : ∀ i, i < 4 → p4 ≠ piv i := by
      intro i hi; match i with | 0 => exact hp4_0 | 1 => exact hp4_1 | 2 => exact hp4_2 | 3 => exact hp4_3
    have hpivNe : ∀ i j, i < 4 → j < 4 → i ≠ j → piv i ≠ piv j :=
      fun i j hi hj hne heq => hne (hpivInj i j hi hj heq)
    -- Every `Avec i` (`i < 4`) is nonzero and has `det2v (Avec i) = 0`!
    have hAvec_ne : ∀ i, i < 4 →
        (Avec i).1 ≠ 0 ∨ (Avec i).2.1 ≠ 0 ∨ (Avec i).2.2.1 ≠ 0 ∨ (Avec i).2.2.2 ≠ 0 := by
      intro i hi
      apply Classical.byContradiction; intro hall
      simp only [not_or, Decidable.not_not] at hall
      have hii := hinner_piv i i hi hi
      simp only [inner4, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, Int.zero_mul, Int.add_zero, ↓reduceIte] at hii
      exact hΔ hii.symm
    have hAvec_det : ∀ i, i < 4 → det2v (Avec i) = 0 := by
      intro i hi
      match i with
      | 0 => exact hFact1 (Avec 0) (piv 1) (piv 2) (piv 3)
               (hpivLt 1 (by omega)) (hpivLt 2 (by omega)) (hpivLt 3 (by omega))
               (hpivNe 1 2 (by omega) (by omega) (by omega))
               (hpivNe 1 3 (by omega) (by omega) (by omega))
               (hpivNe 2 3 (by omega) (by omega) (by omega))
               (by simpa using hinner_piv 0 1 (by omega) (by omega))
               (by simpa using hinner_piv 0 2 (by omega) (by omega))
               (by simpa using hinner_piv 0 3 (by omega) (by omega))
      | 1 => exact hFact1 (Avec 1) (piv 0) (piv 2) (piv 3)
               (hpivLt 0 (by omega)) (hpivLt 2 (by omega)) (hpivLt 3 (by omega))
               (hpivNe 0 2 (by omega) (by omega) (by omega))
               (hpivNe 0 3 (by omega) (by omega) (by omega))
               (hpivNe 2 3 (by omega) (by omega) (by omega))
               (by simpa using hinner_piv 1 0 (by omega) (by omega))
               (by simpa using hinner_piv 1 2 (by omega) (by omega))
               (by simpa using hinner_piv 1 3 (by omega) (by omega))
      | 2 => exact hFact1 (Avec 2) (piv 0) (piv 1) (piv 3)
               (hpivLt 0 (by omega)) (hpivLt 1 (by omega)) (hpivLt 3 (by omega))
               (hpivNe 0 1 (by omega) (by omega) (by omega))
               (hpivNe 0 3 (by omega) (by omega) (by omega))
               (hpivNe 1 3 (by omega) (by omega) (by omega))
               (by simpa using hinner_piv 2 0 (by omega) (by omega))
               (by simpa using hinner_piv 2 1 (by omega) (by omega))
               (by simpa using hinner_piv 2 3 (by omega) (by omega))
      | 3 => exact hFact1 (Avec 3) (piv 0) (piv 1) (piv 2)
               (hpivLt 0 (by omega)) (hpivLt 1 (by omega)) (hpivLt 2 (by omega))
               (hpivNe 0 1 (by omega) (by omega) (by omega))
               (hpivNe 0 2 (by omega) (by omega) (by omega))
               (hpivNe 1 2 (by omega) (by omega) (by omega))
               (by simpa using hinner_piv 3 0 (by omega) (by omega))
               (by simpa using hinner_piv 3 1 (by omega) (by omega))
               (by simpa using hinner_piv 3 2 (by omega) (by omega))
    -- Linear independence of distinct `Avec i, Avec j`: no `(α, β) ≠ (0, 0)` makes `α Avec i + β Avec j = 0`.
    have hPairIndep : ∀ i j (α β : Int), i < 4 → j < 4 → i ≠ j →
        (α * (Avec i).1 + β * (Avec j).1 = 0 ∧
         α * (Avec i).2.1 + β * (Avec j).2.1 = 0 ∧
         α * (Avec i).2.2.1 + β * (Avec j).2.2.1 = 0 ∧
         α * (Avec i).2.2.2 + β * (Avec j).2.2.2 = 0) →
        α = 0 ∧ β = 0 := by
      intro i j α β hi hj hne hcomb
      have heval : ∀ t, α * inner4 (Avec i) t + β * inner4 (Avec j) t = 0 := by
        intro t
        simp only [inner4, Int.mul_add]
        have r : α * ((Avec i).1 * uAt 0 t) + β * ((Avec j).1 * uAt 0 t) =
            (α * (Avec i).1 + β * (Avec j).1) * uAt 0 t := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        have r1 : α * ((Avec i).2.1 * uAt 1 t) + β * ((Avec j).2.1 * uAt 1 t) =
            (α * (Avec i).2.1 + β * (Avec j).2.1) * uAt 1 t := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        have r2 : α * ((Avec i).2.2.1 * uAt 2 t) + β * ((Avec j).2.2.1 * uAt 2 t) =
            (α * (Avec i).2.2.1 + β * (Avec j).2.2.1) * uAt 2 t := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        have r3 : α * ((Avec i).2.2.2 * uAt 3 t) + β * ((Avec j).2.2.2 * uAt 3 t) =
            (α * (Avec i).2.2.2 + β * (Avec j).2.2.2) * uAt 3 t := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        rw [hcomb.1, Int.zero_mul] at r
        rw [hcomb.2.1, Int.zero_mul] at r1
        rw [hcomb.2.2.1, Int.zero_mul] at r2
        rw [hcomb.2.2.2, Int.zero_mul] at r3
        have : α * ((Avec i).1 * uAt 0 t) + α * ((Avec i).2.1 * uAt 1 t) + α * ((Avec i).2.2.1 * uAt 2 t) + α * ((Avec i).2.2.2 * uAt 3 t) +
            (β * ((Avec j).1 * uAt 0 t) + β * ((Avec j).2.1 * uAt 1 t) + β * ((Avec j).2.2.1 * uAt 2 t) + β * ((Avec j).2.2.2 * uAt 3 t)) = 0 := by omega
        exact this
      have hi0 := heval (piv i)
      rw [hinner_piv i i hi hi, hinner_piv j i hj hi] at hi0
      simp only [↓reduceIte, show ¬ (j = i) from hne.symm, Int.mul_zero, Int.add_zero] at hi0
      have hj0 := heval (piv j)
      rw [hinner_piv i j hi hj, hinner_piv j j hj hj] at hj0
      simp only [↓reduceIte, hne, Int.mul_zero, Int.zero_add] at hj0
      constructor
      · apply Classical.byContradiction; intro ha; exact int_mul_ne_zero' ha hΔ hi0
      · apply Classical.byContradiction; intro hb; exact int_mul_ne_zero' hb hΔ hj0
    -- Helper for **Subcase A** (`c_i = c_j = 0` for distinct `i, j`, with complementary `k, l`):
    have hTwoZero : ∀ i j k l, i < 4 → j < 4 → k < 4 → l < 4 →
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        inner4 (Avec i) p4 = 0 → inner4 (Avec j) p4 = 0 → False := by
      intro i j k l hi hj hk hl hij hik hil hjk hjl hkl hci hcj
      let Z : Vec4 := ((Avec i).1 + (Avec j).1, (Avec i).2.1 + (Avec j).2.1,
                       (Avec i).2.2.1 + (Avec j).2.2.1, (Avec i).2.2.2 + (Avec j).2.2.2)
      have hZ_inner : ∀ t, inner4 Z t = inner4 (Avec i) t + inner4 (Avec j) t := by
        intro t; simp only [Z, inner4, Int.add_mul]; omega
      have hZ_det : det2v Z = 0 :=
        hFact1 Z (piv k) (piv l) p4
          (hpivLt k hk) (hpivLt l hl) hp4Lt
          (hpivNe k l hk hl hkl) (hp4_ne k hk).symm (hp4_ne l hl).symm
          (by rw [hZ_inner, hinner_piv i k hi hk, hinner_piv j k hj hk]; simp [hik, hjk])
          (by rw [hZ_inner, hinner_piv i l hi hl, hinner_piv j l hj hl]; simp [hil, hjl])
          (by rw [hZ_inner, hci, hcj]; omega)
      have hbd : bilinDet2v (Avec i) (Avec j) = 0 := by
        have hlin := det2v_lincomb 1 1 (Avec i) (Avec j)
        simp only [Int.one_mul] at hlin
        change det2v Z = _ at hlin
        rw [hZ_det, hAvec_det i hi, hAvec_det j hj] at hlin
        omega
      obtain ⟨si, pi0, pi1, qi0, qi1, hsi, hpi, hqi, hix0, hix1, hix2, hix3⟩ :=
        rank1_factor_int (Avec i) (hAvec_ne i hi) (hAvec_det i hi)
      obtain ⟨sj, pj0, pj1, qj0, qj1, hsj, hpj, hqj, hjx0, hjx1, hjx2, hjx3⟩ :=
        rank1_factor_int (Avec j) (hAvec_ne j hj) (hAvec_det j hj)
      have hcb := bilinDet_rank1_eq (Avec i) (Avec j) si sj pi0 pi1 qi0 qi1 pj0 pj1 qj0 qj1
        hix0 hix1 hix2 hix3 hjx0 hjx1 hjx2 hjx3
      rw [hbd, Int.mul_zero] at hcb
      -- Either `pi × pj = 0` or `qi × qj = 0`:
      have hdisj : pi0 * pj1 - pi1 * pj0 = 0 ∨ qi0 * qj1 - qi1 * qj0 = 0 := by
        apply Classical.byContradiction; intro hboth
        simp only [not_or] at hboth
        exact int_mul_ne_zero' hboth.1 hboth.2 hcb.symm
      -- Also note they CANNOT BOTH be 0 (otherwise `Avec i` and `Avec j` would be collinear!):
      have hnotBoth : ¬ (pi0 * pj1 - pi1 * pj0 = 0 ∧ qi0 * qj1 - qi1 * qj0 = 0) := by
        intro ⟨hp_par, hq_par⟩
        -- Choose nonzero scalar pair `(α, β)` such that `α (si Avec i) = β (sj Avec j)`!
        have hcol : ∀ (a0 a1 b0 b1 : Int), (a0 ≠ 0 ∨ a1 ≠ 0) → (b0 ≠ 0 ∨ b1 ≠ 0) →
            a0 * b1 - a1 * b0 = 0 →
            ∃ u v : Int, u ≠ 0 ∧ v ≠ 0 ∧ u * a0 = v * b0 ∧ u * a1 = v * b1 := by
          intro a0 a1 b0 b1 ha hb hpar
          have hcross : a0 * b1 = a1 * b0 := by omega
          rcases ha with ha0 | ha1
          · have hb0 : b0 ≠ 0 := by
              intro hz; rw [hz, Int.mul_zero] at hcross
              have hb1 : b1 ≠ 0 := by rcases hb with h | h; exact absurd hz h; exact h
              exact int_mul_ne_zero' ha0 hb1 hcross
            exact ⟨b0, a0, hb0, ha0, Int.mul_comm b0 a0, by rw [Int.mul_comm b0 a1, ← hcross, Int.mul_comm a0 b1]⟩
          · have hb1 : b1 ≠ 0 := by
              intro hz; rw [hz, Int.mul_zero] at hcross
              have hb0 : b0 ≠ 0 := by rcases hb with h | h; exact h; exact absurd hz h
              exact int_mul_ne_zero' ha1 hb0 hcross.symm
            exact ⟨b1, a1, hb1, ha1, by rw [Int.mul_comm b1 a0, hcross, Int.mul_comm a1 b0], Int.mul_comm b1 a1⟩
        obtain ⟨up, vp, hup, hvp, hp0e, hp1e⟩ := hcol pi0 pi1 pj0 pj1 hpi hpj hp_par
        obtain ⟨uq, vq, huq, hvq, hq0e, hq1e⟩ := hcol qi0 qi1 qj0 qj1 hqi hqj hq_par
        have hcomb : (up * uq * si) * (Avec i).1 + (-(vp * vq * sj)) * (Avec j).1 = 0 ∧
            (up * uq * si) * (Avec i).2.1 + (-(vp * vq * sj)) * (Avec j).2.1 = 0 ∧
            (up * uq * si) * (Avec i).2.2.1 + (-(vp * vq * sj)) * (Avec j).2.2.1 = 0 ∧
            (up * uq * si) * (Avec i).2.2.2 + (-(vp * vq * sj)) * (Avec j).2.2.2 = 0 := by
          have step : ∀ (xi xj pa qa pb qb : Int),
              si * xi = pa * qa → sj * xj = pb * qb →
              up * pa = vp * pb → uq * qa = vq * qb →
              (up * uq * si) * xi + (-(vp * vq * sj)) * xj = 0 := by
            intro xi xj pa qa pb qb h1 h2 h3 h4
            rw [Int.mul_assoc (up * uq) si xi, h1, Int.neg_mul, Int.mul_assoc (vp * vq) sj xj, h2]
            have e1 : (up * uq) * (pa * qa) = (up * pa) * (uq * qa) := by
              rw [Int.mul_assoc up uq, ← Int.mul_assoc uq pa, Int.mul_comm uq pa, Int.mul_assoc up pa, Int.mul_assoc]
            have e2 : (vp * vq) * (pb * qb) = (vp * pb) * (vq * qb) := by
              rw [Int.mul_assoc vp vq, ← Int.mul_assoc vq pb, Int.mul_comm vq pb, Int.mul_assoc vp pb, Int.mul_assoc]
            rw [e1, e2, h3, h4]; omega
          exact ⟨step _ _ pi0 qi0 pj0 qj0 hix0 hjx0 hp0e hq0e,
                 step _ _ pi0 qi1 pj0 qj1 hix1 hjx1 hp0e hq1e,
                 step _ _ pi1 qi0 pj1 qj0 hix2 hjx2 hp1e hq0e,
                 step _ _ pi1 qi1 pj1 qj1 hix3 hjx3 hp1e hq1e⟩
        have hzero := (hPairIndep i j (up * uq * si) (-(vp * vq * sj)) hi hj hij hcomb).1
        exact int_mul_ne_zero' (int_mul_ne_zero' hup huq) hsi hzero
      rcases hdisj with hp_par | hq_par
      · -- `pi ∥ pj` and `qi × qj ≠ 0` -> any `t` orthogonal to `Avec i` and `Avec j` lies in row-plane `pi^T U_t = 0`!
        have hq_nz : qi0 * qj1 - qi1 * qj0 ≠ 0 := fun hq_par => hnotBoth ⟨hp_par, hq_par⟩
        -- Get nonzero `(up, vp)` with `up * pi = vp * pj`:
        have hrow_van : ∀ t, inner4 (Avec i) t = 0 → inner4 (Avec j) t = 0 →
            pi0 * uAt 0 t + pi1 * uAt 2 t = 0 ∧ pi0 * uAt 1 t + pi1 * uAt 3 t = 0 := by
          intro t hti htj
          let r0 := pi0 * uAt 0 t + pi1 * uAt 2 t
          let r1 := pi0 * uAt 1 t + pi1 * uAt 3 t
          have heq1 : r0 * qi0 + r1 * qi1 = 0 := by
            have h1 : si * inner4 (Avec i) t = 0 := by rw [hti, Int.mul_zero]
            simp only [inner4, Int.mul_add, ← Int.mul_assoc, hix0, hix1, hix2, hix3] at h1
            have hrw : r0 * qi0 + r1 * qi1 =
                pi0 * qi0 * uAt 0 t + pi0 * qi1 * uAt 1 t + pi1 * qi0 * uAt 2 t + pi1 * qi1 * uAt 3 t := by
              simp only [r0, r1, Int.add_mul]
              have c1 : pi0 * uAt 0 t * qi0 = pi0 * qi0 * uAt 0 t := by rw [Int.mul_assoc, Int.mul_comm (uAt 0 t) qi0, ← Int.mul_assoc]
              have c2 : pi1 * uAt 2 t * qi0 = pi1 * qi0 * uAt 2 t := by rw [Int.mul_assoc, Int.mul_comm (uAt 2 t) qi0, ← Int.mul_assoc]
              have c3 : pi0 * uAt 1 t * qi1 = pi0 * qi1 * uAt 1 t := by rw [Int.mul_assoc, Int.mul_comm (uAt 1 t) qi1, ← Int.mul_assoc]
              have c4 : pi1 * uAt 3 t * qi1 = pi1 * qi1 * uAt 3 t := by rw [Int.mul_assoc, Int.mul_comm (uAt 3 t) qi1, ← Int.mul_assoc]
              rw [c1, c2, c3, c4]; omega
            rw [hrw]; exact h1
          have heq2 : r0 * qj0 + r1 * qj1 = 0 := by
            have h2 : sj * inner4 (Avec j) t = 0 := by rw [htj, Int.mul_zero]
            simp only [inner4, Int.mul_add, ← Int.mul_assoc, hjx0, hjx1, hjx2, hjx3] at h2
            -- `pj0 * r0' + ...`: relate `pj` to `pi` via `pi0 * pj1 = pi1 * pj0`
            have hcross : pi0 * pj1 = pi1 * pj0 := by omega
            rcases hpi with hpi0 | hpi1
            · have hpj0 : pj0 ≠ 0 := by
                intro hz; rw [hz, Int.mul_zero] at hcross
                rcases hpj with h | h; exact absurd hz h; exact int_mul_ne_zero' hpi0 h hcross
              have hsc : pj0 * (r0 * qj0 + r1 * qj1) =
                  pi0 * (pj0 * qj0 * uAt 0 t + pj0 * qj1 * uAt 1 t + pj1 * qj0 * uAt 2 t + pj1 * qj1 * uAt 3 t) := by
                simp only [r0, r1, Int.add_mul, Int.mul_add]
                have hcr' : pj0 * pi1 = pi0 * pj1 := by rw [Int.mul_comm, hcross]
                rw [int_mul4_a pj0 pi0 (uAt 0 t) qj0, int_mul4_b pj0 pi1 pi0 pj1 (uAt 2 t) qj0 hcr',
                    int_mul4_a pj0 pi0 (uAt 1 t) qj1, int_mul4_b pj0 pi1 pi0 pj1 (uAt 3 t) qj1 hcr']
                omega
              rw [h2, Int.mul_zero] at hsc
              apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hpj0 hnz hsc
            · have hpj1 : pj1 ≠ 0 := by
                intro hz; rw [hz, Int.mul_zero] at hcross
                rcases hpj with h | h; exact int_mul_ne_zero' hpi1 h hcross.symm; exact absurd hz h
              have hsc : pj1 * (r0 * qj0 + r1 * qj1) =
                  pi1 * (pj0 * qj0 * uAt 0 t + pj0 * qj1 * uAt 1 t + pj1 * qj0 * uAt 2 t + pj1 * qj1 * uAt 3 t) := by
                simp only [r0, r1, Int.add_mul, Int.mul_add]
                have hcr' : pj1 * pi0 = pi1 * pj0 := by rw [Int.mul_comm, hcross]
                rw [int_mul4_b pj1 pi0 pi1 pj0 (uAt 0 t) qj0 hcr', int_mul4_a pj1 pi1 (uAt 2 t) qj0,
                    int_mul4_b pj1 pi0 pi1 pj0 (uAt 1 t) qj1 hcr', int_mul4_a pj1 pi1 (uAt 3 t) qj1]
                omega
              rw [h2, Int.mul_zero] at hsc
              apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hpj1 hnz hsc
          obtain ⟨hr0, hr1⟩ := int_solve_2x2_r r0 r1 qi0 qi1 qj0 qj1 heq1 heq2
          constructor
          · apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hnz hq_nz hr0
          · apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hnz hq_nz hr1
        exact hFact2 pi0 pi1 (piv k) (piv l) p4 hpi
          (hpivLt k hk) (hpivLt l hl) hp4Lt
          (hpivNe k l hk hl hkl) (hp4_ne k hk).symm (hp4_ne l hl).symm
          (hrow_van (piv k) (by rw [hinner_piv i k hi hk]; simp [hik]) (by rw [hinner_piv j k hj hk]; simp [hjk]))
          (hrow_van (piv l) (by rw [hinner_piv i l hi hl]; simp [hil]) (by rw [hinner_piv j l hj hl]; simp [hjl]))
          (hrow_van p4 hci hcj)
      · -- `qi ∥ qj` and `pi × pj ≠ 0` -> any `t` orthogonal to `Avec i` and `Avec j` lies in col-plane `U_t qi = 0`!
        have hp_nz : pi0 * pj1 - pi1 * pj0 ≠ 0 := fun hp_par => hnotBoth ⟨hp_par, hq_par⟩
        have hcol_van : ∀ t, inner4 (Avec i) t = 0 → inner4 (Avec j) t = 0 →
            qi0 * uAt 0 t + qi1 * uAt 1 t = 0 ∧ qi0 * uAt 2 t + qi1 * uAt 3 t = 0 := by
          intro t hti htj
          let c0 := qi0 * uAt 0 t + qi1 * uAt 1 t
          let c1 := qi0 * uAt 2 t + qi1 * uAt 3 t
          have heq1 : pi0 * c0 + pi1 * c1 = 0 := by
            have h1 : si * inner4 (Avec i) t = 0 := by rw [hti, Int.mul_zero]
            simp only [inner4, Int.mul_add, ← Int.mul_assoc, hix0, hix1, hix2, hix3] at h1
            have hrw : pi0 * c0 + pi1 * c1 =
                pi0 * qi0 * uAt 0 t + pi0 * qi1 * uAt 1 t + pi1 * qi0 * uAt 2 t + pi1 * qi1 * uAt 3 t := by
              simp only [c0, c1, Int.mul_add, ← Int.mul_assoc]; omega
            rw [hrw]; exact h1
          have heq2 : pj0 * c0 + pj1 * c1 = 0 := by
            have h2 : sj * inner4 (Avec j) t = 0 := by rw [htj, Int.mul_zero]
            simp only [inner4, Int.mul_add, ← Int.mul_assoc, hjx0, hjx1, hjx2, hjx3] at h2
            have hcross : qi0 * qj1 = qi1 * qj0 := by omega
            rcases hqi with hqi0 | hqi1
            · have hqj0 : qj0 ≠ 0 := by
                intro hz; rw [hz, Int.mul_zero] at hcross
                rcases hqj with h | h; exact absurd hz h; exact int_mul_ne_zero' hqi0 h hcross
              have hsc : qj0 * (pj0 * c0 + pj1 * c1) =
                  qi0 * (pj0 * qj0 * uAt 0 t + pj0 * qj1 * uAt 1 t + pj1 * qj0 * uAt 2 t + pj1 * qj1 * uAt 3 t) := by
                simp only [c0, c1, Int.mul_add]
                have hcr' : qj0 * qi1 = qi0 * qj1 := by rw [Int.mul_comm, hcross]
                rw [int_mul4_c qj0 pj0 qi0 (uAt 0 t), int_mul4_d qj0 qi1 qi0 qj1 pj0 (uAt 1 t) hcr',
                    int_mul4_c qj0 pj1 qi0 (uAt 2 t), int_mul4_d qj0 qi1 qi0 qj1 pj1 (uAt 3 t) hcr']
                omega
              rw [h2, Int.mul_zero] at hsc
              apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hqj0 hnz hsc
            · have hqj1 : qj1 ≠ 0 := by
                intro hz; rw [hz, Int.mul_zero] at hcross
                rcases hqj with h | h; exact int_mul_ne_zero' hqi1 h hcross.symm; exact absurd hz h
              have hsc : qj1 * (pj0 * c0 + pj1 * c1) =
                  qi1 * (pj0 * qj0 * uAt 0 t + pj0 * qj1 * uAt 1 t + pj1 * qj0 * uAt 2 t + pj1 * qj1 * uAt 3 t) := by
                simp only [c0, c1, Int.mul_add]
                have hcr' : qj1 * qi0 = qi1 * qj0 := by rw [Int.mul_comm, hcross]
                rw [int_mul4_d qj1 qi0 qi1 qj0 pj0 (uAt 0 t) hcr', int_mul4_c qj1 pj0 qi1 (uAt 1 t),
                    int_mul4_d qj1 qi0 qi1 qj0 pj1 (uAt 2 t) hcr', int_mul4_c qj1 pj1 qi1 (uAt 3 t)]
                omega
              rw [h2, Int.mul_zero] at hsc
              apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hqj1 hnz hsc
          obtain ⟨hc0, hc1⟩ := int_solve_2x2_c c0 c1 pi0 pi1 pj0 pj1 heq1 heq2
          constructor
          · apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hp_nz hnz hc0
          · apply Classical.byContradiction; intro hnz; exact int_mul_ne_zero' hp_nz hnz hc1
        exact hFact3 qi0 qi1 (piv k) (piv l) p4 hqi
          (hpivLt k hk) (hpivLt l hl) hp4Lt
          (hpivNe k l hk hl hkl) (hp4_ne k hk).symm (hp4_ne l hl).symm
          (hcol_van (piv k) (by rw [hinner_piv i k hi hk]; simp [hik]) (by rw [hinner_piv j k hj hk]; simp [hjk]))
          (hcol_van (piv l) (by rw [hinner_piv i l hi hl]; simp [hil]) (by rw [hinner_piv j l hj hl]; simp [hjl]))
          (hcol_van p4 hci hcj)
    -- Helper for **Subcase B** (three nonzero `c_i, c_j, c_k ≠ 0` with 4th index `l`):
    have hThreeNz : ∀ i j k l, i < 4 → j < 4 → k < 4 → l < 4 →
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        inner4 (Avec i) p4 ≠ 0 → inner4 (Avec j) p4 ≠ 0 → inner4 (Avec k) p4 ≠ 0 → False := by
      intro i j k l hi hj hk hl hij hik hil hjk hjl hkl hci hcj hck
      -- First prove `bilinDet2v (Avec a) (Avec b) = 0` for each pair among `{i, j, k}`!
      have hpair_bd : ∀ a b m, a < 4 → b < 4 → m < 4 →
          a ≠ b → a ≠ m → b ≠ m → a ≠ l → b ≠ l → m ≠ l →
          inner4 (Avec a) p4 ≠ 0 → inner4 (Avec b) p4 ≠ 0 →
          bilinDet2v (Avec a) (Avec b) = 0 := by
        intro a b m ha hb hm hab ham hbm hal hbl hml hca hcb
        let ca := inner4 (Avec a) p4
        let cb := inner4 (Avec b) p4
        let Z : Vec4 := (cb * (Avec a).1 + (-ca) * (Avec b).1,
                         cb * (Avec a).2.1 + (-ca) * (Avec b).2.1,
                         cb * (Avec a).2.2.1 + (-ca) * (Avec b).2.2.1,
                         cb * (Avec a).2.2.2 + (-ca) * (Avec b).2.2.2)
        have hZ_in : ∀ t, inner4 Z t = cb * inner4 (Avec a) t - ca * inner4 (Avec b) t := by
          intro t
          dsimp only [Z, inner4, Avec]
          have e0 : (cb * Adj a 0 + -ca * Adj b 0) * uAt 0 t =
              cb * (Adj a 0 * uAt 0 t) - ca * (Adj b 0 * uAt 0 t) := by
            rw [Int.add_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]; omega
          have e1 : (cb * Adj a 1 + -ca * Adj b 1) * uAt 1 t =
              cb * (Adj a 1 * uAt 1 t) - ca * (Adj b 1 * uAt 1 t) := by
            rw [Int.add_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]; omega
          have e2 : (cb * Adj a 2 + -ca * Adj b 2) * uAt 2 t =
              cb * (Adj a 2 * uAt 2 t) - ca * (Adj b 2 * uAt 2 t) := by
            rw [Int.add_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]; omega
          have e3 : (cb * Adj a 3 + -ca * Adj b 3) * uAt 3 t =
              cb * (Adj a 3 * uAt 3 t) - ca * (Adj b 3 * uAt 3 t) := by
            rw [Int.add_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]; omega
          rw [e0, e1, e2, e3, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
          omega
        have hZ_det : det2v Z = 0 :=
          hFact1 Z (piv m) (piv l) p4
            (hpivLt m hm) (hpivLt l hl) hp4Lt
            (hpivNe m l hm hl hml) (hp4_ne m hm).symm (hp4_ne l hl).symm
            (by rw [hZ_in, hinner_piv a m ha hm, hinner_piv b m hb hm]; simp [ham, hbm])
            (by rw [hZ_in, hinner_piv a l ha hl, hinner_piv b l hb hl]; simp [hal, hbl])
            (by rw [hZ_in]; change cb * ca - ca * cb = 0; rw [Int.mul_comm cb ca]; omega)
        have hlin := det2v_lincomb cb (-ca) (Avec a) (Avec b)
        change det2v Z = _ at hlin
        rw [hZ_det, hAvec_det a ha, hAvec_det b hb, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.zero_add] at hlin
        have hnz : cb * (-ca) ≠ 0 := int_mul_ne_zero' hcb (fun h => hca (by omega))
        apply Classical.byContradiction; intro hbd
        exact int_mul_ne_zero' hnz hbd hlin.symm
      have hbd_ij := hpair_bd i j k hi hj hk hij hik hjk hil hjl hkl hci hcj
      have hbd_ik := hpair_bd i k j hi hk hj hik hij hjk.symm hil hkl hjl hci hck
      have hbd_jk := hpair_bd j k i hj hk hi hjk hij.symm hik.symm hjl hkl hil hcj hck
      obtain ⟨si, pi0, pi1, qi0, qi1, hsi, hpi, hqi, hix0, hix1, hix2, hix3⟩ :=
        rank1_factor_int (Avec i) (hAvec_ne i hi) (hAvec_det i hi)
      obtain ⟨sj, pj0, pj1, qj0, qj1, hsj, hpj, hqj, hjx0, hjx1, hjx2, hjx3⟩ :=
        rank1_factor_int (Avec j) (hAvec_ne j hj) (hAvec_det j hj)
      obtain ⟨sk, pk0, pk1, qk0, qk1, hsk, hpk, hqk, hkx0, hkx1, hkx2, hkx3⟩ :=
        rank1_factor_int (Avec k) (hAvec_ne k hk) (hAvec_det k hk)
      have hcb_ij : pi0 * pj1 - pi1 * pj0 = 0 ∨ qi0 * qj1 - qi1 * qj0 = 0 := by
        have h := bilinDet_rank1_eq (Avec i) (Avec j) si sj pi0 pi1 qi0 qi1 pj0 pj1 qj0 qj1
          hix0 hix1 hix2 hix3 hjx0 hjx1 hjx2 hjx3
        rw [hbd_ij, Int.mul_zero] at h
        apply Classical.byContradiction; intro hb; simp only [not_or] at hb; exact int_mul_ne_zero' hb.1 hb.2 h.symm
      have hcb_ik : pi0 * pk1 - pi1 * pk0 = 0 ∨ qi0 * qk1 - qi1 * qk0 = 0 := by
        have h := bilinDet_rank1_eq (Avec i) (Avec k) si sk pi0 pi1 qi0 qi1 pk0 pk1 qk0 qk1
          hix0 hix1 hix2 hix3 hkx0 hkx1 hkx2 hkx3
        rw [hbd_ik, Int.mul_zero] at h
        apply Classical.byContradiction; intro hb; simp only [not_or] at hb; exact int_mul_ne_zero' hb.1 hb.2 h.symm
      have hcb_jk : pj0 * pk1 - pj1 * pk0 = 0 ∨ qj0 * qk1 - qj1 * qk0 = 0 := by
        have h := bilinDet_rank1_eq (Avec j) (Avec k) sj sk pj0 pj1 qj0 qj1 pk0 pk1 qk0 qk1
          hjx0 hjx1 hjx2 hjx3 hkx0 hkx1 hkx2 hkx3
        rw [hbd_jk, Int.mul_zero] at h
        apply Classical.byContradiction; intro hb; simp only [not_or] at hb; exact int_mul_ne_zero' hb.1 hb.2 h.symm
      -- Three rank-1 matrices sharing a common nonzero row direction `p` are linearly dependent (impossible!).
      have hthree_dep_p : ∀ (a b c : Nat) (sa sb sc pa0 pa1 qa0 qa1 pb0 pb1 qb0 qb1 pc0 pc1 qc0 qc1 : Int),
          a < 4 → b < 4 → c < 4 → a ≠ b → a ≠ c → b ≠ c →
          sa ≠ 0 → sb ≠ 0 → sc ≠ 0 →
          (pa0 ≠ 0 ∨ pa1 ≠ 0) → (pb0 ≠ 0 ∨ pb1 ≠ 0) → (pc0 ≠ 0 ∨ pc1 ≠ 0) →
          (qa0 ≠ 0 ∨ qa1 ≠ 0) → (qb0 ≠ 0 ∨ qb1 ≠ 0) →
          sa * (Avec a).1 = pa0 * qa0 → sa * (Avec a).2.1 = pa0 * qa1 →
          sa * (Avec a).2.2.1 = pa1 * qa0 → sa * (Avec a).2.2.2 = pa1 * qa1 →
          sb * (Avec b).1 = pb0 * qb0 → sb * (Avec b).2.1 = pb0 * qb1 →
          sb * (Avec b).2.2.1 = pb1 * qb0 → sb * (Avec b).2.2.2 = pb1 * qb1 →
          sc * (Avec c).1 = pc0 * qc0 → sc * (Avec c).2.1 = pc0 * qc1 →
          sc * (Avec c).2.2.1 = pc1 * qc0 → sc * (Avec c).2.2.2 = pc1 * qc1 →
          pa0 * pb1 - pa1 * pb0 = 0 → pa0 * pc1 - pa1 * pc0 = 0 → False := by
        intro a b c sa sb sc pa0 pa1 qa0 qa1 pb0 pb1 qb0 qb1 pc0 pc1 qc0 qc1
          ha hb hc hab hac hbc hsa hsb hsc hpa hpb hpc hqa hqb
          hax0 hax1 hax2 hax3 hbx0 hbx1 hbx2 hbx3 hcx0 hcx1 hcx2 hcx3 hpab hpac
        -- Scale `b` and `c` so all three share `pa = (pa0, pa1)`:
        have hscale_vec : ∀ (u0 u1 v0 v1 : Int), (u0 ≠ 0 ∨ u1 ≠ 0) → (v0 ≠ 0 ∨ v1 ≠ 0) →
            u0 * v1 - u1 * v0 = 0 → ∃ m n : Int, m ≠ 0 ∧ n ≠ 0 ∧ m * v0 = n * u0 ∧ m * v1 = n * u1 := by
          intro u0 u1 v0 v1 hu hv hpar
          have hcr : u0 * v1 = u1 * v0 := by omega
          rcases hu with hu0 | hu1
          · have hv0 : v0 ≠ 0 := by
              intro hz; rw [hz, Int.mul_zero] at hcr
              rcases hv with h | h; exact absurd hz h; exact int_mul_ne_zero' hu0 h hcr
            exact ⟨u0, v0, hu0, hv0, Int.mul_comm u0 v0, by rw [hcr, Int.mul_comm u1 v0]⟩
          · have hv1 : v1 ≠ 0 := by
              intro hz; rw [hz, Int.mul_zero] at hcr
              rcases hv with h | h; exact int_mul_ne_zero' hu1 h hcr.symm; exact absurd hz h
            exact ⟨u1, v1, hu1, hv1, by rw [← hcr, Int.mul_comm u0 v1], Int.mul_comm u1 v1⟩
        obtain ⟨mb, nb, hmb, hnb, hpb0, hpb1⟩ := hscale_vec pa0 pa1 pb0 pb1 hpa hpb hpab
        obtain ⟨mc, nc, hmc, hnc, hpc0, hpc1⟩ := hscale_vec pa0 pa1 pc0 pc1 hpa hpc hpac
        -- Now `sa * Avec a = pa * qa`, `(mb*sb) * Avec b = pa * (nb*qb)`, `(mc*sc) * Avec c = pa * (nc*qc)`!
        let qb0' := nb * qb0; let qb1' := nb * qb1
        let qc0' := nc * qc0; let qc1' := nc * qc1
        let d1 := qb0' * qc1' - qb1' * qc0'
        let d2 := qc0' * qa1 - qc1' * qa0
        let d3 := qa0 * qb1' - qa1 * qb0'
        -- If `d3 = 0`, then `qa ∥ qb'` -> `Avec a, Avec b` are linearly dependent!
        by_cases hd3 : d3 = 0
        · have hqb' : qb0' ≠ 0 ∨ qb1' ≠ 0 := by
            rcases hqb with h | h
            · exact Or.inl (int_mul_ne_zero' hnb h)
            · exact Or.inr (int_mul_ne_zero' hnb h)
          obtain ⟨mq, nq, hmq, hnq, hq0e, hq1e⟩ := hscale_vec qa0 qa1 qb0' qb1' hqa hqb' hd3
          have hcomb : (nq * sa) * (Avec a).1 + (-(mq * mb * sb)) * (Avec b).1 = 0 ∧
              (nq * sa) * (Avec a).2.1 + (-(mq * mb * sb)) * (Avec b).2.1 = 0 ∧
              (nq * sa) * (Avec a).2.2.1 + (-(mq * mb * sb)) * (Avec b).2.2.1 = 0 ∧
              (nq * sa) * (Avec a).2.2.2 + (-(mq * mb * sb)) * (Avec b).2.2.2 = 0 := by
            have st : ∀ (xa xb paa pbb qaa qbb : Int),
                sa * xa = paa * qaa → sb * xb = pbb * qbb →
                mb * pbb = nb * paa → mq * (nb * qbb) = nq * qaa →
                (nq * sa) * xa + (-(mq * mb * sb)) * xb = 0 := by
              intro xa xb paa pbb qaa qbb h1 h2 h3 h4
              rw [Int.mul_assoc nq sa xa, h1, Int.neg_mul, Int.mul_assoc (mq * mb) sb xb, h2]
              have e1 : (mq * mb) * (pbb * qbb) = (mb * pbb) * (mq * qbb) := by
                rw [Int.mul_assoc mq mb, Int.mul_comm mq (mb * (pbb * qbb)), ← Int.mul_assoc mb pbb qbb,
                    Int.mul_assoc (mb * pbb) qbb mq, Int.mul_comm qbb mq]
              rw [e1, h3]
              have e2 : (nb * paa) * (mq * qbb) = paa * (mq * (nb * qbb)) := by
                rw [Int.mul_comm nb paa, Int.mul_assoc paa nb, ← Int.mul_assoc nb mq, Int.mul_comm nb mq, Int.mul_assoc mq]
              rw [e2, h4, ← Int.mul_assoc nq paa, Int.mul_comm nq paa, Int.mul_assoc paa nq]; omega
            exact ⟨st _ _ pa0 pb0 qa0 qb0 hax0 hbx0 hpb0 hq0e,
                   st _ _ pa0 pb0 qa1 qb1 hax1 hbx1 hpb0 hq1e,
                   st _ _ pa1 pb1 qa0 qb0 hax2 hbx2 hpb1 hq0e,
                   st _ _ pa1 pb1 qa1 qb1 hax3 hbx3 hpb1 hq1e⟩
          have hz := (hPairIndep a b (nq * sa) (-(mq * mb * sb)) ha hb hab hcomb).1
          exact int_mul_ne_zero' hnq hsa hz
        · -- Otherwise `d3 ≠ 0`, and `d1 * sa * Avec a + d2 * mb * sb * Avec b + d3 * mc * sc * Avec c = 0`!
          have hjac := cross_jacobi_2d qa0 qa1 qb0' qb1' qc0' qc1'
          have htr : ∀ (xa xb xc paa pbb pcc qaa qbb qcc : Int),
              sa * xa = paa * qaa → sb * xb = pbb * qbb → sc * xc = pcc * qcc →
              mb * pbb = nb * paa → mc * pcc = nc * paa →
              d1 * qaa + d2 * (nb * qbb) + d3 * (nc * qcc) = 0 →
              (d1 * sa) * xa + (d2 * mb * sb) * xb + (d3 * mc * sc) * xc = 0 := by
            intro xa xb xc paa pbb pcc qaa qbb qcc h1 h2 h3 h4 h5 h6
            rw [Int.mul_assoc d1 sa xa, h1, Int.mul_assoc (d2 * mb) sb xb, h2, Int.mul_assoc (d3 * mc) sc xc, h3]
            have e1 : d1 * (paa * qaa) = paa * (d1 * qaa) := by rw [← Int.mul_assoc, Int.mul_comm d1 paa, Int.mul_assoc]
            have e2 : (d2 * mb) * (pbb * qbb) = paa * (d2 * (nb * qbb)) := by
              rw [Int.mul_assoc d2 mb, ← Int.mul_assoc mb pbb, h4, Int.mul_assoc nb paa,
                  Int.mul_comm nb (paa * qbb), ← Int.mul_assoc paa, Int.mul_comm (paa * qbb) nb,
                  ← Int.mul_assoc nb paa, Int.mul_comm nb paa, Int.mul_assoc paa nb,
                  ← Int.mul_assoc d2 paa, Int.mul_comm d2 paa, Int.mul_assoc paa]
            have e3 : (d3 * mc) * (pcc * qcc) = paa * (d3 * (nc * qcc)) := by
              rw [Int.mul_assoc d3 mc, ← Int.mul_assoc mc pcc, h5, Int.mul_assoc nc paa,
                  Int.mul_comm nc (paa * qcc), ← Int.mul_assoc paa, Int.mul_comm (paa * qcc) nc,
                  ← Int.mul_assoc nc paa, Int.mul_comm nc paa, Int.mul_assoc paa nc,
                  ← Int.mul_assoc d3 paa, Int.mul_comm d3 paa, Int.mul_assoc paa]
            rw [e1, e2, e3, ← Int.mul_add, ← Int.mul_add, h6, Int.mul_zero]
          have h0 := htr _ _ _ pa0 pb0 pc0 qa0 qb0 qc0 hax0 hbx0 hcx0 hpb0 hpc0 hjac.1
          have h1 := htr _ _ _ pa0 pb0 pc0 qa1 qb1 qc1 hax1 hbx1 hcx1 hpb0 hpc0 hjac.2
          have h2 := htr _ _ _ pa1 pb1 pc1 qa0 qb0 qc0 hax2 hbx2 hcx2 hpb1 hpc1 hjac.1
          have h3 := htr _ _ _ pa1 pb1 pc1 qa1 qb1 qc1 hax3 hbx3 hcx3 hpb1 hpc1 hjac.2
          -- Evaluate linear combination on `piv c`: gives `(d3 * mc * sc) * Δ = 0`!
          have heval : (d1 * sa) * inner4 (Avec a) (piv c) + (d2 * mb * sb) * inner4 (Avec b) (piv c) +
              (d3 * mc * sc) * inner4 (Avec c) (piv c) = 0 := by
            simp only [inner4, Int.mul_add]
            have e0 : (d1 * sa) * ((Avec a).1 * uAt 0 (piv c)) + (d2 * mb * sb) * ((Avec b).1 * uAt 0 (piv c)) +
                (d3 * mc * sc) * ((Avec c).1 * uAt 0 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h0, Int.zero_mul]
            have e1 : (d1 * sa) * ((Avec a).2.1 * uAt 1 (piv c)) + (d2 * mb * sb) * ((Avec b).2.1 * uAt 1 (piv c)) +
                (d3 * mc * sc) * ((Avec c).2.1 * uAt 1 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h1, Int.zero_mul]
            have e2 : (d1 * sa) * ((Avec a).2.2.1 * uAt 2 (piv c)) + (d2 * mb * sb) * ((Avec b).2.2.1 * uAt 2 (piv c)) +
                (d3 * mc * sc) * ((Avec c).2.2.1 * uAt 2 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h2, Int.zero_mul]
            have e3 : (d1 * sa) * ((Avec a).2.2.2 * uAt 3 (piv c)) + (d2 * mb * sb) * ((Avec b).2.2.2 * uAt 3 (piv c)) +
                (d3 * mc * sc) * ((Avec c).2.2.2 * uAt 3 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h3, Int.zero_mul]
            have htot :
                ((d1 * sa) * ((Avec a).1 * uAt 0 (piv c)) + (d1 * sa) * ((Avec a).2.1 * uAt 1 (piv c)) +
                 (d1 * sa) * ((Avec a).2.2.1 * uAt 2 (piv c)) + (d1 * sa) * ((Avec a).2.2.2 * uAt 3 (piv c))) +
                ((d2 * mb * sb) * ((Avec b).1 * uAt 0 (piv c)) + (d2 * mb * sb) * ((Avec b).2.1 * uAt 1 (piv c)) +
                 (d2 * mb * sb) * ((Avec b).2.2.1 * uAt 2 (piv c)) + (d2 * mb * sb) * ((Avec b).2.2.2 * uAt 3 (piv c))) +
                ((d3 * mc * sc) * ((Avec c).1 * uAt 0 (piv c)) + (d3 * mc * sc) * ((Avec c).2.1 * uAt 1 (piv c)) +
                 (d3 * mc * sc) * ((Avec c).2.2.1 * uAt 2 (piv c)) + (d3 * mc * sc) * ((Avec c).2.2.2 * uAt 3 (piv c))) = 0 := by
              omega
            exact htot
          rw [hinner_piv a c ha hc, hinner_piv b c hb hc, hinner_piv c c hc hc] at heval
          simp only [hac, hbc, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add] at heval
          exact int_mul_ne_zero' (int_mul_ne_zero' (int_mul_ne_zero' hd3 hmc) hsc) hΔ heval
      -- Symmetric helper for three rank-1 matrices sharing a common nonzero column direction `q`:
      have hthree_dep_q : ∀ (a b c : Nat) (sa sb sc pa0 pa1 qa0 qa1 pb0 pb1 qb0 qb1 pc0 pc1 qc0 qc1 : Int),
          a < 4 → b < 4 → c < 4 → a ≠ b → a ≠ c → b ≠ c →
          sa ≠ 0 → sb ≠ 0 → sc ≠ 0 →
          (pa0 ≠ 0 ∨ pa1 ≠ 0) → (pb0 ≠ 0 ∨ pb1 ≠ 0) →
          (qa0 ≠ 0 ∨ qa1 ≠ 0) → (qb0 ≠ 0 ∨ qb1 ≠ 0) → (qc0 ≠ 0 ∨ qc1 ≠ 0) →
          sa * (Avec a).1 = pa0 * qa0 → sa * (Avec a).2.1 = pa0 * qa1 →
          sa * (Avec a).2.2.1 = pa1 * qa0 → sa * (Avec a).2.2.2 = pa1 * qa1 →
          sb * (Avec b).1 = pb0 * qb0 → sb * (Avec b).2.1 = pb0 * qb1 →
          sb * (Avec b).2.2.1 = pb1 * qb0 → sb * (Avec b).2.2.2 = pb1 * qb1 →
          sc * (Avec c).1 = pc0 * qc0 → sc * (Avec c).2.1 = pc0 * qc1 →
          sc * (Avec c).2.2.1 = pc1 * qc0 → sc * (Avec c).2.2.2 = pc1 * qc1 →
          qa0 * qb1 - qa1 * qb0 = 0 → qa0 * qc1 - qa1 * qc0 = 0 → False := by
        intro a b c sa sb sc pa0 pa1 qa0 qa1 pb0 pb1 qb0 qb1 pc0 pc1 qc0 qc1
          ha hb hc hab hac hbc hsa hsb hsc hpa hpb hqa hqb hqc
          hax0 hax1 hax2 hax3 hbx0 hbx1 hbx2 hbx3 hcx0 hcx1 hcx2 hcx3 hqab hqac
        have hscale_vec : ∀ (u0 u1 v0 v1 : Int), (u0 ≠ 0 ∨ u1 ≠ 0) → (v0 ≠ 0 ∨ v1 ≠ 0) →
            u0 * v1 - u1 * v0 = 0 → ∃ m n : Int, m ≠ 0 ∧ n ≠ 0 ∧ m * v0 = n * u0 ∧ m * v1 = n * u1 := by
          intro u0 u1 v0 v1 hu hv hpar
          have hcr : u0 * v1 = u1 * v0 := by omega
          rcases hu with hu0 | hu1
          · have hv0 : v0 ≠ 0 := by
              intro hz; rw [hz, Int.mul_zero] at hcr
              rcases hv with h | h; exact absurd hz h; exact int_mul_ne_zero' hu0 h hcr
            exact ⟨u0, v0, hu0, hv0, Int.mul_comm u0 v0, by rw [hcr, Int.mul_comm u1 v0]⟩
          · have hv1 : v1 ≠ 0 := by
              intro hz; rw [hz, Int.mul_zero] at hcr
              rcases hv with h | h; exact int_mul_ne_zero' hu1 h hcr.symm; exact absurd hz h
            exact ⟨u1, v1, hu1, hv1, by rw [← hcr, Int.mul_comm u0 v1], Int.mul_comm u1 v1⟩
        obtain ⟨mb, nb, hmb, hnb, hqb0, hqb1⟩ := hscale_vec qa0 qa1 qb0 qb1 hqa hqb hqab
        obtain ⟨mc, nc, hmc, hnc, hqc0, hqc1⟩ := hscale_vec qa0 qa1 qc0 qc1 hqa hqc hqac
        let pb0' := nb * pb0; let pb1' := nb * pb1
        let pc0' := nc * pc0; let pc1' := nc * pc1
        let d1 := pb0' * pc1' - pb1' * pc0'
        let d2 := pc0' * pa1 - pc1' * pa0
        let d3 := pa0 * pb1' - pa1 * pb0'
        by_cases hd3 : d3 = 0
        · have hpb' : pb0' ≠ 0 ∨ pb1' ≠ 0 := by
            rcases hpb with h | h
            · exact Or.inl (int_mul_ne_zero' hnb h)
            · exact Or.inr (int_mul_ne_zero' hnb h)
          obtain ⟨mp, np, hmp, hnp, hp0e, hp1e⟩ := hscale_vec pa0 pa1 pb0' pb1' hpa hpb' hd3
          have hcomb : (np * sa) * (Avec a).1 + (-(mp * mb * sb)) * (Avec b).1 = 0 ∧
              (np * sa) * (Avec a).2.1 + (-(mp * mb * sb)) * (Avec b).2.1 = 0 ∧
              (np * sa) * (Avec a).2.2.1 + (-(mp * mb * sb)) * (Avec b).2.2.1 = 0 ∧
              (np * sa) * (Avec a).2.2.2 + (-(mp * mb * sb)) * (Avec b).2.2.2 = 0 := by
            have st : ∀ (xa xb paa pbb qaa qbb : Int),
                sa * xa = paa * qaa → sb * xb = pbb * qbb →
                mb * qbb = nb * qaa → mp * (nb * pbb) = np * paa →
                (np * sa) * xa + (-(mp * mb * sb)) * xb = 0 := by
              intro xa xb paa pbb qaa qbb h1 h2 h3 h4
              rw [Int.mul_assoc np sa xa, h1, Int.neg_mul, Int.mul_assoc (mp * mb) sb xb, h2]
              have e1 : (mp * mb) * (pbb * qbb) = (mp * pbb) * (mb * qbb) := by
                rw [Int.mul_assoc mp mb, ← Int.mul_assoc mb pbb, Int.mul_comm mb pbb, Int.mul_assoc mp pbb, Int.mul_assoc]
              rw [e1, h3]
              have e2 : (mp * pbb) * (nb * qaa) = (mp * (nb * pbb)) * qaa := by
                rw [← Int.mul_assoc, Int.mul_assoc mp pbb nb, Int.mul_comm pbb nb]
              rw [e2, h4, Int.mul_assoc np paa]; omega
            exact ⟨st _ _ pa0 pb0 qa0 qb0 hax0 hbx0 hqb0 hp0e,
                   st _ _ pa0 pb0 qa1 qb1 hax1 hbx1 hqb1 hp0e,
                   st _ _ pa1 pb1 qa0 qb0 hax2 hbx2 hqb0 hp1e,
                   st _ _ pa1 pb1 qa1 qb1 hax3 hbx3 hqb1 hp1e⟩
          have hz := (hPairIndep a b (np * sa) (-(mp * mb * sb)) ha hb hab hcomb).1
          exact int_mul_ne_zero' hnp hsa hz
        · have hjac := cross_jacobi_2d pa0 pa1 pb0' pb1' pc0' pc1'
          have htr : ∀ (xa xb xc paa pbb pcc qaa qbb qcc : Int),
              sa * xa = paa * qaa → sb * xb = pbb * qbb → sc * xc = pcc * qcc →
              mb * qbb = nb * qaa → mc * qcc = nc * qaa →
              d1 * paa + d2 * (nb * pbb) + d3 * (nc * pcc) = 0 →
              (d1 * sa) * xa + (d2 * mb * sb) * xb + (d3 * mc * sc) * xc = 0 := by
            intro xa xb xc paa pbb pcc qaa qbb qcc h1 h2 h3 h4 h5 h6
            rw [Int.mul_assoc d1 sa xa, h1, Int.mul_assoc (d2 * mb) sb xb, h2, Int.mul_assoc (d3 * mc) sc xc, h3]
            have e1 : d1 * (paa * qaa) = (d1 * paa) * qaa := by rw [← Int.mul_assoc]
            have e2 : (d2 * mb) * (pbb * qbb) = (d2 * (nb * pbb)) * qaa := by
              rw [Int.mul_assoc d2 mb, ← Int.mul_assoc mb pbb, Int.mul_comm mb pbb, Int.mul_assoc pbb mb,
                  h4, ← Int.mul_assoc pbb nb, Int.mul_comm pbb nb, ← Int.mul_assoc d2]
            have e3 : (d3 * mc) * (pcc * qcc) = (d3 * (nc * pcc)) * qaa := by
              rw [Int.mul_assoc d3 mc, ← Int.mul_assoc mc pcc, Int.mul_comm mc pcc, Int.mul_assoc pcc mc,
                  h5, ← Int.mul_assoc pcc nc, Int.mul_comm pcc nc, ← Int.mul_assoc d3]
            rw [e1, e2, e3, ← Int.add_mul, ← Int.add_mul, h6, Int.zero_mul]
          have h0 := htr _ _ _ pa0 pb0 pc0 qa0 qb0 qc0 hax0 hbx0 hcx0 hqb0 hqc0 hjac.1
          have h1 := htr _ _ _ pa0 pb0 pc0 qa1 qb1 qc1 hax1 hbx1 hcx1 hqb1 hqc1 hjac.1
          have h2 := htr _ _ _ pa1 pb1 pc1 qa0 qb0 qc0 hax2 hbx2 hcx2 hqb0 hqc0 hjac.2
          have h3 := htr _ _ _ pa1 pb1 pc1 qa1 qb1 qc1 hax3 hbx3 hcx3 hqb1 hqc1 hjac.2
          have heval : (d1 * sa) * inner4 (Avec a) (piv c) + (d2 * mb * sb) * inner4 (Avec b) (piv c) +
              (d3 * mc * sc) * inner4 (Avec c) (piv c) = 0 := by
            simp only [inner4, Int.mul_add]
            have e0 : (d1 * sa) * ((Avec a).1 * uAt 0 (piv c)) + (d2 * mb * sb) * ((Avec b).1 * uAt 0 (piv c)) +
                (d3 * mc * sc) * ((Avec c).1 * uAt 0 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h0, Int.zero_mul]
            have e1 : (d1 * sa) * ((Avec a).2.1 * uAt 1 (piv c)) + (d2 * mb * sb) * ((Avec b).2.1 * uAt 1 (piv c)) +
                (d3 * mc * sc) * ((Avec c).2.1 * uAt 1 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h1, Int.zero_mul]
            have e2 : (d1 * sa) * ((Avec a).2.2.1 * uAt 2 (piv c)) + (d2 * mb * sb) * ((Avec b).2.2.1 * uAt 2 (piv c)) +
                (d3 * mc * sc) * ((Avec c).2.2.1 * uAt 2 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h2, Int.zero_mul]
            have e3 : (d1 * sa) * ((Avec a).2.2.2 * uAt 3 (piv c)) + (d2 * mb * sb) * ((Avec b).2.2.2 * uAt 3 (piv c)) +
                (d3 * mc * sc) * ((Avec c).2.2.2 * uAt 3 (piv c)) = 0 := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul, h3, Int.zero_mul]
            have htot :
                ((d1 * sa) * ((Avec a).1 * uAt 0 (piv c)) + (d1 * sa) * ((Avec a).2.1 * uAt 1 (piv c)) +
                 (d1 * sa) * ((Avec a).2.2.1 * uAt 2 (piv c)) + (d1 * sa) * ((Avec a).2.2.2 * uAt 3 (piv c))) +
                ((d2 * mb * sb) * ((Avec b).1 * uAt 0 (piv c)) + (d2 * mb * sb) * ((Avec b).2.1 * uAt 1 (piv c)) +
                 (d2 * mb * sb) * ((Avec b).2.2.1 * uAt 2 (piv c)) + (d2 * mb * sb) * ((Avec b).2.2.2 * uAt 3 (piv c))) +
                ((d3 * mc * sc) * ((Avec c).1 * uAt 0 (piv c)) + (d3 * mc * sc) * ((Avec c).2.1 * uAt 1 (piv c)) +
                 (d3 * mc * sc) * ((Avec c).2.2.1 * uAt 2 (piv c)) + (d3 * mc * sc) * ((Avec c).2.2.2 * uAt 3 (piv c))) = 0 := by
              omega
            exact htot
          rw [hinner_piv a c ha hc, hinner_piv b c hb hc, hinner_piv c c hc hc] at heval
          simp only [hac, hbc, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add] at heval
          exact int_mul_ne_zero' (int_mul_ne_zero' (int_mul_ne_zero' hd3 hmc) hsc) hΔ heval
      -- Pigeonhole on the 3 pairs `(i,j), (i,k), (j,k)`:
      rcases hcb_ij with hp_ij | hq_ij
      · rcases hcb_ik with hp_ik | hq_ik
        · exact hthree_dep_p i j k si sj sk pi0 pi1 qi0 qi1 pj0 pj1 qj0 qj1 pk0 pk1 qk0 qk1
            hi hj hk hij hik hjk hsi hsj hsk hpi hpj hpk hqi hqj
            hix0 hix1 hix2 hix3 hjx0 hjx1 hjx2 hjx3 hkx0 hkx1 hkx2 hkx3 hp_ij hp_ik
        · rcases hcb_jk with hp_jk | hq_jk
          · exact hthree_dep_p j i k sj si sk pj0 pj1 qj0 qj1 pi0 pi1 qi0 qi1 pk0 pk1 qk0 qk1
              hj hi hk hij.symm hjk hik hsj hsi hsk hpj hpi hpk hqj hqi
              hjx0 hjx1 hjx2 hjx3 hix0 hix1 hix2 hix3 hkx0 hkx1 hkx2 hkx3 (int_cross_symm hp_ij) hp_jk
          · exact hthree_dep_q k i j sk si sj pk0 pk1 qk0 qk1 pi0 pi1 qi0 qi1 pj0 pj1 qj0 qj1
              hk hi hj hik.symm hjk.symm hij hsk hsi hsj hpk hpi hqk hqi hqj
              hkx0 hkx1 hkx2 hkx3 hix0 hix1 hix2 hix3 hjx0 hjx1 hjx2 hjx3 (int_cross_symm hq_ik) (int_cross_symm hq_jk)
      · rcases hcb_ik with hp_ik | hq_ik
        · rcases hcb_jk with hp_jk | hq_jk
          · exact hthree_dep_p k i j sk si sj pk0 pk1 qk0 qk1 pi0 pi1 qi0 qi1 pj0 pj1 qj0 qj1
              hk hi hj hik.symm hjk.symm hij hsk hsi hsj hpk hpi hpj hqk hqi
              hkx0 hkx1 hkx2 hkx3 hix0 hix1 hix2 hix3 hjx0 hjx1 hjx2 hjx3 (int_cross_symm hp_ik) (int_cross_symm hp_jk)
          · exact hthree_dep_q j i k sj si sk pj0 pj1 qj0 qj1 pi0 pi1 qi0 qi1 pk0 pk1 qk0 qk1
              hj hi hk hij.symm hjk hik hsj hsi hsk hpj hpi hqj hqi hqk
              hjx0 hjx1 hjx2 hjx3 hix0 hix1 hix2 hix3 hkx0 hkx1 hkx2 hkx3 (int_cross_symm hq_ij) hq_jk
        · exact hthree_dep_q i j k si sj sk pi0 pi1 qi0 qi1 pj0 pj1 qj0 qj1 pk0 pk1 qk0 qk1
            hi hj hk hij hik hjk hsi hsj hsk hpi hpj hqi hqj hqk
            hix0 hix1 hix2 hix3 hjx0 hjx1 hjx2 hjx3 hkx0 hkx1 hkx2 hkx3 hq_ij hq_ik
    -- Dispatch on how many of `c0, c1, c2, c3` are zero:
    by_cases hc0 : inner4 (Avec 0) p4 = 0
    · by_cases hc1 : inner4 (Avec 1) p4 = 0
      · exact hTwoZero 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 hc1
      · by_cases hc2 : inner4 (Avec 2) p4 = 0
        · exact hTwoZero 0 2 1 3 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 hc2
        · by_cases hc3 : inner4 (Avec 3) p4 = 0
          · exact hTwoZero 0 3 1 2 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 hc3
          · exact hThreeNz 1 2 3 0 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc1 hc2 hc3
    · by_cases hc1 : inner4 (Avec 1) p4 = 0
      · by_cases hc2 : inner4 (Avec 2) p4 = 0
        · exact hTwoZero 1 2 0 3 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc1 hc2
        · by_cases hc3 : inner4 (Avec 3) p4 = 0
          · exact hTwoZero 1 3 0 2 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc1 hc3
          · exact hThreeNz 0 2 3 1 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 hc2 hc3
      · by_cases hc2 : inner4 (Avec 2) p4 = 0
        · by_cases hc3 : inner4 (Avec 3) p4 = 0
          · exact hTwoZero 2 3 0 1 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc2 hc3
          · exact hThreeNz 0 1 3 2 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 hc1 hc3
        · exact hThreeNz 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 hc1 hc2

/-- Quotient-rank tail certificate on the residual coordinate box after optional
    support-disjoint block-elimination steps:
    - `matMul222 aIdx bIdx cIdx scale`: certifies an embedded `scale · ⟨2,2,2⟩`
      (`scale ≠ 0`) on 4 indices each in `(aIdx, bIdx, cIdx)`, proving residual
      rank `≥ 7` (= slice dimension `4 + 3`) via `matMul222_rank_ge_7`!
    - `flatMinor cert r`: certifies a residual `r × r` flattening minor. -/
inductive QuotientTail where
  | matMul222 (aIdx bIdx cIdx : List Nat) (scale : Int)
  | flatMinor (cert : FlatMinorCert) (r : Nat)
  deriving Repr, BEq, DecidableEq

/-- Combined substitution + quotient-rank certificate proving
    `rank(T) ≥ substElimTotal steps + tailRank`. -/
structure BilinQuotientRankCert where
  steps : List SubstElimStep
  tail : QuotientTail
  deriving Repr, BEq, DecidableEq

/-- Check that `tail` certifies residual rank `tailRank` inside `(boxA, boxB, boxC)`. -/
def checkQuotientTail (spec : BilinSpec) (boxA boxB boxC : List Nat) (tail : QuotientTail) : Option Nat :=
  match tail with
  | .flatMinor cert r =>
    if checkBilinearMinorInBox spec boxA boxB boxC cert r then some r else none
  | .matMul222 aIdx bIdx cIdx scale =>
    if (aIdx.length == 4) && (bIdx.length == 4) && (cIdx.length == 4) &&
       decide (scale ≠ 0) &&
       aIdx.all (fun a => boxA.contains a) &&
       bIdx.all (fun b => boxB.contains b) &&
       cIdx.all (fun c => boxC.contains c) &&
       (List.range 4).all (fun i =>
         (List.range 4).all (fun j =>
           (List.range 4).all (fun k =>
             targetCoeff spec.entries (aIdx.getD i 0) (bIdx.getD j 0) (cIdx.getD k 0) ==
               scale * matMul222Target i j k))) then
      some 7
    else none

/-- **Decidable Verifier for Substitution + Quotient-Rank Lower Bounds
    (`checkBilinearQuotientRankCert`)**:
    Runs `cert.steps` starting from `[0..nA) × [0..nB) × [0..nC)`, verifies `cert.tail`
    on the surviving box, and checks `expectedLB ≤ substElimTotal cert.steps + tailLB`. -/
def checkBilinearQuotientRankCert (spec : BilinSpec) (cert : BilinQuotientRankCert)
    (expectedLB : Nat) : Bool :=
  match runSubstSteps spec (List.range spec.nA) (List.range spec.nB) (List.range spec.nC) cert.steps with
  | none => false
  | some (fA, fB, fC) =>
    match checkQuotientTail spec fA fB fC cert.tail with
    | none => false
    | some tailLB => decide (expectedLB ≤ substElimTotal cert.steps + tailLB)

/-- **Master Soundness Theorem (`checkBilinearQuotientRankCert_sound`)**:
    If `checkBilinearQuotientRankCert spec cert expectedLB = true`, then ANY valid
    integer/rational bilinear decomposition `terms` accepted by `checkBilinearTensor`
    for `spec` (under ANY positive scale `denom ≥ 1` and ANY resource bounds)
    MUST satisfy `expectedLB ≤ terms.length ∧ expectedLB ≤ expectedRank`!
    In particular, for `<2,2,2>` (`ML001-1`) and 2:4-sparse `<2,2,2>` (`ML012-1`),
    proves `7 ≤ terms.length` over the full bilinear decomposition space. -/
theorem checkBilinearQuotientRankCert_sound
    (spec : BilinSpec)
    (cert : BilinQuotientRankCert)
    (expectedLB : Nat)
    (hcert : checkBilinearQuotientRankCert spec cert expectedLB = true) :
    ∀ (denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps : Nat)
      (terms : List BilinTerm),
      checkBilinearTensor
        { spec with
          maxRank := maxRank
          maxAddOps := maxAddOps
          maxCoeffAbs := maxCoeffAbs
          maxDenom := maxDenom }
        denom terms expectedRank expectedAddOps = true →
      expectedLB ≤ terms.length ∧ expectedLB ≤ expectedRank := by
  unfold checkBilinearQuotientRankCert at hcert
  cases hrun : runSubstSteps spec (List.range spec.nA) (List.range spec.nB) (List.range spec.nC) cert.steps with
  | none => rw [hrun] at hcert; cases hcert
  | some finalBox =>
    rcases finalBox with ⟨fA, fB, fC⟩
    rw [hrun] at hcert
    dsimp only at hcert
    cases htail : checkQuotientTail spec fA fB fC cert.tail with
    | none => rw [htail] at hcert; cases hcert
    | some tailLB =>
      rw [htail] at hcert
      dsimp only at hcert
      simp only [decide_eq_true_eq] at hcert
      intro denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps terms hchk
      obtain ⟨d0, hd0R, hExpR⟩ := decomp_of_checkBilinearTensor spec denom maxRank maxAddOps
        maxCoeffAbs maxDenom expectedRank expectedAddOps terms hchk
      obtain ⟨df, hdf⟩ := runSubstSteps_sound spec cert.steps _ _ _ fA fB fC hrun d0
      have htail_ge : tailLB ≤ df.R := by
        cases htc : cert.tail with
        | flatMinor mcert r =>
          rw [htc] at htail
          simp only [checkQuotientTail] at htail
          cases hm : checkBilinearMinorInBox spec fA fB fC mcert r with
          | false => rw [hm] at htail; cases htail
          | true =>
            simp only [hm, ↓reduceIte, Option.some.injEq] at htail
            subst htail
            exact minorInBox_sound spec fA fB fC mcert r hm df
        | matMul222 aIdx bIdx cIdx scale =>
          rw [htc] at htail
          simp only [checkQuotientTail] at htail
          split at htail
          · rename_i hcond
            simp only [Option.some.injEq] at htail
            subst htail
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
              List.all_eq_true, List.mem_range] at hcond
            rcases hcond with ⟨⟨⟨⟨⟨⟨⟨haLen, hbLen⟩, hcLen⟩, hsc⟩, haBox⟩, hbBox⟩, hcBox⟩, h222⟩
            have hmemA : ∀ idx, idx < 4 → aIdx.getD idx 0 ∈ fA := fun idx hi =>
              (contains_iff_mem' _ _).mp (haBox _ (getD_mem_of_lt aIdx idx 0 (by omega)))
            have hmemB : ∀ idx, idx < 4 → bIdx.getD idx 0 ∈ fB := fun idx hi =>
              (contains_iff_mem' _ _).mp (hbBox _ (getD_mem_of_lt bIdx idx 0 (by omega)))
            have hmemC : ∀ idx, idx < 4 → cIdx.getD idx 0 ∈ fC := fun idx hi =>
              (contains_iff_mem' _ _).mp (hcBox _ (getD_mem_of_lt cIdx idx 0 (by omega)))
            exact matMul222_rank_ge_7 spec _ _ _ df
              (aIdx.getD 0 0) (aIdx.getD 1 0) (aIdx.getD 2 0) (aIdx.getD 3 0)
              (bIdx.getD 0 0) (bIdx.getD 1 0) (bIdx.getD 2 0) (bIdx.getD 3 0)
              (cIdx.getD 0 0) (cIdx.getD 1 0) (cIdx.getD 2 0) (cIdx.getD 3 0)
              scale hsc
              (hmemA 0 (by omega)) (hmemA 1 (by omega)) (hmemA 2 (by omega)) (hmemA 3 (by omega))
              (hmemB 0 (by omega)) (hmemB 1 (by omega)) (hmemB 2 (by omega)) (hmemB 3 (by omega))
              (hmemC 0 (by omega)) (hmemC 1 (by omega)) (hmemC 2 (by omega)) (hmemC 3 (by omega))
              (by
                intro i j k hi hj hk
                have heq := h222 i hi j hj k hk
                match i, j, k with
                | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3
                | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3
                | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 3
                | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3
                | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3
                | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3
                | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3
                | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3
                | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, 3
                | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 1, 3
                | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3
                | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3
                | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, 3
                | 3, 1, 0 | 3, 1, 1 | 3, 1, 2 | 3, 1, 3
                | 3, 2, 0 | 3, 2, 1 | 3, 2, 2 | 3, 2, 3
                | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 => exact heq)
          · cases htail
      exact ⟨by omega, by omega⟩

end RaceToZero.Families.BilinearLowerBound
