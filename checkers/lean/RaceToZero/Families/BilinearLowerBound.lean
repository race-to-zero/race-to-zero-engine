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

end RaceToZero.Families.BilinearLowerBound
