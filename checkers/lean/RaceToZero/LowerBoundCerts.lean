-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.ArithmeticLowerBound
import RaceToZero.Families.ComparatorNetwork

/-!
# Concrete Formally Verified Lower-Bound Certificates (`LowerBoundCerts`)

Exact pure-core Lean 4.14.0 lower-bound theorems proving global optimality of
the shipped v1 reference costs across all 21 saturated cases in the 7 solved
families (`H05-1..3`, `I05-1..3`, `I06-1..3`, `K04-1..3`, `N06-1..3`,
`S02-1..3`, `S03-1..3`), plus `O03-1` (`M(2,2) = 3` sorted-run merge bound).

ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, standard
axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace RaceToZero.LowerBoundCerts

open RaceToZero.Families.ArithmeticCircuit
open RaceToZero.Families.ArithmeticLowerBound
open RaceToZero.Families.ComparatorNetwork

-- ============================================================================
-- H05: Tridiagonal batch solve (arith)
-- ============================================================================

def h05_1TargetPolys : List Poly :=
[
  [([0, 2], 1), ([0, 3], 1), ([1, 2], (-1 : Int)), ([1, 3], (-1 : Int))],
  [([4, 6], 1), ([4, 7], 1), ([5, 6], (-1 : Int)), ([5, 7], (-1 : Int))]
]

def h05_1RankCert : ArithRankCert :=
  { outIndices := [0, 1],
    mons := [[0, 2], [4, 6]],
    leftMat := [[1, 0], [0, 1]],
    detScale := 1 }

theorem h05_1_lower_bound_cert :
    checkArithRankLowerBound h05_1TargetPolys h05_1RankCert 2 = true := by
  decide

/-- Exact multiplication lower bound for `H05-1`: every valid `ArithDAG`
    computing `H05-1` requires at least `2` `.mul` operations (matching
    the shipped reference cost `2`). -/
theorem h05_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 8 maxOps maxMuls maxAddSubs maxCoeffAbs
        h05_1TargetPolys p expectedMuls expectedAddSubs = true →
      2 ≤ arithMulCount p.ops ∧ 2 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 8 2 h05_1TargetPolys h05_1RankCert h05_1_lower_bound_cert

def h05_2TargetPolys : List Poly :=
[
  [([0, 2], 1), ([0, 3], 1), ([1, 2], (-1 : Int)), ([1, 3], (-1 : Int))],
  [([4, 6], 1), ([4, 7], 1), ([5, 6], (-1 : Int)), ([5, 7], (-1 : Int))],
  [([8, 10], 1), ([8, 11], 1), ([9, 10], (-1 : Int)), ([9, 11], (-1 : Int))]
]

def h05_2RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2],
    mons := [[0, 2], [4, 6], [8, 10]],
    leftMat := [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    detScale := 1 }

theorem h05_2_lower_bound_cert :
    checkArithRankLowerBound h05_2TargetPolys h05_2RankCert 3 = true := by
  decide

/-- Exact multiplication lower bound for `H05-2`: every valid `ArithDAG`
    computing `H05-2` requires at least `3` `.mul` operations (matching
    the shipped reference cost `3`). -/
theorem h05_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 12 maxOps maxMuls maxAddSubs maxCoeffAbs
        h05_2TargetPolys p expectedMuls expectedAddSubs = true →
      3 ≤ arithMulCount p.ops ∧ 3 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 12 3 h05_2TargetPolys h05_2RankCert h05_2_lower_bound_cert

def h05_3TargetPolys : List Poly :=
[
  [([0, 2], 1), ([0, 3], 1), ([1, 2], (-1 : Int)), ([1, 3], (-1 : Int))],
  [([4, 6], 1), ([4, 7], 1), ([5, 6], (-1 : Int)), ([5, 7], (-1 : Int))],
  [([8, 10], 1), ([8, 11], 1), ([9, 10], (-1 : Int)), ([9, 11], (-1 : Int))],
  [([12, 14], 1), ([12, 15], 1), ([13, 14], (-1 : Int)), ([13, 15], (-1 : Int))]
]

def h05_3RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3],
    mons := [[0, 2], [4, 6], [8, 10], [12, 14]],
    leftMat := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    detScale := 1 }

theorem h05_3_lower_bound_cert :
    checkArithRankLowerBound h05_3TargetPolys h05_3RankCert 4 = true := by
  decide

/-- Exact multiplication lower bound for `H05-3`: every valid `ArithDAG`
    computing `H05-3` requires at least `4` `.mul` operations (matching
    the shipped reference cost `4`). -/
theorem h05_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 16 maxOps maxMuls maxAddSubs maxCoeffAbs
        h05_3TargetPolys p expectedMuls expectedAddSubs = true →
      4 ≤ arithMulCount p.ops ∧ 4 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 16 4 h05_3TargetPolys h05_3RankCert h05_3_lower_bound_cert

-- ============================================================================
-- I05: Bilinear resampling (arith)
-- ============================================================================

def i05_1TargetPolys : List Poly :=
[
  [([0, 2], 2), ([0, 3], 4), ([1, 2], 3), ([1, 3], 6)],
  [([4, 6], 2), ([4, 7], 4), ([5, 6], 3), ([5, 7], 6)]
]

def i05_1RankCert : ArithRankCert :=
  { outIndices := [0, 1],
    mons := [[0, 2], [4, 6]],
    leftMat := [[1, 0], [0, 1]],
    detScale := 2 }

theorem i05_1_lower_bound_cert :
    checkArithRankLowerBound i05_1TargetPolys i05_1RankCert 2 = true := by
  decide

/-- Exact multiplication lower bound for `I05-1`: every valid `ArithDAG`
    computing `I05-1` requires at least `2` `.mul` operations (matching
    the shipped reference cost `2`). -/
theorem i05_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 8 maxOps maxMuls maxAddSubs maxCoeffAbs
        i05_1TargetPolys p expectedMuls expectedAddSubs = true →
      2 ≤ arithMulCount p.ops ∧ 2 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 8 2 i05_1TargetPolys i05_1RankCert i05_1_lower_bound_cert

def i05_2TargetPolys : List Poly :=
[
  [([0, 2], 2), ([0, 3], 4), ([1, 2], 3), ([1, 3], 6)],
  [([4, 6], 2), ([4, 7], 4), ([5, 6], 3), ([5, 7], 6)],
  [([8, 10], 2), ([8, 11], 4), ([9, 10], 3), ([9, 11], 6)]
]

def i05_2RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2],
    mons := [[0, 2], [4, 6], [8, 10]],
    leftMat := [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    detScale := 2 }

theorem i05_2_lower_bound_cert :
    checkArithRankLowerBound i05_2TargetPolys i05_2RankCert 3 = true := by
  decide

/-- Exact multiplication lower bound for `I05-2`: every valid `ArithDAG`
    computing `I05-2` requires at least `3` `.mul` operations (matching
    the shipped reference cost `3`). -/
theorem i05_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 12 maxOps maxMuls maxAddSubs maxCoeffAbs
        i05_2TargetPolys p expectedMuls expectedAddSubs = true →
      3 ≤ arithMulCount p.ops ∧ 3 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 12 3 i05_2TargetPolys i05_2RankCert i05_2_lower_bound_cert

def i05_3TargetPolys : List Poly :=
[
  [([0, 2], 2), ([0, 3], 4), ([1, 2], 3), ([1, 3], 6)],
  [([4, 6], 2), ([4, 7], 4), ([5, 6], 3), ([5, 7], 6)],
  [([8, 10], 2), ([8, 11], 4), ([9, 10], 3), ([9, 11], 6)],
  [([12, 14], 2), ([12, 15], 4), ([13, 14], 3), ([13, 15], 6)]
]

def i05_3RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3],
    mons := [[0, 2], [4, 6], [8, 10], [12, 14]],
    leftMat := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    detScale := 2 }

theorem i05_3_lower_bound_cert :
    checkArithRankLowerBound i05_3TargetPolys i05_3RankCert 4 = true := by
  decide

/-- Exact multiplication lower bound for `I05-3`: every valid `ArithDAG`
    computing `I05-3` requires at least `4` `.mul` operations (matching
    the shipped reference cost `4`). -/
theorem i05_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 16 maxOps maxMuls maxAddSubs maxCoeffAbs
        i05_3TargetPolys p expectedMuls expectedAddSubs = true →
      4 ≤ arithMulCount p.ops ∧ 4 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 16 4 i05_3TargetPolys i05_3RankCert i05_3_lower_bound_cert

-- ============================================================================
-- I06: Vertex transforms (arith)
-- ============================================================================

def i06_1TargetPolys : List Poly :=
[
  [([0, 1], 1), ([0, 2], 2)],
  [([0, 1], 2), ([0, 2], (-1 : Int))],
  [([0, 3], 1), ([0, 4], 2)],
  [([0, 3], 2), ([0, 4], (-1 : Int))]
]

def i06_1RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3],
    mons := [[0, 1], [0, 2], [0, 3], [0, 4]],
    leftMat := [[1, 2, 0, 0], [2, (-1 : Int), 0, 0], [0, 0, 1, 2], [0, 0, 2, (-1 : Int)]],
    detScale := 5 }

theorem i06_1_lower_bound_cert :
    checkArithRankLowerBound i06_1TargetPolys i06_1RankCert 4 = true := by
  decide

/-- Exact multiplication lower bound for `I06-1`: every valid `ArithDAG`
    computing `I06-1` requires at least `4` `.mul` operations (matching
    the shipped reference cost `4`). -/
theorem i06_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 5 maxOps maxMuls maxAddSubs maxCoeffAbs
        i06_1TargetPolys p expectedMuls expectedAddSubs = true →
      4 ≤ arithMulCount p.ops ∧ 4 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 5 4 i06_1TargetPolys i06_1RankCert i06_1_lower_bound_cert

def i06_2TargetPolys : List Poly :=
[
  [([0, 1], 1), ([0, 2], 2)],
  [([0, 1], 2), ([0, 2], (-1 : Int))],
  [([0, 3], 1), ([0, 4], 2)],
  [([0, 3], 2), ([0, 4], (-1 : Int))],
  [([0, 5], 1), ([0, 6], 2)],
  [([0, 5], 2), ([0, 6], (-1 : Int))]
]

def i06_2RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4, 5],
    mons := [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6]],
    leftMat := [[1, 2, 0, 0, 0, 0], [2, (-1 : Int), 0, 0, 0, 0], [0, 0, 1, 2, 0, 0], [0, 0, 2, (-1 : Int), 0, 0], [0, 0, 0, 0, 1, 2], [0, 0, 0, 0, 2, (-1 : Int)]],
    detScale := 5 }

theorem i06_2_lower_bound_cert :
    checkArithRankLowerBound i06_2TargetPolys i06_2RankCert 6 = true := by
  decide

/-- Exact multiplication lower bound for `I06-2`: every valid `ArithDAG`
    computing `I06-2` requires at least `6` `.mul` operations (matching
    the shipped reference cost `6`). -/
theorem i06_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 7 maxOps maxMuls maxAddSubs maxCoeffAbs
        i06_2TargetPolys p expectedMuls expectedAddSubs = true →
      6 ≤ arithMulCount p.ops ∧ 6 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 7 6 i06_2TargetPolys i06_2RankCert i06_2_lower_bound_cert

def i06_3TargetPolys : List Poly :=
[
  [([0, 1], 1), ([0, 2], 2)],
  [([0, 1], 2), ([0, 2], (-1 : Int))],
  [([0, 3], 1), ([0, 4], 2)],
  [([0, 3], 2), ([0, 4], (-1 : Int))],
  [([0, 5], 1), ([0, 6], 2)],
  [([0, 5], 2), ([0, 6], (-1 : Int))],
  [([0, 7], 1), ([0, 8], 2)],
  [([0, 7], 2), ([0, 8], (-1 : Int))]
]

def i06_3RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4, 5, 6, 7],
    mons := [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [0, 8]],
    leftMat := [[1, 2, 0, 0, 0, 0, 0, 0], [2, (-1 : Int), 0, 0, 0, 0, 0, 0], [0, 0, 1, 2, 0, 0, 0, 0], [0, 0, 2, (-1 : Int), 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0], [0, 0, 0, 0, 2, (-1 : Int), 0, 0], [0, 0, 0, 0, 0, 0, 1, 2], [0, 0, 0, 0, 0, 0, 2, (-1 : Int)]],
    detScale := 5 }

theorem i06_3_lower_bound_cert :
    checkArithRankLowerBound i06_3TargetPolys i06_3RankCert 8 = true := by
  decide

/-- Exact multiplication lower bound for `I06-3`: every valid `ArithDAG`
    computing `I06-3` requires at least `8` `.mul` operations (matching
    the shipped reference cost `8`). -/
theorem i06_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 9 maxOps maxMuls maxAddSubs maxCoeffAbs
        i06_3TargetPolys p expectedMuls expectedAddSubs = true →
      8 ≤ arithMulCount p.ops ∧ 8 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 9 8 i06_3TargetPolys i06_3RankCert i06_3_lower_bound_cert

-- ============================================================================
-- K04: PCA covariance formation (arith)
-- ============================================================================

def k04_1TargetPolys : List Poly :=
[
  [([0, 0], 1), ([0, 2], (-2 : Int)), ([2, 2], 1)],
  [([0, 1], 1), ([0, 2], (-1 : Int)), ([1, 2], (-1 : Int)), ([2, 2], 1)],
  [([1, 1], 1), ([1, 2], (-2 : Int)), ([2, 2], 1)]
]

def k04_1RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2],
    mons := [[0, 0], [0, 1], [1, 1]],
    leftMat := [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    detScale := 1 }

theorem k04_1_lower_bound_cert :
    checkArithRankLowerBound k04_1TargetPolys k04_1RankCert 3 = true := by
  decide

/-- Exact multiplication lower bound for `K04-1`: every valid `ArithDAG`
    computing `K04-1` requires at least `3` `.mul` operations (matching
    the shipped reference cost `3`). -/
theorem k04_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 3 maxOps maxMuls maxAddSubs maxCoeffAbs
        k04_1TargetPolys p expectedMuls expectedAddSubs = true →
      3 ≤ arithMulCount p.ops ∧ 3 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 3 3 k04_1TargetPolys k04_1RankCert k04_1_lower_bound_cert

def k04_2TargetPolys : List Poly :=
[
  [([0, 0], 1), ([0, 3], (-2 : Int)), ([3, 3], 1)],
  [([0, 1], 1), ([0, 3], (-1 : Int)), ([1, 3], (-1 : Int)), ([3, 3], 1)],
  [([0, 2], 1), ([0, 3], (-1 : Int)), ([2, 3], (-1 : Int)), ([3, 3], 1)],
  [([1, 1], 1), ([1, 3], (-2 : Int)), ([3, 3], 1)],
  [([1, 2], 1), ([1, 3], (-1 : Int)), ([2, 3], (-1 : Int)), ([3, 3], 1)],
  [([2, 2], 1), ([2, 3], (-2 : Int)), ([3, 3], 1)]
]

def k04_2RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4, 5],
    mons := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]],
    leftMat := [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
    detScale := 1 }

theorem k04_2_lower_bound_cert :
    checkArithRankLowerBound k04_2TargetPolys k04_2RankCert 6 = true := by
  decide

/-- Exact multiplication lower bound for `K04-2`: every valid `ArithDAG`
    computing `K04-2` requires at least `6` `.mul` operations (matching
    the shipped reference cost `6`). -/
theorem k04_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 4 maxOps maxMuls maxAddSubs maxCoeffAbs
        k04_2TargetPolys p expectedMuls expectedAddSubs = true →
      6 ≤ arithMulCount p.ops ∧ 6 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 4 6 k04_2TargetPolys k04_2RankCert k04_2_lower_bound_cert

def k04_3TargetPolys : List Poly :=
[
  [([0, 0], 1), ([0, 4], (-2 : Int)), ([4, 4], 1)],
  [([0, 1], 1), ([0, 4], (-1 : Int)), ([1, 4], (-1 : Int)), ([4, 4], 1)],
  [([0, 2], 1), ([0, 4], (-1 : Int)), ([2, 4], (-1 : Int)), ([4, 4], 1)],
  [([0, 3], 1), ([0, 4], (-1 : Int)), ([3, 4], (-1 : Int)), ([4, 4], 1)],
  [([1, 1], 1), ([1, 4], (-2 : Int)), ([4, 4], 1)],
  [([1, 2], 1), ([1, 4], (-1 : Int)), ([2, 4], (-1 : Int)), ([4, 4], 1)],
  [([1, 3], 1), ([1, 4], (-1 : Int)), ([3, 4], (-1 : Int)), ([4, 4], 1)],
  [([2, 2], 1), ([2, 4], (-2 : Int)), ([4, 4], 1)],
  [([2, 3], 1), ([2, 4], (-1 : Int)), ([3, 4], (-1 : Int)), ([4, 4], 1)],
  [([3, 3], 1), ([3, 4], (-2 : Int)), ([4, 4], 1)]
]

def k04_3RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    mons := [[0, 0], [0, 1], [0, 2], [0, 3], [1, 1], [1, 2], [1, 3], [2, 2], [2, 3], [3, 3]],
    leftMat := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    detScale := 1 }

theorem k04_3_lower_bound_cert :
    checkArithRankLowerBound k04_3TargetPolys k04_3RankCert 10 = true := by
  decide

/-- Exact multiplication lower bound for `K04-3`: every valid `ArithDAG`
    computing `K04-3` requires at least `10` `.mul` operations (matching
    the shipped reference cost `10`). -/
theorem k04_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 5 maxOps maxMuls maxAddSubs maxCoeffAbs
        k04_3TargetPolys p expectedMuls expectedAddSubs = true →
      10 ≤ arithMulCount p.ops ∧ 10 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 5 10 k04_3TargetPolys k04_3RankCert k04_3_lower_bound_cert

-- ============================================================================
-- N06: Squared distance matrix (arith)
-- ============================================================================

def n06_1TargetPolys : List Poly :=
[
  [([0, 0], 1), ([0, 1], (-2 : Int)), ([1, 1], 1)],
  [([0, 0], 1), ([0, 2], (-2 : Int)), ([2, 2], 1)],
  [([1, 1], 1), ([1, 2], (-2 : Int)), ([2, 2], 1)]
]

def n06_1RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2],
    mons := [[0, 0], [0, 1], [1, 1]],
    leftMat := [[0, 2, 0], [(-1 : Int), 1, 1], [0, 0, 2]],
    detScale := 2 }

theorem n06_1_lower_bound_cert :
    checkArithRankLowerBound n06_1TargetPolys n06_1RankCert 3 = true := by
  decide

/-- Exact multiplication lower bound for `N06-1`: every valid `ArithDAG`
    computing `N06-1` requires at least `3` `.mul` operations (matching
    the shipped reference cost `3`). -/
theorem n06_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 3 maxOps maxMuls maxAddSubs maxCoeffAbs
        n06_1TargetPolys p expectedMuls expectedAddSubs = true →
      3 ≤ arithMulCount p.ops ∧ 3 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 3 3 n06_1TargetPolys n06_1RankCert n06_1_lower_bound_cert

def n06_2TargetPolys : List Poly :=
[
  [([0, 0], 1), ([0, 1], (-2 : Int)), ([1, 1], 1)],
  [([0, 0], 1), ([0, 2], (-2 : Int)), ([2, 2], 1)],
  [([0, 0], 1), ([0, 3], (-2 : Int)), ([3, 3], 1)],
  [([1, 1], 1), ([1, 2], (-2 : Int)), ([2, 2], 1)],
  [([1, 1], 1), ([1, 3], (-2 : Int)), ([3, 3], 1)],
  [([2, 2], 1), ([2, 3], (-2 : Int)), ([3, 3], 1)]
]

def n06_2RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4, 5],
    mons := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]],
    leftMat := [[0, 0, 2, 0, 0, 0], [(-1 : Int), 0, 1, 0, 1, 0], [0, (-1 : Int), 1, 0, 0, 1], [0, 0, 0, 0, 2, 0], [0, 0, 0, (-1 : Int), 1, 1], [0, 0, 0, 0, 0, 2]],
    detScale := 2 }

theorem n06_2_lower_bound_cert :
    checkArithRankLowerBound n06_2TargetPolys n06_2RankCert 6 = true := by
  decide

/-- Exact multiplication lower bound for `N06-2`: every valid `ArithDAG`
    computing `N06-2` requires at least `6` `.mul` operations (matching
    the shipped reference cost `6`). -/
theorem n06_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 4 maxOps maxMuls maxAddSubs maxCoeffAbs
        n06_2TargetPolys p expectedMuls expectedAddSubs = true →
      6 ≤ arithMulCount p.ops ∧ 6 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 4 6 n06_2TargetPolys n06_2RankCert n06_2_lower_bound_cert

def n06_3TargetPolys : List Poly :=
[
  [([0, 0], 1), ([0, 1], (-2 : Int)), ([1, 1], 1)],
  [([0, 0], 1), ([0, 2], (-2 : Int)), ([2, 2], 1)],
  [([0, 0], 1), ([0, 3], (-2 : Int)), ([3, 3], 1)],
  [([0, 0], 1), ([0, 4], (-2 : Int)), ([4, 4], 1)],
  [([1, 1], 1), ([1, 2], (-2 : Int)), ([2, 2], 1)],
  [([1, 1], 1), ([1, 3], (-2 : Int)), ([3, 3], 1)],
  [([1, 1], 1), ([1, 4], (-2 : Int)), ([4, 4], 1)],
  [([2, 2], 1), ([2, 3], (-2 : Int)), ([3, 3], 1)],
  [([2, 2], 1), ([2, 4], (-2 : Int)), ([4, 4], 1)],
  [([3, 3], 1), ([3, 4], (-2 : Int)), ([4, 4], 1)]
]

def n06_3RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    mons := [[0, 0], [0, 1], [0, 2], [0, 3], [1, 1], [1, 2], [1, 3], [2, 2], [2, 3], [3, 3]],
    leftMat := [[0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [(-1 : Int), 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, (-1 : Int), 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, (-1 : Int), 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, (-1 : Int), 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, (-1 : Int), 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, (-1 : Int), 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2]],
    detScale := 2 }

theorem n06_3_lower_bound_cert :
    checkArithRankLowerBound n06_3TargetPolys n06_3RankCert 10 = true := by
  decide

/-- Exact multiplication lower bound for `N06-3`: every valid `ArithDAG`
    computing `N06-3` requires at least `10` `.mul` operations (matching
    the shipped reference cost `10`). -/
theorem n06_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 5 maxOps maxMuls maxAddSubs maxCoeffAbs
        n06_3TargetPolys p expectedMuls expectedAddSubs = true →
      10 ≤ arithMulCount p.ops ∧ 10 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 5 10 n06_3TargetPolys n06_3RankCert n06_3_lower_bound_cert

-- ============================================================================
-- S02: Segmented scan (linear)
-- ============================================================================

def s02_1MatrixW : List (List Int) :=
[
  [1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 1, 1]
]

def s02_1RowIndices : List Nat := [1, 2, 4, 5]

theorem s02_1_lower_bound_cert :
    checkLinearDistinctLowerBound s02_1MatrixW s02_1RowIndices 4 = true := by
  decide

/-- Exact operation lower bound for `S02-1`: every valid `LinearDAG`
    computing `S02-1` requires at least `4` `.add`/`.sub` operations
    (matching the shipped reference cost `4`). -/
theorem s02_1_op_lower_bound :
    ∀ (maxOps maxL1 expectedCost : Nat) (p : LinearDAG),
      checkLinearDAG 6 maxOps maxL1 s02_1MatrixW p expectedCost = true →
      4 ≤ p.ops.length ∧ 4 ≤ expectedCost :=
  checkLinearDistinctLowerBound_sound 6 4 s02_1MatrixW s02_1RowIndices s02_1_lower_bound_cert

def s02_2MatrixW : List (List Int) :=
[
  [1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 0, 1, 1, 1, 1]
]

def s02_2RowIndices : List Nat := [1, 2, 3, 5, 6, 7]

theorem s02_2_lower_bound_cert :
    checkLinearDistinctLowerBound s02_2MatrixW s02_2RowIndices 6 = true := by
  decide

/-- Exact operation lower bound for `S02-2`: every valid `LinearDAG`
    computing `S02-2` requires at least `6` `.add`/`.sub` operations
    (matching the shipped reference cost `6`). -/
theorem s02_2_op_lower_bound :
    ∀ (maxOps maxL1 expectedCost : Nat) (p : LinearDAG),
      checkLinearDAG 8 maxOps maxL1 s02_2MatrixW p expectedCost = true →
      6 ≤ p.ops.length ∧ 6 ≤ expectedCost :=
  checkLinearDistinctLowerBound_sound 8 6 s02_2MatrixW s02_2RowIndices s02_2_lower_bound_cert

def s02_3MatrixW : List (List Int) :=
[
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
]

def s02_3RowIndices : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

theorem s02_3_lower_bound_cert :
    checkLinearDistinctLowerBound s02_3MatrixW s02_3RowIndices 8 = true := by
  decide

/-- Exact operation lower bound for `S02-3`: every valid `LinearDAG`
    computing `S02-3` requires at least `8` `.add`/`.sub` operations
    (matching the shipped reference cost `8`). -/
theorem s02_3_op_lower_bound :
    ∀ (maxOps maxL1 expectedCost : Nat) (p : LinearDAG),
      checkLinearDAG 10 maxOps maxL1 s02_3MatrixW p expectedCost = true →
      8 ≤ p.ops.length ∧ 8 ≤ expectedCost :=
  checkLinearDistinctLowerBound_sound 10 8 s02_3MatrixW s02_3RowIndices s02_3_lower_bound_cert

-- ============================================================================
-- S03: Affine recurrence (arith)
-- ============================================================================

def s03_1TargetPolys : List Poly :=
[
  [([0, 1], 1), ([2], 1)],
  [([0, 0, 1], 1), ([0, 2], 1), ([3], 1)],
  [([0, 0, 0, 1], 1), ([0, 0, 2], 1), ([0, 3], 1), ([4], 1)]
]

def s03_1RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2],
    mons := [[0, 0, 0, 1], [0, 0, 1], [0, 1]],
    leftMat := [[0, 0, 1], [0, 1, 0], [1, 0, 0]],
    detScale := 1 }

theorem s03_1_lower_bound_cert :
    checkArithRankLowerBound s03_1TargetPolys s03_1RankCert 3 = true := by
  decide

/-- Exact multiplication lower bound for `S03-1`: every valid `ArithDAG`
    computing `S03-1` requires at least `3` `.mul` operations (matching
    the shipped reference cost `3`). -/
theorem s03_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 5 maxOps maxMuls maxAddSubs maxCoeffAbs
        s03_1TargetPolys p expectedMuls expectedAddSubs = true →
      3 ≤ arithMulCount p.ops ∧ 3 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 5 3 s03_1TargetPolys s03_1RankCert s03_1_lower_bound_cert

def s03_2TargetPolys : List Poly :=
[
  [([0, 1], 1), ([2], 1)],
  [([0, 0, 1], 1), ([0, 2], 1), ([3], 1)],
  [([0, 0, 0, 1], 1), ([0, 0, 2], 1), ([0, 3], 1), ([4], 1)],
  [([0, 0, 0, 0, 1], 1), ([0, 0, 0, 2], 1), ([0, 0, 3], 1), ([0, 4], 1), ([5], 1)]
]

def s03_2RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3],
    mons := [[0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]],
    leftMat := [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]],
    detScale := 1 }

theorem s03_2_lower_bound_cert :
    checkArithRankLowerBound s03_2TargetPolys s03_2RankCert 4 = true := by
  decide

/-- Exact multiplication lower bound for `S03-2`: every valid `ArithDAG`
    computing `S03-2` requires at least `4` `.mul` operations (matching
    the shipped reference cost `4`). -/
theorem s03_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 6 maxOps maxMuls maxAddSubs maxCoeffAbs
        s03_2TargetPolys p expectedMuls expectedAddSubs = true →
      4 ≤ arithMulCount p.ops ∧ 4 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 6 4 s03_2TargetPolys s03_2RankCert s03_2_lower_bound_cert

def s03_3TargetPolys : List Poly :=
[
  [([0, 1], 1), ([2], 1)],
  [([0, 0, 1], 1), ([0, 2], 1), ([3], 1)],
  [([0, 0, 0, 1], 1), ([0, 0, 2], 1), ([0, 3], 1), ([4], 1)],
  [([0, 0, 0, 0, 1], 1), ([0, 0, 0, 2], 1), ([0, 0, 3], 1), ([0, 4], 1), ([5], 1)],
  [([0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 2], 1), ([0, 0, 0, 3], 1), ([0, 0, 4], 1), ([0, 5], 1), ([6], 1)]
]

def s03_3RankCert : ArithRankCert :=
  { outIndices := [0, 1, 2, 3, 4],
    mons := [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]],
    leftMat := [[0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0]],
    detScale := 1 }

theorem s03_3_lower_bound_cert :
    checkArithRankLowerBound s03_3TargetPolys s03_3RankCert 5 = true := by
  decide

/-- Exact multiplication lower bound for `S03-3`: every valid `ArithDAG`
    computing `S03-3` requires at least `5` `.mul` operations (matching
    the shipped reference cost `5`). -/
theorem s03_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 7 maxOps maxMuls maxAddSubs maxCoeffAbs
        s03_3TargetPolys p expectedMuls expectedAddSubs = true →
      5 ≤ arithMulCount p.ops ∧ 5 ≤ expectedMuls :=
  checkArithRankLowerBound_sound 7 5 s03_3TargetPolys s03_3RankCert s03_3_lower_bound_cert

-- ============================================================================
-- O03-1: Merge two sorted runs of length 2 into length 4 (M(2,2) = 3)
-- ============================================================================

def allValidWires4 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def allValidNets4Le2 : List (List (Nat × Nat)) :=
  [[]] ++
  allValidWires4.map (fun w => [w]) ++
  allValidWires4.flatMap (fun w1 => allValidWires4.map (fun w2 => [w1, w2]))

private theorem mem_allValidWires4 (w : Nat × Nat) (h : validWire 4 w = true) :
    w ∈ allValidWires4 := by
  rcases w with ⟨a, b⟩
  simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hab, hb⟩
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> simp [allValidWires4] <;> omega

private theorem mem_allValidNets4Le2 (net : List (Nat × Nat)) (h : validNetwork 4 2 net = true) :
    net ∈ allValidNets4Le2 := by
  simp only [validNetwork, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hlen, hall⟩
  cases net with
  | nil => simp [allValidNets4Le2]
  | cons w1 rest =>
    cases rest with
    | nil =>
      have hw1 := mem_allValidWires4 w1 (hall w1 (by simp))
      simp [allValidNets4Le2, hw1]
    | cons w2 tail =>
      cases tail with
      | nil =>
        have hw1 := mem_allValidWires4 w1 (hall w1 (by simp))
        have hw2 := mem_allValidWires4 w2 (hall w2 (by simp))
        simp only [allValidNets4Le2, List.mem_append, List.mem_flatMap, List.mem_map]
        right; exact ⟨w1, hw1, w2, hw2, rfl⟩
      | cons _ _ => simp at hlen

private theorem no_merge22_le2_check :
    allValidNets4Le2.all (fun net => !(checkMergeTopK01 2 2 4 net)) = true := by
  decide

/-- Exact comparator lower bound for `O03-1` (`M(2,2) = 3`): NO valid 4-wire
    comparator network of length `≤ 2` merges two sorted runs of length 2. -/
theorem o03_1_lower_bound_3 (net : List (Nat × Nat))
    (hval : validNetwork 4 2 net = true) :
    ¬ MergeTopK01Correct 2 2 4 net := by
  intro hcorr
  have hmem := mem_allValidNets4Le2 net hval
  have hchk := no_merge22_le2_check
  simp only [List.all_eq_true, Bool.not_eq_true'] at hchk
  have hfalse : checkMergeTopK01 2 2 4 net = false := hchk net hmem
  have htrue : checkMergeTopK01 2 2 4 net = true := by
    simp only [checkMergeTopK01, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro c1 hc1 c2 hc2
    exact hcorr c1 c2 (by omega) (by omega)
  rw [htrue] at hfalse
  cases hfalse

-- ============================================================================
-- H07 v1: Coupled 2×2 bilinear transform (full-space bilinear flattening)
-- Proves exact global optimality (4, 8, 12) over ALL unrestricted ArithDAGs!
-- ============================================================================

def h07_1TargetPolys : List Poly :=
[
  [([0, 2], 1), ([0, 5], 1), ([1, 3], 1), ([1, 4], 1)],
  [([0, 2], 1), ([0, 5], (-1 : Int)), ([1, 3], (-1 : Int)), ([1, 4], 1)]
]

def h07_1FlatCert : BilinearFlatteningCert :=
  { xVars := [0, 1],
    yVars := [2, 3, 4, 5],
    pairs := [(0, 0), (0, 1), (1, 0), (1, 1)],
    rightInv := [
      [1, 0, 1, 0],
      [0, 1, 0, (-1 : Int)],
      [0, 1, 0, 1],
      [1, 0, (-1 : Int), 0]
    ],
    detScale := 2 }

theorem h07_1_flattening_cert :
    checkBilinearFlatteningLB h07_1TargetPolys h07_1FlatCert 4 = true := by
  decide

/-- Exact full-space multiplication lower bound for `H07-1`: EVERY valid
    `ArithDAG` (including arbitrary non-bilinear `(x+y)*(x'+y')` products,
    reuse, cancellation, and higher-degree intermediates) computing `H07-1`
    requires at least `4` `.mul` operations (matching reference cost `4`). -/
theorem h07_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 6 maxOps maxMuls maxAddSubs maxCoeffAbs
        h07_1TargetPolys p expectedMuls expectedAddSubs = true →
      4 ≤ arithMulCount p.ops ∧ 4 ≤ expectedMuls :=
  checkBilinearFlatteningLB_sound 6 4 h07_1TargetPolys h07_1FlatCert h07_1_flattening_cert

theorem h07_1_mul_lower_bound_witness :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat)
      (p : ArithDAG) (witness : List Poly),
      checkArithDAGWitness 6 maxOps maxMuls maxAddSubs maxCoeffAbs
        h07_1TargetPolys p witness expectedMuls expectedAddSubs = true →
      4 ≤ arithMulCount p.ops ∧ 4 ≤ expectedMuls :=
  checkBilinearFlatteningLB_witness_sound 6 4 h07_1TargetPolys h07_1FlatCert h07_1_flattening_cert

def h07_2TargetPolys : List Poly :=
[
  [([0, 2], 1), ([0, 5], 1), ([1, 3], 1), ([1, 4], 1)],
  [([0, 2], 1), ([0, 5], (-1 : Int)), ([1, 3], (-1 : Int)), ([1, 4], 1)],
  [([0, 6], 1), ([0, 9], 1), ([1, 7], 1), ([1, 8], 1)],
  [([0, 6], 1), ([0, 9], (-1 : Int)), ([1, 7], (-1 : Int)), ([1, 8], 1)]
]

def h07_2FlatCert : BilinearFlatteningCert :=
  { xVars := [0, 1],
    yVars := [2, 3, 4, 5, 6, 7, 8, 9],
    pairs := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)],
    rightInv := [
      [1, 0, 1, 0, 0, 0, 0, 0],
      [0, 1, 0, (-1 : Int), 0, 0, 0, 0],
      [0, 1, 0, 1, 0, 0, 0, 0],
      [1, 0, (-1 : Int), 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 1, 0],
      [0, 0, 0, 0, 0, 1, 0, (-1 : Int)],
      [0, 0, 0, 0, 0, 1, 0, 1],
      [0, 0, 0, 0, 1, 0, (-1 : Int), 0]
    ],
    detScale := 2 }

theorem h07_2_flattening_cert :
    checkBilinearFlatteningLB h07_2TargetPolys h07_2FlatCert 8 = true := by
  decide

/-- Exact full-space multiplication lower bound for `H07-2`: EVERY valid
    `ArithDAG` computing `H07-2` requires at least `8` `.mul` operations
    (matching reference cost `8`). -/
theorem h07_2_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 10 maxOps maxMuls maxAddSubs maxCoeffAbs
        h07_2TargetPolys p expectedMuls expectedAddSubs = true →
      8 ≤ arithMulCount p.ops ∧ 8 ≤ expectedMuls :=
  checkBilinearFlatteningLB_sound 10 8 h07_2TargetPolys h07_2FlatCert h07_2_flattening_cert

theorem h07_2_mul_lower_bound_witness :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat)
      (p : ArithDAG) (witness : List Poly),
      checkArithDAGWitness 10 maxOps maxMuls maxAddSubs maxCoeffAbs
        h07_2TargetPolys p witness expectedMuls expectedAddSubs = true →
      8 ≤ arithMulCount p.ops ∧ 8 ≤ expectedMuls :=
  checkBilinearFlatteningLB_witness_sound 10 8 h07_2TargetPolys h07_2FlatCert h07_2_flattening_cert

def h07_3TargetPolys : List Poly :=
[
  [([0, 2], 1), ([0, 5], 1), ([1, 3], 1), ([1, 4], 1)],
  [([0, 2], 1), ([0, 5], (-1 : Int)), ([1, 3], (-1 : Int)), ([1, 4], 1)],
  [([0, 6], 1), ([0, 9], 1), ([1, 7], 1), ([1, 8], 1)],
  [([0, 6], 1), ([0, 9], (-1 : Int)), ([1, 7], (-1 : Int)), ([1, 8], 1)],
  [([0, 10], 1), ([0, 13], 1), ([1, 11], 1), ([1, 12], 1)],
  [([0, 10], 1), ([0, 13], (-1 : Int)), ([1, 11], (-1 : Int)), ([1, 12], 1)]
]

def h07_3FlatCert : BilinearFlatteningCert :=
  { xVars := [0, 1],
    yVars := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
    pairs := [
      (0, 0), (0, 1), (1, 0), (1, 1),
      (2, 0), (2, 1), (3, 0), (3, 1),
      (4, 0), (4, 1), (5, 0), (5, 1)
    ],
    rightInv := [
      [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, (-1 : Int), 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, (-1 : Int), 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1 : Int)],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1 : Int), 0]
    ],
    detScale := 2 }

set_option maxHeartbeats 8000000 in
theorem h07_3_flattening_cert :
    checkBilinearFlatteningLB h07_3TargetPolys h07_3FlatCert 12 = true := by
  decide

/-- Exact full-space multiplication lower bound for `H07-3`: EVERY valid
    `ArithDAG` computing `H07-3` requires at least `12` `.mul` operations
    (matching reference cost `12`). -/
theorem h07_3_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 14 maxOps maxMuls maxAddSubs maxCoeffAbs
        h07_3TargetPolys p expectedMuls expectedAddSubs = true →
      12 ≤ arithMulCount p.ops ∧ 12 ≤ expectedMuls :=
  checkBilinearFlatteningLB_sound 14 12 h07_3TargetPolys h07_3FlatCert h07_3_flattening_cert

theorem h07_3_mul_lower_bound_witness :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat)
      (p : ArithDAG) (witness : List Poly),
      checkArithDAGWitness 14 maxOps maxMuls maxAddSubs maxCoeffAbs
        h07_3TargetPolys p witness expectedMuls expectedAddSubs = true →
      12 ≤ arithMulCount p.ops ∧ 12 ≤ expectedMuls :=
  checkBilinearFlatteningLB_witness_sound 14 12 h07_3TargetPolys h07_3FlatCert h07_3_flattening_cert

-- ============================================================================
-- H08-1: Symmetric 5-tap FIR convolution (full-space bilinear flattening)
-- Proves exact global optimality (6) over ALL unrestricted ArithDAGs!
-- (`H08-2` and `H08-3` remain honestly `LOWER_BOUND_PENDING`.)
-- ============================================================================

def h08_1TargetPolys : List Poly :=
[
  [([0, 3], 1), ([0, 7], 1), ([1, 4], 1), ([1, 6], 1), ([2, 5], 1)],
  [([0, 4], 1), ([0, 8], 1), ([1, 5], 1), ([1, 7], 1), ([2, 6], 1)]
]

def h08_1FlatCert : BilinearFlatteningCert :=
  { xVars := [0, 1, 2],
    yVars := [3, 4, 5, 6, 7, 8],
    pairs := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)],
    rightInv := [
      [1, 0, 1, 0, (-1 : Int), 0],
      [0, 1, 0, 0, 0, (-1 : Int)],
      [0, 0, 1, 0, 0, 0],
      [0, 0, 0, 0, 0, 1],
      [0, 0, (-1 : Int), 0, 1, 0],
      [0, (-1 : Int), 0, 1, 0, 1]
    ],
    detScale := 1 }

theorem h08_1_flattening_cert :
    checkBilinearFlatteningLB h08_1TargetPolys h08_1FlatCert 6 = true := by
  decide

/-- Exact full-space multiplication lower bound for `H08-1`: EVERY valid
    `ArithDAG` computing `H08-1` requires at least `6` `.mul` operations
    (matching reference cost `6`). -/
theorem h08_1_mul_lower_bound :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat) (p : ArithDAG),
      checkArithDAG 9 maxOps maxMuls maxAddSubs maxCoeffAbs
        h08_1TargetPolys p expectedMuls expectedAddSubs = true →
      6 ≤ arithMulCount p.ops ∧ 6 ≤ expectedMuls :=
  checkBilinearFlatteningLB_sound 9 6 h08_1TargetPolys h08_1FlatCert h08_1_flattening_cert

theorem h08_1_mul_lower_bound_witness :
    ∀ (maxOps maxMuls maxAddSubs maxCoeffAbs expectedMuls expectedAddSubs : Nat)
      (p : ArithDAG) (witness : List Poly),
      checkArithDAGWitness 9 maxOps maxMuls maxAddSubs maxCoeffAbs
        h08_1TargetPolys p witness expectedMuls expectedAddSubs = true →
      6 ≤ arithMulCount p.ops ∧ 6 ≤ expectedMuls :=
  checkBilinearFlatteningLB_witness_sound 9 6 h08_1TargetPolys h08_1FlatCert h08_1_flattening_cert

end RaceToZero.LowerBoundCerts
