-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.PermutationCache

/-!
# N03 Competitive v2 Formal Checker (`N03-1`, `N03-2`, `N03-3`)

Clean-room Apache-2.0 competitive sparse matrix-vector row-reordering challenge
built on `RaceToZero.Families.PermutationCache` (pure core Lean 4.14.0;
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

Frozen deterministic community-structured sparse block matrices:
- `N03-1` (`64×64`, 16 block-rows × 16 block-cols of `4×4` blocks):
  LRU cache capacity `5`, `permTableBlocks = 1`, `restoreRowsPerBlock = 4`.
- `N03-2` (`256×256`, 32 block-rows × 32 block-cols of `8×8` blocks):
  LRU cache capacity `6`, `permTableBlocks = 2`, `restoreRowsPerBlock = 4`.
- `N03-3` (`1024×1024`, 64 block-rows × 64 block-cols of `16×16` blocks):
  LRU cache capacity `7`, `permTableBlocks = 4`, `restoreRowsPerBlock = 4`.

Cost metric (`Block transfers including reordering`):
  `totalBlockTransfers = lruMisses(cap, rows, plan) + reorderingCost(permTableBlocks, restoreRowsPerBlock, plan)`
where `reorderingCost` is `0` for the identity permutation `[0..R-1]` and
`permTableBlocks + ceil(displacedRows / restoreRowsPerBlock)` otherwise.

Every accepted submission is proved to be a valid bijection on `Fin R`
preserving every nonzero contribution and restoring exact original row order
(`restoreOrder_perm_eq`) at the exact certified block-transfer count.
-/

namespace RaceToZero.N03Competitive

open RaceToZero.Families.PermutationCache

structure CaseSpec where
  numRows : Nat
  cacheCapacity : Nat
  permTableBlocks : Nat
  restoreRowsPerBlock : Nat
  rows : List (List Nat)
  deriving Repr

/-- Frozen `N03-1` (`64×64`, 16 block-rows of `4×4` blocks, `C = 5`). -/
def case1Rows : List (List Nat) :=
  [ [8, 12, 13, 14, 15]
  , [0, 1, 2, 3, 13]
  , [4, 5, 6, 7, 14]
  , [8, 9, 10, 11, 12]
  , [5, 12, 13, 14, 15]
  , [0, 1, 2, 3, 6]
  , [0, 4, 5, 6, 7]
  , [6, 8, 9, 10, 11]
  , [4, 12, 13, 14, 15]
  , [0, 1, 2, 3, 5]
  , [0, 4, 5, 6, 7]
  , [8, 9, 10, 11, 12]
  , [6, 12, 13, 14, 15]
  , [0, 1, 2, 3, 8]
  , [4, 5, 6, 7, 10]
  , [8, 9, 10, 11, 12]
  ]

/-- Frozen `N03-2` (`256×256`, 32 block-rows of `8×8` blocks, `C = 6`). -/
def case2Rows : List (List Nat) :=
  [ [12, 13, 14, 15, 18]
  , [0, 1, 2, 3, 12]
  , [20, 21, 22, 23, 24]
  , [8, 9, 10, 11, 21]
  , [9, 28, 29, 30, 31]
  , [16, 17, 18, 19, 21]
  , [4, 5, 6, 7, 18]
  , [24, 25, 26, 27, 29]
  , [12, 13, 14, 15, 16]
  , [0, 1, 2, 3, 13]
  , [20, 21, 22, 23, 28]
  , [8, 9, 10, 11, 18]
  , [10, 28, 29, 30, 31]
  , [16, 17, 18, 19, 25]
  , [4, 5, 6, 7, 10]
  , [0, 24, 25, 26, 27]
  , [12, 13, 14, 15, 18]
  , [0, 1, 2, 3, 5]
  , [20, 21, 22, 23, 29]
  , [8, 9, 10, 11, 20]
  , [8, 28, 29, 30, 31]
  , [16, 17, 18, 19, 20]
  , [4, 5, 6, 7, 18]
  , [1, 24, 25, 26, 27]
  , [12, 13, 14, 15, 21]
  , [0, 1, 2, 3, 12]
  , [20, 21, 22, 23, 26]
  , [8, 9, 10, 11, 22]
  , [2, 28, 29, 30, 31]
  , [16, 17, 18, 19, 30]
  , [4, 5, 6, 7, 10]
  , [24, 25, 26, 27, 30]
  ]

/-- Frozen `N03-3` (`1024×1024`, 64 block-rows of `16×16` blocks, `C = 7`). -/
def case3Rows : List (List Nat) :=
  [ [24, 25, 26, 28, 41]
  , [0, 1, 2, 6, 8]
  , [1, 40, 41, 42, 44]
  , [16, 17, 18, 22, 42]
  , [16, 56, 57, 58, 63]
  , [32, 33, 34, 37, 41]
  , [8, 9, 10, 11, 32]
  , [0, 48, 49, 50, 54]
  , [24, 25, 26, 31, 32]
  , [0, 1, 2, 7, 24]
  , [1, 40, 41, 42, 47]
  , [16, 17, 18, 22, 34]
  , [18, 56, 57, 58, 61]
  , [32, 33, 34, 38, 49]
  , [8, 9, 10, 14, 16]
  , [9, 48, 49, 50, 55]
  , [24, 25, 26, 28, 42]
  , [0, 1, 2, 4, 24]
  , [40, 41, 42, 47, 57]
  , [16, 17, 18, 20, 25]
  , [8, 56, 57, 58, 63]
  , [32, 33, 34, 39, 58]
  , [8, 9, 10, 12, 17]
  , [8, 48, 49, 50, 53]
  , [24, 25, 26, 27, 49]
  , [0, 1, 2, 6, 10]
  , [1, 40, 41, 42, 43]
  , [16, 17, 18, 20, 34]
  , [17, 56, 57, 58, 60]
  , [32, 33, 34, 39, 58]
  , [8, 9, 10, 15, 16]
  , [48, 49, 50, 52, 58]
  , [24, 25, 26, 31, 32]
  , [0, 1, 2, 4, 17]
  , [40, 41, 42, 47, 49]
  , [16, 17, 18, 21, 24]
  , [1, 56, 57, 58, 63]
  , [32, 33, 34, 37, 56]
  , [8, 9, 10, 14, 26]
  , [2, 48, 49, 50, 53]
  , [24, 25, 26, 27, 32]
  , [0, 1, 2, 5, 10]
  , [40, 41, 42, 43, 57]
  , [16, 17, 18, 20, 32]
  , [1, 56, 57, 58, 60]
  , [32, 33, 34, 37, 56]
  , [8, 9, 10, 13, 16]
  , [9, 48, 49, 50, 51]
  , [24, 25, 26, 28, 32]
  , [0, 1, 2, 4, 26]
  , [0, 40, 41, 42, 47]
  , [16, 17, 18, 21, 33]
  , [1, 56, 57, 58, 63]
  , [32, 33, 34, 36, 42]
  , [8, 9, 10, 13, 34]
  , [48, 49, 50, 53, 56]
  , [24, 25, 26, 29, 34]
  , [0, 1, 2, 4, 8]
  , [40, 41, 42, 44, 50]
  , [16, 17, 18, 23, 41]
  , [0, 56, 57, 58, 62]
  , [32, 33, 34, 38, 49]
  , [8, 9, 10, 14, 24]
  , [9, 48, 49, 50, 55]
  ]

def case1Spec : CaseSpec := ⟨16, 5, 1, 4, case1Rows⟩
def case2Spec : CaseSpec := ⟨32, 6, 2, 4, case2Rows⟩
def case3Spec : CaseSpec := ⟨64, 7, 4, 4, case3Rows⟩

/-- Executable checker for a single competitive N03 v2 case. -/
def checkCase (spec : CaseSpec) (plan : List Nat) (expectedCost : Nat) : Bool :=
  (spec.rows.length == spec.numRows) &&
  checkPermCache spec.cacheCapacity spec.permTableBlocks spec.restoreRowsPerBlock
    spec.rows plan expectedCost

/-- Executable checker across all 3 frozen competitive N03 v2 cases jointly. -/
def checkAllCases
    (p1 p2 p3 : List Nat)
    (c1 c2 c3 : Nat) : Bool :=
  checkCase case1Spec p1 c1 &&
  checkCase case2Spec p2 c2 &&
  checkCase case3Spec p3 c3

/-- Soundness theorem for any competitive N03 v2 case: acceptance proves
    bijection on `0..spec.numRows-1`, exact output-row restoration equivalence,
    and exact total block transfers including permutation table & scatter writes. -/
theorem checkCase_sound (spec : CaseSpec) (plan : List Nat) (expectedCost : Nat)
    (h : checkCase spec plan expectedCost = true) :
    plan.length = spec.numRows ∧
    (∀ r, r ∈ plan → r < spec.numRows) ∧
    (∀ i, i < spec.numRows → plan.count i = 1) ∧
    (∀ {α : Type} (d : α) (f : Nat → α),
      scatterRestore d (plan.map (fun r => (r, f r))) spec.numRows = (List.range spec.numRows).map f) ∧
    totalBlockTransfers spec.cacheCapacity spec.permTableBlocks spec.restoreRowsPerBlock
      spec.rows plan = expectedCost := by
  simp only [checkCase, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hrows, hpc⟩
  have hsound := checkPermCache_sound spec.cacheCapacity spec.permTableBlocks
    spec.restoreRowsPerBlock spec.rows plan expectedCost hpc
  rw [hrows] at hsound
  exact hsound

/-- Combined soundness across all three registered cases (`N03-1`, `N03-2`, `N03-3`). -/
theorem checkAllCases_sound
    (p1 p2 p3 : List Nat) (c1 c2 c3 : Nat)
    (h : checkAllCases p1 p2 p3 c1 c2 c3 = true) :
    checkCase case1Spec p1 c1 = true ∧
    checkCase case2Spec p2 c2 = true ∧
    checkCase case3Spec p3 c3 = true := by
  simp only [checkAllCases, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

-- Frozen baseline (identity row order: zero reordering cost) and SA-discovered plans.

def case1Baseline : List Nat := List.range 16
def case2Baseline : List Nat := List.range 32
def case3Baseline : List Nat := List.range 64

def case1Improved : List Nat := [13, 1, 5, 9, 6, 10, 2, 14, 7, 3, 11, 15, 0, 12, 4, 8]
def case2Improved : List Nat := [10, 18, 2, 26, 7, 15, 23, 31, 29, 5, 13, 21, 11, 19, 3, 27, 17, 25, 9, 1, 8, 0, 24, 16, 6, 22, 14, 30, 12, 28, 20, 4]
def case3Improved : List Nat := [39, 23, 15, 47, 63, 55, 7, 31, 60, 2, 58, 10, 50, 26, 34, 18, 42, 22, 54, 30, 46, 38, 14, 6, 62, 49, 9, 17, 33, 57, 1, 25, 41, 20, 12, 52, 28, 36, 4, 44, 19, 11, 27, 43, 3, 35, 51, 59, 45, 37, 5, 61, 21, 29, 13, 16, 24, 48, 40, 0, 32, 56, 8, 53]

-- Kernel-checked concrete theorems via `decide` (ZERO `native_decide`).

theorem n03_v2_case1_baseline : checkCase case1Spec case1Baseline 72 = true := by decide
theorem n03_v2_case2_baseline : checkCase case2Spec case2Baseline 155 = true := by decide
theorem n03_v2_case3_baseline : checkCase case3Spec case3Baseline 297 = true := by decide

theorem n03_v2_case1_improved : checkCase case1Spec case1Improved 28 = true := by decide
theorem n03_v2_case2_improved : checkCase case2Spec case2Improved 62 = true := by decide
theorem n03_v2_case3_improved : checkCase case3Spec case3Improved 118 = true := by decide

theorem n03_v2_all_improved :
    checkAllCases case1Improved case2Improved case3Improved 28 62 118 = true := by
  decide

theorem n03_v2_strict_improvement :
    28 < 72 ∧
    62 < 155 ∧
    118 < 297 ∧
    (28 + 62 + 118 < 72 + 155 + 297) := by
  omega

-- Negative / adversarial rejections kernel-checked via `decide`.

theorem n03_v2_rejects_duplicate :
    checkCase case1Spec [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14] 72 = false := by
  decide

theorem n03_v2_rejects_oob :
    checkCase case1Spec [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] 72 = false := by
  decide

theorem n03_v2_rejects_wrong_length :
    checkCase case1Spec [0, 1, 2, 3, 4, 5, 6, 7] 21 = false := by
  decide

theorem n03_v2_rejects_underreported_cost :
    checkCase case1Spec case1Improved 27 = false := by
  decide

end RaceToZero.N03Competitive
