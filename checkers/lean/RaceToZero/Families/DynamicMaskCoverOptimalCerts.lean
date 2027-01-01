-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.Families.DynamicMaskCover
import RaceToZero.Families.DynamicMaskCoverDual

/-!
# Formally Proved Exact-Rational Dual Optimality Certificates for `DynamicMaskCover`

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`;
standard axioms `{propext, Classical.choice, Quot.sound}` only).

Certifies exact global optimality across the full admissible cover space for all 9 cases
of `ML025` v1, `ML026` v1, and `ML105` v1 from exact-rational dual witnesses by PENGUIN
(`@code-rascal`), verified by kernel reduction (`rfl`) via `checkDynMaskDualCert` and
`checkDynMaskDualCert_of_true`.
-/

namespace RaceToZero.Families.DynamicMaskCoverOptimalCerts

open RaceToZero.Families.DynamicMaskCover
open RaceToZero.Families.DynamicMaskCoverDual

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-! ## ML025 v1 -/

def spec_ml025_1 : DynMaskSpec := {
  numQ := 16,
  numK := 16,
  docQ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  docK := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  causal := false,
  windowRadius := 3,
  globalK := [0, 1],
  allowedTiles := [(1, 1), (2, 2), (2, 4), (4, 2), (4, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 256,
  maxCost := 2560
}

def wGrid_ml025_1 : List (List Int) := mkSparseGrid 16 0 16 [
  (0, [(0, 8), (1, 5), (2, 8), (3, 1)]),
  (1, [(4, 8)]),
  (2, [(0, 8), (2, 7), (4, 4), (5, 4)]),
  (3, [(1, 1), (4, 6), (6, 8)]),
  (4, [(0, 7), (1, 3), (2, 8), (3, 1), (5, 2), (7, 8)]),
  (5, [(2, 3), (4, 5), (5, (-2)), (6, 5), (8, 8)]),
  (6, [(0, 8), (1, 3), (3, 6), (4, 2), (5, 3), (7, 3), (8, 3), (9, 5)]),
  (7, [(1, 1), (4, 8), (6, 5), (7, (-1)), (8, 1), (9, 3), (10, 8)]),
  (8, [(0, 8), (1, 2), (5, 8), (7, 4), (8, 1), (9, 3), (11, 8)]),
  (9, [(6, 8), (8, 3), (10, 5), (12, 8)]),
  (10, [(0, 8), (7, 8), (8, 3), (9, 2), (10, (-2)), (11, 5), (13, 8)]),
  (11, [(0, 4), (8, 5), (9, 3), (10, 5), (11, (-3)), (12, 6), (14, 8)]),
  (12, [(1, 2), (9, 8), (10, (-2)), (11, 8), (12, (-5)), (13, 5), (15, 8)]),
  (13, [(0, 8), (10, 8), (12, 5), (14, 3), (15, 2)]),
  (14, [(1, 6), (11, 8), (12, (-3)), (13, 6), (15, 3)]),
  (15, [(0, 6), (12, 8), (14, 5), (15, 1)])
]

theorem cert_ml025_1_ok : checkDynMaskDualCert spec_ml025_1 2 wGrid_ml025_1 191 = true := rfl

theorem opt_ml025_1 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml025_1 tiles expectedCost = true) : 191 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml025_1 2 wGrid_ml025_1 191 cert_ml025_1_ok tiles expectedCost h

def spec_ml025_2 : DynMaskSpec := {
  numQ := 20,
  numK := 20,
  docQ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  docK := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  causal := false,
  windowRadius := 4,
  globalK := [0, 1, 10],
  allowedTiles := [(1, 1), (2, 2), (2, 4), (4, 2), (4, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 400,
  maxCost := 4000
}

def wGrid_ml025_2 : List (List Int) := mkSparseGrid 20 0 20 [
  (0, [(0, 4), (1, 3), (2, 4), (4, 4), (10, 4)]),
  (1, [(5, 4), (10, 4)]),
  (2, [(0, 4), (2, 4), (4, 3), (6, 4), (10, 4)]),
  (3, [(4, 1), (6, 1), (7, 3)]),
  (4, [(0, 4), (2, 4), (4, 3), (6, 1), (8, 4), (10, 4)]),
  (5, [(1, 3), (5, 3), (6, 1), (9, 4)]),
  (6, [(0, 4), (2, 2), (3, 2), (4, 2), (5, 2), (6, 1), (7, 1), (8, 3), (10, 1)]),
  (7, [(3, 1), (6, 3), (7, 2), (8, (-2)), (9, 2), (10, 1), (11, 3)]),
  (8, [(4, 4), (6, 1), (7, (-1)), (8, 4), (10, 1), (11, 1), (12, 4)]),
  (9, [(0, 4), (1, 3), (5, 4), (7, 1), (9, 3), (11, 2), (13, 4)]),
  (10, [(6, 4), (7, 1), (8, 2), (9, (-1)), (10, 4), (11, (-2)), (12, 2), (14, 4)]),
  (11, [(0, 4), (7, 3), (8, 1), (9, 2), (10, (-1)), (11, 3), (12, 1), (13, 1), (15, 4)]),
  (12, [(8, 4), (11, 2), (13, 3), (15, 1), (16, 3)]),
  (13, [(0, 4), (1, 3), (9, 4), (10, 1), (11, 1), (12, 3), (13, 1), (14, (-1)), (15, 1), (16, 1), (17, 4)]),
  (14, [(10, 3), (12, (-1)), (13, 2), (14, 4), (18, 4)]),
  (15, [(1, 4), (11, 4), (14, 1), (15, 2), (16, 1), (17, 3), (19, 4)]),
  (16, [(12, 4), (13, 2), (15, 1), (16, 3), (17, (-1)), (19, 1)]),
  (17, [(0, 4), (1, 3), (10, 4), (13, 2), (15, 3), (16, (-2)), (17, 4), (19, 3)]),
  (18, [(10, 4), (14, 4), (16, (-2)), (18, 3)]),
  (19, [(0, 4), (10, 4), (15, 4), (16, 4), (17, 2), (19, 4)])
]

theorem cert_ml025_2_ok : checkDynMaskDualCert spec_ml025_2 1 wGrid_ml025_2 305 = true := rfl

theorem opt_ml025_2 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml025_2 tiles expectedCost = true) : 305 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml025_2 1 wGrid_ml025_2 305 cert_ml025_2_ok tiles expectedCost h

def spec_ml025_3 : DynMaskSpec := {
  numQ := 24,
  numK := 24,
  docQ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  docK := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  causal := false,
  windowRadius := 4,
  globalK := [0, 1, 12],
  allowedTiles := [(1, 1), (2, 2), (2, 4), (4, 2), (4, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 512,
  maxCost := 5760
}

def wGrid_ml025_3 : List (List Int) := mkSparseGrid 24 0 24 [
  (0, [(0, 56), (1, 42), (2, 56), (4, 56), (12, 56)]),
  (1, [(5, 56), (12, 56)]),
  (2, [(0, 56), (2, 56), (4, 42), (6, 56), (12, 56)]),
  (3, [(4, 14), (6, 42), (7, 14)]),
  (4, [(0, 56), (1, 42), (2, 56), (4, 42), (6, 14), (8, 56), (12, 56)]),
  (5, [(0, 54), (1, (-54)), (4, 26), (5, 16), (6, 14), (8, 42), (9, 14), (12, 56)]),
  (6, [(0, 14), (1, 42), (2, 56), (3, (-6)), (4, 48), (5, 8), (6, 48), (7, (-20)), (8, 46), (9, (-16)), (10, 56), (12, 56)]),
  (7, [(3, 20), (4, 8), (5, (-8)), (6, 20), (7, 20), (8, 10), (9, 16), (10, 42)]),
  (8, [(0, 56), (1, 42), (4, 56), (6, 30), (8, 40), (9, 2), (10, 14), (11, 12), (12, 28)]),
  (9, [(5, 56), (7, 14), (8, 2), (9, 54), (10, (-14)), (11, 16), (12, 14), (13, 56)]),
  (10, [(0, 56), (6, 56), (7, 2), (8, 14), (9, (-14)), (10, 54), (11, 9), (14, 56)]),
  (11, [(6, (-1)), (7, 55), (8, 12), (9, 11), (10, 3), (11, 32), (12, 43), (13, 13), (14, 1), (15, 55)]),
  (12, [(0, 56), (1, 42), (8, 45), (9, 30), (10, 12), (13, 9), (14, 17), (15, 16), (16, 41)]),
  (13, [(9, 37), (10, 19), (11, 16), (12, 14), (13, 42), (14, 14), (16, 15), (17, 56)]),
  (14, [(0, 56), (10, 56), (11, 7), (14, 42), (16, 14), (17, 9), (18, 47)]),
  (15, [(11, 49), (12, 40), (13, 16), (15, 56), (16, (-16)), (17, 7), (18, 23), (19, 42)]),
  (16, [(0, 42), (14, 13), (16, 43), (17, 13), (18, 13), (19, 14), (20, 56)]),
  (17, [(0, 56), (12, 42), (13, 56), (14, 15), (15, (-14)), (16, 41), (17, 1), (18, 29), (21, 56)]),
  (18, [(12, 14), (14, 35), (15, 7), (16, 28), (17, 14), (18, 21), (19, (-7)), (20, 14), (22, 35)]),
  (19, [(0, 56), (12, 56), (15, 56), (16, (-7)), (17, 21), (18, (-7)), (19, 49), (20, 7), (21, 35), (22, 21), (23, 56)]),
  (20, [(0, 42), (17, 56), (19, 14), (21, 14), (22, (-14)), (23, 35)]),
  (21, [(0, 56), (12, 56), (17, 56), (18, (-14)), (19, 56), (20, (-14)), (21, 56), (23, 35)]),
  (22, [(12, 56), (18, 56), (20, (-42)), (21, 56), (22, (-14))]),
  (23, [(1, 56), (12, 56), (19, 56), (20, 42), (22, 56), (23, 56)])
]

theorem cert_ml025_3_ok : checkDynMaskDualCert spec_ml025_3 14 wGrid_ml025_3 384 = true := rfl

theorem opt_ml025_3 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml025_3 tiles expectedCost = true) : 384 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml025_3 14 wGrid_ml025_3 384 cert_ml025_3_ok tiles expectedCost h

/-! ## ML026 v1 -/

def spec_ml026_1 : DynMaskSpec := {
  numQ := 16,
  numK := 16,
  docQ := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
  docK := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
  causal := true,
  windowRadius := 4,
  globalK := [0, 5, 11],
  allowedTiles := [(1, 1), (2, 2), (2, 4), (4, 2), (4, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 256,
  maxCost := 2560
}

def wGrid_ml026_1 : List (List Int) := mkSparseGrid 16 0 16 [
  (0, [(0, 4)]),
  (1, [(0, 4)]),
  (2, [(0, 3), (2, 4)]),
  (3, [(2, 3), (3, 1)]),
  (4, [(0, 4), (2, 1), (4, 4)]),
  (5, [(5, 4)]),
  (6, [(5, 4)]),
  (7, [(6, 3)]),
  (8, [(5, 1), (7, 4), (8, 3)]),
  (9, [(5, 3), (9, 4)]),
  (10, [(5, 4), (7, 2), (9, 3), (10, 1)]),
  (11, [(11, 4)]),
  (12, [(11, 4)]),
  (13, [(11, 3), (13, 4)]),
  (14, [(14, 4)]),
  (15, [(11, 4), (13, 1), (15, 4)])
]

theorem cert_ml026_1_ok : checkDynMaskDualCert spec_ml026_1 1 wGrid_ml026_1 92 = true := rfl

theorem opt_ml026_1 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml026_1 tiles expectedCost = true) : 92 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml026_1 1 wGrid_ml026_1 92 cert_ml026_1_ok tiles expectedCost h

def spec_ml026_2 : DynMaskSpec := {
  numQ := 20,
  numK := 20,
  docQ := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3],
  docK := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3],
  causal := true,
  windowRadius := 5,
  globalK := [0, 6, 10, 15],
  allowedTiles := [(1, 1), (2, 2), (2, 4), (4, 2), (4, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 400,
  maxCost := 4000
}

def wGrid_ml026_2 : List (List Int) := mkSparseGrid 20 0 20 [
  (0, [(0, 4)]),
  (1, [(0, 4)]),
  (2, [(0, 3), (2, 4)]),
  (3, [(0, 1), (2, 3), (3, 1)]),
  (4, [(0, 3), (2, 1), (4, 4)]),
  (5, [(0, 4), (4, 3), (5, 1)]),
  (6, [(6, 4)]),
  (7, [(6, 4)]),
  (8, [(8, 4)]),
  (9, [(6, 4), (9, 4)]),
  (10, [(10, 4)]),
  (11, [(10, 4)]),
  (12, [(11, 3), (12, 4)]),
  (13, [(10, 1), (13, 4)]),
  (14, [(10, 3), (12, 1), (14, 4)]),
  (15, [(15, 4)]),
  (16, [(15, 4)]),
  (17, [(16, 3), (17, 2)]),
  (18, [(15, 3), (16, (-2)), (17, 4), (18, 2)]),
  (19, [(15, 3), (17, 1), (19, 4)])
]

theorem cert_ml026_2_ok : checkDynMaskDualCert spec_ml026_2 1 wGrid_ml026_2 112 = true := rfl

theorem opt_ml026_2 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml026_2 tiles expectedCost = true) : 112 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml026_2 1 wGrid_ml026_2 112 cert_ml026_2_ok tiles expectedCost h

def spec_ml026_3 : DynMaskSpec := {
  numQ := 24,
  numK := 24,
  docQ := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3],
  docK := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3],
  causal := true,
  windowRadius := 5,
  globalK := [0, 5, 12, 16],
  allowedTiles := [(1, 1), (2, 2), (2, 4), (4, 2), (4, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 512,
  maxCost := 5760
}

def wGrid_ml026_3 : List (List Int) := mkSparseGrid 24 0 24 [
  (0, [(0, 4)]),
  (1, [(0, 4)]),
  (2, [(0, 3), (2, 4)]),
  (3, [(0, 1), (2, 3), (3, 1)]),
  (4, [(0, 3), (2, 1), (4, 4)]),
  (5, [(5, 4)]),
  (6, [(6, 3)]),
  (7, [(5, 4), (7, 4)]),
  (8, [(8, 4)]),
  (9, [(5, 4), (7, 1), (9, 4)]),
  (10, [(5, 3), (9, 3)]),
  (11, [(5, 4), (7, 3), (10, 4), (11, 4)]),
  (12, [(12, 4)]),
  (13, [(12, 4)]),
  (14, [(14, 4)]),
  (15, [(12, 4), (14, 3), (15, 1)]),
  (16, [(16, 4)]),
  (17, [(16, 4)]),
  (18, [(16, 3), (18, 3)]),
  (19, [(16, 1), (18, 4), (19, 1)]),
  (20, [(16, 2), (18, (-1)), (19, 3), (20, 4)]),
  (21, [(16, 4), (21, 4)]),
  (22, [(16, 3), (18, 2), (20, 3), (22, 4)]),
  (23, [(16, 3), (18, 4), (21, 1), (23, 4)])
]

theorem cert_ml026_3_ok : checkDynMaskDualCert spec_ml026_3 1 wGrid_ml026_3 157 = true := rfl

theorem opt_ml026_3 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml026_3 tiles expectedCost = true) : 157 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml026_3 1 wGrid_ml026_3 157 cert_ml026_3_ok tiles expectedCost h

/-! ## ML105 v1 -/

def spec_ml105_1 : DynMaskSpec := {
  numQ := 16,
  numK := 16,
  docQ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  docK := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  causal := true,
  windowRadius := 2,
  globalK := [0, 1, 8, 9],
  allowedTiles := [(1, 1), (1, 2), (2, 1), (2, 2), (2, 4), (4, 2), (4, 4), (4, 8), (8, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 512,
  maxCost := 1024
}

def wGrid_ml105_1 : List (List Int) := mkSparseGrid 16 0 16 [
  (0, [(0, 4)]),
  (1, [(0, 1), (1, 3)]),
  (2, [(0, 3), (2, 4)]),
  (3, [(0, 1), (2, 1), (3, 3)]),
  (4, [(0, 3), (2, 1), (4, 4)]),
  (5, [(0, 2), (1, (-1)), (3, 3), (5, 4)]),
  (6, [(0, 3), (1, 2), (4, 2), (6, 3)]),
  (7, [(0, 2), (5, 2), (6, 2), (7, 3)]),
  (8, [(8, 4)]),
  (9, [(8, 1), (9, 3)]),
  (10, [(8, 4), (9, (-1)), (10, 3)]),
  (11, [(8, 1), (10, 1), (11, 4)]),
  (12, [(9, 2), (10, 2), (12, 3)]),
  (13, [(8, 1), (9, 1), (11, 2), (12, 2), (13, 3)]),
  (14, [(8, 4), (9, 1), (12, 1), (13, (-1)), (14, 4)]),
  (15, [(8, 1), (9, 1), (13, 4), (15, 4)])
]

theorem cert_ml105_1_ok : checkDynMaskDualCert spec_ml105_1 1 wGrid_ml105_1 110 = true := rfl

theorem opt_ml105_1 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml105_1 tiles expectedCost = true) : 110 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml105_1 1 wGrid_ml105_1 110 cert_ml105_1_ok tiles expectedCost h

def spec_ml105_2 : DynMaskSpec := {
  numQ := 32,
  numK := 32,
  docQ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3],
  docK := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3],
  causal := true,
  windowRadius := 2,
  globalK := [0, 1, 8, 9, 16, 17, 24, 25],
  allowedTiles := [(1, 1), (1, 2), (2, 1), (2, 2), (2, 4), (4, 2), (4, 4), (4, 8), (8, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 512,
  maxCost := 1024
}

def wGrid_ml105_2 : List (List Int) := mkSparseGrid 32 0 32 [
  (0, [(0, 4)]),
  (1, [(0, 1), (1, 3)]),
  (2, [(0, 3), (2, 3)]),
  (3, [(0, 1), (2, 2), (3, 3)]),
  (4, [(0, 2), (2, 2), (4, 4)]),
  (5, [(0, 2), (3, 2), (4, 1), (5, 3)]),
  (6, [(0, 3), (4, 2), (5, 1), (6, 3)]),
  (7, [(1, 4), (5, 1), (6, 2), (7, 3)]),
  (8, [(8, 4)]),
  (9, [(8, 1), (9, 3)]),
  (10, [(8, 4), (9, (-1)), (10, 4)]),
  (11, [(8, 1), (10, 1), (11, 3)]),
  (12, [(8, 3), (10, 2), (11, (-1)), (12, 4)]),
  (13, [(8, 2), (9, (-1)), (11, 3), (12, 1), (13, 3)]),
  (14, [(8, 3), (9, 2), (12, 1), (14, 3)]),
  (15, [(8, 2), (13, 3), (14, 1), (15, 4)]),
  (16, [(16, 4)]),
  (17, [(17, 4)]),
  (18, [(16, 2), (17, 1), (18, 3)]),
  (19, [(16, 1), (18, 1), (19, 4)]),
  (20, [(16, 2), (18, 2), (20, 4)]),
  (21, [(16, 3), (17, (-1)), (19, 2), (21, 4)]),
  (22, [(16, 1), (17, 1), (20, 1), (22, 3)]),
  (23, [(16, 4), (17, 1), (21, 3), (22, 1), (23, 4)]),
  (24, [(24, 4)]),
  (25, [(24, 1), (25, 3)]),
  (26, [(25, 2), (26, 3)]),
  (27, [(24, 2), (26, 2), (27, 3)]),
  (28, [(24, 3), (25, (-1)), (26, 3), (27, (-1)), (28, 4)]),
  (29, [(24, 2), (27, 2), (28, 1), (29, 3)]),
  (30, [(24, 1), (25, 4), (28, 3), (29, (-1)), (30, 4)]),
  (31, [(24, 1), (25, 1), (29, 2), (31, 4)])
]

theorem cert_ml105_2_ok : checkDynMaskDualCert spec_ml105_2 1 wGrid_ml105_2 220 = true := rfl

theorem opt_ml105_2 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml105_2 tiles expectedCost = true) : 220 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml105_2 1 wGrid_ml105_2 220 cert_ml105_2_ok tiles expectedCost h

def spec_ml105_3 : DynMaskSpec := {
  numQ := 48,
  numK := 48,
  docQ := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5],
  docK := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5],
  causal := true,
  windowRadius := 2,
  globalK := [0, 1, 6, 7, 8, 16, 17, 23, 24, 25, 32, 33, 40, 41],
  allowedTiles := [(1, 1), (1, 2), (2, 1), (2, 2), (2, 4), (4, 2), (4, 4), (4, 8), (8, 4)],
  buildCostPerTile := 2,
  metaReadCost := 1,
  partialPredOverhead := 1,
  maxTiles := 512,
  maxCost := 1024
}

def wGrid_ml105_3 : List (List Int) := mkSparseGrid 48 0 48 [
  (0, [(0, 4)]),
  (1, [(0, 1), (1, 3)]),
  (2, [(0, 3), (2, 4)]),
  (3, [(0, 1), (2, 1), (3, 3)]),
  (4, [(0, 3), (2, 1), (4, 4)]),
  (5, [(0, 2), (1, 2), (4, 1), (5, 3)]),
  (6, [(6, 4)]),
  (7, [(6, 1), (7, 3)]),
  (8, [(6, 3), (8, 4)]),
  (9, [(6, 1), (8, 1), (9, 3)]),
  (10, [(6, 3), (8, 1), (10, 4)]),
  (11, [(6, 2), (7, 2), (10, 1), (11, 3)]),
  (12, [(6, 3), (8, 4), (10, 3), (12, 4)]),
  (13, [(6, 1), (11, 1), (12, 1), (13, 3)]),
  (14, [(6, 3), (8, 1), (12, 3), (14, 4)]),
  (15, [(6, 2), (7, 2), (13, 1), (14, 1), (15, 3)]),
  (16, [(16, 4)]),
  (17, [(16, 1), (17, 3)]),
  (18, [(16, 3), (18, 2)]),
  (19, [(17, 1), (18, 3), (19, 2)]),
  (20, [(16, 3), (18, 1), (19, 1), (20, 4)]),
  (21, [(16, 1), (17, 1), (19, 2), (21, 4)]),
  (22, [(16, 4), (17, 1), (20, 3), (22, 3)]),
  (23, [(23, 4)]),
  (24, [(23, 1), (24, 3)]),
  (25, [(23, 3), (25, 1)]),
  (26, [(25, 4), (26, 1)]),
  (27, [(23, 4), (25, 1), (26, 1), (27, 4)]),
  (28, [(24, 3), (25, 1), (27, 1), (28, 3)]),
  (29, [(23, 4), (27, 2), (28, 1), (29, 4)]),
  (30, [(25, 1), (28, 1), (29, 1), (30, 3)]),
  (31, [(23, 4), (25, 4), (29, 2), (30, 1), (31, 4)]),
  (32, [(32, 4)]),
  (33, [(33, 4)]),
  (34, [(32, 4), (33, (-1)), (34, 4)]),
  (35, [(32, 1), (34, 1), (35, 3)]),
  (36, [(34, 2), (35, 1), (36, 3)]),
  (37, [(32, 4), (35, 1), (36, 2), (37, 3)]),
  (38, [(32, 1), (33, 1), (36, 1), (37, (-1)), (38, 4)]),
  (39, [(32, 4), (33, 1), (37, 4), (39, 4)]),
  (40, [(40, 4)]),
  (41, [(40, 1), (41, 3)]),
  (42, [(40, 1), (42, 4)]),
  (43, [(41, 3), (43, 4)]),
  (44, [(40, 3), (42, 1), (44, 4)]),
  (45, [(41, 1), (43, 3), (45, 4)]),
  (46, [(40, 4), (44, 1), (45, 1), (46, 3)]),
  (47, [(41, 3), (45, 2), (46, 1), (47, 4)])
]

theorem cert_ml105_3_ok : checkDynMaskDualCert spec_ml105_3 1 wGrid_ml105_3 336 = true := rfl

theorem opt_ml105_3 (tiles : List MaskTile) (expectedCost : Nat)
    (h : checkDynamicMaskCover spec_ml105_3 tiles expectedCost = true) : 336 ≤ expectedCost :=
  checkDynMaskDualCert_of_true spec_ml105_3 1 wGrid_ml105_3 336 cert_ml105_3_ok tiles expectedCost h

end RaceToZero.Families.DynamicMaskCoverOptimalCerts
