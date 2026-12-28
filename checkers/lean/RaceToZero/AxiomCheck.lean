-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.N03
import RaceToZero.A01Tutorial
import RaceToZero.M03
import RaceToZero.A01Training

-- Print axioms for every exported soundness and concrete theorem.
-- `check_axioms.py` fails closed if any axiom outside
-- {propext, Classical.choice, Quot.sound} appears or if any theorem is missing.

-- N03
#print axioms RaceToZero.N03.isPerm8_sound
#print axioms RaceToZero.N03.checkN03_sound
#print axioms RaceToZero.N03.checkN03_full_sound
#print axioms RaceToZero.N03.lruStep_preserves_wf
#print axioms RaceToZero.N03.lruMisses_baseline
#print axioms RaceToZero.N03.lruMisses_example
#print axioms RaceToZero.N03.checkN03_rejects_dup
#print axioms RaceToZero.N03.n03_trial_1
#print axioms RaceToZero.N03.n03_trial_3
#print axioms RaceToZero.N03.n03_trial_5
#print axioms RaceToZero.N03.n03_trial_61
#print axioms RaceToZero.N03.n03_trial_74
#print axioms RaceToZero.N03.n03_trial_472
#print axioms RaceToZero.N03.n03_trial_781
#print axioms RaceToZero.N03.n03_trial_1235

-- A01Tutorial
#print axioms RaceToZero.A01Tutorial.allowedHeight_iff
#print axioms RaceToZero.A01Tutorial.bandRangesFrom_contiguous
#print axioms RaceToZero.A01Tutorial.bandRangesFrom_countP
#print axioms RaceToZero.A01Tutorial.bandSlotsFrom_eq_ranges
#print axioms RaceToZero.A01Tutorial.checkBands_sound
#print axioms RaceToZero.A01Tutorial.a01_baseline
#print axioms RaceToZero.A01Tutorial.a01_example
#print axioms RaceToZero.A01Tutorial.a01_reject_missing_rows
#print axioms RaceToZero.A01Tutorial.a01_reject_13_bands
#print axioms RaceToZero.A01Tutorial.a01_reject_height_48
#print axioms RaceToZero.A01Tutorial.a01_reject_plan_with_48

-- M03
#print axioms RaceToZero.M03.dot_zipWith_applyOp
#print axioms RaceToZero.M03.checkM03_sound
#print axioms RaceToZero.M03.m03_baseline
#print axioms RaceToZero.M03.m03_example
#print axioms RaceToZero.M03.m03_reject_bad_out0
#print axioms RaceToZero.M03.m03_reject_forward_ref

-- A01Training
#print axioms RaceToZero.A01Training.allLowerTriPairsCovered_sound
#print axioms RaceToZero.A01Training.checkA01Training_sound
#print axioms RaceToZero.A01Training.a01_1_baseline_tile_count
#print axioms RaceToZero.A01Training.a01_1_baseline_fwd_slots
#print axioms RaceToZero.A01Training.a01_1_baseline_causal_pairs
#print axioms RaceToZero.A01Training.a01_1_baseline_check
#print axioms RaceToZero.A01Training.a01_1_reject_missing_tile
