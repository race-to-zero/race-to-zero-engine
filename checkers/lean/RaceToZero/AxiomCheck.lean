-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.N03
import RaceToZero.A01Tutorial
import RaceToZero.M03
import RaceToZero.A01Training
import RaceToZero.Families.PermutationCache
import RaceToZero.Families.ComparatorNetwork
import RaceToZero.Families.ArithmeticCircuit
import RaceToZero.Families.ArithmeticLowerBound
import RaceToZero.Families.GraphDP
import RaceToZero.Families.ExactTilingSchedule
import RaceToZero.Families.BitwiseCodec
import RaceToZero.Families.BitwiseCircuit
import RaceToZero.Families.TropicalCircuit
import RaceToZero.Families.MemorySchedule
import RaceToZero.Families.FusionRematDAG
import RaceToZero.Families.CommunicationSchedule
import RaceToZero.Families.BilinearTensor
import RaceToZero.Families.BilinearLowerBound
import RaceToZero.Families.BilinearOptimalCerts
import RaceToZero.Families.CertifiedPolyApprox
import RaceToZero.Families.PolyApproxLowerBound
import RaceToZero.Families.QuantizedLinear
import RaceToZero.Families.DynamicMaskCover
import RaceToZero.Families.DynamicMaskCoverDual
import RaceToZero.Families.DynamicMaskCoverOptimalCerts
import RaceToZero.Families.PebblingLowerBound
import RaceToZero.Families.CommCutLowerBound
import RaceToZero.Families.ExactTilingLowerBound
import RaceToZero.Families.FusionRematLowerBound
import RaceToZero.Families.FusionOptimalCerts
import RaceToZero.Families.BitwiseDegreeLowerBound
import RaceToZero.Families.CommPortLowerBound
import RaceToZero.Families.PolyDAGApprox
import RaceToZero.Families.CoupledHierarchySchedule
import RaceToZero.Families.JointCommComputeSchedule
import RaceToZero.Families.JointCommComputeLowerBound
import RaceToZero.Families.JointCommComputeOptimalCerts
import RaceToZero.Families.PolyDAGAffineLowerBound
import RaceToZero.Families.JointCommPipelineLowerBound
import RaceToZero.Families.CommWeightedCutLowerBound
import RaceToZero.Families.GraphElimination
import RaceToZero.Families.ExactLowPrecArith
import RaceToZero.Families.UnbiasedEstimator
import RaceToZero.Families.BranchingStateRecovery
import RaceToZero.Families.HierarchicalMerge
import RaceToZero.Families.ExactLinearCode
import RaceToZero.Families.PipelineMicrobatchSchedule
import RaceToZero.Families.MoEExpertPlacementRouting
import RaceToZero.Families.MeshShardingSynthesis
import RaceToZero.Families.NonCommPrefixCircuit
import RaceToZero.Families.BuddyRingAttentionBalance
import RaceToZero.Families.RNSAlphabetGEMM
import RaceToZero.Families.AdaptiveWeightEncoding
import RaceToZero.Families.HadamardOrthogonalCircuit
import RaceToZero.Families.StructuredFactorCircuit
import RaceToZero.Families.HybridRadixCacheEviction
import RaceToZero.Families.AttnFLOPBinPack
import RaceToZero.Families.PrefixTreeBatchSchedule
import RaceToZero.Families.DirectVocabCover
import RaceToZero.Families.ExhaustiveMergeTable
import RaceToZero.Families.SubmodularCoreset
import RaceToZero.Families.BankFreeSwizzle
import RaceToZero.Families.WarpSpecModuloSchedule
import RaceToZero.Families.NMChannelPermMask
import RaceToZero.Families.EGraphIRRewrite
import RaceToZero.N03Competitive
import RaceToZero.O02TopK
import RaceToZero.OptimalityDemo
import RaceToZero.O02RestrictedBound
import RaceToZero.LowerBoundCerts

-- Print axioms for every exported soundness and concrete theorem.
-- `check_axioms.py` fails closed if any axiom outside
-- {propext, Classical.choice, Quot.sound} appears or if any theorem is missing.

-- N03 (tutorial v1)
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

-- Reusable Checker Families (5 families)
#print axioms RaceToZero.Families.PermutationCache.isPermutation_sound
#print axioms RaceToZero.Families.PermutationCache.lruStep_preserves_wf
#print axioms RaceToZero.Families.PermutationCache.restoreOrder_perm_eq
#print axioms RaceToZero.Families.PermutationCache.reorderingCost_identity_zero
#print axioms RaceToZero.Families.PermutationCache.checkPermCache_sound

#print axioms RaceToZero.Families.ComparatorNetwork.applyNet_map_monotone
#print axioms RaceToZero.Families.ComparatorNetwork.checkTopK01Exhaustive_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkMergeTopK01_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkPartitionMergeTopK01_sound
#print axioms RaceToZero.Families.ComparatorNetwork.extractMaxNet_sound
#print axioms RaceToZero.Families.ComparatorNetwork.TopKCert.flatten_valid
#print axioms RaceToZero.Families.ComparatorNetwork.TopKCert.check_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound
#print axioms RaceToZero.Families.ComparatorNetwork.applyWire_mono_bool
#print axioms RaceToZero.Families.ComparatorNetwork.applyNetBool_mono
#print axioms RaceToZero.Families.ComparatorNetwork.exists_weight_k_le
#print axioms RaceToZero.Families.ComparatorNetwork.topK01Correct_of_hamming_le_k
#print axioms RaceToZero.Families.ComparatorNetwork.boolListsOfWeightLe_16_3_len
#print axioms RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkMedian01_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkMergeSortedRunsDepth_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkSort01_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkSort01Cert_sound
#print axioms RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound

#print axioms RaceToZero.Families.ArithmeticCircuit.dot_zipWith_applyOp
#print axioms RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithWitnessOps_append
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_intro
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_false_of_meta_false
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_false_of_out_false
#print axioms RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_false_of_wit_false
#print axioms RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_implies_checkLinearDAG
#print axioms RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound
#print axioms RaceToZero.Families.ArithmeticCircuit.checkLinearWitnessOps_append
#print axioms RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_intro

#print axioms RaceToZero.Families.GraphDP.checkShortestPathCert_sound
#print axioms RaceToZero.Families.GraphDP.checkEditScript_sound
#print axioms RaceToZero.Families.GraphDP.checkAPSPCert_sound
#print axioms RaceToZero.Families.GraphDP.checkBellmanFordCert_sound
#print axioms RaceToZero.Families.GraphDP.maxFlow_weak_duality
#print axioms RaceToZero.Families.GraphDP.checkMaxFlowMinCutCert_sound
#print axioms RaceToZero.Families.GraphDP.konig_weak_duality
#print axioms RaceToZero.Families.GraphDP.checkBipartiteMatchingCert_sound
#print axioms RaceToZero.Families.GraphDP.checkSCCCert_sound
#print axioms RaceToZero.Families.GraphDP.checkTriangleCountCert_sound
#print axioms RaceToZero.Families.GraphDP.checkMSTCert_sound
#print axioms RaceToZero.Families.GraphDP.checkStableSortCert_sound
#print axioms RaceToZero.Families.GraphDP.checkOptimalEditDistanceCert_sound
#print axioms RaceToZero.Families.GraphDP.checkRoutePlan_sound
#print axioms RaceToZero.Families.GraphDP.checkMultiPathPlan_sound

#print axioms RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound
#print axioms RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound

#print axioms RaceToZero.Families.BitwiseCodec.checkBitPack_sound
#print axioms RaceToZero.Families.BitwiseCodec.checkDeltaCodec_sound
#print axioms RaceToZero.Families.BitwiseCodec.rleTotalLen_eq_decode_length
#print axioms RaceToZero.Families.BitwiseCodec.checkRleCodec_sound

#print axioms RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound

#print axioms RaceToZero.Families.TropicalCircuit.tropDot_basisVec
#print axioms RaceToZero.Families.TropicalCircuit.checkTropDAG_sound
#print axioms RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound
#print axioms RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound

#print axioms RaceToZero.Families.MemorySchedule.checkMemSchedule_sound
#print axioms RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound

#print axioms RaceToZero.Families.CommunicationSchedule.maskSum_lor_of_disjoint
#print axioms RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound

#print axioms RaceToZero.Families.BilinearTensor.checkBilinearTensor_intro
#print axioms RaceToZero.Families.BilinearTensor.checkSlicesList_append
#print axioms RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound

#print axioms RaceToZero.Families.CertifiedPolyApprox.qPow_add_eq_binom
#print axioms RaceToZero.Families.CertifiedPolyApprox.evalPolyQ_add_taylor
#print axioms RaceToZero.Families.CertifiedPolyApprox.stepEnclosure_sound
#print axioms RaceToZero.Families.CertifiedPolyApprox.composeEnclosures_sound
#print axioms RaceToZero.Families.CertifiedPolyApprox.checkSubintervalsList_append
#print axioms RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_intro
#print axioms RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound

#print axioms RaceToZero.Families.QuantizedLinear.evalSparse_sparseAdd
#print axioms RaceToZero.Families.QuantizedLinear.evalSparse_natAbs_le_l1Norm
#print axioms RaceToZero.Families.QuantizedLinear.checkQuantInputs_append
#print axioms RaceToZero.Families.QuantizedLinear.checkQuantOpsChunk_append
#print axioms RaceToZero.Families.QuantizedLinear.checkQuantOutputs_append
#print axioms RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_intro
#print axioms RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound

-- DynamicMaskCover (XLR8 Pilot #1 AT04: dynamic attention-mask tile compiler)
#print axioms RaceToZero.Families.DynamicMaskCover.covers_sound
#print axioms RaceToZero.Families.DynamicMaskCover.allTilesOk_append
#print axioms RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_intro
#print axioms RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound
#print axioms RaceToZero.Families.DynamicMaskCoverDual.checkDynMaskDualCert_sound
#print axioms RaceToZero.Families.DynamicMaskCoverDual.checkDynMaskDualCert_of_true
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_1
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_2
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_3
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_1
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_2
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_3
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_1
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_2
#print axioms RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_3

-- N03Competitive (v2)
#print axioms RaceToZero.N03Competitive.checkCase_sound
#print axioms RaceToZero.N03Competitive.checkAllCases_sound
#print axioms RaceToZero.N03Competitive.n03_v2_case1_baseline
#print axioms RaceToZero.N03Competitive.n03_v2_case2_baseline
#print axioms RaceToZero.N03Competitive.n03_v2_case3_baseline
#print axioms RaceToZero.N03Competitive.n03_v2_case1_improved
#print axioms RaceToZero.N03Competitive.n03_v2_case2_improved
#print axioms RaceToZero.N03Competitive.n03_v2_case3_improved
#print axioms RaceToZero.N03Competitive.n03_v2_all_improved
#print axioms RaceToZero.N03Competitive.n03_v2_strict_improvement
#print axioms RaceToZero.N03Competitive.n03_v2_rejects_duplicate
#print axioms RaceToZero.N03Competitive.n03_v2_rejects_oob
#print axioms RaceToZero.N03Competitive.n03_v2_rejects_wrong_length
#print axioms RaceToZero.N03Competitive.n03_v2_rejects_underreported_cost

-- O02TopK (v1)
#print axioms RaceToZero.O02TopK.checkO02Case_sound
#print axioms RaceToZero.O02TopK.o02_v1_case1_baseline
#print axioms RaceToZero.O02TopK.o02_v1_case2_baseline
#print axioms RaceToZero.O02TopK.o02_v1_case3_baseline
#print axioms RaceToZero.O02TopK.o02_v1_case1_improved
#print axioms RaceToZero.O02TopK.o02_v1_case2_improved
#print axioms RaceToZero.O02TopK.o02_v1_case3_improved
#print axioms RaceToZero.O02TopK.o02_v1_strict_improvement
#print axioms RaceToZero.O02TopK.o02_v1_case1_duplicate_tiebreak
#print axioms RaceToZero.O02TopK.o02_v1_rejects_missing_wire
#print axioms RaceToZero.O02TopK.o02_v1_rejects_swapped_wire
#print axioms RaceToZero.O02TopK.o02_v1_rejects_oob_wire
#print axioms RaceToZero.O02TopK.o02_v1_rejects_unsorted_boundary
#print axioms RaceToZero.O02TopK.o02_v1_strided_partition_merge_sound

-- OptimalityDemo (sort3 two-frontier global optimality)
#print axioms RaceToZero.OptimalityDemo.allValidNets3Le2_length
#print axioms RaceToZero.OptimalityDemo.sort3_lower_bound_3
#print axioms RaceToZero.OptimalityDemo.sort3_baseline_4
#print axioms RaceToZero.OptimalityDemo.sort3_optimal_3

-- O02RestrictedBound (Lean-proved leaf/merger lower bounds + Bellman DP soundness)
#print axioms RaceToZero.O02RestrictedBound.leaf_lb_1_1
#print axioms RaceToZero.O02RestrictedBound.leaf_lb_2_2
#print axioms RaceToZero.O02RestrictedBound.leaf_lb_3_3
#print axioms RaceToZero.O02RestrictedBound.leaf_lb_4_3
#print axioms RaceToZero.O02RestrictedBound.leaf_lb_4_4
#print axioms RaceToZero.O02RestrictedBound.merge_lb_1_1_2
#print axioms RaceToZero.O02RestrictedBound.merge_lb_2_2_3
#print axioms RaceToZero.O02RestrictedBound.topKCert_dp_lower_bound

-- ArithmeticLowerBound (reusable fraction-free rank, bilinear flattening & linear distinct-row bounds)
#print axioms RaceToZero.Families.ArithmeticLowerBound.int_matrix_rank_le
#print axioms RaceToZero.Families.ArithmeticLowerBound.symEvalArithOps_nonlinear_span
#print axioms RaceToZero.Families.ArithmeticLowerBound.arithRankLowerBound_of_symEval
#print axioms RaceToZero.Families.ArithmeticLowerBound.checkArithRankLowerBound_sound
#print axioms RaceToZero.Families.ArithmeticLowerBound.checkLinearDistinctLowerBound_sound
#print axioms RaceToZero.Families.ArithmeticLowerBound.symPairCoeff_polyMul
#print axioms RaceToZero.Families.ArithmeticLowerBound.ker_subset_implies_span
#print axioms RaceToZero.Families.ArithmeticLowerBound.quad_vanish_span
#print axioms RaceToZero.Families.ArithmeticLowerBound.bilinearFlatteningLB_of_symEval
#print axioms RaceToZero.Families.ArithmeticLowerBound.checkBilinearFlatteningLB_sound
#print axioms RaceToZero.Families.ArithmeticLowerBound.checkBilinearFlatteningLB_witness_sound

-- LowerBoundCerts (25 concrete solved-family optimality theorems + O03-1)
#print axioms RaceToZero.LowerBoundCerts.h05_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.h05_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.h05_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.i05_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.i05_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.i05_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.i06_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.i06_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.i06_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.k04_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.k04_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.k04_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.n06_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.n06_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.n06_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.s02_1_op_lower_bound
#print axioms RaceToZero.LowerBoundCerts.s02_2_op_lower_bound
#print axioms RaceToZero.LowerBoundCerts.s02_3_op_lower_bound
#print axioms RaceToZero.LowerBoundCerts.s03_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.s03_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.s03_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.o03_1_lower_bound_3
#print axioms RaceToZero.LowerBoundCerts.h07_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.h07_1_mul_lower_bound_witness
#print axioms RaceToZero.LowerBoundCerts.h07_2_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.h07_2_mul_lower_bound_witness
#print axioms RaceToZero.LowerBoundCerts.h07_3_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.h07_3_mul_lower_bound_witness
#print axioms RaceToZero.LowerBoundCerts.h08_1_mul_lower_bound
#print axioms RaceToZero.LowerBoundCerts.h08_1_mul_lower_bound_witness

-- Wave C Lower-Bound Certificate Infrastructure
#print axioms RaceToZero.Families.BilinearLowerBound.rank_ge_of_termsCoeff
#print axioms RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_sound
#print axioms RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_no_lt_rank
#print axioms RaceToZero.Families.BilinearLowerBound.checkBilinearSubstitutionCert_sound
#print axioms RaceToZero.Families.BilinearLowerBound.checkBilinearQuotientRankCert_sound
#print axioms RaceToZero.Families.BilinearOptimalCerts.opt_ml001_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.opt_ml009_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.opt_ml012_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml001_2
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml001_3
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml002_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml002_2
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml003_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml004_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml014_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml015_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml078_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml102_1
#print axioms RaceToZero.Families.BilinearOptimalCerts.lb_ml103_1
#print axioms RaceToZero.Families.PebblingLowerBound.checkPebblingCutCert_sound
#print axioms RaceToZero.Families.CommCutLowerBound.checkCommCutCert_sound

-- ML061/ML062 Polynomial Optimality Lower Bounds (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.PolyApproxLowerBound.bisect_poly_on_01
#print axioms RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound_exists_counterexample
#print axioms RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound_eval
#print axioms RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound
#print axioms RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBoundFor_sound
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml061_1_cert_valid
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml061_2_cert_valid
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml061_3_cert_valid
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml062_1_cert_valid
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml062_2_cert_valid
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml062_3_cert_valid
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml061_1_lower_bound_5
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml061_2_lower_bound_5
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml061_3_lower_bound_7
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml062_1_lower_bound_6
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml062_2_lower_bound_7
#print axioms RaceToZero.Families.PolyApproxLowerBound.ml062_3_lower_bound_8

-- Wave D Lower-Bound Theorems (60 cases, pure core Lean 4.14.0)
#print axioms RaceToZero.Families.ExactTilingLowerBound.exactTiling_cost_ge_activeCells
#print axioms RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells
#print axioms RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells
#print axioms RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned
#print axioms RaceToZero.Families.FusionRematLowerBound.fusionRemat_cost_ge_mandatoryIO
#print axioms RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound
#print axioms RaceToZero.Families.FusionRematLowerBound.checkFusionCapacitySpillCert_sound
#print axioms RaceToZero.Families.FusionRematLowerBound.checkFusionMultiCutCert_sound
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml051_1
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml051_2
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml051_3
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml059_1
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml077_1
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml086_1
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml086_2
#print axioms RaceToZero.Families.FusionOptimalCerts.opt_ml086_3
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml027_1
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml056_1
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml056_2
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml056_3
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml058_1
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml058_2
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml058_3
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml071_1
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml073_1
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml077_2
#print axioms RaceToZero.Families.FusionOptimalCerts.lb_ml077_3
#print axioms RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_anfDegree_sub_one
#print axioms RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one
#print axioms RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound

-- Wave D & P1 Verifier Soundness Theorems (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound
#print axioms RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound
#print axioms RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound
#print axioms RaceToZero.Families.GraphElimination.checkJacobianElim_sound
#print axioms RaceToZero.Families.GraphElimination.checkFillInElim_sound

-- Generation IV Wave 1 Verifier Soundness Theorems (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound
#print axioms RaceToZero.Families.ExactLowPrecArith.lift_scalar_to_gemm
#print axioms RaceToZero.Families.ExactLowPrecArith.int4xInt4_3prod_verified
#print axioms RaceToZero.Families.UnbiasedEstimator.checkOutcomeValid_sound
#print axioms RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound
#print axioms RaceToZero.Families.UnbiasedEstimator.checkHorvitzThompson_sound
#print axioms RaceToZero.Families.UnbiasedEstimator.ex_ht_valid_accepted
#print axioms RaceToZero.Families.UnbiasedEstimator.ex_ht_biased_rejected
#print axioms RaceToZero.Families.UnbiasedEstimator.ex_ht_uncharged_rejected
#print axioms RaceToZero.Families.BranchingStateRecovery.unstepAffine_stepAffine
#print axioms RaceToZero.Families.BranchingStateRecovery.execStep_sound
#print axioms RaceToZero.Families.BranchingStateRecovery.execTrace_sound
#print axioms RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound
#print axioms RaceToZero.Families.BranchingStateRecovery.sample_rollback_valid
#print axioms RaceToZero.Families.BranchingStateRecovery.sample_leaky_rejected
#print axioms RaceToZero.Families.BranchingStateRecovery.non_invertible_rollback_rejected
#print axioms RaceToZero.Families.BranchingStateRecovery.non_invertible_checkpoint_accepted
#print axioms RaceToZero.Families.BranchingStateRecovery.slot_overflow_rejected
#print axioms RaceToZero.Families.BranchingStateRecovery.wrong_commit_rejected
#print axioms RaceToZero.Families.HierarchicalMerge.mergeState_comm
#print axioms RaceToZero.Families.HierarchicalMerge.mergeState_assoc
#print axioms RaceToZero.Families.HierarchicalMerge.isExactShardCover_perm
#print axioms RaceToZero.Families.HierarchicalMerge.foldMerge_perm
#print axioms RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound
#print axioms RaceToZero.Families.HierarchicalMerge.ex_hier_strictly_cheaper
#print axioms RaceToZero.Families.HierarchicalMerge.ex_dropped_shard_rejected
#print axioms RaceToZero.Families.HierarchicalMerge.ex_duplicate_shard_rejected
#print axioms RaceToZero.Families.HierarchicalMerge.ex_wrong_cost_rejected
#print axioms RaceToZero.Families.HierarchicalMerge.ex_corrupted_state_rejected
-- JointCommComputeSchedule universal bottleneck-rank lower-bound certificates (12 PROVEN_OPTIMAL cases)
#print axioms RaceToZero.Families.JointCommComputeLowerBound.checkRankComputeLB_sound
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_1
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_2
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_3
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_1
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_2
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_3
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_1
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_2
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_3
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_1
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_2
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_3
#print axioms RaceToZero.Families.JointCommComputeLowerBound.checkStarEgressTailLB_sound
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_1
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_2
#print axioms RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_3
-- PolyDAG zero-mul affine midpoint-deviation + non-negativity optimality bounds
#print axioms RaceToZero.Families.PolyDAGAffineLowerBound.checkZeroMulAffineImpossible_sound
#print axioms RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_2
#print axioms RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_3
#print axioms RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb
-- JointCommPipeline release + bottleneck-rank + tail lower bounds (ML098)
#print axioms RaceToZero.Families.JointCommPipelineLowerBound.checkPipelineReleaseTailLB_sound
#print axioms RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_1
#print axioms RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_2
#print axioms RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_3
-- CommunicationSchedule weighted ingress/cut + full all-reduce lower bounds (P04, ML048-1)
#print axioms RaceToZero.Families.CommWeightedCutLowerBound.checkWeightedIngressCutLB_sound
#print axioms RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_1
#print axioms RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_2
#print axioms RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_3
#print axioms RaceToZero.Families.CommWeightedCutLowerBound.checkFullAllReduceLB_sound
#print axioms RaceToZero.Families.CommWeightedCutLowerBound.opt_ml048_1
-- Frontier Expansion Wave: ExactLinearCode & PipelineMicrobatchSchedule (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.ExactLinearCode.parityDot_xor
#print axioms RaceToZero.Families.ExactLinearCode.parityDot_two_pow
#print axioms RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound
#print axioms RaceToZero.Families.ExactLinearCode.ex_baseline_verified
#print axioms RaceToZero.Families.ExactLinearCode.ex_optimized_verified
#print axioms RaceToZero.Families.ExactLinearCode.ex_wrong_rejected
#print axioms RaceToZero.Families.ExactLinearCode.ex_cyclic_rejected
#print axioms RaceToZero.Families.PipelineMicrobatchSchedule.liveMemAt_le_of_start_events
#print axioms RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound
#print axioms RaceToZero.Families.PipelineMicrobatchSchedule.ex_pipe_baseline_verified
#print axioms RaceToZero.Families.PipelineMicrobatchSchedule.ex_pipe_zb_verified
#print axioms RaceToZero.Families.PipelineMicrobatchSchedule.ex_pipe_memcap_rejected
#print axioms RaceToZero.Families.PipelineMicrobatchSchedule.ex_pipe_badprec_rejected
-- V2 Stream 1: Hardware Kernels & Compiler IR (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.BankFreeSwizzle.applyF2Matrix_left_inv
#print axioms RaceToZero.Families.BankFreeSwizzle.padMap_injective
#print axioms RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound
#print axioms RaceToZero.Families.BankFreeSwizzle.ex_swiz_base_verified
#print axioms RaceToZero.Families.BankFreeSwizzle.ex_swiz_opt_verified
#print axioms RaceToZero.Families.BankFreeSwizzle.ex_swiz_singular_rejected
#print axioms RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound
#print axioms RaceToZero.Families.WarpSpecModuloSchedule.ex_mod_base_verified
#print axioms RaceToZero.Families.WarpSpecModuloSchedule.ex_mod_opt_verified
#print axioms RaceToZero.Families.WarpSpecModuloSchedule.ex_mod_badiso_rejected
#print axioms RaceToZero.Families.WarpSpecModuloSchedule.ex_mod_baddep_rejected
#print axioms RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound
#print axioms RaceToZero.Families.NMChannelPermMask.ex_nm_base_verified
#print axioms RaceToZero.Families.NMChannelPermMask.ex_nm_opt_verified
#print axioms RaceToZero.Families.NMChannelPermMask.ex_nm_badperm_rejected
#print axioms RaceToZero.Families.NMChannelPermMask.ex_nm_badmask_rejected
#print axioms RaceToZero.Families.EGraphIRRewrite.liveTensorMemAt_le_of_birth_events
#print axioms RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound
#print axioms RaceToZero.Families.EGraphIRRewrite.ex_eg_base_verified
#print axioms RaceToZero.Families.EGraphIRRewrite.ex_eg_opt_verified
#print axioms RaceToZero.Families.EGraphIRRewrite.ex_eg_cyclic_rejected
#print axioms RaceToZero.Families.EGraphIRRewrite.ex_eg_missing_rejected
-- V2 Stream 2: Distributed Pretraining Parallelism & Non-Commutative Scans (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound
#print axioms RaceToZero.Families.MoEExpertPlacementRouting.ex_moe_baseline_verified
#print axioms RaceToZero.Families.MoEExpertPlacementRouting.ex_moe_ref_verified
#print axioms RaceToZero.Families.MoEExpertPlacementRouting.ex_moe_drop_rejected
#print axioms RaceToZero.Families.MoEExpertPlacementRouting.ex_moe_unplaced_rejected
#print axioms RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound
#print axioms RaceToZero.Families.MeshShardingSynthesis.ex_mesh_baseline_verified
#print axioms RaceToZero.Families.MeshShardingSynthesis.ex_mesh_opt_verified
#print axioms RaceToZero.Families.MeshShardingSynthesis.ex_mesh_oom_rejected
#print axioms RaceToZero.Families.MeshShardingSynthesis.ex_mesh_forbidden_edge_rejected
#print axioms RaceToZero.Families.MeshShardingSynthesis.ex_mesh_fixed_rejected
#print axioms RaceToZero.Families.NonCommPrefixCircuit.rangeProd_append
#print axioms RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound
#print axioms RaceToZero.Families.NonCommPrefixCircuit.ex_prefix_baseline_verified
#print axioms RaceToZero.Families.NonCommPrefixCircuit.ex_prefix_opt_verified
#print axioms RaceToZero.Families.NonCommPrefixCircuit.ex_prefix_swapped_rejected
#print axioms RaceToZero.Families.NonCommPrefixCircuit.ex_prefix_toodeep_rejected
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.isPow2_exists_pow
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.pow2_dvd_of_le
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.scaledCommTerm_exact
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.ex_buddy_baseline_verified
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.ex_buddy_ref_verified
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.ex_buddy_misaligned_rejected
#print axioms RaceToZero.Families.BuddyRingAttentionBalance.ex_buddy_unbalanced_rejected
-- V2 Stream 3: Pretraining Numerics, Orthogonal Rotations & Structured Factorizations (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.RNSAlphabetGEMM.checkPairwiseCoprime_sound
#print axioms RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound
#print axioms RaceToZero.Families.RNSAlphabetGEMM.ex_rns_valid
#print axioms RaceToZero.Families.RNSAlphabetGEMM.ex_rns_noncoprime_rejected
#print axioms RaceToZero.Families.RNSAlphabetGEMM.ex_rns_badalpha_rejected
#print axioms RaceToZero.Families.AdaptiveWeightEncoding.isPowerOfTwo_sound
#print axioms RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound
#print axioms RaceToZero.Families.AdaptiveWeightEncoding.ex_awe_valid
#print axioms RaceToZero.Families.AdaptiveWeightEncoding.ex_awe_badmat_rejected
#print axioms RaceToZero.Families.AdaptiveWeightEncoding.ex_awe_badcover_rejected
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.applySylvester_norm_sq
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.applySigns_norm_sq
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.ex_had_baseline
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.ex_had_opt
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.ex_had_badperm_rejected
#print axioms RaceToZero.Families.HadamardOrthogonalCircuit.ex_had_badsign_rejected
#print axioms RaceToZero.Families.StructuredFactorCircuit.dotInt_basisVec
#print axioms RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound
#print axioms RaceToZero.Families.StructuredFactorCircuit.ex_sf_opt
#print axioms RaceToZero.Families.StructuredFactorCircuit.ex_sf_wrong_rejected
-- V2 Stream 4: Hybrid Serving, Pretraining Data, RLVR Batching & Exact Tokenization (pure core Lean 4.14.0)
#print axioms RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound
#print axioms RaceToZero.Families.HybridRadixCacheEviction.ex_hybrid_base_verified
#print axioms RaceToZero.Families.HybridRadixCacheEviction.ex_hybrid_opt_verified
#print axioms RaceToZero.Families.HybridRadixCacheEviction.ex_hybrid_bad_restore_rejected
#print axioms RaceToZero.Families.HybridRadixCacheEviction.ex_hybrid_bad_cap_rejected
#print axioms RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound
#print axioms RaceToZero.Families.AttnFLOPBinPack.ex_pack_base_verified
#print axioms RaceToZero.Families.AttnFLOPBinPack.ex_pack_opt_verified
#print axioms RaceToZero.Families.AttnFLOPBinPack.ex_pack_overcap_rejected
#print axioms RaceToZero.Families.AttnFLOPBinPack.ex_pack_overtrunc_rejected
#print axioms RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound
#print axioms RaceToZero.Families.PrefixTreeBatchSchedule.ex_prefix_base_verified
#print axioms RaceToZero.Families.PrefixTreeBatchSchedule.ex_prefix_opt_verified
#print axioms RaceToZero.Families.PrefixTreeBatchSchedule.ex_prefix_bad_group_rejected
#print axioms RaceToZero.Families.PrefixTreeBatchSchedule.ex_prefix_bad_mem_rejected
#print axioms RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound
#print axioms RaceToZero.Families.DirectVocabCover.ex_vocab_base_verified
#print axioms RaceToZero.Families.DirectVocabCover.ex_vocab_opt_verified
#print axioms RaceToZero.Families.DirectVocabCover.ex_vocab_unselected_rejected
#print axioms RaceToZero.Families.DirectVocabCover.ex_vocab_bad_concat_rejected
#print axioms RaceToZero.Families.ExhaustiveMergeTable.applyOneMerge_length_le
#print axioms RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound
#print axioms RaceToZero.Families.ExhaustiveMergeTable.ex_merge_base_verified
#print axioms RaceToZero.Families.ExhaustiveMergeTable.ex_merge_opt_verified
#print axioms RaceToZero.Families.ExhaustiveMergeTable.ex_merge_fwdref_rejected
#print axioms RaceToZero.Families.ExhaustiveMergeTable.ex_merge_toolong_rejected
#print axioms RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound
#print axioms RaceToZero.Families.SubmodularCoreset.ex_coreset_base_verified
#print axioms RaceToZero.Families.SubmodularCoreset.ex_coreset_opt_verified
#print axioms RaceToZero.Families.SubmodularCoreset.ex_coreset_dup_rejected
#print axioms RaceToZero.Families.SubmodularCoreset.ex_coreset_quota_rejected
