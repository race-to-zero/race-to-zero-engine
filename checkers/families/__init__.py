# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Twelve reusable CPU-verifiable checker families backed by pure core Lean 4.14.0."""

from __future__ import annotations

from .arithmetic_circuit import ArithmeticCircuitChecker, LinearDAGCase, PolyEvalCase
from .base import CheckerResult, CheckerValidationError, parse_strict_json_bytes
from .bilinear_tensor import (
    BilinearTensorCase,
    BilinearTensorChecker,
    BilinTensorEntry,
    BilinTerm,
    check_bilinear_tensor,
    compute_bilinear_add_ops,
)
from .bitwise_circuit import (
    BitwiseCircuitCase,
    BitwiseCircuitChecker,
    compute_input_truth_tables,
    evaluate_bit_dag,
)
from .certified_poly_approx import (
    CertifiedPolyApproxChecker,
    PolyApproxCase,
    build_covering_intervals,
    step_matmuls,
    total_matmuls,
)
from .comparator_network import (
    ComparatorCase,
    ComparatorNetworkChecker,
    apply_network_bool,
    apply_network_tagged_desc,
    check_median_01_exhaustive,
    check_merge_topk_01,
    check_topk_01_exhaustive,
    extract_max_net,
    verify_and_flatten_topk_cert,
)
from .dynamic_mask_cover import (
    DynamicMaskCoverCase,
    DynamicMaskCoverChecker,
    MaskTileSpec,
    active_cells,
    check_dynamic_mask_cover,
    compute_tile_cost,
    mask_pred,
)
from .exact_tiling_schedule import (
    TILE_PLAN_UNPROVED_OBLIGATIONS,
    ExactTilingScheduleChecker,
    GroupedPackingCase,
    MaskTileCase,
)
from .graph_dp import EditDistanceCase, GraphDPChecker, ShortestPathCase
from .memory_schedule import (
    MemNodeSpec,
    MemoryScheduleCase,
    MemoryScheduleChecker,
    simulate_mem_schedule,
)
from .fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    FusionRematDAGChecker,
    simulate_fusion_remat_dag,
)
from .permutation_cache import (
    PermutationCacheCase,
    PermutationCacheChecker,
    compute_reordering_cost,
    simulate_lru_misses,
    validate_permutation,
)
from .quantized_linear import (
    QuantizedLinearCase,
    QuantizedLinearChecker,
    simulate_quant_linear_dag,
)
from .tropical_circuit import (
    TropicalCircuitCase,
    TropicalCircuitChecker,
    evaluate_tropical_dag_symbolic,
)

CHECKER_FAMILIES: dict[str, type] = {
    "PermutationCacheChecker": PermutationCacheChecker,
    "ComparatorNetworkChecker": ComparatorNetworkChecker,
    "ArithmeticCircuitChecker": ArithmeticCircuitChecker,
    "GraphDPChecker": GraphDPChecker,
    "ExactTilingScheduleChecker": ExactTilingScheduleChecker,
}

ALL_CHECKER_FAMILIES: dict[str, type] = {
    **CHECKER_FAMILIES,
    "BitwiseCircuitChecker": BitwiseCircuitChecker,
    "TropicalCircuitChecker": TropicalCircuitChecker,
    "MemoryScheduleChecker": MemoryScheduleChecker,
    "FusionRematDAGChecker": FusionRematDAGChecker,
    "BilinearTensorChecker": BilinearTensorChecker,
    "CertifiedPolyApproxChecker": CertifiedPolyApproxChecker,
    "QuantizedLinearChecker": QuantizedLinearChecker,
    "DynamicMaskCoverChecker": DynamicMaskCoverChecker,
}

RACE_TO_CHECKER_FAMILY: dict[str, str] = {}
for _name, _cls in CHECKER_FAMILIES.items():
    for _rid in sorted(_cls.SUPPORTED_RACES):
        RACE_TO_CHECKER_FAMILY.setdefault(_rid, _name)

__all__ = [
    "CHECKER_FAMILIES",
    "ALL_CHECKER_FAMILIES",
    "RACE_TO_CHECKER_FAMILY",
    "CheckerResult",
    "CheckerValidationError",
    "parse_strict_json_bytes",
    "PermutationCacheCase",
    "PermutationCacheChecker",
    "simulate_lru_misses",
    "compute_reordering_cost",
    "validate_permutation",
    "ComparatorCase",
    "ComparatorNetworkChecker",
    "apply_network_bool",
    "apply_network_tagged_desc",
    "check_topk_01_exhaustive",
    "check_merge_topk_01",
    "check_median_01_exhaustive",
    "extract_max_net",
    "verify_and_flatten_topk_cert",
    "LinearDAGCase",
    "PolyEvalCase",
    "ArithmeticCircuitChecker",
    "ShortestPathCase",
    "EditDistanceCase",
    "GraphDPChecker",
    "GroupedPackingCase",
    "MaskTileCase",
    "ExactTilingScheduleChecker",
    "TILE_PLAN_UNPROVED_OBLIGATIONS",
    "BitwiseCircuitCase",
    "BitwiseCircuitChecker",
    "compute_input_truth_tables",
    "evaluate_bit_dag",
    "TropicalCircuitCase",
    "TropicalCircuitChecker",
    "evaluate_tropical_dag_symbolic",
    "MemNodeSpec",
    "MemoryScheduleCase",
    "MemoryScheduleChecker",
    "simulate_mem_schedule",
    "FusionNodeSpec",
    "FusionRematDAGCase",
    "FusionRematDAGChecker",
    "simulate_fusion_remat_dag",
    "BilinTensorEntry",
    "BilinTerm",
    "BilinearTensorCase",
    "BilinearTensorChecker",
    "check_bilinear_tensor",
    "compute_bilinear_add_ops",
    "PolyApproxCase",
    "CertifiedPolyApproxChecker",
    "build_covering_intervals",
    "step_matmuls",
    "total_matmuls",
    "QuantizedLinearCase",
    "QuantizedLinearChecker",
    "simulate_quant_linear_dag",
    "DynamicMaskCoverCase",
    "DynamicMaskCoverChecker",
    "MaskTileSpec",
    "mask_pred",
    "active_cells",
    "compute_tile_cost",
    "check_dynamic_mask_cover",
]
