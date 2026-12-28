# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Five reusable CPU-verifiable checker families backed by pure core Lean 4.14.0."""

from __future__ import annotations

from .arithmetic_circuit import ArithmeticCircuitChecker, LinearDAGCase, PolyEvalCase
from .base import CheckerResult, CheckerValidationError, parse_strict_json_bytes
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
from .exact_tiling_schedule import (
    TILE_PLAN_UNPROVED_OBLIGATIONS,
    ExactTilingScheduleChecker,
    GroupedPackingCase,
    MaskTileCase,
)
from .graph_dp import EditDistanceCase, GraphDPChecker, ShortestPathCase
from .permutation_cache import (
    PermutationCacheCase,
    PermutationCacheChecker,
    compute_reordering_cost,
    simulate_lru_misses,
    validate_permutation,
)

CHECKER_FAMILIES: dict[str, type] = {
    "PermutationCacheChecker": PermutationCacheChecker,
    "ComparatorNetworkChecker": ComparatorNetworkChecker,
    "ArithmeticCircuitChecker": ArithmeticCircuitChecker,
    "GraphDPChecker": GraphDPChecker,
    "ExactTilingScheduleChecker": ExactTilingScheduleChecker,
}

RACE_TO_CHECKER_FAMILY: dict[str, str] = {}
for _name, _cls in CHECKER_FAMILIES.items():
    for _rid in sorted(_cls.SUPPORTED_RACES):
        RACE_TO_CHECKER_FAMILY.setdefault(_rid, _name)

__all__ = [
    "CHECKER_FAMILIES",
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
]
