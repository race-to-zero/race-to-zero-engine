# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Draft classical pilot specifications, baselines, deterministic checkers, and receipts.

All pilots are strictly `draft_pilot` (`official_race_id: None`) with zero
search-strategy restrictions and pure Python stdlib implementations.
"""

from .cl01_route_finding import (
    CL01_CASES,
    run_cl01_pilot,
    solve_cl01_astar,
    solve_cl01_dijkstra,
    verify_cl01_result,
)
from .cl07_kmeans import (
    CL07_CASES,
    run_cl07_pilot,
    solve_cl07_elkan,
    solve_cl07_lloyd,
    verify_cl07_result,
)
from .cl13_stable_sort import (
    CL13_CASES,
    run_cl13_pilot,
    sort_cl13_merge_stable,
    sort_cl13_radix_stable,
    verify_cl13_result,
)
from .cl19_edit_distance import (
    CL19_CASES,
    run_cl19_pilot,
    solve_cl19_myers64,
    solve_cl19_wagner_fischer,
    verify_cl19_result,
)

__all__ = [
    "CL01_CASES",
    "CL07_CASES",
    "CL13_CASES",
    "CL19_CASES",
    "run_cl01_pilot",
    "run_cl07_pilot",
    "run_cl13_pilot",
    "run_cl19_pilot",
    "solve_cl01_astar",
    "solve_cl01_dijkstra",
    "solve_cl07_elkan",
    "solve_cl07_lloyd",
    "solve_cl19_myers64",
    "solve_cl19_wagner_fischer",
    "sort_cl13_merge_stable",
    "sort_cl13_radix_stable",
    "verify_cl01_result",
    "verify_cl07_result",
    "verify_cl13_result",
    "verify_cl19_result",
]
