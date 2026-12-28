# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Draft ML integration pilots (ML01, ML02, ML28, ML39) in pure Python stdlib.

All pilots are strictly `draft_pilot` (`official_race_id: None`) with exact
float64 references, duality-gap / finite-difference / causal / memory checks,
negative tests, and reproducible JSON receipts.
"""

from .ml01_linear_svm import (
    ML01_CASES,
    ML01_LARGER_DRAFT_SPECS,
    run_ml01_pilot,
    solve_ml01_linear_svm,
    verify_ml01_result,
)
from .ml02_kernel_svm_smo import (
    ML02_CASES,
    ML02_LARGER_DRAFT_SPECS,
    run_ml02_pilot,
    solve_ml02_smo,
    verify_ml02_result,
)
from .ml28_decoder_block import (
    ML28_CASES,
    ML28_LARGER_DRAFT_SPECS,
    run_ml28_forward_backward,
    run_ml28_pilot,
    verify_ml28_result,
)
from .ml39_moe_training import (
    ML39_CASES,
    ML39_LARGER_DRAFT_SPECS,
    run_ml39_forward_backward,
    run_ml39_pilot,
    verify_ml39_result,
)

__all__ = [
    "ML01_CASES",
    "ML01_LARGER_DRAFT_SPECS",
    "ML02_CASES",
    "ML02_LARGER_DRAFT_SPECS",
    "ML28_CASES",
    "ML28_LARGER_DRAFT_SPECS",
    "ML39_CASES",
    "ML39_LARGER_DRAFT_SPECS",
    "run_ml01_pilot",
    "run_ml02_pilot",
    "run_ml28_forward_backward",
    "run_ml28_pilot",
    "run_ml39_forward_backward",
    "run_ml39_pilot",
    "solve_ml01_linear_svm",
    "solve_ml02_smo",
    "verify_ml01_result",
    "verify_ml02_result",
    "verify_ml28_result",
    "verify_ml39_result",
]
