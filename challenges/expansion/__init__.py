# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unified 120-proposal expansion map, coverage audit, and validator."""

from importlib import import_module
from typing import Any

__all__ = [
    "DEFAULT_COVERAGE_AUDIT_PATH",
    "DEFAULT_PROPOSAL_MAP_PATH",
    "EXPECTED_DUPLICATE_COUNT",
    "EXPECTED_TOTAL_PROPOSAL_IDS",
    "EXPECTED_UNIQUE_CANONICAL_COUNT",
    "load_coverage_audit",
    "load_proposal_map",
    "validate_coverage_audit",
    "validate_proposal_map",
]

_EXPORTS = frozenset(__all__)


def __getattr__(name: str) -> Any:
    if name in _EXPORTS:
        mod = import_module(".validator", __name__)
        val = getattr(mod, name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
