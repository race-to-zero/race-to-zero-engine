# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Problem registry loading, invariant validation, and tutorial scoring.

Exports are loaded lazily (PEP 562) so ``python3 -m challenges.registry.validator``
executes without triggering runpy's eager-import RuntimeWarning.
"""

from __future__ import annotations

from importlib import import_module
from typing import Any

__all__ = [
    "DEFAULT_PROBLEMS_PATH",
    "DEFAULT_SCHEMAS_DIR",
    "DEFAULT_SPECS_DIR",
    "EXPECTED_COUNTS",
    "MAX_PLAN_BYTES",
    "MAX_PLAN_DEPTH",
    "MAX_REGISTRY_BYTES",
    "MAX_REGISTRY_DEPTH",
    "TUTORIAL_IDS",
    "ValidationError",
    "check_json_nesting_depth",
    "load_json_strict",
    "load_registry",
    "score_demo_causal",
    "score_demo_spmv",
    "score_demo_ternary",
    "score_plan",
    "validate_against_schema",
    "validate_all_schemas",
    "validate_all_specs",
    "validate_plan_envelope",
    "validate_registry",
    "validate_schema_document",
]

_EXPORT_SET = frozenset(__all__)


def __getattr__(name: str) -> Any:
    if name in _EXPORT_SET:
        mod = import_module(".validator", __name__)
        value = getattr(mod, name)
        globals()[name] = value
        return value
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(list(globals().keys()) + __all__)
