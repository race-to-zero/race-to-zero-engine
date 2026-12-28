# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Curated classical algorithm draft backlog, aliases, and search utilities."""

from importlib import import_module
from typing import Any

__all__ = [
    "DEFAULT_ALIASES_PATH",
    "DEFAULT_BACKLOG_PATH",
    "EXPECTED_AREA_COUNT",
    "EXPECTED_PILOT_IDS",
    "EXPECTED_PROPOSAL_COUNT",
    "EXPECTED_RESEARCH_QUEUE_IDS",
    "load_aliases",
    "load_backlog",
    "search_catalogue",
    "validate_aliases",
    "validate_backlog",
]

_EXPORT_SET = frozenset(__all__)


def __getattr__(name: str) -> Any:
    if name in _EXPORT_SET:
        mod = import_module(".validator", __name__)
        val = getattr(mod, name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
