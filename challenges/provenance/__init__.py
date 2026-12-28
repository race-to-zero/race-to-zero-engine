# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Licence and provenance audit loader & validator package (lazy imports for clean -m CLI)."""

from __future__ import annotations

from typing import Any

__all__ = [
    "DEFAULT_PROVENANCE_PATH",
    "assert_no_uncleared_sources_in_production",
    "load_provenance",
    "validate_provenance",
]


def __getattr__(name: str) -> Any:
    if name in __all__:
        from challenges.provenance import validator

        return getattr(validator, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
