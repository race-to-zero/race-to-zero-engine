# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Shared strict JSON validation and result types for the 5 reusable checker families."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
from typing import Any


class CheckerValidationError(ValueError):
    """Raised when a candidate plan fails strict bounded schema or type checks."""


@dataclass(frozen=True)
class CheckerResult:
    """Structured result emitted by any reusable Race to Zero checker family."""

    family: str
    race_id: str
    case_id: str
    valid: bool
    cost: int | None
    cost_unit: str
    lean_module: str | None
    lean_theorem: str | None
    scope: str = "exact_mathematical_contract"
    proves_fp_kernel_correctness: bool = False
    unproved_obligations: tuple[str, ...] = ()
    error: str | None = None
    details: dict[str, Any] = field(default_factory=dict)


def require_strict_int(val: Any, label: str, *, min_value: int | None = None, max_value: int | None = None) -> int:
    """Require an exact Python `int` (rejecting `bool`, `float`, `str`, `None`)."""
    if type(val) is not int:
        raise CheckerValidationError(f"{label} must be an exact int (got {type(val).__name__}).")
    if min_value is not None and val < min_value:
        raise CheckerValidationError(f"{label}={val} < min {min_value}.")
    if max_value is not None and val > max_value:
        raise CheckerValidationError(f"{label}={val} > max {max_value}.")
    return val


def require_strict_bool(val: Any, label: str) -> bool:
    if type(val) is not bool:
        raise CheckerValidationError(f"{label} must be a strict bool (got {type(val).__name__}).")
    return val


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise CheckerValidationError(f"Duplicate JSON key: {k!r}.")
        out[k] = v
    return out


def _reject_constant(token: str) -> Any:
    raise CheckerValidationError(f"Non-finite JSON numeric constant rejected: {token!r}.")


def _check_depth(obj: Any, max_depth: int, cur: int = 0) -> None:
    if cur > max_depth:
        raise CheckerValidationError(f"JSON nesting exceeds max depth {max_depth}.")
    if isinstance(obj, dict):
        for v in obj.values():
            _check_depth(v, max_depth, cur + 1)
    elif isinstance(obj, list):
        for v in obj:
            _check_depth(v, max_depth, cur + 1)


def parse_strict_json_bytes(
    raw: bytes,
    *,
    max_bytes: int = 131_072,
    max_depth: int = 12,
) -> Any:
    """Parse bounded JSON rejecting duplicate keys, NaN/Infinity, and excess depth."""
    if not isinstance(raw, (bytes, bytearray)):
        raise CheckerValidationError("Input payload must be bytes.")
    if len(raw) > max_bytes:
        raise CheckerValidationError(f"Payload size {len(raw)} exceeds cap {max_bytes} bytes.")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CheckerValidationError(f"Invalid UTF-8 payload: {exc}") from exc
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys_hook,
            parse_constant=_reject_constant,
        )
    except CheckerValidationError:
        raise
    except json.JSONDecodeError as exc:
        raise CheckerValidationError(f"Malformed JSON: {exc}") from exc
    _check_depth(parsed, max_depth)
    return parsed
