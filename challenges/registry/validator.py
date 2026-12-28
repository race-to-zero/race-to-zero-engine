# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Strict stdlib JSON validator, registry checker, and tutorial scorers.

Zero third-party dependencies. Fails closed on duplicate keys, NaN/Infinity,
invalid UTF-8, excessive byte size, excessive nesting depth, external $ref
pointers, unknown fields, and out-of-bounds indices.

Supported JSON Schema (Draft 2020-12) validation subset:
  $ref (local "#/" pointers only), $defs, type, const, enum,
  properties, required, additionalProperties, minProperties, maxProperties,
  items, prefixItems, minItems, maxItems, uniqueItems,
  minimum, maximum, exclusiveMinimum, exclusiveMaximum, multipleOf,
  minLength, maxLength, pattern, allOf, anyOf, oneOf, not, if/then/else.
Format keywords are treated as Draft 2020-12 annotations (not asserted).
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
import math
from pathlib import Path
import re
import sys
from typing import Any

REGISTRY_DIR = Path(__file__).resolve().parent
CHALLENGES_DIR = REGISTRY_DIR.parent
DEFAULT_PROBLEMS_PATH = REGISTRY_DIR / "problems.json"
DEFAULT_SCHEMAS_DIR = CHALLENGES_DIR / "schemas"
DEFAULT_SPECS_DIR = CHALLENGES_DIR / "specs"

MAX_REGISTRY_BYTES = 1_048_576  # 1 MiB (upstream problems.json is 175,835 bytes)
MAX_REGISTRY_DEPTH = 16  # upstream problems.json max depth is 7
MAX_PLAN_BYTES = 65_536  # 64 KiB cap for untrusted plans/envelopes
MAX_PLAN_DEPTH = 12
MAX_SCHEMA_BYTES = 262_144  # 256 KiB cap for local schema/spec JSON
MAX_SCHEMA_DEPTH = 24
MAX_REF_DEPTH = 32

EXPECTED_SCHEMA_VERSION = "rtz-proposals-v2"
DRAFT_2020_12_META = "https://json-schema.org/draft/2020-12/schema"

EXPECTED_TOP_LEVEL_KEYS = frozenset(
    {
        "schema_version",
        "title",
        "mission",
        "status",
        "rules",
        "queue",
        "tutorials",
        "families",
        "submission_policy",
        "provenance",
        "references",
    }
)

EXPECTED_FAMILY_KEYS = frozenset(
    {
        "id",
        "title",
        "family",
        "phase",
        "cases",
        "task",
        "required_result",
        "proposed_work_unit",
        "publication",
        "record_enabled",
        "dispatch_enabled",
        "domain",
        "reference_ids",
    }
)

TUTORIAL_IDS = frozenset({"demo-causal", "demo-ternary", "demo-spmv"})

EXPECTED_COUNTS: dict[str, int] = {
    "families": 144,
    "collections": 20,
    "machine_learning": 100,
    "general_computing": 44,
    "cases": 433,
    "tutorials": 3,
    "open_races": 0,
    "dispatched_races": 0,
}

# Constants for the three frozen unranked tutorials
DEMO_SPMV_NUM_ROWS = 8
DEMO_SPMV_CACHE_CAPACITY = 3
DEMO_CAUSAL_NUM_ROWS = 512
DEMO_CAUSAL_MAX_BANDS = 12
DEMO_CAUSAL_ALLOWED_HEIGHTS = frozenset({16, 32, 64})
DEMO_TERNARY_NUM_INPUTS = 32
DEMO_TERNARY_NUM_OUTPUTS = 16
DEMO_TERNARY_MAX_OPS = 96

# Maps tutorial race_id -> schema filename inside challenges/schemas/
TUTORIAL_SCHEMA_FILES: dict[str, str] = {
    "demo-spmv": "demo-spmv.schema.json",
    "demo-causal": "demo-causal.schema.json",
    "demo-ternary": "demo-ternary.schema.json",
}

_VALID_JSON_SCHEMA_TYPES = frozenset(
    {"object", "array", "string", "number", "integer", "boolean", "null"}
)


class ValidationError(ValueError):
    """Raised when registry data, schema input, or a candidate plan fails validation."""


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_json_number(value: Any) -> bool:
    if isinstance(value, bool):
        return False
    if isinstance(value, int):
        return True
    if isinstance(value, float):
        return math.isfinite(value)
    return False


def _json_equal(left: Any, right: Any) -> bool:
    """Strict JSON value equality where booleans never equal integers."""
    if isinstance(left, bool) or isinstance(right, bool):
        return type(left) is type(right) and left == right
    if _is_json_number(left) and _is_json_number(right):
        return left == right
    if type(left) is not type(right):
        return False
    if isinstance(left, list):
        return len(left) == len(right) and all(
            _json_equal(a, b) for a, b in zip(left, right)
        )
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(
            _json_equal(left[k], right[k]) for k in left
        )
    return left == right


def check_json_nesting_depth(text: str, max_depth: int) -> int:
    """Iteratively measure max container nesting depth outside JSON strings.

    Prevents Python RecursionError on hostile deeply nested inputs.
    Raises ValidationError if container depth exceeds max_depth.
    """
    if max_depth < 1:
        raise ValidationError(f"max_depth must be >= 1, got {max_depth}")

    depth = 0
    observed_max = 0
    in_string = False
    escaped = False

    for ch in text:
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            continue

        if ch == '"':
            in_string = True
        elif ch == "{" or ch == "[":
            depth += 1
            if depth > observed_max:
                observed_max = depth
            if depth > max_depth:
                raise ValidationError(
                    f"JSON nesting depth exceeds maximum of {max_depth}"
                )
        elif ch == "}" or ch == "]":
            if depth > 0:
                depth -= 1

    return observed_max


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValidationError(f"Duplicate JSON object key: {key!r}")
        obj[key] = value
    return obj


def _reject_non_finite_constant(token: str) -> Any:
    raise ValidationError(f"Non-standard JSON numeric constant rejected: {token}")


def load_json_strict(
    source: Path | str | bytes,
    *,
    max_bytes: int = MAX_REGISTRY_BYTES,
    max_depth: int = MAX_REGISTRY_DEPTH,
) -> Any:
    """Load JSON strictly with byte limit, UTF-8 check, depth check, and duplicate-key rejection."""
    if isinstance(source, bytes):
        raw = source
        label = "<bytes>"
    else:
        path = Path(source)
        label = str(path)
        if not path.is_file():
            raise ValidationError(f"JSON file not found: {label}")
        size = path.stat().st_size
        if size > max_bytes:
            raise ValidationError(
                f"{label} exceeds byte limit ({size} > {max_bytes})"
            )
        raw = path.read_bytes()

    if len(raw) > max_bytes:
        raise ValidationError(
            f"{label} exceeds byte limit ({len(raw)} > {max_bytes})"
        )
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValidationError(f"{label} contains a UTF-8 BOM, which is rejected")

    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValidationError(f"{label} is not valid UTF-8: {exc}") from exc

    check_json_nesting_depth(text, max_depth)

    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_non_finite_constant,
        )
    except ValidationError:
        raise
    except (json.JSONDecodeError, RecursionError) as exc:
        raise ValidationError(f"Invalid JSON in {label}: {exc}") from exc


def load_registry(path: Path | str = DEFAULT_PROBLEMS_PATH) -> dict[str, Any]:
    """Load the problem registry strictly."""
    data = load_json_strict(
        path, max_bytes=MAX_REGISTRY_BYTES, max_depth=MAX_REGISTRY_DEPTH
    )
    if not isinstance(data, dict):
        raise ValidationError("Registry root must be a JSON object")
    return data


def _get_tutorial_entry(
    tutorial_id: str, registry: dict[str, Any] | None = None
) -> dict[str, Any]:
    source = load_registry() if registry is None else registry
    tutorials = source.get("tutorials")
    if not isinstance(tutorials, list):
        raise ValidationError("Registry 'tutorials' must be a list")
    for item in tutorials:
        if isinstance(item, dict) and item.get("id") == tutorial_id:
            return item
    raise ValidationError(f"Tutorial {tutorial_id!r} not found in registry")


def score_demo_spmv(
    plan: Any,
    *,
    block_columns_by_row: list[list[int]] | None = None,
    cache_capacity: int = DEMO_SPMV_CACHE_CAPACITY,
) -> dict[str, Any]:
    """Score a demo-spmv (N03-1) row permutation under an empty 3-block LRU cache.

    Accepts either a raw list of 8 row indices or {"order": [...]}.
    Returns {"cost": int, "per_row_misses": list[int], "trace": list[dict]}.
    """
    if isinstance(plan, dict):
        if set(plan.keys()) != {"order"}:
            raise ValidationError(
                f"demo-spmv plan object must have exact key {{'order'}}, got {sorted(plan.keys())!r}"
            )
        order = plan["order"]
    else:
        order = plan

    if not isinstance(order, list):
        raise ValidationError("demo-spmv plan must be a list of 8 row indices 0..7")

    if len(order) != DEMO_SPMV_NUM_ROWS:
        raise ValidationError(
            f"demo-spmv plan must have length {DEMO_SPMV_NUM_ROWS}, got {len(order)}"
        )

    for idx, row in enumerate(order):
        if not _is_strict_int(row):
            raise ValidationError(
                f"demo-spmv row at position {idx} must be an integer, got {row!r}"
            )
        if row < 0 or row >= DEMO_SPMV_NUM_ROWS:
            raise ValidationError(
                f"demo-spmv row index out of bounds at position {idx}: {row} (expected 0..{DEMO_SPMV_NUM_ROWS - 1})"
            )

    counts = Counter(order)
    expected_set = set(range(DEMO_SPMV_NUM_ROWS))
    duplicates = sorted(k for k, c in counts.items() if c > 1)
    missing = sorted(expected_set - set(counts.keys()))
    if duplicates or missing:
        parts = []
        if duplicates:
            parts.append(f"repeated {duplicates}")
        if missing:
            parts.append(f"missing {missing}")
        raise ValidationError(
            f"demo-spmv plan must be a permutation of 0..{DEMO_SPMV_NUM_ROWS - 1}: "
            + ", ".join(parts)
        )

    if not _is_strict_int(cache_capacity) or cache_capacity < 1:
        raise ValidationError(f"cache_capacity must be a positive int, got {cache_capacity!r}")

    if block_columns_by_row is None:
        entry = _get_tutorial_entry("demo-spmv")
        block_columns_by_row = entry.get("block_columns_by_row")

    if (
        not isinstance(block_columns_by_row, list)
        or len(block_columns_by_row) != DEMO_SPMV_NUM_ROWS
    ):
        raise ValidationError("demo-spmv block_columns_by_row must contain 8 rows")

    cache: list[int] = []  # index 0 = LRU, index -1 = MRU
    total_misses = 0
    per_row_misses: list[int] = []
    trace: list[dict[str, Any]] = []
    step = 0

    for row in order:
        blocks = block_columns_by_row[row]
        if not isinstance(blocks, list) or not all(_is_strict_int(b) for b in blocks):
            raise ValidationError(f"Invalid block list for row {row}")
        row_misses = 0
        for block in blocks:
            evicted: int | None = None
            if block in cache:
                hit = True
                cache.remove(block)
                cache.append(block)
            else:
                hit = False
                row_misses += 1
                total_misses += 1
                if len(cache) >= cache_capacity:
                    evicted = cache.pop(0)
                cache.append(block)
            trace.append(
                {
                    "step": step,
                    "row": row,
                    "block": block,
                    "hit": hit,
                    "evicted": evicted,
                    "cache_after": list(cache),
                }
            )
            step += 1
        per_row_misses.append(row_misses)

    return {
        "cost": total_misses,
        "per_row_misses": per_row_misses,
        "trace": trace,
    }


def score_demo_causal(plan: Any) -> dict[str, Any]:
    """Score a demo-causal (A01-1 forward slots only) band height partition.

    Accepts either a raw list of heights or {"heights": [...]}.
    Returns {"cost": int, "bands": list[dict]}.
    """
    if isinstance(plan, dict):
        if set(plan.keys()) != {"heights"}:
            raise ValidationError(
                f"demo-causal plan object must have exact key {{'heights'}}, got {sorted(plan.keys())!r}"
            )
        heights = plan["heights"]
    else:
        heights = plan

    if not isinstance(heights, list):
        raise ValidationError("demo-causal plan must be a list of band heights")

    if len(heights) == 0:
        raise ValidationError("demo-causal plan must contain at least 1 band")

    if len(heights) > DEMO_CAUSAL_MAX_BANDS:
        raise ValidationError(
            f"demo-causal plan has {len(heights)} bands, exceeding maximum of {DEMO_CAUSAL_MAX_BANDS}"
        )

    for idx, h in enumerate(heights):
        if not _is_strict_int(h):
            raise ValidationError(
                f"demo-causal band height at index {idx} must be an integer, got {h!r}"
            )
        if h not in DEMO_CAUSAL_ALLOWED_HEIGHTS:
            raise ValidationError(
                f"demo-causal band height {h} at index {idx} is not allowed; "
                f"must be one of {sorted(DEMO_CAUSAL_ALLOWED_HEIGHTS)}"
            )

    total_rows = sum(heights)
    if total_rows < DEMO_CAUSAL_NUM_ROWS:
        missing = DEMO_CAUSAL_NUM_ROWS - total_rows
        raise ValidationError(
            f"Missing {missing} rows (got {total_rows}, expected {DEMO_CAUSAL_NUM_ROWS})"
        )
    if total_rows > DEMO_CAUSAL_NUM_ROWS:
        extra = total_rows - DEMO_CAUSAL_NUM_ROWS
        raise ValidationError(
            f"Exceeds {DEMO_CAUSAL_NUM_ROWS} rows by {extra} (got {total_rows})"
        )

    bands: list[dict[str, int]] = []
    start_row = 0
    total_slots = 0
    for idx, h in enumerate(heights):
        end_row = start_row + h
        slots = h * end_row
        bands.append(
            {
                "index": idx,
                "start_row": start_row,
                "end_row": end_row,
                "height": h,
                "slots": slots,
            }
        )
        total_slots += slots
        start_row = end_row

    return {"cost": total_slots, "bands": bands}


def score_demo_ternary(
    plan: Any, *, matrix_w: list[list[int]] | None = None
) -> dict[str, Any]:
    """Score a demo-ternary (M03-1) exact-integer add/sub DAG program symbolically.

    Requires exact keys {"ops", "out"} and arbitrary-precision Python integer
    coefficient propagation matching matrix W row-for-row.
    """
    if not isinstance(plan, dict):
        raise ValidationError("demo-ternary plan must be a JSON object with keys {'ops', 'out'}")

    if set(plan.keys()) != {"ops", "out"}:
        raise ValidationError(
            f"demo-ternary plan must have exact keys ['ops', 'out'], got {sorted(plan.keys())!r}"
        )

    ops = plan["ops"]
    out = plan["out"]

    if not isinstance(ops, list):
        raise ValidationError("demo-ternary 'ops' must be a list")
    if len(ops) > DEMO_TERNARY_MAX_OPS:
        raise ValidationError(
            f"demo-ternary 'ops' length {len(ops)} exceeds maximum of {DEMO_TERNARY_MAX_OPS}"
        )

    if matrix_w is None:
        entry = _get_tutorial_entry("demo-ternary")
        matrix_w = entry.get("W")

    if (
        not isinstance(matrix_w, list)
        or len(matrix_w) != DEMO_TERNARY_NUM_OUTPUTS
        or not all(
            isinstance(row, list)
            and len(row) == DEMO_TERNARY_NUM_INPUTS
            and all(_is_strict_int(v) for v in row)
            for row in matrix_w
        )
    ):
        raise ValidationError(
            f"demo-ternary matrix W must be {DEMO_TERNARY_NUM_OUTPUTS}x{DEMO_TERNARY_NUM_INPUTS} integers"
        )

    if not isinstance(out, list) or len(out) != DEMO_TERNARY_NUM_OUTPUTS:
        raise ValidationError(
            f"demo-ternary 'out' must be a list of length {DEMO_TERNARY_NUM_OUTPUTS}"
        )

    # Basis vectors e_0 .. e_31 in exact arbitrary-precision Python int
    regs: list[list[int]] = [
        [1 if col == reg_idx else 0 for col in range(DEMO_TERNARY_NUM_INPUTS)]
        for reg_idx in range(DEMO_TERNARY_NUM_INPUTS)
    ]

    for op_idx, op in enumerate(ops):
        if not isinstance(op, list) or len(op) != 3:
            raise ValidationError(
                f"demo-ternary op {op_idx} must be a 3-element list [add|sub, left, right]"
            )
        op_kind, left, right = op
        if op_kind not in ("add", "sub") or not isinstance(op_kind, str):
            raise ValidationError(
                f"demo-ternary op {op_idx} operator must be 'add' or 'sub', got {op_kind!r}"
            )
        limit = DEMO_TERNARY_NUM_INPUTS + op_idx
        if not _is_strict_int(left) or left < 0 or left >= limit:
            raise ValidationError(
                f"demo-ternary op {op_idx} left register {left!r} out of bounds (must be 0..{limit - 1})"
            )
        if not _is_strict_int(right) or right < 0 or right >= limit:
            raise ValidationError(
                f"demo-ternary op {op_idx} right register {right!r} out of bounds (must be 0..{limit - 1})"
            )

        lvec = regs[left]
        rvec = regs[right]
        if op_kind == "add":
            regs.append([a + b for a, b in zip(lvec, rvec)])
        else:
            regs.append([a - b for a, b in zip(lvec, rvec)])

    total_regs = len(regs)
    for row_idx, reg_ref in enumerate(out):
        if not _is_strict_int(reg_ref) or reg_ref < 0 or reg_ref >= total_regs:
            raise ValidationError(
                f"demo-ternary output {row_idx} register {reg_ref!r} out of bounds (must be 0..{total_regs - 1})"
            )
        if regs[reg_ref] != matrix_w[row_idx]:
            raise ValidationError(
                f"demo-ternary output {row_idx} (register {reg_ref}) does not match matrix row W[{row_idx}]"
            )

    return {
        "cost": len(ops),
        "out": list(out),
        "num_registers": total_regs,
        "rows_verified": len(matrix_w),
    }


def score_plan(
    race_id: str,
    plan: Any,
    *,
    registry: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Dispatch deterministic scoring strictly by exact tutorial race_id."""
    if not isinstance(race_id, str):
        raise ValidationError(f"race_id must be a string, got {race_id!r}")
    if race_id == "demo-spmv":
        cols = (
            _get_tutorial_entry("demo-spmv", registry)["block_columns_by_row"]
            if registry is not None
            else None
        )
        return score_demo_spmv(plan, block_columns_by_row=cols)
    if race_id == "demo-causal":
        return score_demo_causal(plan)
    if race_id == "demo-ternary":
        matrix_w = (
            _get_tutorial_entry("demo-ternary", registry)["W"]
            if registry is not None
            else None
        )
        return score_demo_ternary(plan, matrix_w=matrix_w)
    raise ValidationError(
        f"No active deterministic scorer for race_id {race_id!r}; only tutorials {sorted(TUTORIAL_IDS)} are scorable"
    )


def _resolve_local_pointer(root: dict[str, Any], pointer: str) -> Any:
    if not pointer.startswith("#/"):
        raise ValidationError(
            f"Only local JSON pointer '$ref' starting with '#/' is allowed, got {pointer!r}"
        )
    parts = pointer[2:].split("/")
    current: Any = root
    for raw_part in parts:
        part = raw_part.replace("~1", "/").replace("~0", "~")
        if isinstance(current, dict) and part in current:
            current = current[part]
        elif isinstance(current, list):
            try:
                idx = int(part)
            except ValueError as exc:
                raise ValidationError(f"Unresolvable JSON pointer {pointer!r}") from exc
            if idx < 0 or idx >= len(current):
                raise ValidationError(f"Unresolvable JSON pointer {pointer!r}")
            current = current[idx]
        else:
            raise ValidationError(f"Unresolvable JSON pointer {pointer!r}")
    return current


def _matches_type(value: Any, expected_type: str) -> bool:
    if expected_type == "object":
        return isinstance(value, dict)
    if expected_type == "array":
        return isinstance(value, list)
    if expected_type == "string":
        return isinstance(value, str)
    if expected_type == "integer":
        return _is_strict_int(value)
    if expected_type == "number":
        return _is_json_number(value)
    if expected_type == "boolean":
        return isinstance(value, bool)
    if expected_type == "null":
        return value is None
    raise ValidationError(f"Unsupported JSON Schema type {expected_type!r}")


def _collect_schema_errors(
    instance: Any,
    schema: Any,
    *,
    root_schema: dict[str, Any],
    path: str,
    ref_depth: int,
) -> list[str]:
    if isinstance(schema, bool):
        return [] if schema else [f"{path}: value rejected by false schema"]
    if not isinstance(schema, dict):
        raise ValidationError(f"{path}: schema node must be an object or boolean")

    errors: list[str] = []

    if "$ref" in schema:
        if ref_depth >= MAX_REF_DEPTH:
            raise ValidationError(f"{path}: '$ref' resolution exceeded max depth {MAX_REF_DEPTH}")
        ref = schema["$ref"]
        if not isinstance(ref, str):
            raise ValidationError(f"{path}: '$ref' must be a string")
        target = _resolve_local_pointer(root_schema, ref)
        errors.extend(
            _collect_schema_errors(
                instance,
                target,
                root_schema=root_schema,
                path=path,
                ref_depth=ref_depth + 1,
            )
        )

    if "const" in schema and not _json_equal(instance, schema["const"]):
        errors.append(f"{path}: expected const {schema['const']!r}, got {instance!r}")

    if "enum" in schema:
        enum_vals = schema["enum"]
        if not isinstance(enum_vals, list):
            raise ValidationError(f"{path}: 'enum' must be a list")
        if not any(_json_equal(instance, v) for v in enum_vals):
            errors.append(f"{path}: value {instance!r} not in enum {enum_vals!r}")

    if "type" in schema:
        declared = schema["type"]
        if isinstance(declared, str):
            ok = _matches_type(instance, declared)
            desc = declared
        elif isinstance(declared, list) and all(isinstance(t, str) for t in declared):
            ok = any(_matches_type(instance, t) for t in declared)
            desc = "|".join(declared)
        else:
            raise ValidationError(f"{path}: invalid 'type' keyword {declared!r}")
        if not ok:
            errors.append(f"{path}: expected type {desc}, got {type(instance).__name__}")
            return errors

    if "allOf" in schema:
        for idx, sub in enumerate(schema["allOf"]):
            errors.extend(
                _collect_schema_errors(
                    instance,
                    sub,
                    root_schema=root_schema,
                    path=f"{path}<allOf[{idx}]>",
                    ref_depth=ref_depth,
                )
            )

    if "anyOf" in schema:
        if not any(
            not _collect_schema_errors(
                instance, sub, root_schema=root_schema, path=path, ref_depth=ref_depth
            )
            for sub in schema["anyOf"]
        ):
            errors.append(f"{path}: value did not match any schema in 'anyOf'")

    if "oneOf" in schema:
        matches = sum(
            1
            for sub in schema["oneOf"]
            if not _collect_schema_errors(
                instance, sub, root_schema=root_schema, path=path, ref_depth=ref_depth
            )
        )
        if matches != 1:
            errors.append(f"{path}: expected exactly 1 match in 'oneOf', got {matches}")

    if "not" in schema:
        if not _collect_schema_errors(
            instance, schema["not"], root_schema=root_schema, path=path, ref_depth=ref_depth
        ):
            errors.append(f"{path}: value must not match 'not' schema")

    if "if" in schema:
        cond_ok = not _collect_schema_errors(
            instance, schema["if"], root_schema=root_schema, path=path, ref_depth=ref_depth
        )
        if cond_ok and "then" in schema:
            errors.extend(
                _collect_schema_errors(
                    instance,
                    schema["then"],
                    root_schema=root_schema,
                    path=path,
                    ref_depth=ref_depth,
                )
            )
        elif not cond_ok and "else" in schema:
            errors.extend(
                _collect_schema_errors(
                    instance,
                    schema["else"],
                    root_schema=root_schema,
                    path=path,
                    ref_depth=ref_depth,
                )
            )

    if isinstance(instance, str):
        if "minLength" in schema and len(instance) < schema["minLength"]:
            errors.append(f"{path}: string length {len(instance)} < minLength {schema['minLength']}")
        if "maxLength" in schema and len(instance) > schema["maxLength"]:
            errors.append(f"{path}: string length {len(instance)} > maxLength {schema['maxLength']}")
        if "pattern" in schema and re.search(schema["pattern"], instance) is None:
            errors.append(f"{path}: string {instance!r} does not match pattern {schema['pattern']!r}")

    if _is_json_number(instance):
        if "minimum" in schema and instance < schema["minimum"]:
            errors.append(f"{path}: value {instance} < minimum {schema['minimum']}")
        if "maximum" in schema and instance > schema["maximum"]:
            errors.append(f"{path}: value {instance} > maximum {schema['maximum']}")
        if "exclusiveMinimum" in schema and instance <= schema["exclusiveMinimum"]:
            errors.append(
                f"{path}: value {instance} <= exclusiveMinimum {schema['exclusiveMinimum']}"
            )
        if "exclusiveMaximum" in schema and instance >= schema["exclusiveMaximum"]:
            errors.append(
                f"{path}: value {instance} >= exclusiveMaximum {schema['exclusiveMaximum']}"
            )
        if "multipleOf" in schema:
            mult = schema["multipleOf"]
            if not _is_json_number(mult) or mult <= 0:
                raise ValidationError(f"{path}: invalid multipleOf {mult!r}")
            if _is_strict_int(instance) and _is_strict_int(mult):
                if instance % mult != 0:
                    errors.append(f"{path}: value {instance} is not a multipleOf {mult}")
            else:
                q = instance / mult
                if not math.isclose(q, round(q), rel_tol=0.0, abs_tol=1e-12):
                    errors.append(f"{path}: value {instance} is not a multipleOf {mult}")

    if isinstance(instance, list):
        if "minItems" in schema and len(instance) < schema["minItems"]:
            errors.append(f"{path}: array length {len(instance)} < minItems {schema['minItems']}")
        if "maxItems" in schema and len(instance) > schema["maxItems"]:
            errors.append(f"{path}: array length {len(instance)} > maxItems {schema['maxItems']}")
        if schema.get("uniqueItems") is True:
            for i in range(len(instance)):
                for j in range(i + 1, len(instance)):
                    if _json_equal(instance[i], instance[j]):
                        errors.append(
                            f"{path}: duplicate item {instance[j]!r} at indices {i} and {j}"
                        )
                        break
        prefix_len = 0
        if "prefixItems" in schema:
            prefix = schema["prefixItems"]
            prefix_len = len(prefix)
            for idx, sub_schema in enumerate(prefix):
                if idx < len(instance):
                    errors.extend(
                        _collect_schema_errors(
                            instance[idx],
                            sub_schema,
                            root_schema=root_schema,
                            path=f"{path}[{idx}]",
                            ref_depth=ref_depth,
                        )
                    )
        if "items" in schema:
            items_schema = schema["items"]
            for idx in range(prefix_len, len(instance)):
                errors.extend(
                    _collect_schema_errors(
                        instance[idx],
                        items_schema,
                        root_schema=root_schema,
                        path=f"{path}[{idx}]",
                        ref_depth=ref_depth,
                    )
                )

    if isinstance(instance, dict):
        props = schema.get("properties", {})
        if not isinstance(props, dict):
            raise ValidationError(f"{path}: 'properties' must be an object")
        req = schema.get("required", [])
        for key in req:
            if key not in instance:
                errors.append(f"{path}: missing required property {key!r}")
        if "minProperties" in schema and len(instance) < schema["minProperties"]:
            errors.append(
                f"{path}: property count {len(instance)} < minProperties {schema['minProperties']}"
            )
        if "maxProperties" in schema and len(instance) > schema["maxProperties"]:
            errors.append(
                f"{path}: property count {len(instance)} > maxProperties {schema['maxProperties']}"
            )
        additional = schema.get("additionalProperties", True)
        for key, val in instance.items():
            if key in props:
                errors.extend(
                    _collect_schema_errors(
                        val,
                        props[key],
                        root_schema=root_schema,
                        path=f"{path}.{key}",
                        ref_depth=ref_depth,
                    )
                )
            elif additional is False:
                errors.append(f"{path}: unexpected additional property {key!r}")
            elif isinstance(additional, dict):
                errors.extend(
                    _collect_schema_errors(
                        val,
                        additional,
                        root_schema=root_schema,
                        path=f"{path}.{key}",
                        ref_depth=ref_depth,
                    )
                )

    return errors


def validate_against_schema(
    instance: Any,
    schema: dict[str, Any],
    *,
    root_schema: dict[str, Any] | None = None,
    path: str = "$",
) -> None:
    """Validate instance against a Draft 2020-12 JSON Schema subset; raise ValidationError on failure."""
    if not isinstance(schema, dict):
        raise ValidationError("Schema must be a JSON object")
    root = schema if root_schema is None else root_schema
    errors = _collect_schema_errors(
        instance, schema, root_schema=root, path=path, ref_depth=0
    )
    if errors:
        raise ValidationError("; ".join(errors))


def validate_schema_document(schema: Any, *, label: str = "<schema>") -> None:
    """Verify required Draft 2020-12 metadata fields on a schema document."""
    if not isinstance(schema, dict):
        raise ValidationError(f"{label}: schema root must be an object")
    if schema.get("$schema") != DRAFT_2020_12_META:
        raise ValidationError(
            f"{label}: '$schema' must be {DRAFT_2020_12_META!r}, got {schema.get('$schema')!r}"
        )
    schema_id = schema.get("$id")
    if not isinstance(schema_id, str) or not schema_id.startswith("https://"):
        raise ValidationError(f"{label}: '$id' must be an https:// URI string")
    declared_type = schema.get("type")
    if isinstance(declared_type, str):
        if declared_type not in _VALID_JSON_SCHEMA_TYPES:
            raise ValidationError(f"{label}: unknown 'type' {declared_type!r}")
    elif isinstance(declared_type, list) and declared_type and all(
        isinstance(t, str) and t in _VALID_JSON_SCHEMA_TYPES for t in declared_type
    ):
        pass
    else:
        raise ValidationError(f"{label}: missing or invalid top-level 'type'")


def validate_plan_envelope(
    envelope: Any,
    *,
    schemas_dir: Path = DEFAULT_SCHEMAS_DIR,
    registry: dict[str, Any] | None = None,
    score_tutorial: bool = True,
) -> dict[str, Any]:
    """Validate a plan envelope against plan-envelope.schema.json and race-specific checks."""
    env_schema = load_json_strict(
        schemas_dir / "plan-envelope.schema.json",
        max_bytes=MAX_SCHEMA_BYTES,
        max_depth=MAX_SCHEMA_DEPTH,
    )
    validate_against_schema(envelope, env_schema)

    race_id = envelope["race_id"]
    plan = envelope["plan"]
    if race_id in TUTORIAL_SCHEMA_FILES:
        plan_schema = load_json_strict(
            schemas_dir / TUTORIAL_SCHEMA_FILES[race_id],
            max_bytes=MAX_SCHEMA_BYTES,
            max_depth=MAX_SCHEMA_DEPTH,
        )
        validate_against_schema(plan, plan_schema, path="$.plan")
        result: dict[str, Any] = {"race_id": race_id, "schema_valid": True}
        if score_tutorial:
            result["score"] = score_plan(race_id, plan, registry=registry)
        return result

    raise ValidationError(
        f"Race {race_id!r} is not an active tutorial or approved race"
    )


def validate_registry(
    data: dict[str, Any] | None = None,
    *,
    path: Path | str = DEFAULT_PROBLEMS_PATH,
) -> dict[str, Any]:
    """Validate exact registry schema, counts, draft invariants, and tutorial checks.

    Returns a summary dictionary with exact counts and observed gaps.
    """
    registry = load_registry(path) if data is None else data
    if not isinstance(registry, dict):
        raise ValidationError("Registry root must be a JSON object")

    actual_top = set(registry.keys())
    if actual_top != EXPECTED_TOP_LEVEL_KEYS:
        missing = sorted(EXPECTED_TOP_LEVEL_KEYS - actual_top)
        extra = sorted(actual_top - EXPECTED_TOP_LEVEL_KEYS)
        raise ValidationError(
            f"Registry top-level keys mismatch: missing={missing}, extra={extra}"
        )

    if registry["schema_version"] != EXPECTED_SCHEMA_VERSION:
        raise ValidationError(
            f"Expected schema_version {EXPECTED_SCHEMA_VERSION!r}, got {registry['schema_version']!r}"
        )

    for str_key in ("title", "mission", "status", "provenance"):
        if not isinstance(registry[str_key], str) or not registry[str_key].strip():
            raise ValidationError(f"Registry key {str_key!r} must be a non-empty string")

    references = registry["references"]
    if not isinstance(references, dict) or not references:
        raise ValidationError("Registry 'references' must be a non-empty object")
    for ref_id, ref_obj in references.items():
        if not isinstance(ref_obj, dict):
            raise ValidationError(f"Reference {ref_id!r} must be an object")
        for fld in ("name", "url", "scope"):
            val = ref_obj.get(fld)
            if not isinstance(val, str) or not val.strip():
                raise ValidationError(f"Reference {ref_id!r}.{fld} must be a non-empty string")
        if not ref_obj["url"].startswith("https://"):
            raise ValidationError(f"Reference {ref_id!r}.url must start with 'https://'")

    families = registry["families"]
    if not isinstance(families, list):
        raise ValidationError("Registry 'families' must be a list")

    seen_family_ids: set[str] = set()
    seen_case_ids: set[str] = set()
    collections: Counter[str] = Counter()
    collection_domains: dict[str, set[str]] = {}
    domains: Counter[str] = Counter()
    open_races = 0
    dispatched_races = 0
    total_cases = 0
    null_work_unit_families: list[str] = []
    launch_benchmark_families: list[str] = []
    families_without_3_cases: dict[str, int] = {}

    for idx, fam in enumerate(families):
        if not isinstance(fam, dict):
            raise ValidationError(f"Family at index {idx} must be an object")
        fkeys = set(fam.keys())
        if fkeys != EXPECTED_FAMILY_KEYS:
            raise ValidationError(
                f"Family {fam.get('id', idx)!r} keys mismatch: "
                f"missing={sorted(EXPECTED_FAMILY_KEYS - fkeys)}, "
                f"extra={sorted(fkeys - EXPECTED_FAMILY_KEYS)}"
            )

        fid = fam["id"]
        if not isinstance(fid, str) or not fid.strip():
            raise ValidationError(f"Family at index {idx} has invalid id {fid!r}")
        if fid in seen_family_ids:
            raise ValidationError(f"Duplicate family id: {fid!r}")
        seen_family_ids.add(fid)

        for str_fld in ("title", "family", "phase", "task", "required_result", "domain"):
            if not isinstance(fam[str_fld], str) or not fam[str_fld].strip():
                raise ValidationError(f"Family {fid}.{str_fld} must be a non-empty string")

        domain = fam["domain"]
        if domain not in ("Machine learning", "General computing"):
            raise ValidationError(f"Family {fid} has unexpected domain {domain!r}")
        domains[domain] += 1

        col = fam["family"]
        collections[col] += 1
        collection_domains.setdefault(col, set()).add(domain)

        if fam["publication"] != "draft":
            raise ValidationError(
                f"Family {fid} must have publication=='draft', got {fam['publication']!r}"
            )
        if fam["record_enabled"] is not False:
            open_races += 1
            raise ValidationError(
                f"Family {fid} must have record_enabled is False, got {fam['record_enabled']!r}"
            )
        if fam["dispatch_enabled"] is not False:
            dispatched_races += 1
            raise ValidationError(
                f"Family {fid} must have dispatch_enabled is False, got {fam['dispatch_enabled']!r}"
            )

        wu = fam["proposed_work_unit"]
        if wu is None:
            null_work_unit_families.append(fid)
        elif not isinstance(wu, str) or not wu.strip():
            raise ValidationError(
                f"Family {fid}.proposed_work_unit must be a non-empty string or null"
            )

        if fam["phase"] == "launch_benchmark":
            launch_benchmark_families.append(fid)

        ref_ids = fam["reference_ids"]
        if not isinstance(ref_ids, list) or not ref_ids:
            raise ValidationError(f"Family {fid}.reference_ids must be a non-empty list")
        for rid in ref_ids:
            if not isinstance(rid, str) or rid not in references:
                raise ValidationError(f"Family {fid} references unknown reference_id {rid!r}")

        cases = fam["cases"]
        if not isinstance(cases, list) or not cases:
            raise ValidationError(f"Family {fid}.cases must be a non-empty list")
        if len(cases) != 3:
            families_without_3_cases[fid] = len(cases)
        for case in cases:
            if not isinstance(case, dict) or set(case.keys()) != {"case_id", "shape"}:
                raise ValidationError(f"Invalid case object in family {fid}: {case!r}")
            cid = case["case_id"]
            if not isinstance(cid, str) or not cid.startswith(f"{fid}-"):
                raise ValidationError(
                    f"Case id {cid!r} must be a string starting with '{fid}-'"
                )
            if cid in seen_case_ids:
                raise ValidationError(f"Duplicate case_id: {cid!r}")
            seen_case_ids.add(cid)
            shape = case["shape"]
            if not isinstance(shape, dict) or not shape:
                raise ValidationError(f"Case {cid}.shape must be a non-empty object")
            for sk, sv in shape.items():
                if not isinstance(sk, str) or not sk:
                    raise ValidationError(f"Case {cid} has invalid shape key {sk!r}")
                if isinstance(sv, bool) or not isinstance(sv, (int, float, str)):
                    raise ValidationError(
                        f"Case {cid}.shape.{sk} has unsupported value {sv!r}"
                    )
                if isinstance(sv, (int, float)) and (not math.isfinite(sv) or sv <= 0):
                    raise ValidationError(
                        f"Case {cid}.shape.{sk} must be positive and finite, got {sv!r}"
                    )
            total_cases += 1

    # Verify queue references
    queue = registry["queue"]
    if not isinstance(queue, dict):
        raise ValidationError("Registry 'queue' must be an object")
    for qkey in ("first", "prepare_next"):
        qlist = queue.get(qkey)
        if not isinstance(qlist, list) or not qlist:
            raise ValidationError(f"Registry queue.{qkey} must be a non-empty list")
        for fid in qlist:
            if fid not in seen_family_ids:
                raise ValidationError(f"queue.{qkey} references unknown family {fid!r}")

    # Verify exact required counts
    actual_counts = {
        "families": len(families),
        "collections": len(collections),
        "machine_learning": domains["Machine learning"],
        "general_computing": domains["General computing"],
        "cases": total_cases,
        "open_races": open_races,
        "dispatched_races": dispatched_races,
    }
    for key, actual in actual_counts.items():
        if actual != EXPECTED_COUNTS[key]:
            raise ValidationError(
                f"Registry count mismatch for {key}: expected {EXPECTED_COUNTS[key]}, got {actual}"
            )

    # Verify tutorials & replay deterministic baseline/example/negative checks
    tutorials = registry["tutorials"]
    if not isinstance(tutorials, list):
        raise ValidationError("Registry 'tutorials' must be a list")
    if len(tutorials) != EXPECTED_COUNTS["tutorials"]:
        raise ValidationError(
            f"Expected {EXPECTED_COUNTS['tutorials']} tutorials, got {len(tutorials)}"
        )

    seen_tutorials: set[str] = set()
    tutorial_scores: dict[str, dict[str, Any]] = {}
    demo_ternary_negative_is_prose = False

    for tut in tutorials:
        if not isinstance(tut, dict):
            raise ValidationError("Tutorial entry must be an object")
        tid = tut.get("id")
        if tid not in TUTORIAL_IDS or tid in seen_tutorials:
            raise ValidationError(f"Unexpected or duplicate tutorial id: {tid!r}")
        seen_tutorials.add(tid)

        related_case = tut.get("related_case")
        if related_case not in seen_case_ids:
            raise ValidationError(
                f"Tutorial {tid} related_case {related_case!r} does not exist in families"
            )

        base_res = score_plan(tid, tut["baseline"], registry=registry)
        if base_res["cost"] != tut["baseline_cost"]:
            raise ValidationError(
                f"Tutorial {tid} baseline cost mismatch: computed {base_res['cost']}, expected {tut['baseline_cost']}"
            )
        ex_res = score_plan(tid, tut["example"], registry=registry)
        if ex_res["cost"] != tut["example_cost"]:
            raise ValidationError(
                f"Tutorial {tid} example cost mismatch: computed {ex_res['cost']}, expected {tut['example_cost']}"
            )

        negative_plan = tut["negative"]
        if tid == "demo-ternary" and isinstance(negative_plan, str):
            demo_ternary_negative_is_prose = True
            mutated = {
                "ops": [list(op) for op in tut["example"]["ops"]],
                "out": list(tut["example"]["out"]),
            }
            mutated["out"][0] = 0
            negative_to_test: Any = mutated
        else:
            negative_to_test = negative_plan

        neg_rejected = False
        try:
            score_plan(tid, negative_to_test, registry=registry)
        except ValidationError:
            neg_rejected = True
        if not neg_rejected:
            raise ValidationError(
                f"Tutorial {tid} negative case was unexpectedly accepted"
            )

        tutorial_scores[tid] = {
            "related_case": related_case,
            "baseline_cost": base_res["cost"],
            "example_cost": ex_res["cost"],
            "negative_rejected": True,
        }

    if seen_tutorials != TUTORIAL_IDS:
        raise ValidationError(
            f"Tutorial IDs mismatch: expected {sorted(TUTORIAL_IDS)}, got {sorted(seen_tutorials)}"
        )

    spanning = sorted(
        col for col, dset in collection_domains.items() if len(dset) > 1
    )

    return {
        "schema_version": registry["schema_version"],
        "counts": {
            **actual_counts,
            "tutorials": len(tutorials),
            "references": len(references),
        },
        "tutorials": tutorial_scores,
        "observations": {
            "launch_benchmark_families": sorted(launch_benchmark_families),
            "null_work_unit_families": sorted(null_work_unit_families),
            "collections_spanning_multiple_domains": spanning,
            "families_without_3_cases": dict(sorted(families_without_3_cases.items())),
            "demo_ternary_negative_is_prose": demo_ternary_negative_is_prose,
        },
    }


def validate_all_schemas(schemas_dir: Path = DEFAULT_SCHEMAS_DIR) -> list[str]:
    """Load and validate metadata for all *.schema.json files."""
    if not schemas_dir.is_dir():
        raise ValidationError(f"Schemas directory not found: {schemas_dir}")
    paths = sorted(schemas_dir.glob("*.schema.json"))
    if not paths:
        raise ValidationError(f"No schema files found in {schemas_dir}")
    seen_ids: set[str] = set()
    names: list[str] = []
    for p in paths:
        doc = load_json_strict(
            p, max_bytes=MAX_SCHEMA_BYTES, max_depth=MAX_SCHEMA_DEPTH
        )
        validate_schema_document(doc, label=p.name)
        sid = doc["$id"]
        if sid in seen_ids:
            raise ValidationError(f"Duplicate schema $id {sid!r} in {p.name}")
        seen_ids.add(sid)
        names.append(p.name)
    return names


def validate_all_specs(
    specs_dir: Path = DEFAULT_SPECS_DIR,
    *,
    registry: dict[str, Any] | None = None,
) -> dict[str, list[str]]:
    """Validate all tutorial and draft spec files and verify safety invariants."""
    if not specs_dir.is_dir():
        raise ValidationError(f"Specs directory not found: {specs_dir}")

    reg = load_registry() if registry is None else registry
    family_map = {f["id"]: f for f in reg["families"]}
    tutorial_map = {t["id"]: t for t in reg["tutorials"]}

    tut_dir = specs_dir / "tutorials"
    draft_dir = specs_dir / "drafts"
    if not tut_dir.is_dir() or not draft_dir.is_dir():
        raise ValidationError(
            f"Expected 'tutorials/' and 'drafts/' subdirectories in {specs_dir}"
        )

    validated_tutorials: list[str] = []
    for p in sorted(tut_dir.glob("*.json")):
        spec = load_json_strict(
            p, max_bytes=MAX_SCHEMA_BYTES, max_depth=MAX_SCHEMA_DEPTH
        )
        if not isinstance(spec, dict):
            raise ValidationError(f"{p.name}: tutorial spec must be an object")
        tid = spec.get("id")
        if tid not in tutorial_map:
            raise ValidationError(f"{p.name}: unknown tutorial id {tid!r}")
        if spec.get("status") != "tutorial":
            raise ValidationError(f"{p.name}: tutorial status must be 'tutorial'")
        if spec.get("ranked") is not False:
            raise ValidationError(f"{p.name}: tutorial ranked must be false")
        if spec.get("record_enabled") is not False or spec.get("dispatch_enabled") is not False:
            raise ValidationError(
                f"{p.name}: tutorial must have record_enabled=false and dispatch_enabled=false"
            )
        reg_tut = tutorial_map[tid]
        if spec.get("baseline_cost") != reg_tut["baseline_cost"]:
            raise ValidationError(f"{p.name}: baseline_cost mismatch against registry")
        if spec.get("example_cost") != reg_tut["example_cost"]:
            raise ValidationError(f"{p.name}: example_cost mismatch against registry")
        base_score = score_plan(tid, spec["baseline"], registry=reg)
        ex_score = score_plan(tid, spec["example"], registry=reg)
        if base_score["cost"] != spec["baseline_cost"] or ex_score["cost"] != spec["example_cost"]:
            raise ValidationError(f"{p.name}: scorer output mismatch")
        neg_val = spec.get("negative_plan", spec.get("negative"))
        neg_rejected = False
        try:
            score_plan(tid, neg_val, registry=reg)
        except ValidationError:
            neg_rejected = True
        if not neg_rejected:
            raise ValidationError(f"{p.name}: tutorial negative plan was not rejected")
        validated_tutorials.append(p.name)

    manifest_schema = load_json_strict(
        DEFAULT_SCHEMAS_DIR / "race-manifest.schema.json",
        max_bytes=MAX_SCHEMA_BYTES,
        max_depth=MAX_SCHEMA_DEPTH,
    )
    validated_drafts: list[str] = []
    for p in sorted(draft_dir.glob("*.json")):
        spec = load_json_strict(
            p, max_bytes=MAX_SCHEMA_BYTES, max_depth=MAX_SCHEMA_DEPTH
        )
        if not isinstance(spec, dict):
            raise ValidationError(f"{p.name}: draft spec must be an object")
        validate_against_schema(spec, manifest_schema, path=p.name)
        fid = spec["race_id"]
        if fid not in family_map:
            raise ValidationError(f"{p.name}: unknown family race_id {fid!r}")
        if spec.get("status") != "draft":
            raise ValidationError(f"{p.name}: draft spec must have status=='draft'")
        if spec.get("record_enabled") is not False:
            raise ValidationError(f"{p.name}: draft spec must have record_enabled is false")
        if spec.get("dispatch_enabled") is not False:
            raise ValidationError(f"{p.name}: draft spec must have dispatch_enabled is false")
        blockers = spec.get("blockers")
        if not isinstance(blockers, list) or not blockers or not all(
            isinstance(b, str) and b.strip() for b in blockers
        ):
            raise ValidationError(f"{p.name}: draft spec must declare non-empty 'blockers'")
        reg_fam = family_map[fid]
        if spec.get("proposed_work_unit") != reg_fam["proposed_work_unit"]:
            raise ValidationError(
                f"{p.name}: proposed_work_unit mismatch against registry "
                f"({spec.get('proposed_work_unit')!r} vs {reg_fam['proposed_work_unit']!r})"
            )
        if spec.get("cases") != reg_fam["cases"]:
            raise ValidationError(f"{p.name}: cases mismatch against registry")
        if spec.get("domain") != reg_fam["domain"]:
            raise ValidationError(f"{p.name}: domain mismatch against registry")
        if spec.get("collection") != reg_fam["family"]:
            raise ValidationError(f"{p.name}: collection mismatch against registry")
        if spec.get("phase") != reg_fam["phase"]:
            raise ValidationError(f"{p.name}: phase mismatch against registry")
        if spec.get("proposed_work_unit") is None and spec.get("timing_only") is not True:
            raise ValidationError(
                f"{p.name}: null proposed_work_unit requires timing_only=true"
            )
        validated_drafts.append(p.name)

    return {"tutorials": validated_tutorials, "drafts": validated_drafts}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate the Race to Zero problem registry, JSON schemas, and specs."
    )
    parser.add_argument(
        "--registry",
        type=Path,
        default=DEFAULT_PROBLEMS_PATH,
        help="Path to problems.json (default: challenges/registry/problems.json)",
    )
    parser.add_argument(
        "--schemas-dir",
        type=Path,
        default=DEFAULT_SCHEMAS_DIR,
        help="Path to JSON schemas directory (default: challenges/schemas)",
    )
    parser.add_argument(
        "--specs-dir",
        type=Path,
        default=DEFAULT_SPECS_DIR,
        help="Path to specs directory (default: challenges/specs)",
    )
    parser.add_argument(
        "--registry-only",
        action="store_true",
        help="Only validate the registry file, skipping schemas and specs.",
    )
    args = parser.parse_args(argv)

    try:
        reg = load_registry(args.registry)
        summary = validate_registry(reg, path=args.registry)
        counts = summary["counts"]
        obs = summary["observations"]
        print(f"Registry schema_version: {summary['schema_version']}")
        print(f"Families: {counts['families']}")
        print(f"Collections: {counts['collections']}")
        print(f"Machine learning: {counts['machine_learning']}")
        print(f"General computing: {counts['general_computing']}")
        print(f"Total cases: {counts['cases']}")
        print(f"Tutorials: {counts['tutorials']}")
        print(f"References: {counts['references']}")
        print(f"Open races (record_enabled): {counts['open_races']}")
        print(f"Dispatched races (dispatch_enabled): {counts['dispatched_races']}")
        for tid in ("demo-spmv", "demo-causal", "demo-ternary"):
            ts = summary["tutorials"][tid]
            print(
                f"Tutorial {tid} ({ts['related_case']}): "
                f"baseline={ts['baseline_cost']}, example={ts['example_cost']}, "
                f"negative_rejected={ts['negative_rejected']}"
            )
        print(
            "Observations: "
            f"launch_benchmark={obs['launch_benchmark_families']}, "
            f"null_work_unit={obs['null_work_unit_families']}, "
            f"multi_domain_collections={obs['collections_spanning_multiple_domains']}, "
            f"non_3_case_families={obs['families_without_3_cases']}, "
            f"demo_ternary_negative_is_prose={obs['demo_ternary_negative_is_prose']}"
        )

        if not args.registry_only:
            schema_names = validate_all_schemas(args.schemas_dir)
            print(f"Schemas validated: {len(schema_names)}")
            spec_names = validate_all_specs(args.specs_dir, registry=reg)
            print(
                f"Specs validated: {len(spec_names['tutorials'])} tutorials, "
                f"{len(spec_names['drafts'])} drafts"
            )

        print("VALIDATION: PASS")
        return 0
    except ValidationError as exc:
        print(f"VALIDATION: FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
